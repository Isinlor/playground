#!/usr/bin/env python3
"""Proof-worksheet compiler for set.mm extensions.

Source format (file *.src):
  Raw Metamath text is copied through verbatim (and loaded into the
  in-memory database), except for theorem blocks:

    @thm LABEL
    @desc free text (one or more lines)
    @hyp HLABEL |- expr
    @dv x y z
    STEP LABEL [REF ...] :: |- expr
    ...
    @end

  The last step is the theorem's conclusion.  REFs are step names or
  hypothesis labels.

  LABEL may be '?'.  With REFs, the tool picks an assertion whose
  hypotheses are exactly those REFs (any order).  Without REFs, it picks
  hypotheses among the earlier steps, and proves small side goals (such as
  `A e. _V`) by a depth-limited search.  A named LABEL that is unknown or
  does not match is replaced the same way.  Each replacement is reported
  on stderr (AUTO / FIX) so it can be written back into the source.
  Special labels: !cong (equality congruence), !lw (membership in LW).
"""
import sys, os, os, re, time, pickle, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mmdb import DB, load_setmm, ParseError, tokenize

SETMM = os.environ.get("SETMM", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "set.mm"))
CACHE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "setmm.pkl")


_dvt = os.environ.get("MMDVTRACE")
_DVTRACE = None
if _dvt:
    _a, _b = _dvt.split(";")
    _DVTRACE = (set(_a.split(",")), set(frozenset(x.split("-")) for x in _b.split(",")))

_FASTCHECK = bool(os.environ.get("MMFASTCHECK"))

_OPEN = frozenset(("(", "<.", "{"))
_CLOSE = frozenset((")", ">.", "}"))


class BuildError(Exception):
    pass


class Tool:
    writeback = []

    def tree_of_syn(self, pf):
        lab, ch = pf
        if not hasattr(self, "_flrev"):
            self._flrev = {fl[0]: v for v, fl in self.db.floats.items()}
        if lab in self._flrev:
            return ("$V", self._flrev[lab])
        a = self.db.assertions[lab]
        return (lab, tuple(self.tree_of_syn(c) for c in ch))

    def proof_steps(self, pf, stepnames, prefix, out):
        """Render a proof tree as worksheet steps; returns the step name."""
        for nm, p0 in stepnames:
            if p0 is pf:
                return nm
        lab, ch = pf
        a = self.db.assertions[lab]
        sub = {}
        refs = []
        k = 0
        for kind, idx in a.hypexprs:
            if kind == "f":
                fl, ftc, fv = a.fhyps[idx]
                sub[fv] = self.tree_of_syn(ch[k])
            else:
                refs.append(self.proof_steps(ch[k], stepnames, prefix, out))
            k += 1
        concl = self.atrees(lab)[0]
        stmt = self.inst(concl, sub)
        name = "%s_%d" % (prefix, len(out) + 1)
        out.append("%s %s %s :: |- %s" % (name, lab, " ".join(refs), " ".join(self.db.tree_str(stmt))))
        return name

    def __init__(self):
        self.db = load_setmm(SETMM, CACHE)
        extra = os.environ.get("LEANMM")
        if extra:
            with open(extra) as f:
                txt = f.read().replace("$[ set.mm $]", "")
            self.db.load_text(txt)
        self.db.build_grammar()
        self.ptree = {}
        self.index = None
        self._cong_memo = None      # (phi, tsubst memo) left by fast_cong_target for cong_top
        self._rmemo = {}            # id of a tree -> (tree, its text), reset per theorem
        self._tpls = {}

    # ---------------- parsing helpers
    def parse_stmt(self, tc, expr):
        if tc == "|-":
            return self.db.parse("wff", expr)
        return self.db.parse(tc, expr)

    def atrees(self, label):
        if label in self.ptree:
            return self.ptree[label]
        a = self.db.assertions[label]
        concl = self.parse_stmt(a.tc, a.expr)
        hyps = [self.parse_stmt(tc, e) for (l, tc, e) in a.ehyps]
        self.ptree[label] = (concl, hyps)
        return self.ptree[label]

    # ---------------- matching
    def match(self, pat, tgt, sub):
        if pat[0] == "$V":
            v = pat[1]
            if v in sub:
                return sub[v] == tgt
            if self.db.vartc.get(v) == "setvar" and tgt[0] != "$V":
                return False
            sub[v] = tgt
            return True
        if tgt[0] != pat[0]:
            return False
        for pc, tc in zip(pat[1], tgt[1]):
            if not self.match(pc, tc, sub):
                return False
        return True

    def try_assertion(self, label, tgt, reftrees):
        a = self.db.assertions[label]
        if a.tc != "|-" or len(a.ehyps) != len(reftrees):
            return None
        concl, hyps = self.atrees(label)
        sub = {}
        if not self.match(concl, tgt, sub):
            return None
        for h, r in zip(hyps, reftrees):
            if not self.match(h, r, sub):
                return None
        return sub

    def build_index(self):
        if self.index is not None:
            for lab in self.db.order[self.indexed_upto:]:
                a = self.db.assertions.get(lab)
                if a is None or a.tc != "|-":
                    continue
                try:
                    root = self.atrees(lab)[0][0]
                except ParseError:
                    continue
                self.index.setdefault(root, []).append(lab)
            self.indexed_upto = len(self.db.order)
            return
        cache = os.path.join(os.path.dirname(os.path.abspath(__file__)), "index.pkl")
        if os.path.exists(cache) and os.path.getmtime(cache) > os.path.getmtime(CACHE):
            with open(cache, "rb") as f:
                self.ptree.update(pickle.load(f))
        else:
            for lab in self.db.order:
                a = self.db.assertions[lab]
                if a.tc == "|-":
                    try:
                        self.atrees(lab)
                    except ParseError:
                        pass
            with open(cache, "wb") as f:
                pickle.dump(self.ptree, f, protocol=pickle.HIGHEST_PROTOCOL)
        self.index = {}
        for lab in self.db.order:
            a = self.db.assertions[lab]
            if a.tc != "|-":
                continue
            if lab not in self.ptree:
                try:
                    self.atrees(lab)
                except ParseError:
                    continue
            root = self.ptree[lab][0][0]
            self.index.setdefault(root, []).append(lab)
        self.indexed_upto = len(self.db.order)

    def search(self, tgt, reftrees, limit=30, allow_perm=True):
        self.build_index()
        cands = self.index.get(tgt[0], []) + self.index.get("$V", [])
        out = []
        for lab in cands:
            a = self.db.assertions[lab]
            if len(a.ehyps) != len(reftrees):
                continue
            perms = [tuple(range(len(reftrees)))]
            if allow_perm and 1 < len(reftrees) <= 4:
                perms = list(itertools.permutations(range(len(reftrees))))
            for perm in perms:
                rt = [reftrees[i] for i in perm]
                sub = self.try_assertion(lab, tgt, rt)
                if sub is not None:
                    out.append((lab, perm))
                    break
            if len(out) >= limit:
                break
        return out

    # ---------------- statements computed instead of parsed
    def _tpl(self, lab):
        """the syntax axiom's tokens with each variable replaced by its child index"""
        r = self._tpls.get(lab)
        if r is None:
            a = self.db.assertions[lab]
            varpos = {fv: k for k, (fl, ftc, fv) in enumerate(a.fhyps)}
            r = self._tpls[lab] = tuple(varpos[x] if x in varpos else x for x in a.expr)
        return r

    def _render(self, t):
        """the text of tree t, memoized by subtree object for the current theorem"""
        m = self._rmemo
        r = m.get(id(t))
        if r is not None and r[0] is t:
            return r[1]
        if t[0] == "$V":
            s = t[1]
        else:
            tpl = self._tpls.get(t[0]) or self._tpl(t[0])
            ch = t[1]
            s = " ".join([it if type(it) is str else self._render(ch[it]) for it in tpl])
        m[id(t)] = (t, s)
        return s

    def _first_tok(self, t):
        while t[0] != "$V":
            it = self._tpl(t[0])[0]
            if type(it) is str:
                return it
            t = t[1][it]
        return t[1]

    def _flat(self, lab):
        """the tokens of lab's conclusion: ('c', constant) and ('v', variable) items"""
        fl = self.__dict__.setdefault("_flats", {})
        r = fl.get(lab)
        if r is None:
            out = []

            def walk(t):
                if t[0] == "$V":
                    out.append(("v", t[1]))
                    return
                for it in self._tpl(t[0]):
                    if type(it) is str:
                        out.append(("c", it))
                    else:
                        walk(t[1][it])

            walk(self.atrees(lab)[0])
            r = fl[lab] = tuple(out)
        return r

    @staticmethod
    def _depths(expr):
        """depths[i]: the number of brackets open before token i"""
        d = [1 if x in _OPEN else (-1 if x in _CLOSE else 0) for x in expr]
        return list(itertools.accumulate(d, initial=0))

    @staticmethod
    def _find_at_depth(expr, tok, start, d, depths):
        i = start
        while True:
            try:
                i = expr.index(tok, i)
            except ValueError:
                return -1
            if depths[i] == d:
                return i
            i += 1

    def fast_target(self, lab, tc, expr, reftrees):
        """The step's tree computed from lab and the trees of its hypotheses (in the given
        order), with the variables they leave open parsed from their spans of the text,
        if the result prints as expr; else None."""
        a = self.db.assertions[lab]
        if tc != "|-" or a.tc != "|-" or len(a.ehyps) != len(reftrees):
            return None
        try:
            concl, hyps = self.atrees(lab)
            items = self._flat(lab)
        except ParseError:
            return None
        sub = {}
        for h, r in zip(hyps, reftrees):
            if not self.match(h, r, sub):
                return None
        db = self.db
        n = len(expr)
        S = " ".join(expr)
        L = len(S)
        nit = len(items)
        pos = 0             # token position
        cpos = 0            # its character position in S
        depths = None
        for k in range(nit):
            kind, x = items[k]
            if kind == "c":
                if pos >= n or expr[pos] != x:
                    return None
                pos += 1
                cpos += len(x) + 1
                continue
            t = sub.get(x)
            if t is not None:
                r = self._render(t)
                e = cpos + len(r)
                if not S.startswith(r, cpos) or (e < L and S[e] != " "):
                    return None
                pos += r.count(" ") + 1
                cpos = e + 1
                continue
            if pos >= n:
                return None
            vtc = db.vartc.get(x)
            if vtc == "setvar":
                end = pos + 1
            elif k + 1 == nit:
                end = n
            else:
                nk, nx = items[k + 1]
                if nk == "c":
                    anchor = nx
                else:
                    t2 = sub.get(nx)
                    if t2 is None:
                        return None
                    anchor = self._first_tok(t2)
                if depths is None:
                    depths = self._depths(expr)
                end = self._find_at_depth(expr, anchor, pos + 1, depths[pos], depths)
                if end < 0:
                    return None
            span = expr[pos:end]
            try:
                tr = db.parse(vtc, span)
            except ParseError:
                return None
            if vtc == "setvar" and tr[0] != "$V":
                return None
            sub[x] = tr
            pos = end
            cpos += len(" ".join(span)) + 1
        if pos != n:
            return None
        return self.inst(concl, sub)

    def fast_cong_target(self, tc, expr):
        """The tree of a !cong step ( A = B -> ( T1 <-> T2 ) ) or ( A = B -> T1 = T2 ):
        A = B and T1 parsed, T2 computed by substitution and compared with the text."""
        n = len(expr)
        if tc != "|-" or n < 7 or expr[0] != "(" or expr[-1] != ")":
            return None
        db = self.db
        depths = self._depths(expr)
        i = self._find_at_depth(expr, "->", 1, 1, depths)
        if i < 0 or i + 1 >= n - 1:
            return None
        j = -1
        if expr[i + 1] == "(" and expr[n - 2] == ")" and min(depths[i + 2:n - 1]) >= 2:
            j = self._find_at_depth(expr, "<->", i + 2, 2, depths)
            if j >= n - 2:
                j = -1
        if j >= 0:
            rel, ttc, s1, e1, s2, e2 = "wb", "wff", i + 2, j, j + 1, n - 2
        else:
            j = self._find_at_depth(expr, "=", i + 1, 1, depths)
            if j < 0 or j >= n - 1:
                return None
            rel, ttc, s1, e1, s2, e2 = "wceq", "class", i + 1, j, j + 1, n - 1
        try:
            phi = db.parse("wff", expr[1:i])
            t1 = db.parse(ttc, expr[s1:e1])
        except ParseError:
            return None
        if phi[0] != "wceq":
            return None
        if phi[1][0][0] == "cv":
            v = phi[1][0][1][0][1]
        else:
            v = phi[1][0]
        rep = phi[1][1]
        memo = {}
        t2 = self.tsubst_m(t1, v, rep, memo)
        if self._render(t2) != " ".join(expr[s2:e2]):
            return None
        tgt = ("wi", (phi, (rel, (t1, t2))))
        self._cong_memo = (phi, memo)
        return tgt

    # ---------------- proof trees
    def syn_proof(self, tree):
        # memoized by object within a theorem (compile_thm resets it): parse trees share
        # their subterms (mmdb's caches), and the memo keeps each tree alive, so an id is
        # never reused for another tree
        memo = self.__dict__.setdefault("_synmemo", {})
        r = memo.get(id(tree))
        if r is not None and r[0] is tree:
            return r[1]
        if tree[0] == "$V":
            fl = self.db.floats[tree[1]][0]
            out = (fl, ())
        else:
            out = (tree[0], tuple(self.syn_proof(c) for c in tree[1]))
        memo[id(tree)] = (tree, out)
        return out

    def show(self, label):
        a = self.db.assertions[label]
        s = []
        for (l, tc, e) in a.ehyps:
            s.append("   %s $e %s %s" % (l, tc, " ".join(e)))
        s.append("   %s $%s %s %s" % (label, a.kind, a.tc, " ".join(a.expr)))
        if a.dv:
            s.append("   dv: " + " ".join("{%s}" % ",".join(sorted(p)) for p in a.dv))
        return "\n".join(s)

    # ---------------- theorem compilation
    def compile_thm(self, thm):
        self._synmemo = {}
        self._rmemo = {}
        name = thm["name"]
        db = self.db
        hyps = thm["hyps"]          # list of (label, tc, expr)
        steps = thm["steps"]        # list of (stepname, label, refs, tc, expr, lineno)
        trees = {}
        proofs = {}
        hypinfo = {}
        for (hl, tc, e) in hyps:
            trees[hl] = self.parse_stmt(tc, e)
            proofs[hl] = (hl, ())
            hypinfo[hl] = (tc, e)
        need_dv = set(frozenset(p) for p in thm["dv"])
        self._cong_dv = need_dv
        for (sn, lab, refs, tc, expr, ln) in steps:
            # fast paths: the statement is computed (from the lemma and the trees of its
            # hypotheses, or for !cong by substitution) and compared with the text token by
            # token; a tree that prints as the text is its parse (set.mm's grammar is
            # unambiguous), so on agreement the parse is skipped, and on any failure the
            # step goes through the parser as before
            tgt = None
            if lab == "!cong":
                tgt = self.fast_cong_target(tc, expr)
            elif lab in db.assertions and "?" not in refs and all(r in trees for r in refs):
                tgt = self.fast_target(lab, tc, expr, [trees[r] for r in refs])
            if tgt is not None and _FASTCHECK:
                if tgt != self.parse_stmt(tc, expr):
                    raise BuildError("%s step %s (line %d): fast path disagrees with the parser" % (name, sn, ln))
            if tgt is None:
                try:
                    tgt = self.parse_stmt(tc, expr)
                except ParseError as ex:
                    raise BuildError("%s step %s (line %d): %s" % (name, sn, ln, ex))
            trees[sn] = tgt
            if "?" in refs:
                # LABEL ? : use LABEL, choosing its hypotheses among earlier steps
                refs = [r for r in refs if r != "?"]
                if lab in db.assertions and lab in self.ptree or (lab in db.assertions and self._ensure_tree(lab)):
                    lconcl, lhyps = self.ptree[lab]
                    sub0 = {}
                    if self.match(lconcl, tgt, sub0):
                        avail = [(k, trees[k]) for k in reversed(list(trees.keys())) if k != sn]
                        r0 = self.match_hyps(lhyps, avail, sub0, [])
                        if r0 is not None and self.dv_ok(lab, r0[1]):
                            refs = r0[0]
                            Tool.writeback.append({"thm": name, "step": sn, "label": lab, "refs": list(refs)})
                            sys.stderr.write("AUTO %s %s -> %s %s\n" % (name, sn, lab, " ".join(refs)))
                if not refs and lab in db.assertions and db.assertions[lab].ehyps:
                    lab = "?"
            for r in refs:
                if r not in trees:
                    raise BuildError("%s step %s: unknown ref %s" % (name, sn, r))
            reftrees = [trees[r] for r in refs]
            if lab == "!lw":
                try:
                    if tgt[0] != "wcel" or tgt[1][1] != ("clw", ()):
                        raise BuildError("!lw: expected X e. LW")
                    # refs may supply ` X e. LW ` for subterms that are not closed (variables)
                    known = {}
                    for r in refs:
                        rt = trees[r]
                        if rt[0] == "wcel" and rt[1][1] == ("clw", ()):
                            known[rt[1][0]] = (rt, proofs[r])
                    proofs[sn] = self.lwprove(tgt[1][0], known)[1]
                except BuildError as ex:
                    raise BuildError("%s step %s (line %d): %s" % (name, sn, ln, ex))
                continue
            if lab == "!cong":
                try:
                    proofs[sn] = self.cong_top(tgt)
                except BuildError as ex:
                    raise BuildError("%s step %s (line %d): %s" % (name, sn, ln, ex))
                continue
            if lab == "?" or lab not in db.assertions:
                avail = [(k, trees[k]) for k in reversed(list(trees.keys())) if k != sn]
                r = self.resolve(tgt, refs, reftrees, avail)
                if r is not None:
                    lab, refs = r
                    reftrees = [trees[x] for x in refs]
                    sys.stderr.write("AUTO %s %s -> %s %s\n" % (name, sn, lab, " ".join(refs)))
                    Tool.writeback.append({"thm": name, "step": sn, "label": lab, "refs": list(refs)})
                elif not refs:
                    av2 = [(trees[k], proofs[k]) for k in reversed(list(trees.keys())) if k != sn and k in proofs]
                    pf = self.prove_deep(tgt, av2, need_dv)
                    if pf is not None:
                        sys.stderr.write("AUTO %s %s -> %s (search)\n" % (name, sn, pf[0]))
                        self._record_search(name, sn, pf, proofs, tgt)
                        proofs[sn] = pf
                        continue
            if lab == "?" or lab not in db.assertions:
                if lab != "?":
                    msg = "unknown label %s; " % lab
                else:
                    msg = ""
                res = self.search(tgt, reftrees)
                lines = [msg + "%s step %s (line %d) candidates:" % (name, sn, ln)]
                for l, perm in res:
                    lines.append("  %s perm=%s" % (l, perm))
                    lines.append(self.show(l))
                raise BuildError("\n".join(lines))
            sub = self.try_assertion(lab, tgt, reftrees)
            if sub is None and 1 < len(refs) <= 5:
                for perm in itertools.permutations(range(len(refs))):
                    rt = [reftrees[i] for i in perm]
                    sub = self.try_assertion(lab, tgt, rt)
                    if sub is not None:
                        refs = [refs[i] for i in perm]
                        reftrees = rt
                        break
            if sub is None:
                avail = [(k, trees[k]) for k in reversed(list(trees.keys())) if k != sn]
                r = self.resolve(tgt, refs, reftrees, avail)
                if r is not None:
                    sys.stderr.write("FIX %s %s: %s -> %s %s\n" % (name, sn, lab, r[0], " ".join(r[1])))
                    Tool.writeback.append({"thm": name, "step": sn, "label": r[0], "refs": list(r[1])})
                    lab, refs = r
                    reftrees = [trees[x] for x in refs]
                    sub = self.try_assertion(lab, tgt, reftrees)
                else:
                    pref = [(trees[k], proofs[k]) for k in refs if k in proofs]
                    rest = [(trees[k], proofs[k]) for k in reversed(list(trees.keys()))
                            if k != sn and k in proofs and k not in refs]
                    pf = self.prove_deep(tgt, pref + rest, need_dv)
                    if pf is not None:
                        sys.stderr.write("FIX %s %s: %s -> %s (search)\n" % (name, sn, lab, pf[0]))
                        self._record_search(name, sn, pf, proofs, tgt)
                        proofs[sn] = pf
                        continue
            if sub is None:
                a = db.assertions[lab]
                detail = self.diagnose(lab, tgt, reftrees)
                raise BuildError("%s step %s (line %d): %s does not match.\n%s\n%s" %
                                 (name, sn, ln, lab, self.show(lab), detail))
            a = db.assertions[lab]
            # dv conditions
            for p in a.dv:
                v1, v2 = tuple(p)
                vs1 = db.tree_vars(sub[v1])
                vs2 = db.tree_vars(sub[v2])
                for x in vs1:
                    for y in vs2:
                        if x == y:
                            raise BuildError("%s step %s: dv violation %s/%s both contain %s"
                                             % (name, sn, v1, v2, x))
                        need_dv.add(frozenset((x, y)))
                        if _DVTRACE and (name in _DVTRACE[0] or '*' in _DVTRACE[0]) and frozenset((x, y)) in _DVTRACE[1]:
                            sys.stderr.write("DVTRACE %s %s %s %s/%s %s-%s\n" % (name, sn, lab, v1, v2, x, y))
            ch = []
            ei = 0
            for kind, idx in a.hypexprs:
                if kind == "f":
                    fl, ftc, fv = a.fhyps[idx]
                    ch.append(self.syn_proof(sub[fv]))
                else:
                    ch.append(proofs[refs[idx]])
            proofs[sn] = (lab, tuple(ch))
        last = steps[-1]
        concl_tc, concl_expr = last[3], last[4]
        final = proofs[last[0]]
        # register theorem in db (frame: outer hyps + own e-hyps + dv)
        hyplist = list(db.outer_hyps) + [("e", hl, tc, e) for (hl, tc, e) in hyps]
        db._add_assertion(name, "p", concl_tc, tuple(concl_expr), hyplist, list(need_dv))
        a = db.assertions[name]
        text = self.emit(name, thm, a, final, need_dv, hyps, concl_tc, concl_expr)
        self._rmemo = {}
        return text

    def _record_search(self, name, sn, pf, proofs, tgt):
        stepnames = [(k, v) for k, v in proofs.items()]
        out = []
        self.proof_steps(pf, stepnames, sn + "x", out)
        # the last generated step proves the target: rename it to sn
        last = out[-1].split(" ", 1)
        oldname = last[0]
        out[-1] = sn + " " + last[1]
        out = [l.replace(" " + oldname + " ", " " + sn + " ") for l in out]
        Tool.writeback.append({"thm": name, "step": sn, "lines": out})

    # ---------------- automatic lemma resolution
    def _ensure_tree(self, lab):
        try:
            self.atrees(lab)
            return True
        except ParseError:
            return False

    def dv_ok(self, lab, sub):
        a = self.db.assertions[lab]
        for p in a.dv:
            v1, v2 = tuple(p)
            if v1 not in sub or v2 not in sub:
                continue
            if set(self.db.tree_vars(sub[v1])) & set(self.db.tree_vars(sub[v2])):
                return False
        return True

    def match_hyps(self, hyps, avail, sub, chosen):
        if not hyps:
            return list(chosen), sub
        h = hyps[0]
        for name, tree in avail:
            s2 = dict(sub)
            if self.match(h, tree, s2):
                r = self.match_hyps(hyps[1:], avail, s2, chosen + [name])
                if r is not None:
                    return r
        return None

    def resolve(self, tgt, refs, reftrees, avail, maxhyps=3, budget=6.0):
        """Find an assertion proving tgt.  With refs given, the hypotheses
        must be exactly those refs (any order); with no refs, hypotheses are
        chosen among avail (name, tree) pairs, newest first."""
        self.build_index()
        t0 = time.time()
        cands = self.index.get(tgt[0], []) + self.index.get("$V", [])
        best = None
        for lab in cands:
            a = self.db.assertions[lab]
            if a.tc != "|-" or lab not in self.ptree:
                continue
            nh = len(a.ehyps)
            concl, hyps = self.ptree[lab]
            sub = {}
            if not self.match(concl, tgt, sub):
                continue
            if refs:
                if nh != len(refs):
                    continue
                perms = itertools.permutations(range(nh)) if nh <= 4 else [tuple(range(nh))]
                for perm in perms:
                    s2 = dict(sub)
                    if all(self.match(h, reftrees[i], s2) for h, i in zip(hyps, perm)):
                        if self.dv_ok(lab, s2):
                            return lab, [refs[i] for i in perm]
            else:
                if nh > maxhyps:
                    continue
                # every variable of the hypotheses must be fixed by the
                # conclusion or by matching; reject lemmas that leave a
                # hypothesis variable unbound (cannot be emitted)
                r = self.match_hyps(hyps, avail, sub, [])
                if r is not None:
                    chosen, s2 = r
                    fv = set()
                    for h in hyps:
                        fv |= set(self.db.tree_vars(h))
                    if all(v in s2 for v in fv) and self.dv_ok(lab, s2):
                        if best is None or nh < best[2]:
                            best = (lab, chosen, nh)
                            if nh == 0:
                                break
            if time.time() - t0 > budget:
                break
        if best:
            return best[0], best[1]
        return None

    def build_proof(self, lab, sub, hypproofs):
        a = self.db.assertions[lab]
        ch = []
        for kind, idx in a.hypexprs:
            if kind == "f":
                fl, ftc, fv = a.fhyps[idx]
                ch.append(self.syn_proof(sub[fv]))
            else:
                ch.append(hypproofs[idx])
        return (lab, tuple(ch))

    def inst(self, t, sub):
        if t[0] == "$V":
            return sub.get(t[1])
        cs = []
        for c in t[1]:
            x = self.inst(c, sub)
            if x is None:
                return None
            cs.append(x)
        return (t[0], tuple(cs))

    def tsize(self, t):
        if t[0] == "$V":
            return 1
        return 1 + sum(self.tsize(c) for c in t[1])

    def _lemma_size(self, lab):
        ls = self.__dict__.setdefault("_lsizes", {})
        r = ls.get(lab)
        if r is None:
            r = ls[lab] = self.tsize(self.ptree[lab][0])
        return r

    @staticmethod
    def _size_le(t, lim):
        """tsize(t) <= lim, counting no further than lim + 1 nodes"""
        cnt = 0
        stack = [t]
        while stack:
            x = stack.pop()
            cnt += 1
            if cnt > lim:
                return False
            if x[0] != "$V":
                stack.extend(x[1])
        return True

    def prove_deep(self, tgt, avail, dvacc, maxdepth=3, budget=12.0):
        t0 = time.time()
        self._fail = set()
        for d in range(1, maxdepth + 1):
            acc = set()
            pf = self.prove_auto(tgt, avail, d, acc, t0, budget)
            if pf is not None:
                dvacc |= acc
                return pf
        return None

    GLUE = ["ax-mp", "syl", "a1i", "mpbi", "mpbir", "sylib", "sylibr", "sylbi", "sylbir",
            "syl2anc", "syl3anc", "mpbid", "mpbird", "eqtrd", "eqtrid", "eqtrdi",
            "sseldd", "sselda", "sseld", "eleqtrd", "eleqtrrd", "eqeltrd", "eqeltrrd",
            "jca", "adantr", "adantl", "simpl", "simpr", "mpd", "imp", "ex"]

    def _cands(self, tgt):
        """Assertions whose conclusion matches tgt: glue lemmas first, then
        the rest, most specific first."""
        cache = getattr(self, "_ccache", None)
        if cache is None:
            cache = self._ccache = {}
        if tgt in cache:
            return cache[tgt]
        glue = []
        for lab in self.GLUE:
            if lab in self.ptree:
                sub = {}
                if self.match(self.ptree[lab][0], tgt, sub):
                    glue.append((lab, sub))
        gl = set(self.GLUE)
        out = []
        for lab in self.index.get(tgt[0], []) + self.index.get("$V", []):
            if lab in gl:
                continue
            a = self.db.assertions[lab]
            if a.tc != "|-" or lab not in self.ptree:
                continue
            concl = self.ptree[lab][0]
            sub = {}
            if self.match(concl, tgt, sub):
                out.append((-self._lemma_size(lab), len(a.ehyps), lab, sub))
        out.sort(key=lambda x: (x[0], x[1]))
        res = glue + [(lab, sub) for _, _, lab, sub in out]
        if len(cache) > 20000:
            cache.clear()
        cache[tgt] = res
        return res

    def prove_auto(self, tgt, avail, depth, dvacc, t0, budget=8.0, maxhyps=3):
        """avail: list of (tree, proof).  Returns a proof or None."""
        for tr, pf in avail:
            if tr == tgt:
                return pf
        if depth <= 0:
            return None
        key = (tgt, depth)
        if key in self._fail:
            return None
        self.build_index()
        for lab, sub in self._cands(tgt):
            if time.time() - t0 > budget:
                return None
            a = self.db.assertions[lab]
            if len(a.ehyps) > maxhyps:
                continue
            concl, hyps = self.ptree[lab]
            sub = dict(sub)
            r = self._auto_hyps(hyps, 0, sub, avail, depth, dvacc, t0, budget)
            if r is not None:
                s2, hp = r
                if self.dv_ok(lab, s2):
                    for pr in self.db.assertions[lab].dv:
                        v1, v2 = tuple(pr)
                        for x in self.db.tree_vars(s2[v1]):
                            for y in self.db.tree_vars(s2[v2]):
                                dvacc.add(frozenset((x, y)))
                    return self.build_proof(lab, s2, hp)
        if time.time() - t0 <= budget:
            self._fail.add(key)
        return None

    def _auto_hyps(self, hyps, k, sub, avail, depth, dvacc, t0, budget):
        if k == len(hyps):
            return sub, []
        h = hyps[k]
        it = self.inst(h, sub)
        if it is not None:
            pf = None
            for tr, p0 in avail:
                if tr == it:
                    pf = p0
                    break
            if pf is None and self._size_le(it, 90):
                pf = self.prove_auto(it, avail, depth - 1, dvacc, t0, budget, maxhyps=2)
            if pf is None:
                return None
            r = self._auto_hyps(hyps, k + 1, sub, avail, depth, dvacc, t0, budget)
            return None if r is None else (r[0], [pf] + r[1])
        for tr, pf in avail:
            s2 = dict(sub)
            if self.match(h, tr, s2):
                r = self._auto_hyps(hyps, k + 1, s2, avail, depth, dvacc, t0, budget)
                if r is not None:
                    return r[0], [pf] + r[1]
        return None

    # ---------------- automatic equality congruence
    CONG = {
        "cop": "opeq12d", "ctp": "tpeq123d", "cpr": "preq12d", "csn": "sneqd",
        "csuc": "suceqd", "cif": "ifbieq12d", "cun": "uneq12d", "cin": "ineq12d",
        "wcel": "eleq12d", "wceq": "eqeq12d", "wa": "anbi12d", "w3a": "3anbi123d",
        "cfv": "fveq12d", "wi": "imbi12d", "wb": "bibi12d", "cxp": "xpeq12d",
        "cima": "imaeq12d", "wss": "sseq12d", "wn": "notbid", "wo": "orbi12d",
        "wne": "neeq12d", "cint": "inteqd", "cpw": "pweqd", "cdif": "difeq12d",
        "wer": "ereq12d", "crn": "rneqd", "cqs": "qseq12d", "cec": "eceq12d",
        "cuni": "unieqd", "wbr": "breq123d", "co": "oveq123d",
        "crdg": "rdgeq12d", "cdm": "dmeqd", "cfrecs": "frecseq123d",
        "cseqom": "kseqomeq12d", "wfun": "funeqd",
    }
    BINDER = {"wral": "raleqbidv", "wrex": "rexeqbidv", "wex": "exbidv", "wal": "albidv",
              "crab": "rabeqbidv", "copab": "opabbidv", "ciun": "iuneq12d",
              "cpil": "pileq12d", "clam": "lameq12d", "cmpt": "mpteq12dv",
              "cmpo": "mpoeq123dv", "crio": "riotaeqbidv"}

    def tsubst(self, t, v, rep):
        if t == v or t == ("cv", (("$V", v),)):
            return rep
        if t[0] == "$V":
            return t
        return (t[0], tuple(self.tsubst(c, v, rep) for c in t[1]))

    def tsubst_m(self, t, v, rep, memo):
        """tsubst, memoized by subtree object; unchanged subtrees are returned as they are,
        so the result shares them with t"""
        r = memo.get(id(t))
        if r is not None and r[0] is t:
            return r[1]
        if t == v or t == ("cv", (("$V", v),)):
            res = rep
        elif t[0] == "$V":
            res = t
        else:
            ch = t[1]
            nch = tuple(self.tsubst_m(c, v, rep, memo) for c in ch)
            res = t if all(x is y for x, y in zip(nch, ch)) else (t[0], nch)
        memo[id(t)] = (t, res)
        return res

    def ttc(self, t):
        if t[0] == "$V":
            return self.db.vartc[t[1]]
        return self.db.assertions[t[0]].tc

    def apply(self, lab, tgt, subs):
        """subs: list of (tree, proof) for e-hyps; returns proof."""
        reftrees = [x[0] for x in subs]
        for perm in itertools.permutations(range(len(subs))):
            rt = [reftrees[i] for i in perm]
            sub = self.try_assertion(lab, tgt, rt)
            if sub is not None:
                a = self.db.assertions[lab]
                ch = []
                for kind, idx in a.hypexprs:
                    if kind == "f":
                        fl, ftc, fv = a.fhyps[idx]
                        if fv not in sub:
                            raise BuildError("cong: unbound var %s in %s" % (fv, lab))
                        ch.append(self.syn_proof(sub[fv]))
                    else:
                        ch.append(subs[perm[idx]][1])
                self._dv_check(lab, sub)
                return (lab, tuple(ch))
        raise BuildError("cong: %s does not apply to %s" % (lab, " ".join(self.db.tree_str(tgt))))

    def _dv_check(self, lab, sub):
        a = self.db.assertions[lab]
        for p in a.dv:
            v1, v2 = tuple(p)
            if v1 not in sub or v2 not in sub:
                continue
            for x in self.db.tree_vars(sub[v1]):
                for y in self.db.tree_vars(sub[v2]):
                    if x == y:
                        raise BuildError("cong: dv violation in %s on %s" % (lab, x))
                    self._cong_dv.add(frozenset((x, y)))

    def cong(self, phi, v, rep, t1):
        # memoized per subtree object within one cong_top call (same phi, v, rep)
        r = self._cmemo.get(id(t1))
        if r is not None and r[0] is t1:
            return r[1]
        res = self._cong(phi, v, rep, t1)
        self._cmemo[id(t1)] = (t1, res)
        return res

    def _cong(self, phi, v, rep, t1):
        t2 = self.tsubst_m(t1, v, rep, self._tmemo)
        tc = self.ttc(t1)
        rel = "wb" if tc == "wff" else "wceq"
        tgt = ("wi", (phi, (rel, (t1, t2))))
        if t1 == t2:
            return tgt, self.apply("biidd" if tc == "wff" else "eqidd", tgt, [])
        if t1 == v or t1 == ("cv", (("$V", v),)):
            return tgt, self.apply("id", tgt, [])
        lab = t1[0]
        if lab in self.BINDER:
            a = self.db.assertions[lab]
            subs = []
            for c in t1[1]:
                ctc = self.ttc(c)
                if ctc == "wff":
                    subs.append(self.cong(phi, v, rep, c))
                elif ctc == "setvar":
                    if c == ("$V", v) or (isinstance(v, tuple) and c[1] in self.db.tree_vars(v)):
                        raise BuildError("cong: substituted variable is bound")
                else:
                    subs.append(self.cong(phi, v, rep, c))
            return tgt, self.apply(self.BINDER[lab], tgt, subs)
        if lab not in self.CONG:
            raise BuildError("cong: no congruence lemma for " + lab)
        a = self.db.assertions[lab]
        varpos = {fv: k for k, (fl, ftc, fv) in enumerate(a.fhyps)}
        order = [varpos[x] for x in a.expr if x in varpos]
        subs = [self.cong(phi, v, rep, t1[1][k]) for k in order]
        return tgt, self.apply(self.CONG[lab], tgt, subs)

    NUMCN = {"cc0": "0cn", "c1": "ax-1cn", "c2": "2cn", "c3": "3cn", "c4": "4cn",
             "c5": "5cn", "c6": "6cn", "c7": "7cn", "c8": "8cn", "c9": "9cn"}
    NUMNN0 = {"cc0": "0nn0", "c1": "1nn0", "c2": "2nn0", "c3": "3nn0", "c4": "4nn0",
              "c5": "5nn0", "c6": "6nn0", "c7": "7nn0", "c8": "8nn0", "c9": "9nn0"}
    LWI = {"cop": "lwopi", "csuc": "lwsuci", "cun": "lwuni"}

    def lwprove(self, t, known=None):
        """Proof of |- t e. LW for a finite term t, closed except for the subterms in known."""
        if known and t in known:
            return known[t]
        tgt = ("wcel", (t, ("clw", ())))
        lab = t[0]
        if lab == "c0":
            return tgt, self.apply("lw0", tgt, [])
        if lab == "cc":
            return tgt, self.apply("lwccc", tgt, [])
        if lab in self.NUMCN:
            cn = ("wcel", (t, ("cc", ())))
            return tgt, self.apply("lwcni", tgt, [(cn, self.apply(self.NUMCN[lab], cn, []))])
        if lab == "cdc" and t == ("cdc", (("c1", ()), ("cc0", ()))):
            re = ("wcel", (t, ("cr", ())))
            cn = ("wcel", (t, ("cc", ())))
            p = self.apply("recni", cn, [(re, self.apply("10re", re, []))])
            return tgt, self.apply("lwcni", tgt, [(cn, p)])
        if lab == "cdc" and all(c[0] in self.NUMCN for c in t[1]):
            nn = ("cn0", ())
            dig = []
            for c in t[1]:
                st = ("wcel", (c, nn))
                dig.append((st, self.apply(self.NUMNN0[c[0]], st, [])))
            st = ("wcel", (t, nn))
            p = self.apply("deccl", st, dig)
            cn = ("wcel", (t, ("cc", ())))
            return tgt, self.apply("lwcni", tgt, [(cn, self.apply("nn0cni", cn, [(st, p)]))])
        if lab in self.LWI:
            subs = [self.lwprove(c, known) for c in t[1]]
            return tgt, self.apply(self.LWI[lab], tgt, subs)
        if lab == "cif":
            subs = [self.lwprove(c, known) for c in t[1][1:]]
            return tgt, self.apply("lwifi", tgt, subs)
        raise BuildError("!lw: cannot handle " + lab)

    def cong_top(self, tgt):
        if tgt[0] != "wi":
            raise BuildError("cong: expected implication")
        phi, body = tgt[1]
        if phi[0] != "wceq":
            raise BuildError("cong: antecedent must be A = B")
        if phi[1][0][0] == "cv":
            v = phi[1][0][1][0][1]
        else:
            v = phi[1][0]
        rep = phi[1][1]
        if body[0] not in ("wb", "wceq"):
            raise BuildError("cong: consequent must be <-> or =")
        t1, t2 = body[1]
        cm = self._cong_memo
        self._tmemo = cm[1] if cm is not None and cm[0] is phi else {}
        self._cong_memo = None
        self._cmemo = {}
        if self.tsubst_m(t1, v, rep, self._tmemo) != t2:
            raise BuildError("cong: right side is not the substitution instance")
        st, pf = self.cong(phi, v, rep, t1)
        self._tmemo = self._cmemo = None
        return pf

    def diagnose(self, lab, tgt, reftrees):
        concl, hyps = self.atrees(lab)
        sub = {}
        out = []
        if not self.match(concl, tgt, sub):
            out.append("  conclusion mismatch: target is " + " ".join(self.db.tree_str(tgt)))
            return "\n".join(out)
        for k, (h, r) in enumerate(zip(hyps, reftrees)):
            s2 = dict(sub)
            if not self.match(h, r, s2):
                out.append("  hyp %d mismatch; ref is %s" % (k + 1, " ".join(self.db.tree_str(r))))
                out.append("  subst so far: " + ", ".join("%s:=%s" % (v, " ".join(self.db.tree_str(t))) for v, t in sub.items()))
                return "\n".join(out)
            sub = s2
        return "\n".join(out)

    def emit(self, name, thm, a, final, need_dv, hyps, concl_tc, concl_expr):
        # mandatory hyp labels in order
        mand = []
        for kind, idx in a.hypexprs:
            if kind == "f":
                mand.append(a.fhyps[idx][0])
            else:
                mand.append(a.ehyps[idx][0])
        mandset = {l: i + 1 for i, l in enumerate(mand)}
        # intern DAG
        ids = {}
        nodes = []

        seen_obj = {}          # id of a proof subtree -> its node (subtrees are shared objects)

        def intern(t):
            r = seen_obj.get(id(t))
            if r is not None:
                return r
            key = (t[0], tuple(intern(c) for c in t[1]))
            if key not in ids:
                ids[key] = len(nodes)
                nodes.append(key)
            seen_obj[id(t)] = ids[key]
            return ids[key]

        root = intern(final)
        # count uses
        uses = [0] * len(nodes)

        def count(i):
            uses[i] += 1
            if uses[i] == 1:
                for c in nodes[i][1]:
                    count(c)

        count(root)
        labels = []
        labidx = {}

        def collect(i, seen):
            if i in seen:
                return
            seen.add(i)
            for c in nodes[i][1]:
                collect(c, seen)
            l = nodes[i][0]
            if l not in mandset and l not in labidx:
                labidx[l] = len(labels)
                labels.append(l)

        collect(root, set())
        m = len(mand)
        nl = len(labels)
        saved = {}
        out = []

        def enc(n):
            s = chr(ord("A") + (n - 1) % 20)
            n = (n - 1) // 20
            while n > 0:
                s = chr(ord("U") + (n - 1) % 5) + s
                n = (n - 1) // 5
            return s

        def emit_node(i):
            if i in saved:
                out.append(enc(saved[i]))
                return
            for c in nodes[i][1]:
                emit_node(c)
            l = nodes[i][0]
            num = mandset[l] if l in mandset else m + 1 + labidx[l]
            out.append(enc(num))
            if uses[i] > 1 and nodes[i][1]:
                saved[i] = m + nl + 1 + len(saved)
                out.append("Z")

        emit_node(root)
        letters = "".join(out)
        # format
        lines = ["${"]
        dvl = sorted(tuple(sorted(p)) for p in need_dv)
        for x, y in dvl:
            lines.append("  $d %s %s $." % (x, y))
        for (hl, tc, e) in hyps:
            lines.append("  %s $e %s %s $." % (hl, tc, " ".join(e)))
        if thm["desc"]:
            lines.append(wrap("$( " + thm["desc"] + " $)", "  "))
        lines.append(wrap("%s $p %s %s $=" % (name, concl_tc, " ".join(concl_expr)), "  ", "      "))
        body = "( " + " ".join(labels) + " ) " + letters + " $."
        lines.append(wrapproof(labels, letters))
        lines.append("$}")
        return "\n".join(lines) + "\n"


def wrap(s, ind, ind2=None):
    if ind2 is None:
        ind2 = ind + "   "
    words = s.split()
    lines = []
    cur = ind
    for w in words:
        if len(cur) + len(w) + 1 > 79 and cur.strip():
            lines.append(cur.rstrip())
            cur = ind2
        cur += w + " "
    lines.append(cur.rstrip())
    return "\n".join(lines)


def wrapproof(labels, letters):
    ind = "    "
    out = []
    cur = ind + "("
    for l in labels:
        if len(cur) + len(l) + 1 > 79:
            out.append(cur)
            cur = ind
        cur += " " + l
    if len(cur) + 2 > 79:
        out.append(cur)
        cur = ind
    cur += " )"
    out.append(cur)
    k = 0
    while k < len(letters):
        out.append(ind + letters[k:k + 74])
        k += 74
    out[-1] += " $."
    return "\n".join(out)


def parse_src(text):
    """Split source into ('raw', text) and ('thm', dict) items."""
    items = []
    lines = text.split("\n")
    raw = []
    i = 0
    while i < len(lines):
        ln = lines[i]
        if ln.strip().startswith("@thm"):
            if raw:
                items.append(("raw", "\n".join(raw)))
                raw = []
            name = ln.split()[1]
            thm = dict(name=name, desc="", hyps=[], dv=[], steps=[], line=i + 1)
            i += 1
            while not lines[i].strip().startswith("@end"):
                s = lines[i].strip()
                if not s or s.startswith("#"):
                    pass
                elif s.startswith("@desc"):
                    thm["desc"] += (" " if thm["desc"] else "") + s[5:].strip()
                elif s.startswith("@hyp"):
                    parts = s[4:].split()
                    thm["hyps"].append((parts[0], parts[1], tuple(parts[2:])))
                elif s.startswith("@dv"):
                    vs = s[3:].split()
                    for a in range(len(vs)):
                        for b in range(a + 1, len(vs)):
                            thm["dv"].append((vs[a], vs[b]))
                else:
                    if "::" not in s:
                        raise BuildError("line %d: bad step %r" % (i + 1, s))
                    left, right = s.split("::", 1)
                    lw = left.split()
                    rw = right.split()
                    thm["steps"].append((lw[0], lw[1], lw[2:], rw[0], tuple(rw[1:]), i + 1))
                i += 1
            items.append(("thm", thm))
            i += 1
            continue
        raw.append(ln)
        i += 1
    if raw:
        items.append(("raw", "\n".join(raw)))
    return items


def _lines_split(f):
    """the lines of a file as text.split("\\n") gives them, read one at a time"""
    last_nl = True
    for ln in f:
        if ln.endswith("\n"):
            yield ln[:-1]
            last_nl = True
        else:
            yield ln
            last_nl = False
    if last_nl:
        yield ""


def iter_src(f):
    """parse_src on a file, one item at a time (keeps one theorem in memory)"""
    raw = []
    it = enumerate(_lines_split(f))
    for i, ln in it:
        if ln.strip().startswith("@thm"):
            if raw:
                yield ("raw", "\n".join(raw))
                raw = []
            name = ln.split()[1]
            thm = dict(name=name, desc="", hyps=[], dv=[], steps=[], line=i + 1)
            for i, ln2 in it:
                s = ln2.strip()
                if s.startswith("@end"):
                    break
                if not s or s.startswith("#"):
                    pass
                elif s.startswith("@desc"):
                    thm["desc"] += (" " if thm["desc"] else "") + s[5:].strip()
                elif s.startswith("@hyp"):
                    parts = s[4:].split()
                    thm["hyps"].append((parts[0], parts[1], tuple(parts[2:])))
                elif s.startswith("@dv"):
                    vs = s[3:].split()
                    for a in range(len(vs)):
                        for b in range(a + 1, len(vs)):
                            thm["dv"].append((vs[a], vs[b]))
                else:
                    if "::" not in s:
                        raise BuildError("line %d: bad step %r" % (i + 1, s))
                    left, right = s.split("::", 1)
                    lw = left.split()
                    rw = right.split()
                    thm["steps"].append((lw[0], lw[1], lw[2:], rw[0], tuple(rw[1:]), i + 1))
            yield ("thm", thm)
            thm = None
            continue
        raw.append(ln)
    if raw:
        yield ("raw", "\n".join(raw))


def build(srcs, out, header="$[ set.mm $]\n"):
    tool = Tool()
    # the loaded database lives to the end: keep the collector from rescanning it
    import gc
    gc.collect()
    gc.freeze()
    gc.set_threshold(50000, 20, 20)
    pieces = [header]
    nthm = 0
    for src in srcs:
        with open(src) as f:
            items = iter_src(f)
            for kind, x in items:
                if kind == "raw":
                    tool.db.load_text(x)
                    # register any new syntax axioms
                    for lab in tool.db.order[-200:]:
                        pass
                    tool.db.build_grammar()
                    pieces.append(x + "\n")
                else:
                    pieces.append(tool.compile_thm(x))
                    nthm += 1
    with open(out, "w") as f:
        f.write("".join(pieces))
    import json
    with open(out + ".autofix.json", "w") as f:
        json.dump(Tool.writeback, f, indent=0)
    return nthm


def main():
    cmd = sys.argv[1]
    if cmd == "build":
        out = sys.argv[2]
        srcs = sys.argv[3:]
        try:
            n = build(srcs, out)
        except BuildError as e:
            print("BUILD ERROR:", e)
            sys.exit(1)
        print("built %d theorems -> %s" % (n, out))
    elif cmd == "find":
        tool = Tool()
        # optional: prelude sources to load
        expr = sys.argv[2].split()
        nh = int(sys.argv[3]) if len(sys.argv) > 3 else 0
        tgt = tool.parse_stmt(expr[0], expr[1:])
        tool.build_index()
        cands = tool.index.get(tgt[0], []) + tool.index.get("$V", [])
        k = 0
        for lab in cands:
            a = tool.db.assertions[lab]
            if nh is not None and len(a.ehyps) != nh:
                continue
            concl, hyps = tool.atrees(lab)
            if tool.match(concl, tgt, {}):
                print(tool.show(lab))
                k += 1
                if k > 40:
                    break
    elif cmd == "show":
        tool = Tool()
        for l in sys.argv[2:]:
            if l in tool.db.assertions:
                print(tool.show(l))
            else:
                print("   ?? " + l)


if __name__ == "__main__":
    main()
