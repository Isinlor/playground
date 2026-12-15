import subprocess, os, re
subprocess.check_call(["python3", "genkd.py"])
subprocess.check_call(["python3", "k5cores.py"])
have = set(re.findall(r"^@thm ksem(\S+)", open("k5h.msrc").read(), re.M))
snd = open("k5snd.msrc").read().split("@thm ")
keep = [snd[0]] + ["@thm " + b for b in snd[1:] if b.split()[0][4:] in have]
out = []
for f in ["k5h0.msrc", "k5gen.msrc", "k5defs.msrc", "k5h.msrc"]:
    out += open(f).read().split("\n")
out += "".join(keep).split("\n")
import genkd
if len(have) == len(genkd.RULES):
    out += open("k5tail1.msrc").read().split("\n")
    out += open("k5tail2.msrc").read().split("\n")
open("k5.msrc", "w").write("\n".join(out) + "\n")
