import sys
# expand @set NAME = value macros: lines "@set NAME value" define; occurrences of $NAME$ are replaced
src = open(sys.argv[1]).read()
out = []
macros = {}
for line in src.split("\n"):
    if line.startswith("@set "):
        _, name, val = line.split(" ", 2)
        macros[name] = val
        continue
    for k, v in macros.items():
        line = line.replace("$" + k + "$", v)
    out.append(line)
open(sys.argv[2], "w").write("\n".join(out))
