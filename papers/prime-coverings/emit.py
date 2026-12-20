"""Emit verified integer trees for the packed checker or the reference checker."""
from pathlib import Path
from sys import argv
from prove import primes, verify, load, cap


def lean(x):
    if isinstance(x, tuple):
        return '('+','.join(map(lean, x))+')'
    if isinstance(x, list):
        return '['+','.join(map(lean, x))+']'
    return str(x)


def terms(node):
    if "w" in node:
        return '.wleaf ' + lean([tuple(v) for v in node['w']])
    # Split on all nonzero residues and leave zero to the "rest" case.
    # Its descendant weights never use a target hit by that zero class.
    q, r = node['q'], node['r']
    parts = [f"({a},{terms(r[a])})" for a in range(1, q)]
    return f".split {q} [\n" + ',\n'.join(parts) + f"]\n ({terms(r[0])})"


def leaves(node):
    return 1 if 'w' in node else sum(map(leaves, node['r']))


def packed_terms(node, qs):
    if 'w' in node:
        w = node['w']
        return ('.stop ' + lean([tuple(v) for v in w]) +
                ' ' + lean([cap(w, q) for q in qs]))
    if node['q'] != qs[0]:
        raise ValueError("unordered branch")
    return '.node [' + (','+chr(10)).join(packed_terms(n, qs[1:]) for n in node['r']) + ']'


def export(y, z, t, a, tree, packed=True, matched=False):
    verify(y, z, t, a, tree)
    prefix = ("Match" if matched else "Fast") if packed else "Proof"
    module = "Packed" if packed else "Check"
    lines = [f"""import {module}
namespace Endpoint.Y{y}
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def qa : List (Nat × Nat) := {lean(list(zip(primes(y),a)))}
"""]

    def part(ps, qs, node):
        # Match the profiles originally used for the two reference replays.
        reference = (leaves(node) <= 12 if y == 61 else
                     leaves(node) <= 8 and (len(ps) <= 75 or "w" in node))
        if packed and (reference if matched else leaves(node) <= 25):
            proof = ("by" + chr(10) + "  exact Packed.sound (" +
                     packed_terms(node, qs) + ") (by decide +kernel)")
        elif not packed and reference:
            proof = "by\n  exact leaf (" + terms(node) + ") (by decide +kernel)"
        else:
            q = node["q"]
            if qs[0] != q:
                raise ValueError("unordered branch")
            parts = [part([p for p in ps if p % q != r], qs[1:], child)
                     for r, child in enumerate(node['r'])]
            proof = ("by\n  apply branch (by decide)\n  intro r hr\n  interval_cases r\n" +
                     "\n".join("  · exact " + part_name for part_name in parts))
        name = "piece" + str(len(lines))
        lines.append(f"theorem {name} : Fails {lean(ps)} {lean(qs)} := {proof}\n")
        return name

    name = part(primes(t), primes(y), tree)
    lines.append(f"""theorem exact_{y} : Exact {y} {z} :=
  close (t := {t}) (ps := {lean(primes(t))}) (qs := {lean(primes(y))}) qa
    (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) {name}
#print axioms exact_{y}
end Endpoint.Y{y}
""")
    Path(f"build/{prefix}{y}.lean").write_text("\n".join(lines))


if __name__ == '__main__':
    for path in argv[1:]:
        if path not in ('--original', '--matched'):
            export(*load(path), packed='--original' not in argv, matched='--matched' in argv)
