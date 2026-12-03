"""Exact classification of real squarefree 3x2 grids of binary cubics (twisted cubic case).

Reduction (see twisted_cubic_reduction.md): put the unique real root p of the column nonic at
infinity and the roots of q_0 at i, -i. Rows m = 0,1,2 own the root pairs w_m, conj(w_m), and v = w_3
is the fourth pair; all w_n lie in the upper half plane. With c(w, u) = (w - u)/(w - conj(u)),
row m imposes  c(w_m, w_a) c(w_m, w_b) = c(w_m, w_cm)  where cm is the "odd one out" index.
The script writes the six real equations (real and imaginary parts) for each of the 27 patterns,
saturates by y1*y2*y3 * prod |w_i - w_j|^2 with Singular and prints the minimal associated primes
in lexicographic order.

Run: SINGULAR=/path/to/Singular python3 -B twisted_cubic_hyperbolic.py
(needs sympy; Singular from any install, e.g. the passagemath-singular wheel).
"""
import itertools, os, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor
import sympy as sp

SING = os.environ.get('SINGULAR', 'Singular')
x1, y1, x2, y2, x3, y3 = sp.symbols('x1 y1 x2 y2 x3 y3', real=True)
W = [sp.I, x1 + sp.I * y1, x2 + sp.I * y2, x3 + sp.I * y3]
h = y1 * y2 * y3
for i, j in itertools.combinations(range(4), 2):
    h *= sp.expand(sp.re(W[i] - W[j]) ** 2 + sp.im(W[i] - W[j]) ** 2)
h = sp.expand(h)

def run(pat):
    eqs = []
    for m in range(3):
        cm = pat[m]
        a, b = [n for n in range(4) if n not in (m, cm)]
        w = W[m]
        e = sp.expand((w - W[a]) * (w - W[b]) * (w - sp.conjugate(W[cm]))
                      - (w - sp.conjugate(W[a])) * (w - sp.conjugate(W[b])) * (w - W[cm]))
        eqs += [sp.expand(sp.re(e)), sp.expand(sp.im(e))]
    name = ''.join(map(str, pat))
    script = (
        'LIB "elim.lib"; LIB "primdec.lib";\n'
        'ring r = 0, (x1,y1,x2,y2,x3,y3), dp;\n'
        'ideal I = ' + ',\n'.join(str(e).replace('**', '^') for e in eqs) + ';\n'
        'poly h = ' + str(h).replace('**', '^') + ';\n'
        'def SS = sat(I, h); ideal J; if (typeof(SS) == "list") { J = SS[1]; } else { J = SS; }\n'
        'J = std(J);\n'
        f'print("pattern {name}: dim " + string(dim(J)));\n'
        'if (dim(J) >= 0) { list L = minAssGTZ(J); int k;\n'
        '  ring rl = 0, (x1,y1,x2,y2,x3,y3), lp; list Ll = imap(r, L);\n'
        '  for (k = 1; k <= size(Ll); k++) { ideal G = std(Ll[k]); print("  component " + string(k) + ", dim " + string(dim(G))); print(G); kill G; } }\n'
        'quit;\n')
    with tempfile.NamedTemporaryFile('w', suffix='.sing', delete=False) as f:
        f.write(script)
        path = f.name
    out = subprocess.run([SING, '-q', path], capture_output=True, text=True, timeout=3600).stdout
    os.unlink(path)
    return '\n'.join(l for l in out.splitlines() if 'redefining' not in l)


PATTERNS = list(itertools.product(*[[n for n in range(4) if n != m] for m in range(3)]))
with ThreadPoolExecutor(max_workers=int(os.environ.get('JOBS', '8'))) as ex:
    for text in ex.map(run, PATTERNS):
        print(text, flush=True)
