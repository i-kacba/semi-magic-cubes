#!/usr/bin/env python3
"""Leading-order shapes of ONE line of rank <= 2 (three vectors in R^2).

Parameters: v_a, v_b, v_c in R^2 (mod rotation) and K >= 0.  Then
   X_i = h_i - K,  X1_c = (X_c + g_ab)/3,  Xw_c = (2 X_c - g_ab)/3   (g_ab = 2<v_a,v_b>).
Constraints: X1, Xw >= 0; floors for n = (1,1,m), (1,w,alpha), (1,w^2,alpha);
K-floor (|n.v|^2 >= K or n.v = 0).  Random sampling to see the dimension of the
feasible set, with the fraction killed by each family of constraints.
"""
import itertools, sys
import numpy as np
W = np.exp(2j*np.pi/3)
MS = np.arange(-6, 7)
AL = np.array([a + b*W for a in range(-4, 5) for b in range(-4, 5)])
NS = np.array([n for n in itertools.product(range(-4, 5), repeat=3) if any(n)])

def check(V, K, tol=1e-9, verbose=False):
    h = (V*V).sum(1)
    res = {}
    ok_box = True; X1 = np.zeros(3); Xw = np.zeros(3)
    for c in range(3):
        a, b = [q for q in range(3) if q != c]
        g = 2*V[a]@V[b]; X = h[c]-K
        X1[c] = (X+g)/3; Xw[c] = (2*X-g)/3
    res['box'] = (X1.min() >= -tol) and (Xw.min() >= -tol) and K >= -tol
    fl = True
    for c in range(3):
        a, b = [q for q in range(3) if q != c]
        S = V[a]+V[b]
        U = S[None, :] + MS[:, None]*V[c][None, :]
        q = (U*U).sum(1)
        need = K + np.where(MS == 0, 3, 1)*max(X1[c], 0)
        bad = (q < need - tol) & ~((q < tol) & (X1[c] < tol))
        if bad.any(): fl = False
        for sg in (W, np.conj(W)):
            Sw = V[a] + sg*V[b]
            U = Sw[None, :] + AL[:, None]*V[c][None, :]
            q = (abs(U)**2).sum(1)
            need = K + np.where(AL == 0, 1.5, 0.5)*max(Xw[c], 0)
            bad = (q < need - tol) & ~((q < tol) & (Xw[c] < tol))
            if bad.any(): fl = False
    res['floor'] = fl
    U = NS @ V
    q = (U*U).sum(1)
    res['kfloor'] = not ((q < K - tol) & (q > tol)).any()
    res['X1'] = X1; res['Xw'] = Xw
    return res

def main():
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
    cnt = dict(box=0, floor=0, kfloor=0, all=0, allK0=0, allKpos=0)
    examples = []
    for it in range(N):
        V = rng.normal(size=(3, 2))
        V /= np.sqrt((V*V).sum()/3)
        h = (V*V).sum(1)
        K = rng.choice([0.0, rng.uniform(0, h.min())])
        r = check(V, K)
        if r['box']:
            cnt['box'] += 1
            if r['floor']:
                cnt['floor'] += 1
                if r['kfloor']:
                    cnt['all'] += 1
                    cnt['allK0' if K == 0 else 'allKpos'] += 1
                    if len(examples) < 6 or (K > 0 and sum(1 for e in examples if e[1] > 0) < 6):
                        examples.append((V, K, r))
    print("samples", N, cnt)
    np.set_printoptions(precision=3, suppress=True)
    for V, K, r in examples:
        print("V=", V.tolist(), "K=", round(K, 3), "h=", (V*V).sum(1), "X1=", r['X1'], "Xw=", r['Xw'])

if __name__ == "__main__":
    main()
