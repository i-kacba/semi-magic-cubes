#!/usr/bin/env python3
"""Search for leading-order shapes: nine vectors in R^r plus atom masses >= 0 with
   h_c = |v_c|^2,  g_ab = 2<v_a,v_b> (18 general-position pairs),
   depth floors  H(n.v) >= D(n) = sum_atoms m * delta(n)   for the test vectors n,
   with the escape "n.P = O exactly" allowed when n.v = 0 and no atom is hard for n.
usage: solver.py r kinds trials seed      (kinds e.g. single,all or single,trans,x,all)
"""
import sys, pickle, os
import numpy as np
from atoms import build_atoms, test_vectors, GP_PAIRS, CELLS, LINES

W = np.exp(2j * np.pi / 3)
KAPPA = 30.0


class Model:
    def __init__(self, kinds, r):
        self.r = r
        self.atoms = build_atoms(kinds)
        self.N = test_vectors()
        self.Nc = self.N[..., 0] + self.N[..., 1] * W            # (M,9) complex
        A = len(self.atoms)
        self.Ah = np.zeros((9, A)); self.Ag = np.zeros((len(GP_PAIRS), A))
        self.D = np.zeros((len(self.N), A)); self.Dhard = np.zeros((len(self.N), A))
        for j, at in enumerate(self.atoms):
            self.Ah[:, j], self.Ag[:, j] = at.gram()
            d1, h1 = at.depth(self.N)
            d2, h2 = at.conj().depth(self.N)
            self.D[:, j] = (d1 + d2) / 2
            self.Dhard[:, j] = (d1 * h1 + d2 * h2) / 2
        keep = self.D.any(1)
        self.N, self.Nc, self.D, self.Dhard = self.N[keep], self.Nc[keep], self.D[keep], self.Dhard[keep]
        self.pa = np.array([p[0] for p in GP_PAIRS]); self.pb = np.array([p[1] for p in GP_PAIRS])
        self.noesc = np.array([self.never_zero(n) for n in self.N])
        self.nv = 9 * r

    @staticmethod
    def never_zero(n):
        """n = n1 + w*n2 with n1, n2 in Z^9; n.P = O iff n1.P = O and n2.P = O (no torsion,
        rational points).  True if n1 or n2 is a combination that can never vanish:
        a single cell, a difference of two cells on one axis, or a sum of two cells on
        one transversal (P_a = -P_b would need c = 0)."""
        for part in (n[:, 0], n[:, 1]):
            sup = np.nonzero(part)[0]
            if len(sup) == 1:
                return True
            if len(sup) == 2:
                a, b = sup
                same_axis = (a // 3 == b // 3) or (a % 3 == b % 3)
                if same_axis and part[a] == -part[b]:
                    return True
                if (not same_axis) and part[a] == part[b]:
                    return True
        return False

    def split(self, x):
        return x[: self.nv].reshape(9, self.r), x[self.nv:] ** 2

    def quantities(self, x):
        V, m = self.split(x)
        U = self.Nc @ V                                       # (M,r) complex
        q = (abs(U) ** 2).sum(1)
        return V, m, U, q

    def residual_jac(self, x, jac=True):
        V, m, U, q = self.quantities(x)
        mu = x[self.nv:]
        h = (V * V).sum(1)
        rh = self.Ah @ m - h
        g = 2 * (V[self.pa] * V[self.pb]).sum(1)
        rg = self.Ag @ m - g
        Dm = self.D @ m; Dh = self.Dhard @ m
        hardv = np.maximum(Dh - q, 0.0)
        softraw = np.maximum(Dm - q, 0.0)
        esc = KAPPA * q
        use_esc = (esc < softraw) & ~self.noesc
        softv = np.where(use_esc, esc, softraw)
        rn = np.array([h.sum() - 9.0])
        res = np.concatenate([rh, rg, hardv, softv, rn])
        if not jac:
            return res
        nx = len(x); M = len(q)
        J = np.zeros((len(res), nx))
        # rh
        for c in range(9):
            J[c, c * self.r:(c + 1) * self.r] = -2 * V[c]
        J[:9, self.nv:] = self.Ah * (2 * mu)[None, :]
        # rg
        for i in range(len(self.pa)):
            a, b = self.pa[i], self.pb[i]
            J[9 + i, a * self.r:(a + 1) * self.r] += -2 * V[b]
            J[9 + i, b * self.r:(b + 1) * self.r] += -2 * V[a]
        J[9:27, self.nv:] = self.Ag * (2 * mu)[None, :]
        # dq/dV : (M,9,r) = 2 Re(conj(n_c) U_k)
        dq = 2 * np.real(np.conj(self.Nc)[:, :, None] * U[:, None, :]).reshape(M, self.nv)
        o = 27
        act = hardv > 0
        J[o:o + M][act, : self.nv] = -dq[act]
        J[o:o + M][act, self.nv:] = self.Dhard[act] * (2 * mu)[None, :]
        o += M
        a1 = (softv > 0) & ~use_esc
        a2 = (softv > 0) & use_esc
        J[o:o + M][a1, : self.nv] = -dq[a1]
        J[o:o + M][a1, self.nv:] = self.D[a1] * (2 * mu)[None, :]
        J[o:o + M][a2, : self.nv] = KAPPA * dq[a2]
        o += M
        for c in range(9):
            J[o, c * self.r:(c + 1) * self.r] = 2 * V[c]
        return res, J

    def init_masses(self, V, rng, noise=0.02):
        """Starting masses: clipped least squares for the 27 Gram equations."""
        h = (V * V).sum(1)
        g = 2 * (V[self.pa] * V[self.pb]).sum(1)
        A = np.vstack([self.Ah, self.Ag]); b = np.concatenate([h, g])
        m = np.linalg.lstsq(A, b, rcond=None)[0]
        m = np.clip(m, 0, None) + noise * np.abs(rng.normal(size=A.shape[1]))
        return np.sqrt(m)

    def solve(self, x, iters=300):
        lam = 1e-2
        res, J = self.residual_jac(x)
        best = res @ res
        for _ in range(iters):
            g = J.T @ res
            A = J.T @ J
            ok = False
            for _ in range(10):
                try:
                    step = np.linalg.solve(A + lam * (np.diag(np.diag(A)) + 1e-9 * np.eye(len(x))), -g)
                except np.linalg.LinAlgError:
                    lam *= 10; continue
                r2 = self.residual_jac(x + step, jac=False)
                val = r2 @ r2
                if val < best:
                    x = x + step; best = val; lam = max(lam / 3, 1e-10); ok = True; break
                lam *= 10
            if not ok or best < 1e-24:
                break
            res, J = self.residual_jac(x)
        return x, best

    def report(self, x, tol=1e-6):
        V, m, U, q = self.quantities(x)
        h = (V * V).sum(1)
        np.set_printoptions(precision=3, suppress=True, linewidth=220)
        lines = []
        lines.append("  h = " + str(h.reshape(3, 3).round(3).tolist()))
        lines.append("  V = " + str(V.round(3).tolist()))
        big = [(self.atoms[j].name, round(float(m[j]), 3)) for j in np.argsort(-m) if m[j] > 1e-4]
        lines.append("  masses: " + str(big))
        Dm = self.D @ m
        rel = [(self.fmt(self.N[i]), round(float(Dm[i]), 3)) for i in np.where((q < tol) & (Dm > 1e-3))[0]]
        lines.append(f"  forced exact relations ({len(rel)}): " + str(rel[:12]))
        return "\n".join(lines)

    @staticmethod
    def fmt(n):
        out = []
        for c in range(9):
            a, b = n[c]
            if a or b:
                co = f"{a}" if b == 0 else (f"{b}w" if a == 0 else f"({a}{b:+d}w)")
                out.append(f"{co}*P{CELLS[c][0]+1}{CELLS[c][1]+1}")
        return " + ".join(out)


def main():
    r = int(sys.argv[1]); kinds = tuple(sys.argv[2].split(",")); trials = int(sys.argv[3]); seed = int(sys.argv[4])
    mdl = Model(kinds, r)
    rng = np.random.default_rng(seed)
    print(f"# r={r} kinds={kinds} atoms={len(mdl.atoms)} floors={len(mdl.N)}", flush=True)
    sols = []
    nfeas = 0
    for t in range(trials):
        V0 = rng.normal(size=(9, r))
        mode = rng.integers(0, 3)
        if mode == 1:                      # near row-constant
            base = rng.normal(size=(3, r)); V0 = np.repeat(base, 3, axis=0) + 0.2 * rng.normal(size=(9, r))
        elif mode == 2:                    # near all-equal
            V0 = rng.normal(size=(1, r)) + 0.3 * rng.normal(size=(9, r))
        x0 = np.concatenate([V0.ravel(), np.abs(rng.normal(size=len(mdl.atoms))) * 0.3])
        x, val = mdl.solve(x0)
        if val < 1e-16:
            nfeas += 1
            V, m, U, q = mdl.quantities(x)
            key = tuple(np.sort((V * V).sum(1)).round(2))
            if key not in [k for k, _ in sols]:
                sols.append((key, x))
                print(f"trial {t}: FEASIBLE  penalty={val:.1e}", flush=True)
                print(mdl.report(x), flush=True)
    print(f"# feasible in {nfeas} of {trials} trials; distinct height profiles: {len(sols)}")
    with open(f"sols_r{r}_{'_'.join(kinds)}_{seed}.pkl", "wb") as fh:
        pickle.dump([x for _, x in sols], fh)


if __name__ == "__main__":
    main()
