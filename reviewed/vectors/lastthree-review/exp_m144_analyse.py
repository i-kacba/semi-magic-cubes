"""Referee experiment: shape of the non-boundary survivors of class 199 at modulus 144 (primes <= 3000)."""
import numpy as np
import mysieve as S
c = S.run(199, 0, [500, 500, 1300, 3000], stages=(12, 36, 72, 144), log=lambda *a: None)
m = 144
I, J = np.divmod(c, m)
zero = (I[:, 0] == 0) & (J[:, 0] == 0)
summ = ((I[:, 1] + I[:, 2]) % m == 0) & ((J[:, 1] + J[:, 2]) % m == 0)
nb = ~(zero & summ)
print(f'survivors {len(c)}; boundary {int((zero & summ).sum())}; non-boundary {int(nb.sum())}')
print(f'non-boundary with zero-class mark = O mod 144: {int((nb & zero).sum())}; with zero-class mark != O mod 144: {int((nb & ~zero).sum())}')
print('zero-class marks of the non-boundary survivors (i,j) mod 144:', sorted({(int(a), int(b)) for a, b in zip(I[nb, 0], J[nb, 0])}))
print('sums of the other two marks (i,j) mod 144:', sorted({(int(a), int(b)) for a, b in zip((I[nb, 1] + I[nb, 2]) % m, (J[nb, 1] + J[nb, 2]) % m)}))
print('parity (i,j) mod 2 of R for the non-boundary survivors:', sorted({(int(a) % 2, int(b) % 2) for a, b in zip(I[nb, 1], J[nb, 1])}))
