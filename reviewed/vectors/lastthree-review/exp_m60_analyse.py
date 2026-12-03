"""Referee experiment: which survivors modulo 60 are compatible with the proved boundary shape modulo 12 (a projection of 72)?"""
import sys
import numpy as np
import mysieve as S
d = int(sys.argv[1]); b12 = int(sys.argv[2]); b60 = int(sys.argv[3])
c = S.run(d, 0, [b12, b60], stages=(12, 60), log=lambda *a: None)
m = 60
I, J = np.divmod(c, m)
def is_boundary(mod):
    i, j = I % mod, J % mod
    return (i[:, 0] == 0) & (j[:, 0] == 0) & ((i[:, 1] + i[:, 2]) % mod == 0) & ((j[:, 1] + j[:, 2]) % mod == 0)
b60_, b12_, b5 = is_boundary(60), is_boundary(12), is_boundary(5)
zero5 = (I[:, 0] % 5 == 0) & (J[:, 0] % 5 == 0)
print(f'd={d}: survivors mod 60: {len(c)}; boundary mod 60: {int(b60_.sum())}; boundary mod 12: {int(b12_.sum())}; '
      f'boundary mod 12 but not mod 60: {int((b12_ & ~b60_).sum())}; boundary mod 12 with zero-class mark not in 5E: {int((b12_ & ~zero5).sum())}')
