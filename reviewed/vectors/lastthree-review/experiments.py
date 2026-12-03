"""Referee experiments (not part of the report's claims): robustness without the inert rule, further moduli."""
import sys
import mysieve as S
def log(*a):
    print(*a, flush=True)
which = sys.argv[1]
if which == 'noinert':
    S.run(199, 0, [500, 1000, 1500], inert_rule=False, log=log)
    S.run(68, 0, [1000, 1000, 2500], inert_rule=False, log=log)
    S.run(68, 1, [1000, 1000, 2500], inert_rule=False, log=log)
if which == 'm60':
    d = int(sys.argv[2]); b12 = int(sys.argv[3]); b60 = int(sys.argv[4])
    S.run(d, 0, [b12, b60], stages=(12, 60), log=log)
if which == 'm144':
    d = int(sys.argv[2])
    S.run(d, 0, [500, 1000, 1500, int(sys.argv[3])], stages=(12, 36, 72, 144), log=log)
if which == 'm216':
    d = int(sys.argv[2])
    S.run(d, 0, [500, 1000, 1500, int(sys.argv[3])], stages=(12, 36, 72, 216), log=log)
