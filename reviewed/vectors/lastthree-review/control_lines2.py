"""Referee control: identify the non-boundary survivors modulo 72 in classes -23 and 96."""
import mysieve as S
CTL = {
    96: (((1828, 49, -79304, 343), (-8, 1, 32, 1)), (1, 0, -3, -10), [(-1, -1), (-1, -2), (-1, -3)], [400, 400, 400]),
    -23: (((944, 1, -29004, 1), (9, 1, 19, 1)), (1, 0, -6, -3), [(-1, 2), (-2, 3), (-2, 2)], [400, 1200, 1500]),
}
m = 72
neg = lambda r: (-(r // m) % m) * m + (-(r % m) % m)
for d, (basis, field, tri, bounds) in CTL.items():
    cands = S.run(d, 0, bounds, basis=basis, field=field, log=lambda *a: None)
    got = {tuple(int(v) for v in r) for r in cands}
    enc = tuple((i % m) * m + (j % m) for i, j in tri)
    minus = (neg(enc[0]), neg(enc[2]), neg(enc[1]))
    bd = {r for r in got if r[0] == 0 and r[2] == neg(r[1])}
    rest = got - bd
    print(f'd={d} bounds {bounds}: survivors {len(got)}, boundary {len(bd)}, non-boundary {len(rest)}; '
          f'non-boundary survivors are exactly the line packet and its negative: {rest == {enc, minus}}', flush=True)
