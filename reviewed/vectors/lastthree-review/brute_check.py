"""Compare the solved (a,b)->c list with a full p^3 enumeration, per prime."""
import mysieve as S
tot = 0
for d in (68, 181, 199):
    for m in (12, 36, 72):
        for p in range(5, 80):
            if not S.is_prime(p) or (6*d) % p == 0: continue
            l1, e1, c1 = S.local_data(p, d, m, S.BASIS[d], S.FIELD[d], True, brute=False)
            l2, e2, c2 = S.local_data(p, d, m, S.BASIS[d], S.FIELD[d], True, brute=True)
            assert c1 == c2 and (l1 == l2).all() and e1 == e2, (d, m, p)
            tot += 1
print('brute-force agreement on', tot, 'class/modulus/prime rows')
