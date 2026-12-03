"""Referee experiment: 199 at modulus 144 with all primes <= 3000 and six larger primes (8063 is composite and is skipped)."""
import mysieve as S
log = lambda *a: print(*a, flush=True)
S.run(199, 0, [500, 500, 1300, 3000], extra=(1297, 4799, 5039, 5471, 6047, 6911, 7487, 8063), stages=(12, 36, 72, 144), log=log)
