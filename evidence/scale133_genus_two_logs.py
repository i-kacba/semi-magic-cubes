"""First formal-group residues of the known generators at a totally split prime.

Compute t=-x/y modulo p² after clearing the finite group by its order. For two
inverse non-2-torsion reductions the addition slope is infinite and t(P+Q)
is (x_Q-x_P)/(y_Q-y_P) modulo p², by the Weierstrass addition formulas.
"""
from itertools import combinations

H, K = 152551, 8727992


def compute(p):
    M = p*p
    roots = [t for t in range(M) if (t*t*t-H) % M == 0]
    if len(roots) != 3 or (6*H*K*(K-H)) % p == 0:
        return
    k = 4*(K-H)*pow(H,-1,M) % M
    sq = [0]*p
    for z in range(p):
        sq[z*z % p] += 1
    N = 1+sum(sq[(x**3+(3*x-k)**2) % p] for x in range(p))

    def residue(P):
        x,y = P
        if not y % p: return
        assert (y*y-x**3-(3*x-k)**2) % M == 0
        X,Y = x,y
        for n in range(2,N+1):
            if n == 2:
                slope = (3*x*x+18*x-6*k)*pow(2*y,-1,M) % M
            elif (X-x) % p == 0:
                assert (Y+y) % p == 0 and N % n == 0
                t = (x-X)*pow(y-Y,-1,M) % M
                assert not t % p
                return (N//n)*(t//p) % p
            else:
                slope = (Y-y)*pow(X-x,-1,M) % M
            Z = (slope*slope-9-x-X) % M
            X,Y = Z,(slope*(x-Z)-y) % M
        raise AssertionError('missing point order')

    rows = []
    for a,b,c,w in ((24,55,206,1),(115,178,619,3)):
        if c*w % p == 0: return
        u = a*b*pow(c*w,-1,M) % M
        h = (2*pow(a*pow(w,-1,M),3,M)+H-u**3) % M
        v = []
        for tau in roots:
            if (u+tau) % p == 0: return
            f = pow(u+tau,-1,M)
            z = residue((k*tau*u*f*f % M,k*h*f**3 % M))
            if z is None: return
            v.append(z)
        assert not sum(v) % p
        rows.append(v)
    for i,j in combinations(range(3),2):
        det = (rows[0][i]*rows[1][j]-rows[0][j]*rows[1][i]) % p
        if det:
            return N,roots,rows,(i,j),det


if __name__ == '__main__':
    from scale133_genus_two_parity import primes
    for p in primes(500):
        cert = compute(p)
        if cert:
            print('prime, group order, lifted cubic roots, formal residues, minor, determinant')
            print(p,*cert)
            break
    else:
        raise AssertionError('no independent prime')

