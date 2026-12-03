"""Exact point-count differences for the relative Prym of two reverse slopes."""
from itertools import product
import numpy as np


class Field:
    """Base-p digits modulo the first monic polynomial for which X is primitive."""
    def __init__(self, p, n):
        self.p, self.n, self.size = p, n, p**n
        self.points = np.arange(self.size)
        if n == 1:
            for g in range(2, p):
                powers = [pow(g, j, p) for j in range(p-1)]
                if len(set(powers)) == p-1:
                    break
        else:
            for coeff in product(range(p), repeat=n):
                if not coeff[0]:
                    continue
                x, powers = 1, []
                while x != 1 or not powers:
                    powers.append(x)
                    top, x = divmod(x, p**(n-1))
                    x *= p
                    if top:
                        x = sum(((x // p**i - top*coeff[i]) % p)*p**i for i in range(n))
                    if x == 0:
                        break
                if len(powers) == self.size-1:
                    break
            else:
                raise ArithmeticError("no primitive polynomial")
        assert len(set(powers)) == self.size-1 and 0 not in powers
        self.exp = np.array(powers)
        self.log = np.zeros(self.size, dtype=np.int64)
        self.log[self.exp] = np.arange(self.size-1)

    def add(self, a, b):
        return sum(((a//self.p**j % self.p + b//self.p**j % self.p) % self.p)*self.p**j
                   for j in range(self.n))

    def mul(self, a, b):
        return np.where((a == 0) | (b == 0), 0,
                        self.exp[(self.log[a]+self.log[b]) % (self.size-1)])

    def rows(self, s):
        t = self.points
        def gap(a):
            # G_a = a(3t^2+3at+a^2).
            return self.mul(a, self.add(self.mul(3, self.mul(t,t)),
                            self.add(self.mul(self.mul(3,a),t), self.mul(a,a))))
        small, big = gap(s), gap(1)
        assert not np.any((small == 0) & (big == 0))
        k = np.where(small == 0, self.size, np.where(big == 0, 0,
                     self.exp[(self.log[big]-self.log[small]) % (self.size-1)]))
        values = np.where(small == 0, big, small)
        indices = 3*k+self.log[values] % 3
        return np.bincount(indices, minlength=3*(self.size+1)).reshape(-1,3)


def good(p,s,r):
    def m(a):return 6*a*(2-3*a+2*a*a)%p
    def n(a):return -3*pow(a,4,p)%p
    def f(a,k):return (-3+m(a)*k+n(a)*k*k)%p
    def norm(a):return (a*a-a+1)%p
    if not ((s-r)*s*r*(1-s)*(1-r)*norm(s)*norm(r))%p:
        return None
    d,l=(n(s)-n(r))%p,(m(s)-m(r))%p
    if (not d and not l) or (d and f(s,-l*pow(d,-1,p))==0):
        return None
    e1=f(s,pow(r,-1,p))==0
    e2=f(r,pow(s,-1,p))==0
    return 4-int(e1)-int(e2)


def data(p, slopes):
    pairs={pair:good(p,*pair) for pair in slopes}
    assert all(g == 4 for g in pairs.values())
    traces={k:[] for k in pairs}
    for n in range(1,5):
        if (p**n-1)%3:
            for t in traces.values():
                t.append(0)
            continue
        F=Field(p,n)
        roster={s:F.rows(s) for s in set(v for pair in pairs for v in pair)}
        for pair,t in traces.items():
            a,b=(roster[s] for s in pair)
            t.append(int(np.sum(a.sum(1)*b.sum(1))-3*np.sum(a*b)))
    for pair,g in pairs.items():
        t=traces[pair][:g]
        c=[1]
        for j in range(1,g+1):
            v=-sum(c[j-i]*t[i-1] for i in range(1,j+1))
            assert v%j==0
            c.append(v//j)
        poly=c+[p**i*c[g-i] for i in range(1,g+1)]
        print(p,pair,g,t,poly)


if __name__ == "__main__":
    data(11, [(2,4), (2,8)])

