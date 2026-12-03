"""Uniform lower bounds for nonzero rational cell points, using integer arithmetic."""
from fractions import Fraction as F
from math import gcd,isqrt
def cb(n):
    r=0
    for bit in reversed(range(n.bit_length()//3+1)):
        if (r+(1<<bit))**3<=n:r+=1<<bit
    return r
def hbounds(x,k):
    t=x**3/k
    for _ in range(4):
        a,b=t.as_integer_ratio()
        t=F(a*(a-8*b)**3,64*b*(a+b)**3)
    bits=max(abs(t.numerator),t.denominator).bit_length()
    return ((bits-1)*F(6931,10000)/6-F(62,100))/256,(bits*F(6932,10000)/6+F(37,100))/256
for d,L,m in [(68,F(22,100),8),(181,F(93,100),14),(199,F(28,10),30)]:
    # hhat <= L implies h(t)<=6*(L+.62) < m*log(2).
    assert 6*(L+F(62,100))<m*F(6931,10000)
    N=2**m;k=16*d
    count=0;least=100
    for b in range(1,isqrt(cb(N))+1):
        for a in range(-cb(k*N),cb(k*N)+1):
            if gcd(a,b)>1:continue
            t=F(a**3,k*b**6)
            if max(abs(t.numerator),t.denominator)>N:continue
            v=a**3+k*b**6
            if v<0 or isqrt(v)**2!=v:continue
            lo,_=hbounds(F(a,b*b),k)
            count+=1;least=min(lo,least)
            assert lo>L
    # hhat <= 2 log Z + .602; use .61. log 10 < 2.303.
    digits=int((72**2*L-F(61,100))/(2*F(2303,1000)))
    print('signed primitive line height > 10^',int((72**2*L-F(74,100))/F(2303,1000)))
    print('zero axis',d,'x candidates',count,'least lower bound',str(least),'Z > 10^',digits)
# For the nonzero coset use S= +/-2B of negative abscissa.
x=F(16);y=F(72);x2=(3*x*x/(2*y))**2-2*x
assert x2<0
_,upper=hbounds(x2,16*68)
# sqrt(.22)>.469, sqrt(h(2B))<1.26.
assert F(469,1000)**2<F(22,100) and upper<F(126,100)**2
lower=(72*F(469,1000)-F(126,100))**2
digits=int((lower-F(61,100))/(2*F(2303,1000)))
print('nonzero coset 68','x(2B)',x2,'h upper',upper,'Z > 10^',digits)
# The three small representatives of the nonzero coset are the signed packet.
S=[(F(-32,9),F(-872,27)),(F(32),F(184)),(F(-4),F(32))]
co=[F(-3),F(1,3),F(-8,3)]
assert all((4*co[(i+1)%3]*co[(i+2)%3],4*(2*co[i]**3-sum(a**3 for a in co)))==P for i,P in enumerate(S))
assert all(hbounds(x,16*68)[1]<F(126,100)**2 for x,y in S)
print('68 other signed primitive line height > 10^',int((lower-F(74,100))/F(2303,1000)))
print('full bases and three distinct points on an axis')
for d,L,L2,A,B in [
    (68,F(22,100),F(39,100),(-8,24),(16,72)),
    (181,F(93,100),F(218,100),(12,68),(F(220,9),F(3572,27))),
    (199,F(28,10),F(431,100),(F(249,4),F(3955,8)),(F(2041,225),F(211589,3375)))]:
    k=16*d
    x,y=map(F,A);u,v=map(F,B);z=((y-v)/(x-u))**2-x-u
    a,aa=hbounds(x,k);b,bb=hbounds(u,k);c,cc=hbounds(z,k)
    assert (aa+bb)/4<L and aa<b and 4*a>bb and b>L2
    assert a>max(abs(cc-a-b),abs(c-aa-bb))
    e=int((72**2*L2-F(61,100))/(2*F(2303,1000)))
    print('full basis',d,'second minimum >',L2,'zero-axis Z > 10^',e)
    if d==68:
        assert F(624,1000)**2<L2
        e=int(((72*F(624,1000)-F(126,100))**2-F(61,100))/(2*F(2303,1000)))
        print('nonzero-coset Z > 10^',e)
