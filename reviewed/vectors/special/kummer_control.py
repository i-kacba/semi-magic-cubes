"""Recover the repeated-row example by searching the degree-one value dictionary."""
from fractions import Fraction
from kummer_lifts import dictionary,rectangles
def add(a,b,p):return tuple((x+y)%p for x,y in zip(a,b))
def reduce(q,p):return q.numerator*pow(q.denominator,-1,p)%p
if __name__=='__main__':
    for p in (5,11):
        forms=dictionary(p,1,0)
        origin=(1,0);gap=(7%p,0)
        z=reduce(Fraction(17,38),p);w=reduce(Fraction(73,38),p)
        expect=(origin,(z**3%p,0),(0,-7%p))
        expected=expect+expect+((8%p,0),(w**3%p,0),(7%p,-7%p))
        count=hits=0
        for b in forms:
            for c in forms:
                top=(origin,b,c)
                last=tuple(add(t,gap,p) for t in top)
                if all(t in forms for t in last):
                    g=top+top+last;count+=1
                    assert not any(v%p for v in rectangles(g))
                    hits+=g==expected
        assert hits==1
        print(p,'relaxed ordered grids',count,'control hits',hits)
    a=Fraction(65882,40049);b=Fraction(90271,40049)
    xs=[Fraction(1),Fraction(17,38),a];ys=[Fraction(2),Fraction(73,38),b]
    assert all(v**3-u**3==7 for u,v in zip(xs,ys))
    assert min(xs+ys)>0 and len(set(xs+ys))==6
    from cypari2 import Pari
    P=Pari();E=P.ellinit([0,0,0,0,-432*49])
    assert list(map(int,P.ellrank(E)[:2]))==[1,1]
    assert P.elltors(E)[0]==1
    print('Exact six-distinct positive specialization; rank 1, trivial torsion.')
