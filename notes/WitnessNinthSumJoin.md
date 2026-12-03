# R90 reconstruction from the ninth-root fraction

Fix the northwest diagonal width \(t=(v-x)/(x+v)\) and the
proposed ninth-root fraction \(\lambda=r/(w+z)\). Here \(w,z\)
are the southwest and northeast roots and \(r\) is the southeast
root. Every one of the 2,301 selected pairs \((t,\lambda)\) rules
out a rational completion for every rational diagonal-sum ratio.
Three controls in the width range give eight distinct positive
rational roots and a ninth noncube. Two of their supports are absent
from the Euler and fixed-sum archives.
[Lean](../lean/WitnessNinthSumJoin.lean) · [Scan](../evidence/WitnessNinthSumJoin.scan.jsonl)

## Relation to the previous constructions

Write the northwest rectangle as \((x,y;u,v)\). The reflected line
uses the chord through \((-y,-x),(u,v)\); its first coordinate at
the remaining intersection is \(w\). With \(a=x,b=v,c=y,d=u\),
this equals \(-\operatorname{chordY}(a,c,-b,-d)\), the Euler
section \(M_0-M_1\). Transposing gives \(z\) and the other Euler
section. Lean proves the equality for all nonsingular rectangular
inputs. The original chart and Euler's construction thus produce
the same support at a common seed.
[Quotient construction](../lean/WitnessQuotientSection.lean)
· [Section and archive history](witness_search.md#12-positive-constructions-on-the-corner-fibers-round-6)

R62 fixes the intercept \(6t\) of the scaled ninth root at \(k=0\)
and searches residual quadratics under linear changes in \(k\).
The quadratic-contact search and R87 hold the diagonal ratio fixed
while varying the quotient coordinate. Here the diagonal ratio is
the unknown and the scaled root follows \(6\mu\lambda t\). Modulo a
prime the unknown is constrained to the image of the cube map before
the cubic is evaluated.
[R62](WitnessMovingDiagonalSections.md)
· [Quadratic contacts](WitnessQuadraticDiagonal.md)
· [R87](WitnessAdjacentQuotientSecants.md)

## Elimination and coverage

Normalize \(x+v=1\), put \(\mu=y+u\), \(d=u-y\), and
\(k=\mu^3-1\). The rectangle gives \(3t^2-3\mu d^2=k\).
The two secants yield
\[
 2kw=3\mu t-(2\mu^3+1)d,\qquad
 2kz=3\mu t+(2\mu^3+1)d.
\]
Thus \(r=\lambda(w+z)\) imposes \(2kr=6\mu\lambda t\).
The ninth-cube condition \(r^3=w^3+z^3-x^3\) and the rectangle
equation eliminate \(d^2\), giving
\[
 F(t,k)=216(k+1)\lambda^3 t^3,
\]
where \(F\) is the existing R62 cubic quotient. Write \(t=m/n\),
\(\lambda=a/b\) in lowest terms with positive denominators. Clearing
\(n^3b^3\) gives the binary cubic \(G(U,V)\), with \(G(k,1)\) the
cleared equation. For \(\mu=M/N\) in lowest terms, a rational
completion requires \(G(M^3-N^3,N^3)=0\).

At a prime \(p\) there are two reduction charts. For \(p\mid N\),
\(M\) is a unit and the leading coefficient of \(G\) must vanish.
Otherwise \(G(q^3-1,1)=0\) for \(q=M/N\bmod p\). This checks all
reductions, including the point at infinity. Lean proves the transfer
from an arbitrary rational \(\mu\) and replays the residue tests.

The complete scope uses reduced \(1/4<t<1\) and
\(1/2<\lambda<1\), both with denominator at most 16. The lists have
59 widths and 39 fractions. The first rejecting primes
\(7,13,19,31,37,43,61,67,73\) account for
\(728,818,444,169,97,30,8,5,2\) pairs respectively.
There is no bound on the numerator or denominator of \(\mu\), or
on the height of any reconstructed root. The remaining widths and
fractions lie outside this certificate.

## Exact controls

| \(t\) | \(\mu\) | Forced southeast cube value | Fixed-sum archive match |
|---|---|---|---|
| \(5/7\) | \(124/91\) | \(33830807282214629714/19475031378606873993\) | No |
| \(5/12\) | \(169/148\) | \(15382470416111573490883/2038786431922790355456\) | No |
| \(7/13\) | \(16/13\) | \(1731042520570/557238592989\) | Yes |

For each control Lean checks the rectangle, eight positive pairwise
distinct roots, a positive larger ninth value, six equal sums in the
semimagic placement, and exact rational noncubeness. It also checks
\(((w+z)/2)^3<r^3<(w+z)^3\) for the forced value, so the real
fraction belongs to the selected interval. The archive comparison
uses sorted roots divided by their minimum. It checks both the saved
Euler examples and the 4,315 fixed-sum crossing records.
[Exact roots and sums](../evidence/WitnessNinthSumJoin.scan.jsonl)

## Reproduction

Run at the pinned checkout in the original environment through the shared slot.

~~~sh
bin/slot /usr/bin/timeout -k 5s 190s bin/build-module WitnessNinthSumJoin
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessNinthSumJoin.py > ../jobs/WitnessNinthSumJoin.scan.jsonl'
~~~

[Pins, SHA-256 and Lean axiom audit](../evidence/WitnessNinthSumJoin.kernel.log)
