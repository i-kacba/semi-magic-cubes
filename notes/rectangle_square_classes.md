# Opposite-corner square classes for arbitrary perpendicular gaps

Let the four positive cube values be \(Lt,L(t+h),L(t+v),L(t+h+v)\), with \(L,t>0\) rational. The positive integer gaps \(h,v\) can be taken coprime by reducing their ratio and absorbing the common factor into \(L\). Let \(r\) be the product of the first and last roots divided by the product of the other two. Write \(r=u/d\) in lowest terms with \(d>0\). Then \(0<r<1\). Put \(F=u^2+ud+d^2\).

**Every prime of odd valuation in \(F\) is either 3 or a prime \(p\equiv1\bmod3\) dividing \(hv\).** At 3 the exact valuation is one if \(u\equiv d\bmod3\), and zero otherwise. The result holds for the primitive perpendicular gap ratio of every rectangle in a sorted root grid. [Lean proof](../lean/RectangleSquareClasses.lean)

## Why the support is finite

Put \(a=h+v\), \(b=h-v\). Clearing the two cube products and completing the square gives
\[
 r^3(t+h)(t+v)=t(t+h+v),\qquad
 (1-r^3)(a^2-b^2r^3)=((2t+a)(1-r^3))^2.
\]
Clearing \(d^6\) gives an integer square \(FG\), where \(G=(d-u)(a^2d^3-b^2u^3)\). An integral rational square is an integer square. Every prime of \(F\) is prime to \(u\) and to \(d\), by primitivity. At a prime of \(F\) other than 3, \(u/d\) has order three in the residue field, since \(u^3-d^3=(u-d)F\), and \(u\equiv d\) would give \(F\equiv3d^2\). Consequently all these primes split, including when one axis gap is even. In particular 2 never divides \(F\).

If \(v_p(F)\) is odd, the square \(FG\) gives \(p\mid G\). For \(p\ne3\), the first factor of \(G\) is a unit. The second is congruent to \((a^2-b^2)d^3=4hv\,d^3\bmod p\). Hence \(p\mid hv\). At 3, \(F\equiv(u-d)^2\bmod3\). When \(u=d+3s\), we have \(F=3(d^2+3ds+3s^2)\), with \(3\nmid d\). This handles denominator primes, 2 and the full exponent at 3.

Thus \(F=c k^2\) for a positive squarefree divisor \(c\mid3hv\), all of whose prime factors other than 3 are \(1\bmod3\). Writing \(z=k/d\) gives \(1+r+r^2=cz^2\). Substituting into the completed square and setting \(w=(2t+a)(1-r^3)/z\) gives
\[
 w^2=c(1-r)(a^2-b^2r^3).
\]
The finite list depends only on the gap ratio when the gaps are taken coprime. Individual coefficients need not be realized. [Finite square classes](../lean/RectangleSquareClasses.lean)

## The short cubic

For \(r\ne1\), set \(x=c(a^2-b^2)/(1-r)+cb^2\) and \(y=c(a^2-b^2)w/(1-r)^2\). Direct substitution gives
\[
 y^2=x^3-3c^2a^2b^2x+c^3a^2b^2(a^2+b^2),\qquad x>ca^2.
\]
The discriminant is \(-432c^6a^4b^4(a^2-b^2)^2\). It is nonzero for positive unequal gaps. Equal gaps would place three distinct positive cubes in arithmetic progression. The displayed integral model uses undivided \(h+v,h-v\) also for opposite parities. When both gaps are odd, halving \(a,b\) rescales \(w,x,y\) by \(1/2,1/4,1/8\) respectively. For \(h=47,v=53\), both gap primes are 2 modulo 3, so the list is \(c\in\{1,3\}\). The four-offset modulo-nine argument forces \(u\equiv d\bmod3\) for a genuine cube rectangle, selecting \(c=3\) and recovering the earlier model. The general support and point constructions use no rank calculation. [Four-offset application and its external rank calculation](control_global_obstruction.md)

For a fixed \(0<r<1\) the norm and quartic data together recover a unique positive base. Let \(s=|wz|/(1-r^3)\). Then \(s^2(1-r^3)=a^2-b^2r^3\), hence \(s^2-a^2=(a^2-b^2)r^3/(1-r^3)>0\). The base is \(t=(s-a)/2\). Any other positive base would have the same positive value of \(2t+a\) by the completed square. This gives an exact single-ratio lift when the point comes with its norm and quartic coordinates. [Unique-base equivalence](../lean/RectangleSquareClasses.lean)

## Compatibility in a grid

For a fixed pair of rows, order three columns \(j<l<n\). The actual opposite-corner root ratios satisfy \(r_{jn}=r_{jl}r_{ln}\). The same identity holds for any three rows at a fixed pair of columns. Define \(D(r)\) by \(r_{\rm num}\equiv r_{\rm den}\bmod3\). This is precisely the condition \(3\mid c(r)\). In lowest terms \(D(r)\) means that \(r\) is a 3-adic unit with residue 1. Therefore if any two of the three coefficients are divisible by 3, so is the third. This excludes exactly two marked coefficients on any of the six lines of the \(3\times3\) array of rectangle twists. The proof also covers ratios whose reduced numerator or denominator is divisible by 3. It gives a compatibility check on a proposed assignment of twists; whether that check alone excludes any particular collection of independently admissible gap ratios requires information about which coefficients are realized.

The following three marks have the same vertical gap. Their horizontal gaps add, and each separately passes the exact diagonal equation, including the norm-square and short-cubic tests.

| Horizontal gap | Vertical gap | Base \(t\) | Reduced ratio \(r\) | Norm \(F\) | Squarefree twist \(c\) |
|---:|---:|---:|---:|---:|---:|
| 7 | 117 | 4 | \(8/11\) | 273 | 273 |
| 65 | 117 | 63 | \(7/8\) | 169 | 1 |
| 72 | 117 | 3 | \(2/5\) | 39 | 39 |

No simultaneous choice of rational marks with these same three twist classes can occur on a line, since exactly two coefficients are divisible by 3. Other assignments of twists for these gap sizes remain possible under this argument. [Exact independent marks and exclusion](../lean/RectangleSquareClasses.lean)

The six line tests leave exactly 50 of the 512 labelled masks. They are sharp for abstract multiplicative gluing at 3. Choose the four adjacent ratios to be powers of 3 with integral exponents \(A,B,C,D\). The nine exponents, in row-major order with the two short pairs followed by the long pair, are
\[
 A,B,A+B,\quad C,D,C+D,\quad A+C,B+D,A+B+C+D.
\]
A twist is marked precisely where that exponent vanishes. Taking \(A,B,C,D\in\{-2,-1,0,1,2\}\) realizes all 50 masks at this abstract level. Dividing each of the four adjacent powers by 10 places all nine product ratios strictly between zero and one and preserves the masks, because \(10\equiv1\bmod3\).

The additive cube equations sharpen this in the all-unit case. For four integral roots prime to 3, the cube residues modulo 9 are \(1\) and \(-1\). Equality of the two diagonal sums forces equal multisets of these signs. The two diagonal root products are therefore congruent modulo 3, which gives \(D(r)\). In an integral grid of nine such units every coefficient is divisible by 3. This uses no denominator condition on the translated base. The face statement also applies after a common rational rescaling that makes the four roots integral units at 3.

At one common translation, even knowing that all the diagonal product ratios of the *values* are rational cubes leaves an explicit condition. Four anchored rectangles suffice to express every normalized cell \(g_{ij}/g_{00}\) as its anchored diagonal ratio times \((g_{i0}/g_{00})(g_{0j}/g_{00})\). Thus the first row and first column must have the cube class of the anchor, and those four boundary tests together with the four anchored diagonal tests suffice. The twist-to-cubic map by itself retains neither the norm-square condition, the common translation, nor those boundary cube classes. This criterion explains what must still be matched when combining points from separate short cubics. [Grid identities and exact boundary criterion](../lean/RectangleSquareClasses.lean)

## Verification

All 20 public theorems compile with Lean 4.33.1 on `formal-conjectures` revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The finite mask certificate uses only `propext`. Every other axiom report lists `propext`, `Classical.choice` and `Quot.sound`. The import of `RationalGapDenominator` provides the primitive norm congruences, including the exact factor of 3. No Mordell–Weil input enters these theorems. [Source with axiom reports](../lean/RectangleSquareClasses.lean)
