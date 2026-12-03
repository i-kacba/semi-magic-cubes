# Finite sieve for the three marked surfaces

The full signed box \([-19100,19100]^3\) has **zero physically eligible survivors** on each surface in the two-prime computation. This is a finite-box statement, independent of the analytic height bound. A strict class-3 point uses an index \(n\equiv1\bmod3\) and never \(n=1\), because \(B=(3,6)\) has ordinate reading 1. The input pair of a physical plane has distinct indices. The sum equations are symmetric in their first two readings, and the product equation was tested in both orders. [Original surface reduction](WholeSquareTieEllipticPair.md) · [Physical index restrictions](../lean/WholeSquarePlaneSieveBridge.lean)

## Projective reduction

At any prime \(p\nmid6\) reduce \([n]B\) by the elliptic group homomorphism. Use the reading \((a,b)=((Y-3)/3,1)\) after finite reduction and the reading \((1,0)\) at the origin. If the rational reading \(U\) is nonintegral, the reciprocal chart \((1,1/U)\) is integral and reduces to \((1,0)\). This follows because an integral abscissa on \(Y^2=X^3+9\) is equivalent to an integral ordinate, and 3 is a unit. Thus every rational triple admits coordinatewise integral representatives before reduction, including all primes where some reading has a pole.

Write the pairs as \((a,b),(c,d),(w,z)\). The complete necessary polynomial tests are
\[
\begin{aligned}
 (z-w)\bigl(2bd-ad-bc-e(b-a)(d-c)\bigr)&=(b-a)(d-c)z
   && (e=0,1),\\
 (z-w)(bd-ac)d&=(d-c)^2bz.
\end{aligned}
\]
They follow by clearing the rational denominators once, before reduction. In particular a finite reading equal to \(1\), an origin, or a zero coefficient of \(W\) is never treated as permission to divide. The Lean transfer covers any good prime and any signed integer in the class. Where a computational orbit has positive period \(T\), the nth point uses the table entry at the Euclidean remainder \(n\bmod T\), including negative \(n\). [Lean transfer](../lean/WholeSquareTieIndexSieve.lean)

The chosen primes also have 3 as a noncube, so a rational class-3 reading is integral there by the anisotropy of \(a^3=3b^3\). For the two sum surfaces the additional tied cube is \(W\) itself, and for the product surface it is \(V/W\). In terms of the root ratios, the tie value is \(w\) or \(v/w\). The other corner cube readings are products and quotients of these cubes and the arms, and the remaining readings are products of the corners. Thus the rational cube conditions for the whole profile already follow from the three rational cubes used by the surfaces. This accounts for the fourth reading without an extra search variable. [Cubed profile](../lean/WholeSquareTieReadingProfile.lean)

## Large-prime run

The first prime is \(1\,000\,033\) and the second \(100\,000\,081\). The program computes both signed orbits only through absolute index 19100, using the chord and tangent laws from \(O\) and negating points for negative indices. It builds a lookup of all eligible third indices for each ordinate at the first prime. For each pair it writes the affine polynomial equation as \(C(1-W)=D\). If \(C\ne0\), it retrieves **all** entries at \(1-D/C\). If \(C=0,D\ne0\), no entry passes. If both are zero, it passes every third index to the second prime. The second prime only checks the first prime's surviving triples. Using separate ordinate buckets preserves multiplicities when distinct group points have the same ordinate. Both inputs retain their original signed indices between the two primes, so both conditions apply to the same triple. No rational elliptic coordinates are computed.

| Surface | Pairs before reduction | Pairs after first prime | Triples after first prime | Triples after second prime |
|---|---:|---:|---:|---:|
| Sum \(e=0\) | 81,058,278 | 1,001,922 | 1,031,303 | 0 |
| Sum \(e=1\) | 81,058,278 | 1,000,275 | 1,029,710 | 0 |
| Product | 162,116,556 | 2,005,012 | 2,064,449 | 0 |

Each prime table had 12,733 eligible entries, zero origins and zero readings equal to 1. There were no cases with \(C=D=0\) at the first prime. A third prime in the program is an optional additional filter and received no triples. The full run took about 3.5 seconds in the original environment through the shared slot. [C++](../evidence/WholeSquareTieIndexSieve.cpp) · [SHA and run log](../evidence/WholeSquareTieIndexSieve.scan.log)

The finite calculation excludes the physical marked triples within this signed box. Combining it with a universal \(\pm19100\) index cutoff would eliminate the plane branch without lifting any remaining grid fibre. The larger \(\pm42\,000\,000\) cutoff alone leaves indices outside the enumerated box. The two-prime execution above is computational evidence. Lean proves the projective transfer and the full signed-box implication from the exact finite emptiness premise. The kernel certification of exhaustive finite execution belongs to the separate small-period certificate. [Lean](../lean/WholeSquareTieIndexSieve.lean) · [Pinned audit](../evidence/WholeSquareTieIndexSieve.kernel.log)
