# A four-offset exclusion for the 36-quotient control

The four offsets \(39,86,92,139\) in the control already exclude a common translation and positive rational scale. Subtracting 39 gives the rectangle \(0,47,53,100\). The proof uses the ratio of the two opposite-corner products. Its square class is forced globally, and the resulting quadratic twist has no rational affine points. The rank calculation below uses PARI/GP 2.19.1 with unconditional bounds from 2-descent. [Lean reduction](../lean/ControlGlobalObstruction.lean) · [The 36 independent projections](complementary_quotient.md)

More generally, any positive rational realization of a shape containing \(o+k\{0,47,53,100\}\) with \(k>0\) gives a point of the same curve with \(x>7500\). If the shape uses base \(a\) and scale \(L\), its four selected cells have base \(a+Lo\) and scale \(Lk\). The anchor is itself a realized positive cube, so \(o\) may have either sign. In a sorted grid, choose any two rows and two columns. If the perpendicular cube gaps have ratio \(47/53\) or \(53/47\), their four corners give precisely this shape. Thus the same single Mordell–Weil input excludes both ratios in every such grid. [General shape and grid corollaries](../lean/ControlGlobalObstruction.lean)

## The opposite-corner ratio

Suppose \(L(t+i)=x_i^3\) for \(i=0,47,53,100\) with \(L,t>0\). Put \(r=x_0x_{100}/(x_{47}x_{53})\). Then
\[
 r^3(t+47)(t+53)=t(t+100),\qquad 0<r<1 ,
\]
since the products inside the first equation differ by \(47\cdot53=2491\). Completing the square gives
\[
 (1-r^3)(2500-9r^3)=\big((t+50)(1-r^3)\big)^2. \tag{1}
\]

Write \(t=a/b\) in lowest terms, \(b>0\). Every \((a+bi)(a+bj)^2\) is an integer cube, since it is an integer and the rational cube of \((b/L)x_ix_j^2\). If \(3\nmid b\), the four values \(a+bi\) have distinct residues modulo 9. Choose a unit among them as \(a+bj\). Multiplication by its square would put four distinct residues in \(\{0,1,-1\}\), the cubic residues. Thus \(3\mid b\) and \(3\nmid a\). Write \(r=u/v\) in lowest terms, \(v>0\). Multiplying the ratio equation by \(v^3b^2\) and reducing modulo 3 gives \(u^3a^2=v^3a^2\), hence \(u\equiv v\not\equiv0\pmod3\). This step uses only the four chosen offsets. [Common-base integer products](../lean/CommonBaseProducts.lean) · [Four-offset reduction](../lean/ControlGlobalObstruction.lean)

## The global square class

Let \(F=u^2+uv+v^2\) and \(G=(v-u)(2500v^3-9u^3)\). Equation (1) gives an integer square \(FG\), after clearing \(v^6\). Since \(u=v+3s\), we have \(F=3f\), where \(f=v^2+3vs+3s^2\) is positive and prime to 3. Coprimality of \(u,v\) gives \(\gcd(f,v)=\gcd(f,s)=1\). In particular all primes dividing the denominator of \(r\) are accounted for. The prime 2 cannot divide \(F\), as the reduction of \((u,v)\) modulo 2 is nonzero.

The congruence \(2500v^3-9u^3\equiv 2491v^3\pmod f\) follows from \(u^3-v^3=(u-v)F\). The two prime factors \(47,53\) of \(2491\) are 2 modulo 3. The quadratic \(u^2+uv+v^2\) has no nonzero zero modulo either prime. Otherwise \(u/v\) would have order three in the multiplicative group. Therefore \(\gcd(f,3G)=1\), and the square \(f\cdot3G\) forces \(f=k^2\). This proves the exact square class \(1+r+r^2=3(k/v)^2\). Substituting it into (1) produces
\[
 w^2=3(1-r)(2500-9r^3).
\]
The proof in Lean uses Bézout coprimality and integer squares. It includes the two finite-field checks for \(47,53\). [Square-class proof](../lean/ControlGlobalObstruction.lean)

## The rank-zero elliptic curve

Set \(U=1/(1-r)\), \(x=7473U+27\), and \(y=7473wU^2\). Then \(x>7500\) and
\[
 E:\quad y^2=x^3-607500x+1524217500 .
\]
The following exact PARI/GP commands reproduce the arithmetic on this integral model.

```gp
E = ellinit([0,0,0,-607500,1524217500]);
ellrank(E)                  \\ [0, 0, 0, []]
elltors(E)                  \\ [1, [], []]
[ellcard(E,7),ellcard(E,11)] \\ [5, 16]
```

The upper rank bound is zero. PARI computes the 2-Selmer rank unconditionally. The curve has good reduction at 7 and 11. Prime-to-residue-characteristic torsion injects under good reduction, so the two point counts also prove trivial rational torsion: 7 does not divide 16, 11 does not divide 5, and the two counts are relatively prime. Hence \(E(\mathbb Q)=\{O\}\). This excludes the four chosen offsets at every positive rational scale, and therefore the full control. For positive rectangles the Lean implication takes the absence of an affine point with \(x>7500\) as an explicit hypothesis. The rank computation is external. [PARI’s rank algorithm](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Elliptic_curves.html#ellrank) · [Lean bridge](../lean/ControlGlobalObstruction.lean)

## All signed rational points

For signed cubes and any nonzero rational scale, the same modulo-nine argument still gives \(3\mid b\). In particular \(t\) cannot be the negative of an integer offset, so all four cells are nonzero. The reduced norm \(F\) is positive for either sign of \(u\) because \(4F=(2u+v)^2+3v^2\). The algebra giving (1) and the quadratic twist is unchanged. At finite \(t\), substituting \(r=1\) in the ratio equation would give \(2491=0\). Every other \(r\) yields a rational affine point on \(E\). Thus the projective curve of four signed cubes at the given offsets has exactly one rational point, the constant configuration \([1:1:1:1]\). [Signed reduction](../lean/ControlGlobalObstruction.lean)

Every proper triple of these offsets admits infinitely many positive configurations up to common scaling. For ordered offsets \(d_0,d_1,d_2\), put \(m=d_1-d_0,\ n=d_2-d_0\). The cubic \((n-m)X^3+mZ^3=nY^3\) contains \(O=(1:1:1)\). Its Jacobian is \(J_D:y^2=x^3-432D^2\), where \(D=mn(n-m)\). The four triples give just two values of \(D\). The following points have infinite order by Nagell–Lutz, since their doubles have nonintegral abscissas. [Jacobian identification](simultaneous_arithmetic.md)

| \(D\) | Point | Abscissa of its double |
|---:|---:|---:|
|14946|\((10108,967600)\)|\(71259920812969/14628902500\)|
|249100|\((30036,539784)\)|\(38875188070009/6245001\)|

Taking \(O\) as origin identifies the cubic with its Jacobian. Multiples of an infinite-order point in the real identity component are dense in its circle. On the chart \(X=1\), the variable \(Y\) is a local coordinate at \(O\), since the defining equation has nonzero derivative in \(Z\). The rational points with \(Y>1\) arbitrarily close to one give a positive scale \(L=(Y^3-1)/m\) and positive base \(1-d_0L\). Thus the four-offset obstruction first occurs when all four cube values are required. This minimality argument uses classical elliptic-curve theory separately from the Lean reduction.

## Kernel verification

Lean 4.33.1 checked the file against the `formal-conjectures` pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. All fifteen axiom reports list exactly `propext`, `Classical.choice` and `Quot.sound`. `pattern_forces_point` and `signed_rectangle_forces_point` construct their affine points unconditionally. `grid_excludes_ratios` takes the absence of an affine point with \(x>7500\) as a hypothesis. `four_cubes_iff_diagonal` takes the absence of every rational affine point. `reduction_counts` verifies the two finite-field counts in the kernel. The remaining arithmetic for those hypotheses is the rank and torsion argument above. [Lean source and axiom reports](../lean/ControlGlobalObstruction.lean)
