# Elliptic readings and finiteness on the parity ties

Write \(r=q_{22}, b=q_{20}, c=q_{02}, t=q_{00}\), with every ratio in \((0,1)\). The determinant relation from `WholeSquareSixShiftGlobal` gives the two charts below. The class-3 arms used in both charts are \(q_{21}=rb\) and \(q_{01}=ct\).

| Tie | \(U,V\) | \(S\) | Required value of \(S\) |
| --- | --- | --- | --- |
| \(b=c=s\) | \((rs)^3,(st)^3\) | \(s^3\) | \(F_0(U,V)=(1-UV)/(2-U-V)\) |
| \(r=t=s\) | \((bs)^3,(cs)^3\) | \(s^3\) | \(F_1(U,V)=(U+V-2UV)/(1-UV)\) |

In the first row the determinant becomes \((S-U)(S-V)=(1-S)^2\). The quadratic terms in \(S\) cancel. In the second row, multiplication by \(S\) gives \(S(1-UV)=U+V-2UV\). The two denominators are positive in the strict chamber. `even_chart` and `odd_chart` prove the two equivalences with the determinant equation. `plane_pair` applies `plane_tie` and `center_arms` to select the two marked readings. The same proof applies to a tied full grid of any marked rank if the two displayed arms still satisfy the class-3 shift equations.

If \(U=a^3\) and \(U+2=3x^3\), then \((3ax,3(U+1))\) is on \(E:Y^2=X^3+9\). The checked class-3 orbit in `WholeSquareSixShiftClassification` writes this point as \([n]B\), where \(B=(3,6)\), \(n\equiv1\bmod3\), and \(U=(Y([n]B)-3)/3\). Apply the same construction to \(V\). `one_tie` shows that a strict pair can pass at most one branch, since \(F_0F_1=2F_0-1\) and simultaneous cube values would give three rational cubes in arithmetic progression with positive middle term. On the diagonal \(U=V\), the two formulas are \((1+U)/2\) and \(2U/(1+U)\). When \(U\) is a cube, either again gives a forbidden progression. In particular the two signed indices must be distinct.

## Integer cube and denominator tests

For reduced positive root ratios \(U=(a/b)^3\), \(V=(c/d)^3\), set

\[
N=(bd)^3-(ac)^3,\quad
D_0=2(bd)^3-(ad)^3-(bc)^3,\quad
D_1=(ad)^3+(bc)^3-2(ac)^3 .
\]

The two rational tests are \(N/D_0\) and \(D_1/N\). Equivalently, test the single integer \(ND_0^2\) in the first branch or \(D_1N^2\) in the second for an integer cube. The identity \(D_0+D_1=2N\) makes the cancellation the same integer \(G=\gcd(N,D_0)=\gcd(N,D_1)\). In either branch, passing the cube test forces \(N/G\) to be an integer cube. Fermat for exponent three precludes \(N\) itself from being a cube, so \(G\) must be a noncube.

For reduced inputs, `common_zero` locates the common factors prime by prime. A prime divides both cleared forms exactly when both denominators are units and \(a^3=b^3,\ c^3=d^3\) in the residue field. A passing pair must have a prime with both readings reducing to \(1\) and \(v_p(G)\not\equiv0\bmod3\). This depth condition matters because both class-3 readings always reduce to \(1\) at \(7\). The exact depth can be computed with \(G=\gcd(N,(b^3-a^3)(d^3-c^3))\).

## Good reduction and height

At \(13\), the arm equations make both readings integral and restrict their residues to \(0,1,8\). The first branch requires at least one residue \(1\). The second forbids \((8,8)\). The checked reduction of \(B\) has period \(21\), with the congruence restrictions

\[
\begin{array}{ll}
b=c: & n\bmod21\in\{1,4,16\}\ \text{or}\ m\bmod21\in\{1,4,16\},\\
r=t: & (n\bmod21,m\bmod21)\notin\{10,13,19\}^2 .
\end{array}
\]

The rational casts are used only at residue-unit denominators. In particular \((1,1)\) in the readings requires further analysis and is left in the sieve. Both sieve conditions allow infinitely many distinct index pairs.

For an actual class-3 grid arm, both coordinates \(a/b,x\) of the shift equation can be written over the arm denominator \(b\le Z^2\). Hence the abscissa denominator of \([n]B\) divides \(b^2\) and the existing canonical-height comparison yields

\[
n^2\widehat h(B)-19/6\le2\log_2 Z .
\]

Among signed indices with \(|n|\le15\), the checked interval \(0<U<1\) allows only \(n=-14\). A strict pair has distinct indices, so at least one has absolute value at least \(16\). The exact height \(H(X([4]B))=497145\) and the existing error bound give \(\widehat h(B)\ge97/192\), so any primitive grid satisfying the shifted-class valuation-plane hypothesis has \(Z>2^{63}\). This gives a finite range of indices at any imposed root height. A height bound from the two readings alone remains open. The additional third reading below supplies ineffective finiteness on the valuation plane.


## Finiteness of the full valuation-plane locus

Let \(p=q_{21}\), \(q=q_{01}\). They are two strict class-3 root ratios, with \(p=rb\) and \(q=ct\). The determinant and the diagonal test show \(p\ne q\). The four masks of `plane_four` force a third mark on the *same* fixed curve. Write \(f(a)=1/(1-a^3)\) on strict root ratios.

| Tie | Mask | Third mark and equation, or exclusion |
| --- | --- | --- |
| \(b=c=s\) | main spine | \(s\) is class 3 and \(f(s)=f(p)+f(q)\) |
| \(b=c=s\) | opposite spine | both \(r,t\) are class 3, which is impossible |
| \(b=c=s\) | mask omitting \((0,0)\) | \(t\) is class 3 and \(f(p)(f(t)-f(q))=f(q)(f(q)-1)\) |
| \(b=c=s\) | mask omitting \((2,2)\) | the preceding equation with \(p,q\) exchanged and \(t\) replaced by \(r\) |
| \(r=t=s\) | main spine | both \(b,c\) are class 3, which is impossible |
| \(r=t=s\) | opposite spine | \(s\) is class 3 and \(f(s)=f(p)+f(q)-1\) |
| \(r=t=s\) | either mask omitting one diagonal corner | equal ratios \(r,t\) have the same canonical class and hence the same good-prime mask membership |

For the two impossible spines, write the untied corners as \(a,b\), so the four strict class-3 ratios would be \(a,b,sa,sb\). They give the multiplicative relation \((sa)^3 b^3=(sb)^3a^3\). The signed-reading independence theorem applies to all four indexed readings with coefficients \(+1,+1,-1,-1\). The reading of \(sa\) differs from both terms with sign \(-1\), since \(a\ne b\) and \(s<1\). Its coefficient cannot cancel. In the first sum equation, expand the determinant to obtain \(1-F_0(U,V)=(1-U)(1-V)/(2-U-V)\). In the second the denominator is \(1-UV\), which yields the extra \(-1\) in the reciprocal sum. For the omitted-corner case with \(T=t^3\) and \(V=S T\), the determinant gives
\[
  (1-T)(1-UV)=(1-V)^2.
\]
Clearing the factor \(1-V\) gives the product equation in the table. These three identities, the impossible spines, and the complete case table are checked by `plane_third_mark`.

### Rational elliptic cosets on the three fixed surfaces

Use the simultaneous fixed model \(E:Y^2=X^3+9\) with \(B=(3,6)\) and now set \(f(P)=3/(6-Y(P))\). Each class-3 ratio \(a\) goes to the rational point already described, and the two definitions of \(f\) agree there. In the strict chamber all three \(f\)-values exceed \(1\). Let \(W_0,W_1,W_\times\subseteq E^3\) be the Zariski closures of the open loci for the three displayed equations, over \(\mathbb Q\). Each is proper, with the stated rational equation holding where all three functions are finite.

Mordell–Lang for the finitely generated group \(E^3(\mathbb Q)\) reduces finiteness in this chamber to excluding every positive-dimensional abelian coset contained in one \(W\) and obtained from rational points. Indeed the Zariski closure of an infinite subgroup of rational points is algebraic and defined over \(\mathbb Q\), as is its identity component \(H\). In any connected component containing a chamber point choose that rational point as the coset representative \(R\). Even when \(\dim H\) is two or three, a nonzero projection \(H\to E\) yields a nonzero \(\mathbb Q\)-homomorphism \(E\to H\). One can dualize the projection and compose with an inverse polarization isogeny after clearing a denominator. Thus such a coset supplies a rationally defined elliptic line
\[
 P_i=[n_i]P+R_i\quad (i=1,2,3),\qquad n_i\in\mathbb Z,
\]
with some \(n_i\ne0\). The multipliers are integers since the differential injects \(\operatorname{End}_{\mathbb Q}(E)\) into \(\mathbb Q\) and endomorphisms are integral. The chosen coset representative ensures that any constant coordinate is in the strict chamber. These facts apply with complex multiplication present. [Mordell–Lang for abelian varieties](WholeSquareParityFrameFiniteness.md) · [Poincaré reducibility](https://www.jmilne.org/math/CourseNotes/AV.pdf)

Here is a pole test for every such line. The function \(f\) has simple poles at \(B,\zeta B,\zeta^2 B\) and one triple zero at \(O\). Here \(\zeta\) is a primitive complex cube root of unity acting on abscissae, and \(1+\zeta+\zeta^2=0\) as endomorphisms. For the invariant differential \(\omega=dX/(2Y)\), we have \(dY/\omega=3X^2\), so the residues of \(f\,\omega\) at the three poles are \(-1/9,-\zeta/9,-\zeta^2/9\). The point \(B\) is nontorsion by its positive canonical height. No nonzero multiple of \(\zeta B\) is rational even modulo torsion, since conjugation would make a nonzero multiple of \((\zeta-\zeta^2)B\) torsion. The endomorphism \(\zeta-\zeta^2\) is a nonzero isogeny.

Choose a point on the source line where some moving \(P_i\) equals \(\zeta B\). Such points exist by surjectivity of \([n_i]\). If another moving \(P_j\) is a pole there, then
\[
 [n_j]P_i-[n_i]P_j=[n_j]R_i-[n_i]R_j\in E(\mathbb Q).
\]
Using \(P_j\in\{B,\zeta B,\zeta^2 B\}\) and the independence just proved, the only possibilities are \(n_j=n_i,\ P_j=P_i\) there, or \(n_j=-n_i,\ P_j=\zeta^2 B\) there. In the first case \(P_j=P_i\) as maps. In the second \(P_j=-B-P_i\) as maps, since their sum is constant and \(\zeta B+\zeta^2B=-B\). Thus at the chosen point all polar terms are copies of one of two functions. Relative to the residue of \(f(P_i)\,\omega\), the residues are \(1\) and \(\lambda=-\zeta\). Indeed pulling back a simple pole of \(f\,\omega\) by a map of differential \(n\) gives residue divided by \(n\) for the function times the source differential. The reflected coefficient has derivative \(-n_i\), and \(-\zeta^2/9\) is its residue before pullback. In particular \(\lambda\notin\mathbb Q\) and \(\lambda^2-\lambda=-1\).

For a sum surface \(f_1+f_2-f_3=e\) with \(e=0,1\), the rational signed residue counts of the original and reflected functions must each vanish. The chosen pole has a nonempty original group, so two identical functions must cancel, one from the positive terms and one from the negative term. Their cancellation as functions forces the remaining positive term to equal \(e\) everywhere. This contradicts its value greater than \(1\) at \(R\). The argument also covers one moving coordinate, two positive moving coordinates, and any number of constant coordinates.

For the product surface \(f_1(f_3-f_2)=f_2(f_2-1)\), first suppose \(P_2\) moves. Choose a pole with \(P_2=\zeta B\) and divide the double-pole coefficient by that of \(f_2^2\). The right side has coefficient \(1\). The left side cannot have a double pole unless \(f_1\) has a pole there. If \(f_3\) is regular, its double-pole coefficient would be \(-1\) or \(-\lambda\), neither of which equals \(1\). If \(f_3\) is a pole from the original group, it equals \(f_2\) identically. If \(f_3\) is reflected, the possible coefficients are \(\lambda-1\) and \(\lambda(\lambda-1)=-1\). Again neither equals \(1\). This handles every pattern with the middle coordinate moving, including constant first or third coordinates. If \(P_2\) is constant, \(f_2>1\) and the right side is a nonzero constant. Then \(P_1,P_3\) must both move or both be constant. In the moving case any simple pole of \(f_3-f_2\) would require a simple zero of \(f_1\). Its zeros all have order three, since multiplication maps in characteristic zero are unramified. The constant case would make all three coordinates constant, contrary to the elliptic line. There are therefore no positive-dimensional cosets from the rational subgroup in the chamber of any of the three surfaces.

Mordell–Lang gives finitely many chamber triples on \(E^3\). Their \(Y\)-coordinates recover the associated strict rational ratios uniquely by the real cube map. The two projections for \(p,q\) yield a single finite ratio menu on all four branches of `plane_third_mark`. These ratios sit at the distinct rectangles \((2,1)\) and \((0,1)\), even if one of the parity choices interchanges them. The existing `rectangle_hit` and `finite_two_distinct` then give
\[
  \{g\in\mathrm{candidates}:\ \mathrm{Plane}(\mathrm{cells}(g))\}\quad\text{finite}.
\]
The two curve hypotheses in that last theorem are `FibreFinite` and `ShiftFiniteness`. Both follow from the same rational-point finiteness theorem for smooth monic sextics \(y^2=x^6+Ax^3+B\). The projective completion has genus two, so Faltings supplies the input. The resulting argument is ineffective. The Lean transfer takes the three fixed-surface finiteness statements and the sextic input as explicit hypotheses. The geometric pole, Poincaré and Mordell–Lang argument is the written discharge of the three surface inputs. [Rectangle and normalized-line fibres](../lean/WholeSquareTwoRectangleLines.lean) · [Rectangle sextic](../lean/WholeSquareScoreSexticLift.lean) · [Shift sextic](../lean/WholeSquareShiftFinitenessBridge.lean) · [Faltings](https://doi.org/10.1007/BF01388432)

[Lean declarations](../lean/WholeSquareTieEllipticPair.lean) · [Pinned audit](../evidence/WholeSquareTieEllipticPair.kernel.log) · [Class-3 arithmetic](WholeSquareSixShiftArithmetic.md) · [Rank-two curves](WholeSquareTieRankTwoCurves.md)
