# Four-cycle closure on a fixed diagonal cubic surface

Fix a nonzero rational common sum \(S\) and write \(X_S\) for \(x^3+y^3+z^3=S\). Represent a line of a prospective square by the unordered triple of its roots. Two intersecting lines share one coordinate. A square contains a four-cycle of such lines through any chosen line and any two of its neighbors.

**Theorem.** If \(S\) is not a rational cube, there is no rational formula over \(\mathbf Q(X_S)\) constructing a four-cycle of distinct lines through its generic triple, with different shared coordinates at every vertex. In particular there is no fiberwise birational Vieta move even for the first edge other than swapping the two remaining coordinates. For every \(S\), the four-cycle obstruction applies if its first two edges are obtained by group multiplication on their respective coordinate sections. The four candidate missing cube classes are independent over the geometric function field in this last case.

This concerns rational formulas in the initial triple. The integer example at the end has a genuine four-cycle on a noncube-sum surface, with independent points on all four elliptic sections around the cycle.

## The coordinate pencil

Fix the first coordinate \(x\). The smooth projective fiber \(E\) over \(\mathbf Q(x)\) is \(y^3+z^3=(S-x^3)w^3\), with origin \(O=(1:-1:0)\). Adjoining \(u^3=S-x^3\) identifies \(E\) with \(F\colon Y^3+Z^3=W^3\) by \((y:z:w)\mapsto(y:z:uw)\). Thus a section gives a rational map \(B_S\to F\), where \(B_S\colon x^3+u^3=S v^3\) is a smooth plane cubic. The map extends everywhere and intertwines \(u\mapsto\zeta_3u\) with \(\beta(Y:Z:W)=(Y:Z:\zeta_3W)\).

For noncube \(S\) there is no nonconstant map \(B_S\to F\) over \(\mathbf Q\). Indeed \(B_S\) has origin \((1:-1:0)\). Subtracting the image of the origin from a nonconstant map gives a nonzero homomorphism. Set \(K=\mathbf Q(\zeta_3)\), \(s^3=S\). Over \(K(s)\), the isomorphism \(\iota(x:u:v)=(x:u:sv)\) identifies \(B_S\) with \(F\) and preserves the origins. The extension \(K(s)/K\) has degree three, and a generator sends \(\iota\) to \(\beta\iota\). All endomorphisms of \(F\) are defined over \(K\), since its endomorphism ring is \(\mathbf Z[\zeta_3]\) and \(\beta\) generates it. A descended nonzero homomorphism would therefore have the form \(h\iota=h\beta\iota\) with \(h\ne0\), impossible since \(\beta-1\) is an isogeny. A constant equivariant section must be a rational fixed point of \(\beta\). All three fixed points are at infinity, and only \(O\) is rational. Thus \(E(\mathbf Q(x))=\{O\}\).

An alternative triple retaining \(x\), rational in the generic seed \((x,y,z)\), defines a rational self-map of the generic fiber over \(\mathbf Q(x)\). Every such map is an endomorphism followed by translation by a rational point, including constant maps. The endomorphisms defined over the real field \(\mathbf Q(x)\) are the integers: complex conjugation acts nontrivially on \(\mathbf Z[\zeta_3]\). Hence all affine alternatives at noncube \(S\) come from \([n]\), with \(n\ne0\). The choices \([1]\) and \([-1]\) give the original unordered pair, since inversion interchanges the two coordinates. A nontrivial choice has degree \(n^2\ge4\). For cube \(S=s^3\) there is an extra section \((s,-x)\), so the noncube hypothesis matters to this classification. The facts about elliptic-curve morphisms and endomorphisms used here are standard. [Silverman, *The Arithmetic of Elliptic Curves*, Chapters III and VI](https://doi.org/10.1007/978-0-387-09494-6)

## Two neighbors give four independent missing cube classes

Write \(t=x/z\) and \(v=y/z\). They are independent variables and
\[
 z^3=S/(1+t^3+v^3).
\]
Use multiplication by \(n\) on the pair \((x,z)\), and by \(m\) on \((y,z)\), with \(|n|,|m|\ge2\). After division by \(z\), the new pairs have the form \((A_1(t),A_2(t))\), \((B_1(v),B_2(v))\), with
\[
 A_1^3+A_2^3=1+t^3,\qquad B_1^3+B_2^3=1+v^3.
\]
Indeed multiplication commutes with scaling the two roots and the right-hand side. The functions \(A_i\) are defined by applying \([n]\) to \((t,1)\) over \(\mathbf Q(t)\).

Each \(A_i\) has degree at least \(n^2-1\). To see this, work on the smooth cubic \(w^3=1+t^3\), identified with \(F\) by \((t:1:w)\). Its point \((t/w,1/w)\) is its generic point on \(F\). The two affine coordinates of its multiple are \(A_i(t)/w\). Each affine coordinate of \(F\) has degree three, so each composite with \([n]\) has degree \(3n^2\). On this cubic, both \(t\) and \(w\) have degree three. The pole bound on a quotient gives \(3n^2\le3\deg A_i+3\). Likewise \(\deg B_j\ge m^2-1\ge3\).

A fourth line uses one new root from each neighboring line; the two coordinates used to connect them to the seed are already occupied. If the *unused* roots of the new pairs are \(zA_i,zB_j\), the remaining cube of the fourth line, divided by \(z^3\), must be
\[
 H_{ij}=A_i(t)^3+B_j(v)^3-1.
\]
This follows by subtracting the two used cubes from \(S\) and using the two pair sums. There are four choices.

Over \(\overline{\mathbf Q}(t,v)\), each \(H_{ij}\) has a simple zero away from \(D=1+t^3+v^3\) and away from the zeros and poles of the other three \(H\)'s. To see this, hold \(t\) transcendental and work over the algebraic closure of \(\overline{\mathbf Q}(t)\). The equation \(B_j(v)^3=1-A_i(t)^3\) has \(3\deg B_j\ge9\) distinct finite solutions in \(v\). The target is transcendental over \(\overline{\mathbf Q}\), so it avoids all critical values and the value at infinity of the fixed rational function \(B_j^3\). Each solution \(v\) is itself transcendental over \(\overline{\mathbf Q}\), so it cannot be a pole of either \(B\).

Changing only \(i\) cannot give the same zero: \(A_1^3-A_2^3\) is a nonzero rational function, since \(1+t^3\) has simple zeros and cannot be twice a rational cube. Changing only \(j\) cannot give the same zero either, by the same argument and transcendence of \(v\). Changing both indices can give a common zero only on \(t^3+v^3=0\), since \(H_{ij}+H_{3-i,3-j}=t^3+v^3\). Its three roots together with the three roots of \(D\) exclude at most six of the at least nine choices.

At any remaining simple zero the extension adjoining \(z^3=S/D\) is unramified. The corresponding valuation upstairs gives 1 on \(H_{ij}\) and 0 on the other three. Doing this for each choice proves independence of the four classes modulo cubes, even over the geometric function field of \(X_S\). The argument with the enlarged field of constants suffices: any relation downstairs would persist after that extension. In particular no choice can close generically. Adjoining all four cube roots over the geometric function field has degree \(3^4=81\) by Kummer theory.

## Arithmetic finiteness after fixing one taxicab equality

**Theorem.** Fix any equality \(x^3+z^3=p^3+q^3\) of four distinct positive rational cubes up to common scaling. Fix relatively prime integers \(k>0,\ l\ne0\), with \(\max(k,|l|)\ge2\). There are only finitely many rational four-cycles up to common scaling in which this equality gives one edge and the section points \(P,Q\) at an adjacent edge satisfy \([l]P=[k]Q\) in some ordering. The common sum \(S\) can vary. The first edge may consist of independent elliptic points. The conclusion also holds for any bounded set of coefficient pairs.

Fix an ordering and let \(a=q/z\) be the unused root on the first edge, normalized by the original root \(z\). Its neighboring section contains \(P=(y,z)\) and \(Q\). Bézout gives a rational point \(R\) on that section with \(P=[k]R,\ Q=[l]R\): choose \(u k+w l=1\) and put \(R=[u]P+[w]Q\). Writing \(t\) for the ratio of the two coordinates of \(R\), the unused coordinate of \(Q\) divided by \(z\) is a rational function \(B(t)\). Indeed apply \([k]\) and \([l]\) to \((t,1)\) on the section of sum \(1+t^3\), then divide the selected coordinate of the latter by the second coordinate of the former. This procedure follows from homogeneity and covers all affine seeds with distinct positive pairs; a zero coordinate or infinity for \(R\) would be a flex whose multiples cannot be a pair of distinct positive roots. Closure requires a rational point on
\[
 C_d\colon h^3=B(t)^3-d,\qquad d=1-a^3\ne0.
\]
A rational \(t\) determines \(y/z\) by the coordinate ratio of \([k](t,1)\), hence the original triple up to scaling. We show that **for every real \(d\ne0\)** the smooth projective model of \(C_d\) has geometric genus at least two. There are only finitely many orderings, so Faltings proves the theorem. For generic \(d\), the \(3\deg B\) zeros are simple and all poles have orders divisible by three, giving genus \(3\deg B-2\). [Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*](https://doi.org/10.1007/BF01388432)

The functions \(B\) are nonconstant, as the poles, zeros or formulas below show. Map \(C_d\) to \(F_d\colon h^3=b^3-d\) by \(b=B(t)\). The target is a smooth plane cubic. The source is geometrically irreducible, since a rational cube \(B(t)^3-d\) over \(\mathbf C(t)\) would give a nonconstant map \(\mathbf P^1\to F_d\). Thus \(C_d\) has genus at least one. If its genus were one, the map to \(F_d\) would be unramified. On the real loci the projections \(C_d\to\mathbf P^1_t\) and \(F_d\to\mathbf P^1_b\) are homeomorphisms. Each real argument has exactly one real preimage, also on the normalization: locally extract the cube root of the nonvanishing real analytic unit, then normalize \(h^3=s^j\); if \(3\mid j\) exactly one branch is real, and otherwise the unique branch is real. The argument applies at poles using reciprocals. Compactness gives the homeomorphism. Consequently, genus one requires \(B\colon\mathbf{RP}^1\to\mathbf{RP}^1\) to be a local homeomorphism everywhere, with the same orientation at every point.

On \(F(\mathbf R)\) take a group coordinate \(\theta\in\mathbf R/\mathbf Z\) with \(\theta(O)=0\). Write \(U,V\) for the two affine coordinates of \(F\), and \(L=U\) or \(V\) for the selected one. The parameter \(t=U/V\) identifies the real circle with \(\mathbf{RP}^1\), since cubing is bijective over \(\mathbf R\). As a function of this circle, \(B\) is \(L([l]R)/V([k]R)\). Each affine coordinate has one simple real pole at \(O\) and one simple real zero at one of the nonzero real points of order three. Its signs on the two complementary arcs, of lengths \(1/3\) and \(2/3\), are opposite.

* If \(|l|\ge4\), multiplication by \(k\) permutes the \(|l|\)-torsion on the real circle. Choose two such points with \([k]R\) at \(1/|l|\) and \(1-1/|l|\). The numerator of \(B\) has a simple pole with the same leading coefficient in the translated \(\theta\)-coordinate at both, since \([l]\) has derivative \(l\). The signs of the denominator are opposite. Therefore \(1/B\) has opposite derivative signs at two preimages of infinity.
* If \(k\ge4\), take the \(k\) preimages of the zero of \(V\) under \([k]\). Their images under \([l]\) form a coset of \(k\) equally spaced points by coprimality. Each open sign arc of \(L\) has length at least \(1/3>1/k\), so one can select a point in each arc. The denominator has a simple zero with identical derivative at the two selected preimages and the numerators have opposite signs. Again the orientations at the two poles are opposite.
* If \(3\mid l\), choose a real three-torsion point \(R\) with \([k]R\) the zero of \(V\). The numerator has a simple pole at that point and the denominator a simple zero. A double pole gives a local extremum in a coordinate at infinity. If \(3\mid k\), take a real three-torsion point \(R\) with \([l]R\) the zero of \(L\). The numerator then has a simple zero and the denominator a simple pole, giving a double zero. Each point \(R\) chosen here is different from \(O\), and \(t=U/V\) is unramified there. These even local orders exclude a local homeomorphism.

The first two arguments compare orientations in the circle coordinate; composing with the homeomorphism \(R\mapsto t\) preserves the contradiction. The remaining index pairs are \((1,\pm2),(2,\pm1)\). Sign changes on \([l]\) just interchange the numerator coordinates. The tangent formula for the ordered pair \((t,1)\) is \([2](t,1)=(g(t),f(t))\) with
\[
 f(t)=t(t^3+2)/(t^3-1),\qquad g(t)=-(2t^3+1)/(t^3-1).
\]
For \(k=1\) the two functions \(B\) are \(f,g\); for \(k=2\) they are \(1/f,t/f\). The derivative of \(f\) at \(0\) is \(-2\), while \(f(t)\sim t\) at infinity, giving opposite orientations. Its reciprocal likewise fails the orientation condition. Both remaining functions are Möbius transforms of \(t^3\). The two critical values of \(g\) are \(1,-2\); those of \(t/f=(t^3-1)/(t^3+2)\) are \(-1/2,1\). In either case the two values have different cubes. At least one is outside \(b^3=d\). The two vertical cube-root projections are unramified there, so \(C_d\to F_d\) ramifies over that critical point. This proves the genus bound for all prescribed coefficient pairs and all real nonzero \(d\). The finiteness result gives no effective height bound and leaves unbounded coefficient pairs open.

## An exceptional rational four-cycle and two controls

Use the eight-cube square
~~~
72³          678³    619³
178³         618³    675³
543202659    115³    165³
~~~
Its sum is \(549215659\), strictly between \(818^3\) and \(819^3\). The first two rows and last two columns give a four-cycle. At every one of its four intersections, the two pairs on \(u^3+v^3=T=S-c\) are independent rational elliptic points. The same holds even at the missing cell, whose complementary pairs consist of cubes. Thus the four-cycle survives at a special rational point by using moves outside the entire generic group-multiplication list. [Construction](README.md#elliptic-constructions-from-the-eight-cube-example)

| Cell | \(T\) | First prime | Second prime |
|---|---:|---:|---:|
| \((1,2)\) | 237549907 | 5 | 41 |
| \((1,3)\) | 312039000 | 29 | 17 |
| \((2,2)\) | 313186627 | 53 | 17 |
| \((2,3)\) | 241668784 | 5 | 41 |
| \((3,1)\) | 6013000 | 29 | 17 |

Map \((a,b)\) to \((12q,36q(a-b))\) on \(Y^2=X^3-432T^2\), with \(q=a^2-ab+b^2\). Each listed prime \(p\equiv2\bmod3\) has good reduction and the group has \(p+1\) points, since cubing permutes the field. At the first prime, multiplication by \((p+1)/2\) kills the column point alone; at the second it kills the row point alone. Any integer relation therefore has both coefficients even. The verifier checks \(432T^2\) is a noncube for each \(T\), excluding rational two-torsion. Dividing the relation repeatedly proves independence. The other four \(T\)'s each have a pair of distinct positive cube roots from a complete line. Consequently every one of the nine \(T\)'s admits infinitely many positive rational pairs: such a pair is nontorsion and infinitely many multiples return to its positive real neighborhood. Any finite list of desired multiplicities can be realized simultaneously over the integers after one common scaling; the missing entry stays a noncube. [Torsion argument](single_gap_limits.md)

These five simultaneous rank-two certificates persist in infinitely many primitive eight-cube squares. Fix six roots of the displayed square, and replace only \(678,675\) by \(y,b\) satisfying \(y^3-b^3=4118877\). Set \(S=72^3+y^3+619^3\) and put \(S-6013000\) in the missing cell. The six line sums still agree. Take \((y,b)\) sufficiently close to \((678,675)\) at the primes in the table and at \(13,19,31\). The two finite-field images in each certificate remain unchanged. In table order, the primes \(19,31,19,13,13\) certify that \(432T^2\) remains a noncube. The missing cell is a noncube modulo 31 and \(S\) is a noncube modulo 19. Real closeness preserves positivity and distinctness.

Infinitely many rational pairs satisfy these neighborhoods at once. The initial point on the smooth projective difference curve has infinite order by the positive-pair argument. The product of its real and finitely many \(p\)-adic elliptic groups is compact. Infinitely many distinct multiples of a nontorsion point approach the identity simultaneously in these groups: take differences of a convergent subsequence of multiples, with increasing gaps. Translating back to the initial point gives the required pairs. Clearing root denominators and dividing out the gcd produces primitive squares. Different pairs in a small ordered neighborhood have different scale-invariant ratios \(y/72\), so infinitely many primitive examples remain even up to the finite square symmetries. Thus global independence on a whole four-cycle is compatible with an eight-cube square in an infinite family.

At the same fixed rational sum one can also attach arbitrary finite trees of actual triples to the four-cycle, with all vertex degrees at most three and each new contact using a free coordinate. Given a free root \(c_0\) of an existing triple, its complementary pair already gives a positive nontorsion point on \(E_{S-c_0^3}\). Infinitely many positive alternatives are available. Each previously used root forbids at most one unordered pair, so each new triple can meet the existing configuration in precisely the prescribed root. This rules out an obstruction based solely on a single four-cycle with attached trees.

For a control with actual multiplication moves, start from \((4,6,5)\), \(S=405\). Tripling on each of the two sections for \((4,5)\) and \((6,5)\) gives two positive neighbors, with all seven roots distinct. The two new pairs are \((4381019,9226981)/1663260\) and \((53241571,29621429)/8035290\). The four possible closing values are noncubes modulo \(67,67,31,31\) in the order used by the script. Run the exact checks with `python3 -B common_sum_incidence.py`. [Verifier](../evidence/common_sum_incidence.py)

A full incidence at an individual rational specialization, or one in which the section points are independent, remains open.

## Fixed-sum local tests

If \(S\) has even one triple of nonzero rational roots, its full nine-cell incidence passes every finite set of local cube tests while keeping the very same \(S\). Put the three cube values in a cyclic Latin square, and add \(\epsilon\) times
\[
\begin{pmatrix}-1&4&-3\\-2&0&2\\3&-4&1\end{pmatrix}.
\]
The row and column sums stay fixed. The nine slopes are distinct, so only finitely many \(\epsilon\)'s give repeated cells. In each prescribed completion, cubes form an open neighborhood of each initial nonzero cube by the local inverse function theorem. Weak approximation supplies one nonzero rational \(\epsilon\) small enough at every prescribed place and avoiding the finitely many collisions. If the initial roots are positive, imposing sufficient real smallness preserves positivity. In particular the noncube \(S=549215659\) above admits distinct positive rational entries passing the full incidence and any finite collection of local cube tests.
