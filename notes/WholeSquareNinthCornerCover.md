# Reconstruction and arithmetic of the ninth corner

Use the eight root labels from the periodic Pell construction,
\[
\begin{pmatrix}
 a&b&l\\ c&d&m\\ h&k&z
\end{pmatrix},
\]
with \(z\) omitted. The three conditions on the marked roots are
\[
a^3+d^3=b^3+c^3,\quad k^3-h^3=b^3-a^3,\quad m^3-l^3=c^3-a^3.
\]
The five independent additive values can be taken from \(a,b,l,c,h\); they determine all nine cube values. The unmarked value is
\[
N=h^3+l^3-a^3=k^3+l^3-b^3=h^3+m^3-c^3.
\]
The two complete boundary vectors give the same answer by a Schur complement. Put
\[
M=\begin{pmatrix}a^3&b^3\\c^3&d^3\end{pmatrix},\qquad
P=(h^3,k^3)\operatorname{adj}(M)(l^3,m^3)^T.
\]
Then \(\det M=-(b^3-a^3)(c^3-a^3)\) and \(P=(\det M)N\) on the eight-cube base. Thus this determinant division already cancels on the primitive Pell controls. Its denominator is nonzero for every distinct grid in this labelling. The normalized rational chart at any nonzero marked root \(e\) uses \(N/e^3\), and switching \(e\) multiplies the normalized value by a rational cube. Clearing denominators recovers the integer cube test, since an integer that is a rational cube is an integer cube. [Reconstruction and change of chart](../lean/WholeSquareNinthCornerCover.lean) · [Earlier witness charts](../lean/WitnessSearch.lean)

## The relative cubic cover

Let \(Y_8\subset\mathbf P^7\) be the three compatible cubic equations, and let \(Y_9\subset\mathbf P^8\) impose \(z^3=N\) as well. Choose a nonzero marked pivot. Its chart on \(Y_8\) has seven marked ratios, and its chart on \(Y_9\) adjoins one element with cube \(N/e^3\). These charts cover the entire projective map: if all marked coordinates vanish, the ninth must vanish too. The algebra of the cover is locally free with basis \(1,z/e,(z/e)^2\); switching pivots gives the line bundle description \(\mathcal O\oplus\mathcal O(-1)\oplus\mathcal O(-2)\), with multiplication by the cubic section \(N\). The cover is finite flat of degree three and has the geometric \(\mu_3\) action on \(z\). Over \(\mathbb Q\) the action is by the group scheme \(\mu_3\); the automorphisms given by a primitive cube root of unity are defined over \(\mathbb Q(\zeta_3)\). In characteristic zero the affine derivative in the new coordinate vanishes exactly over \(N=0\). [Lean chart identities](../lean/WholeSquareNinthCornerCover.lean)

Here is the obstruction to rational reconstruction of the **root**. Over an algebraic closure, project the additive values to their linear \(\mathbf P^4\). The eight marked hyperplanes are distinct. With one marked hyperplane as pivot the seven other marked ratios have independent classes modulo cubes, detected by their individual orders at their numerator hyperplanes. By Kummer theory the marked cover is geometrically integral, with generic degree \(3^7\) over the additive value space. At a generic point of the missing hyperplane \(L_{22}=0\) the marked ratios are all units and their cube adjunctions are étale. At any valuation of the marked field above that hyperplane the missing ratio \(L_{22}/L_{\rm pivot}\) therefore still has order one. A cube has order divisible by three. The relative polynomial is irreducible over the marked function field, and the degree-three cover has no rational section. The valuation implication is kernel-checked with the valuation supplied as an explicit input. Kummer theory and the construction of the divisorial valuation are external geometry. [Kummer extensions](https://stacks.math.columbia.edu/tag/09I6) · [Earlier whole-grid geometry](translated_pencil.md) · [Lean valuation implication](../lean/WholeSquareNinthCornerCover.lean)

The ramification calculation also applies on the normalized pullback of the wonderful model of the nine hyperplanes. At a boundary divisor for a flat \(F\), choose a marked pivot outside its support. Such a pivot exists because the eight marks span the additive value space. The valuation of each cell ratio downstairs is one if the cell vanishes on \(F\) and zero otherwise. If any marked cell vanishes on \(F\), the marked cover already has ramification index three. The ninth ratio then has order zero or three in the marked field, so its adjunction adds no ramification at those divisors. The only boundary divisor with the missing cell and no marked cell in its support is the strict transform of \(L_{22}=0\); it retains relative index three. On any further divisorial chart in residue characteristic zero the relative index is \(3/\gcd(3,\nu(N/e^3))\). This tame Kummer formula follows by adjoining cube roots of units over the strict henselization, then computing the value group of the remaining power of a uniformizer. It is independent of the chosen pivot. These statements concern divisorial ramification; every original boundary specialization has at least one zero cell and is excluded by positivity. [Wonderful-model coordinates](WholeSquareArrangementHeight.md)

The positive distinct real patch is Zariski dense on the geometric cover: its values fill a real open subset of the additive value space, and the finite map sends any proper closed subvariety into a set of smaller dimension. Consequently a finite list of rational functions of the eight marks cannot reconstruct the ninth root on this real patch. Otherwise the product of their cubic discrepancies would vanish in the marked function field, forcing one rational cube root of \(N\). Equivalently, a polynomial equality on the completed geometric patch gives zero remainder modulo \(z^3-N\). In particular a nonzero quadratic auxiliary polynomial cannot vanish on that patch. This argument makes no density assumption on the rational full grids. [Quadratic remainder check](../lean/WholeSquareNinthCornerCover.lean)

## Two-sided approximation and the exact exceptional chart

For any positive candidate face value \(N\) and positive known root \(u\), put
\[
L_N(u)=N/u^2,\qquad U_N(u)=(2u+L_N(u))/3 .
\]
The tangent norm identity is
\[
U_N(u)^3-N=(u-L_N(u))^2(8u+L_N(u))/27.
\]
Use the smaller of \(U_N(k)\) and \(U_N(m)\) to combine the two directions of the corner. From that upper value, iteration of \(U_N\) gives \(u_n^3\ge N\ge L_N(u_n)^3\); each iteration shrinks \(u_n-L_N(u_n)\) by a factor at most \(2/3\). Once the bracket has width less than one, the upper floor is the only possible integer root. With \(s=\lfloor u_n\rfloor\), the exact norm test is \(N-s^3=0\). This gives zero on every completed table and a nonzero integer on each incomplete Pell control. It does not decide which members of the Pell family complete without evaluating their norm. The floor is the discrete operation absent from rational reconstruction. [Rounding and norm](../lean/WholeSquareNinthCornerApprox.lean)

The cancellation chart for the two tangents has an arithmetic exclusion without a height hypothesis. For distinct positive rational anchors \(u,v\), equality \(U_N(u)=U_N(v)\) gives \(N(u+v)=2u^2v^2\). If the ninth value is \(N=z^3\), the coordinates
\[
X=2u/z,\qquad Y=2u/v+1
\]
give \(X>0,\ Y>1,\ Y^2=X^3+1,\ Y\ne3\). The checked two-isogeny descent for the shifted abscissa \(X+1\) gives \(X+1\in\{1,3\}\). Positivity forces \((X,Y)=(2,3)\), so equality of the two tangent estimates rules out a ninth rational cube for any two distinct anchors, in either order. The exact integer controlling how close the approximants come is \(2u^2v^2-N(u+v)\) before dividing by their denominators. A uniform estimate forcing its vanishing on large grids remains missing. [Tangent cancellation](../lean/WholeSquareNinthCornerApprox.lean) · [Existing two-isogeny descent](../lean/CubeProgressions.lean)

## Scope of finiteness

Fixing the two complete columns up to scale gives a diagonal elliptic curve in the new column variables \(v^3-u^3=H\lambda^3\). The omitted cell then adds \(z^3=u^3+K\lambda^3\). For \(H,K,H-K\ne0\), the normalized function \(u^3/\lambda^3+K\) has nine simple geometric zeros and three poles of order three. The zeros have both affine coordinates nonzero, so the two cube equations are unramified in the parameter \(u^3/\lambda^3\) there. At infinity \(u,v\) are nonzero and \(\lambda\) is a uniformizer. Riemann–Hurwitz gives genus ten. The degenerate cases identify two row values and have no positive distinct full grids. Faltings gives finiteness in each fixed fibre. The base of this fibration still varies, and the rounding certificate imposes one integral norm equation at arbitrarily large inputs. A uniform height bound on the rational points in the interior with \(N\) a cube remains open. [Earlier fibre analysis](fresh_global_hypotheses.md) · [Faltings, finiteness for curves of genus at least two](https://doi.org/10.1007/BF01388516)
