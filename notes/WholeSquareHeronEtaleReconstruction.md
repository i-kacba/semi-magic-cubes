# Reconstruction from six labelled projective Fermat lines

Let \(g=(g_{ij})\) be a \(3\times3\) nonzero root table over a field of
characteristic zero. The cubes of its entries have one common sum in
all rows and columns. Keep six line labels, three omitted rows and
three omitted columns. On each line keep the three coefficient slots
from the other axis, allowing an independent nonzero scalar on each
line. These six individually projective triples determine the
projective root table. There is no assumption on distinct values,
the common sum or the discriminant.
[Note14 §§3, 8.1 and 8.4–8.5](<../reviewed/vectors/etale/REPORT.md>) · [Independent review](<../reviewed/vectors/etale-review/REVIEW-section8.md>)

## Reconstruction and label conventions

For two sources \(g,h\), put \(r_{ij}=h_{ij}/g_{ij}\).
At a fixed \(j\), equality of the three row-pair lines up to their
respective scalars gives
\[
  (r_{ij}/r_{i0})(r_{kj}/r_{k0})=1
  \qquad(i\ne k).
\]
The three ratios are therefore one sign \(\epsilon_j\). The transposed
argument applied on column zero gives \(r_{i0}/r_{00}=\eta_i\) with
\(\eta_i^2=1\). This is the entire ambient torus kernel. Every such
product of signs and common scalar also preserves the labelled
projective packets. This calculation complements the earlier
fourth-power inverse from nine common-scale corner products.
[Earlier monomial inverse](../lean/WholeSquareHeronAbelOrbit.lean)

Absorb the majority sign of each sign vector into the overall scalar.
Each vector now consists either entirely of \(+1\) or of two \(+1\)'s
and one \(-1\). Let \(M=(g_{ij}^3)\) have common sum \(S\) and let the
sign-changed matrix have sum \(T\), after removing the common cube
scale. The row and column equations give
\[
 M\epsilon=T\eta,\qquad M^{\mathsf T}\eta=T\epsilon,\qquad
 S\sum\epsilon=T\sum\eta,\qquad S\sum\eta=T\sum\epsilon .
\]
If \(\epsilon\) is mixed, then both sums are 1 when \(\eta\) is mixed,
so \(S=T\). If \(\eta\) is constant, the sums are 1 and 3, giving
\(S=3T\) and \(3S=T\), hence \(S=T=0\). In either case pick a plus row.
Its equation at the single minus column \(j\) gives
\(S-2M_{ij}=T\), contradicting nonzero entries. Transpose the argument
to remove a mixed \(\eta\). The resulting scalar is positive when the
two sources are positive. The usual primitive denominator cancellation
then gives equality of the primitive integer representatives.
[Primitive normalization](../lean/WholeSquareCanonicalPrimitive.lean) · [Lean uniqueness](../lean/WholeSquareHeronEtaleReconstruction.lean)

For the additive layout \(h_{ij}=g_{j-i,j+i}\) on \(\mathbf F_3\),
the transversal \(j=i+t\) omits physical row \(t\), and \(j=t-i\)
omits physical column \(t\). If \(k\) is the retained-pair index
\((01),(02),(12)\) in this order on the additive rows, its slot in the
physical packet is \(t+k+1\) or \(t-k-1\), respectively. Both maps
are permutations. Physical reindexing \(g'_{ij}=g_{\rho i,\sigma j}\)
sends the omitted-row label by \(\rho\) and its slots by \(\sigma\),
with the dual action for omitted columns. Physical transpose exchanges
the two lists. On additive coordinates independent relabelings send
\(\pi\) to \(\sigma\pi\rho^{-1}\). Every permutation of \(\mathbf F_3\)
is affine of slope \(\pm1\), so conjugating this reindexing by the layout
change gives row and column relabeling, with physical transpose when the
two affine slopes differ.
[Existing opposite-product identities](../lean/WholeSquareHeronTransversalIsogeny.lean)

The distinct Fermat intersection points on \(D\ne0\) recover the
labelled line equation by its normal, whether or not a point is a flex.
Reordering the intersection points leaves this normal unchanged. The
\(6^6\) ordering choices in §8.5 are choices of intersection-point
labels in the six twisted targets. A different loss of information
would be to forget the three coefficient slots on every line.
Lean bounds that fibre by \(6^6\) projective sources with the six
line labels retained, one per coefficient alignment. Forgetting the
line labels as well in a full six-term multiset adds at most a factor
\(6!\). These coefficient-alignment factors are separate from the
intersection-point orderings and are unnecessary on the labelled
image used in §8.5.

Over the algebraic closure, the ambient projective torus map is a
monomial isogeny onto its image with finite étale sign kernel.
The kernel translates of the closed grid locus in the torus are
pairwise disjoint by the reconstruction above. After base change
along that isogeny the image restricts to the disjoint union of these
translates. Finite étale descent gives the closed immersion of the
grid in the image torus. This scheme statement and the passage to
ordered intersections are the written geometric transfer of §8.1.
[Review of the torus inverse](<../reviewed/vectors/etale-review/REVIEW-section8.md#i-81--jets-through-flexes-inverse-on-the-whole-nonzero-torus-correct>)

## Repeated values and the shape obstruction

For the unlabelled shapes of §8.4, positivity absorbs the common
cube-root phase into the positive scalar. On a given grid with
\(D\ne0\), the common homogeneous degree-six discriminant then forces
this scalar to be 1. The product of the three cubed coefficients at
a transversal \(\pi\) is \((\prod_{ij}M_{ij})/V_\pi\), where
\(V_\pi=\prod_i M_{i,\pi(i)}\). If one additive axis is ternary and the
other varies, three different \(V_\pi\) give three shapes. With two
ternary axes sort both and exchange an increasing pair twice, using
the strict additive rectangle determinant. With a binary axis and
minority shift \(g\ne0\), placing its minority at column \(j\) gives
\((\prod_i x_i)(1+g/x_j)\), distinct at the three ternary values.
The sorted transversal is scalene in either case.

The binary-by-binary boundary has a separate obstruction. With cell
values \(x,x+r,x+s,x+r+s\), a permutation joining the two minorities
gives the cubed triple
\(\{x^2,(x+r)(x+s),(x+r)(x+s)\}\). Separating them gives
\(\{x(x+r),x(x+s),x(x+r+s)\}\). With four distinct positive values the
first triple is nonscalene and the second scalene. There are exactly
two shapes and the elliptic obstruction uses their mixed line
characters. The first can be equilateral. A genuine binary-by-binary
positive rational cube grid necessarily has four values. An opposite
corner collision would put three different positive rational cubes
in arithmetic progression.
[Signed progression theorem](../lean/CubeProgressions.lean) · [Binary profile and label proof](../lean/WholeSquareHeronEtaleReconstruction.lean)

At three distinct values a repeated additive axis gives the sharp
Latin boundary. Indeed, when one axis is ternary and the other varies,
the three values in the smallest translate and the largest value in
a higher translate already give four values. Two binary axes give
four by the progression obstruction above. For a positive scalene
line \((a_0,a_1,a_2)\), the
physical roots \(g_{ij}=1/a_{i+j}\) have three distinct cubed values,
one common cube sum, and all six packets equal to the original
coefficient triple up to \((\prod a_i)^{-1}\) and permutation.
The other axis is obtained by reversing one physical index.
The one unordered shape therefore coexists with unique labelled
reconstruction. The infinite family at fixed \(d,T\) additionally
uses the written recurrence of a nontorsion cubic line. Its arithmetic
and no-new-ramification claims are supplied by Note14.
[Sharpness argument](<../reviewed/vectors/etale/REPORT.md#84-the-positive-shape-count-and-the-finiteness-theorem>)

The module checks the labelled uniqueness, the parity and permutation
map, the coefficient-alignment count, the binary profiles and their
three-value exclusion, and the Latin realization. The geometric
coset classifications, the finite splitting-field input, the active
rank count and the coset-cover form of Mordell–Lang remain written
inputs to the \(C^{1+r}\) theorem.
[Lean](../lean/WholeSquareHeronEtaleReconstruction.lean) · [Pinned axiom audit](../evidence/WholeSquareHeronEtaleReconstruction.kernel.log) · [Gao–Ge–Kühne, Theorem 1.1](https://arxiv.org/abs/2105.15085)
