# Scope review of Note 15 on low-genus grid curves

I reviewed the side group's report with SHA-256
`0baf16518a5763d876358a925337fa5021e3feac9f253db4ec06a002c5a07af3`
against the cited written proofs and checked declarations. The four cited
obstructions apply in the indicated sectors once their field and fibre
conditions are stated explicitly. The opening summary should assign genus
one to the two **root normalizations**. The first value image is a line
of genus zero and the second is a Fermat plane cubic of genus one.
[Note 15 §2, especially its final paragraph](../reviewed/vectors/special/REPORT.md#2-classification-for-one-constant-axial-shape)

## Fixed corners and fixed ratios

- **Fixed positive rectangle (§4) applies.** After permuting the two rows
  and two columns, the actual cube values are four distinct positive reals
  \((\alpha,\alpha+d,\beta,\beta+d)\), \(d>0,\ \beta>\alpha\).
  The source theorem rules out a nonconstant completion with generically
  distinct entries on a smooth normalization of geometric genus zero or
  one, over \(\mathbb C\). A projectively fixed block through a positive
  point meets the same hypotheses after dividing the roots by a nonzero
  corner coordinate. Its three remaining corner ratios are constant
  because their cubes are constant. All five completion equations must
  be imposed. Fixing an axial gap alone leaves a different fibre.
  The exclusion applies to low-genus families. Rational points on the
  fixed completion surface and uniformity as the four constants vary
  require separate inputs.
  [Fixed-corner theorem](fixed_corner_elliptic_curves.md) ·
  [Independent review](fixed_pair_review.md)
- **Fixed axial shape (§2) is a curve condition.** On a nine-distinct
  chamber point all relevant gaps are nonzero. A constant ratio on one
  axis fixes its ordered triple of offsets up to affine change on the
  curve. Our earlier geometric statement already handles any constant
  ratio of two of the six gaps, including a perpendicular pair. The
  perpendicular proof gives a genus-ten cover until the four normalized
  corner values themselves become constant, when the fixed-corner
  theorem applies. Note 15 additionally classifies the complex
  fixed-axis low-genus shapes. The exceptional equilateral offset triple
  has nonreal gap ratio, so cannot occur at a real chamber point.
  [Prior all-gap-ratios proof](constant_gap_ratios.md) ·
  [Note 15 §2](../reviewed/vectors/special/REPORT.md#2-classification-for-one-constant-axial-shape)
- **The two fixed transversal fibre statements have different parameter
  spaces.** A constant Fermat coefficient triple on the nonzero-root
  torus with \(D\ne0\) makes the raw \(D\) a constant times a sixth power
  in a root chart. Over algebraically closed constants the normalized
  packets then map from the original parameter curve into the fixed
  elliptic cube. The no-coset lemma forces each packet constant in
  genus zero or one, and the complete inverse forces the projective
  root grid constant. Genus \(82\), by contrast, is the normalized full
  lift of the fixed *adjacent* aligned pair in the Klein chart, with
  \(\alpha\beta\gamma\gamma'\ne0\), \(\alpha,\beta\ne1\) and \(D\ne0\).
  Here adjacent means the two additive transversals meet in one cell.
  A same-axis pair of original row-pair or column-pair packets is a
  disjoint additive pair and has a different reconstruction. These
  fibre statements give no bound along varying pairs.
  [Fixed packet geometry](WholeSquareHeronFixedTwist.md) ·
  [Exact inverse](WholeSquareHeronAbelOrbit.md) ·
  [Adjacent fibre](../reviewed/vectors/klein/REPORT.md#adjacent-transversals) ·
  [Parallel pair criterion](WholeSquareHeronPairCriterion.md)

## Arrangement lines, planes and small root degrees

**The use in §3 at value degree three is valid.** The checked four-zero
bound applies to a projective line in the *additive value space* through
the cube values of nine positive distinct real roots. Its direction is
allowed to be complex. It counts distinct zero directions of the nine
restricted cell forms. For a fixed value line with \(b\) distinct zeros,
the component degree is \(3^{b-1}\) and its normalized root genus is
\(1+3^{b-2}(b-3)\). In the chamber \(b\ge4\), so the root genus is at
least ten. Faltings applies per fixed line defined over a number field.
A line not defined over \(\mathbb Q\) contains at most one rational
value point, with only finitely many cube lifts. This is a fixed-line
result.
[Four-zero theorem and written genus calculation](WholeSquareArrangementLines.md) ·
[Checked declaration](../lean/WholeSquareArrangementLines.lean#L302)

For a real-defined elliptic value normalization with an unramified cube
lift, each cell divisor is three times an effective *real* divisor.
The difference classes lie in the real subgroup of the Jacobian's
three-torsion, which has order three by the Weil pairing. Thus the
geometric component degree is \(1\) or \(3\) and the value degree is a
multiple of three. At value degree three the complete system is a real
plane cubic and the cell sections give real flex tangents. At most three
distinct such tangents restrict to a generic line of this plane through
the chamber point, contradicting the four-zero theorem. This yields
value degree at least six for a real-defined value curve meeting the
chamber as in the report. At value degree six, geometric component
degree one would give a birational genus-one root image of degree two,
which cannot exist. The remaining degree is \(e=3\), with root degree
six. The pinned earlier coefficient setup already imposes three bundle
colours and at most two of any colour in a rectangle when the real root
normalization is marked over the positive chamber. This supplies tests
for the proposed sector without deciding its occupation.
[Real descent, degree and bundle tests](WholeSquareEllipticUnramified.md) ·
[Note 15 §§3 and 5](../reviewed/vectors/special/REPORT.md#3-constraints-when-the-shape-moves)

**State the field and the projection degree in the low-degree
summary (§§3–4).** The real plane theorem takes a real plane frame, a
real homogeneous equation, divisibility of the restricted cubics by
that equation, and a positive distinct point on it. It applies to
real-defined plane curves with that containment, including the singular
quadric cases in the checked corollary. A complex plane curve containing
a real image point does not by itself supply a real plane and equation.
For genuine root lines the separate contact lemma already works over
every characteristic-zero field at a point with nonzero roots and
distinct cubes. The twisted-cubic exclusion cited in the report is for
a twisted cubic over \(\mathbb Q\); its real strip reduction alone does
not close the remaining orbit without rationality. The quartic and
quintic endpoint proof assumes a genus-zero root curve with the real
descent hypotheses and excludes only the degree-three cube projection.
Its two deck branch points descend over the field of definition, and in
those degrees the real chamber point yields a real normalized branch.
Birational cube projection remains open in degrees four and five.
The argument supplies no exclusion in root degree six.
[Real plane statement](../lean/PlaneEquation.lean#L318) ·
[Root line contact](../lean/TangentGridRigidity.lean#L283) ·
[Rational twisted cubics](twisted_cubic_elementary.md) ·
[Quartic and quintic endpoint scope](WholeSquareLowDegreeBranch.md)

## Fixed branches on an integer-slope surface

**The span refinement of §3 applies with its rational hypotheses.**
Let \(C\) be the geometric normalization of the root curve defined
over \(\mathbb Q\), with a rational positive nine-distinct point on its
image. Assume generically nonzero cells and \(D\ne0\), as in §3. Choose
a component \(C_6\) of the common root cover \(\delta^6=D\) in the root
pivot chart, and let \(Y\) be its exact nine-mark image closure.

1. The deck action permutes the components transitively. Complex
   conjugation carries \(C_6\) to one of these scalar translates. The
   connected span \(A\) generated by differences on \(Y\) is invariant
   under diagonal CM scalars, so its slope subspace over
   \(K=\mathbb Q(\sqrt{-3})\) is invariant under coefficient conjugation.
   Each vector \(v\) is \(v_++\sqrt{-3}\,v_-\), with
   \(v_+=(v+\bar v)/2\) and \(v_-=(v-\bar v)/(2\sqrt{-3})\) in the same
   subspace and rational. A rational basis and saturation give integer
   slopes. This uses curve descent, beyond merely having a rational
   point on an arbitrary complex curve.
2. Dimension one is impossible by the packet no-coset lemma. In
   dimension two the full translate of \(A\) cannot be contained in the
   matching locus: some packet projection moves, and its image would
   be a positive-dimensional abelian coset through a packet with
   affine nonzero abscissae. Thus \(Y\) is a curve component on the
   integer-slope surface. Each chosen covering component dominates the
   root normalization. Above a branch of the given root point its
   normalized marks are a physical tuple, since the nonzero pivot and
   \(D\) make normalization regular there. The needed physical
   hypothesis is on the image tuple; a rational branch above a singular
   root point is unnecessary.
3. On this open the explicit packet inverse recovers each normalized
   pair product, all root ratios and \(\delta\). It is defined on the
   curve itself and identifies its covering function field with the
   function field of \(Y\). The stabilizer of \(Y\) under diagonal
   scalars is therefore exactly the deck subgroup preserving \(C_6\).
   The normalization of \(Y\) modulo that stabilizer is the
   normalization \(C\). The written fixed-branch theorem proves genus
   at least two for this quotient, a contradiction.

This application uses the dimension of a geometric span, not the
Mordell–Weil rank of the nine points at the specialization. The
fixed-branch theorem works for an exact matching curve on an
integer-slope translate through a rational physical tuple. When a
nontrivial scalar stabilizes the curve it fixes the quotient offset
geometrically, giving the appropriate split \(2\)-torsion, flex or zero
representative. There is no need to infer arithmetic torsion of a
general offset, or to specialize to the finite catalogue. A real
chamber point alone does not give the rational physical hypotheses of
the branch theorem. The full marked-rank-two finiteness theorem uses
additional height and catalogue arguments. With dimension at least
three the bounds \(24,18\) for the stated sixth-root residue sum follow
for genus zero and one, respectively. Each individual packet still
only has the separate dimension-two lower bound.
[Note 15 span refinement](../reviewed/vectors/special/REPORT.md#3-constraints-when-the-shape-moves) ·
[Rank-two fixed-branch theorem](WholeSquareHeronDirectionMatroid.md) ·
[Geometric offset audit](WholeSquareHeronDirectionAudit.md) ·
[Exact common orbit and function-field inverse](WholeSquareHeronAbelOrbit.md)

## The complex flex example and the arithmetic boundary

The explicit Fermat family in §1 really has no real *projective value*
point, including its boundary. If a common complex scalar made all
nine values real and \(H\ne0\), the two first-column differences
would be nonzero reals with ratio
\((\omega-1)/(\omega^2-1)\notin\mathbb R\). Hence \(H=0\).
The entries in the first two columns are then \(T,\omega T\), so
\(T=0\), and the Fermat equation forces \(U=0\). Projective cubing
sends every real projective root point to a real projective value
point. Thus every root component of this family misses the real locus,
regardless of the constant root phases. Its genus one and degree nine
describe a geometric example only. The six tangent divisors generate
the geometric three-torsion and give an unramified cube lift of
degree nine. The separate Heron discriminant has twelve simple zeros
on the value cubic and \(108\) on the root normalization. The
quadratic and sextic Heron normalizing covers therefore have genera
\(55\) and \(271\). This distinguishes genus of the root image from
genus of its Heron cover. The example disproves confinement of
geometric elliptic curves to the repeated-value or Heron-zero loci.
It has no primitive positive rational specialization and supplies no
arithmetic cutoff.
[Explicit flex construction and discriminant](../reviewed/vectors/special/REPORT.md#1-six-flex-tangents-give-the-example)

In §3's zero-cell paragraph, the claim about a cubic sixth-root sheet
uses \(D\ne0\) generically on that boundary branch. The common marked
cover argument applies to the two retained nonzero packets there; a
branch entirely in \(D=0\) has no such normalization. In §5 the
repeated-axis four- and six-value families drop nine-distinctness and
the uniform arithmetic data. They are compatible with the finiteness
theorem for fixed square class and fixed line defect support. The
remaining moving-axis problem has no bound on curve degree or on
isolated primitive grids from Note 15.
[Zero-cell and arithmetic scope](../reviewed/vectors/special/REPORT.md#5-arithmetic-consequence-and-the-next-calculation) ·
[Reviewed fixed-defect theorem](../reviewed/vectors/etale-review/REVIEW-section8.md)

The audit uses the existing checked algebra and the written geometric
hypotheses above. The conjugation and exact quotient transfer uses the
existing inverse, with no new algebra certificate needed.

The separate arithmetic bookkeeping now has a kernel proof on the
original semi-magic square of nonzero rational cubes. A shared
nonzero value between two distinct translates would give a
nonconstant three-term arithmetic progression of rational cubes.
Thus the number of distinct entries factors as the product of the
two axis cardinalities. In particular any such square with at least
seven distinct entries has nine. [Value counts and axioms](../evidence/WholeSquareDistinctValueCounts.kernel.log)
