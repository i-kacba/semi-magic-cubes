# Common masked cohorts and the two real boundary sectors

Use a marked scaffold with six supplied positive roots and two visible candidate values. The level, order, spacing and primitive selection are fixed before either arm test. This gives a common exposure for six, seven and eight roots. Its symbolic inverse-Jacobian baseline has shell masses of orders \(H^3,\ H\log H,\ H^{-1}\log H\), respectively. The archived full-exposure census gives exact rates for its own finite selection. The other archives and the compact Euler family have different supports or select the successful arms in advance. [Paired calibration](WholeSquareRarityCalibration.md) · [Real boundary analysis](WholeSquareRarityRealBoundary.md)

## A selection on eight visible positions

Use the positive real sorted additive chart with values
\[
 \begin{pmatrix}
 a&a+r&a+r+s\\
 a+p&a+p+r&a+p+r+s\\
 a+p+q&a+p+q+r&\cdot
 \end{pmatrix},\qquad a,p,q,r,s>0 .
\]
The six-mask \(S_6\) contains the upper-left rectangle, the upper-right entry and the lower-left entry. The arm \(A\) is the added value \(L=a+p+r+s\) at \((1,2)\), and \(B\) is \(R=a+p+q+r\) at \((2,1)\). Define \(S_{7,A}=S_6\cup\{A\}\), \(S_{7,B}=S_6\cup\{B\}\), and \(S_8=S_6\cup\{A,B\}\). The common height is \(h_8=\max(L,R)^{1/3}\). This maximum formula follows from monotonicity on the eight visible positions. Use the dyadic window \([H,2H)\), the orientation \(r<p\) from the larger/smaller gap convention, minimum root at least one, and pairwise distances at least one between the real roots of the eight visible values. Both candidate values enter this pre-test selection whether or not their roots are integers. When a candidate is integral, an integer \(d\) dividing the six supplied roots divides its root too, since its cube is a signed sum of three supplied cubes. Therefore the six-root gcd defines the same primitive filter for both stages. [Mask, height, transposition and gcd proof in Lean](../lean/WholeSquareRarityMaskedCohorts.lean)

We allow the literal core height cap \(K\), meaning \(a+p+r\le K^3\). A necessary bound, valid for every real scaffold in the common spacing selection, is
\[
 h_8^2<K^3.
 \tag{1}
\]
Indeed \(L-(a+r+s)=p\) and \(R-(a+p+q)=r\) are the gaps to the smaller root in two visible pairs. For the larger endpoint \(w\) of either pair, a unit root gap forces a value gap at least \(w^3-(w-1)^3\ge w^2\), for \(w\ge1\). Both \(p,r\) are strictly less than \(K^3\). With a fixed core cap the common exposure is empty at all sufficiently large heights. With \(K=H^\alpha\), it is empty when \(\alpha\le2/3\). [Spacing ceiling in Lean](../lean/WholeSquareRarityMaskedCohorts.lean)

## Symbolic baseline on the common selection

For a mask \(S\) of \(m\) positions integrate its weight \(3^{-m}\prod_{c\in S}V_c^{-2/3}\) in the five additive value coordinates over the same selected region. Call the resulting shell mass \(J_S(H)\). This is a product-Jacobian baseline for marked scaffolds. The primitive filter and the exact joint cube conditions belong to the discrete census. Normalizing values by \(H^3\) gives the physical factor \(3^{-m}H^{15-2m}\), relative minimum cutoff \(\epsilon=H^{-3}\), and relative root spacing cutoff \(t=H^{-1}\).

Write \(w=\max(L,R)\) in normalized value units. For the row face use \(L\le R/4\), \(w=R\), \(\rho=L/w\), and \((a,p,r,s)=w\rho\theta\) with \(\theta_a+\theta_p+\theta_r+\theta_s=1\). The six entries in the first two rows are scaled by \(w\rho\), and the two remaining visible values are \(w(1-\rho\theta_r)\) and \(w\). The chart replaces \(q\) by \(w=a+p+q+r\) with determinant one. Scaling the four independent variables and then using their sum \(\rho\) gives \(w^4\rho^3\,dw\,d\rho\,d\theta\). The column face \(R\le L/4\) is its transpose. Both charts use only \(L,R\) and the displayed entries. [Eight-value formulas and transpose in Lean](../lean/WholeSquareRarityMaskedCohorts.lean)

The numbers of weighted low cells on the two faces are respectively \((5,5),(6,5),(5,6),(6,6)\) for \(S_6,S_{7,A},S_{7,B},S_8\). The radial factor in a face with \(\ell\) weighted low cells is \(\rho^{3-2\ell/3}\,d\rho\). For five it has integral \(O(U^{2/3})\) on \(\rho\le U\) with any of the cutoffs. The angular five-factor weight is bounded by the six-factor weight since each normalized low value is at most one. For six the same angular coefficient \(A_0=\beta^3/6\), \(\beta=\mathrm B(1/3,1/3)\), occurs as in the real boundary calculation. The high factors contribute \(1+O(\rho)\) after normalization by \(w\). [Mask counts in Lean](../lean/WholeSquareRarityMaskedCohorts.lean) · [Angular beta integral](WholeSquareRarityRealBoundary.md#normalization-and-logarithmic-coefficient)

For the orientation \(r<p\), split \(A_0=A_-+A_+\) where \(A_-\) integrates over \(\theta_r<\theta_p\) in the row chart and \(A_+\) over \(\theta_r>\theta_p\) in the transposed chart. Equivalently, on the positive octant coordinates \(0<u<v<b\) of the beta integral these are the two regions \(v-u<1\) and \(v-u>1\). Both angular integrals are positive. Exact ties lie on a null hyperplane and violate the spacing condition. In the symmetric chart without the orientation, each individual logarithmic face has the full coefficient \(A_0\).

All other zero strata give bounded normalized mass. Apply the increasing-coordinate sectors to the five normalized values of \(a,p,q,r,s\). For each prefix of size \(1,2,3\) the count of enclosed low supports is bounded by \(1,2,4\), giving positive deficits even at the \(12/11\) power. For a four-coordinate prefix the only potentially critical omission is \(q\) or \(s\). If the largest variable is \(q\) outside the row face, then \(L>R/4\ge q/4\) makes the second-largest coordinate at least \(q/16\). The analogous bound holds outside the column face when \(s\) is largest. The remaining sector ratios are integrable. The annular largest coordinate is bounded above and below by constants since \(1\le w<8\). For \(S_6\) the fourth deficit is positive everywhere even at power \(12/11\), since a four-coordinate prefix encloses at most five of its supports. Thus \(S_6\) has finite uncut normalized mass \(C_6>0\) in the oriented chart. The minimum and spacing excisions change it by \(O(\epsilon^{1/12}+t^{1/12})\) by Hölder on the corresponding value slabs. The root-distance excision lies in a fixed multiple of the value slab since normalized roots are at most two. [Sector deficits and collision slabs](WholeSquareRarityRealBoundary.md#uniform-neighborhoods-of-zero-values-and-coincidences)

## Moving cutoffs down to the faces

For a logarithmic face fix an upper face radius \(U\le1/4\). If a core cap is present put \(k=K/H\), and set \(k=+\infty\) without the cap. The normalized contribution before \(3^{-m}H^{15-2m}\) is
\[
 D_m A_{\rm face}\log_+\!\left(\frac{\min(U,k^3)}{\max(\epsilon,t)}\right)+O(1),
 \qquad D_m=\int_1^8 w^{4-2m/3}\,dw .
 \tag{2}
\]
Here \(A_{\rm face}\) is \(A_-\) or \(A_+\) in the oriented chart, and \(\log_+(x)=\max(0,\log x)\). The error is uniform for \(0<\epsilon,t\le1/8\) and \(0<U\le1/4\). In the row chart the smallest value is \(w\rho\theta_a\), the core cap is \(w\rho(1-\theta_s)\le k^3\), and the difference of the two high values is \(w\rho\theta_r\). Near the opposite face use transposition.

For the proof put \(d=\max(\epsilon,t)\). The high-root spacing and minimum cutoff require \(\rho\gg d\). In particular the two high roots stay in a compact positive interval, so their difference is comparable to \(w^{1/3}\rho\theta_r\) with absolute comparison constants. The interval \(\rho\ll\min(U,k^3)\) satisfies the core cap automatically. Above \(\rho\asymp k^3\) its allowed angular mass is \(O((k^3/\rho)^{1/12})\) by the slab bound for \(1-\theta_s\), yielding a bounded radial integral. On the main radial interval the cut \(w\rho\theta_a\ge\epsilon\) and the high-root spacing each delete at most \(O((d/\rho)^{1/12})\) in angular weight. Low-root collisions have bound \(O(\min(1,(t/\rho^{1/3})^{1/12}))\), which is at most a constant times \((d/\rho)^{1/12}\) for \(\rho\le1\). The low/high groups are uniformly separated. All deletion errors integrate to \(O(1)\) against \(d\rho/\rho\) above a fixed multiple of \(d\), including their intersections. Moving fixed constants in the radial endpoints changes the clipped logarithm by \(O(1)\). The \(O(\rho)\) high-factor correction also has bounded integral. This proves (2). [Angular slab estimates and radial power tail](WholeSquareRarityRealBoundary.md#uniform-neighborhoods-of-zero-values-and-coincidences)

For \(K=H^\alpha\) with \(2/3<\alpha<1\) and \(U=1/4\), the common leading logarithm in (2) is \((3\alpha-2)\log H\). With a fixed positive fraction of the full root height as core cap, or no cap, its leading term is \(\log H\). Taking the limit \(t\downarrow0\) at \(\epsilon=H^{-3}\) gives \(3\log H\) for these latter caps. The unit root-spacing condition thus divides each logarithmic mass coefficient by three, as in the full real calculation. A range with a bounded logarithm in (2) has a bounded normalized critical contribution. In particular a cap on the scale \(H^{2/3}\) cannot expose a growing logarithmic range.

## Baseline conditional rates

With no core cap, write \(J_6,J_A,J_B,J_8\) for the four masses. Since \(D_7=3\) and \(D_8=3/2\), the leading terms in the oriented chart are
\[
 \begin{aligned}
 J_6&\sim 3^{-6} C_6 H^3,\\
 J_A&\sim 3^{-6} A_- H\log H,\qquad
 J_B\sim 3^{-6} A_+ H\log H,\\
 J_8&\sim 3^{-8}(3/2)A_0\,H^{-1}\log H.
 \end{aligned}
\]
The six-to-any-arm baseline is asymptotic to \((A_0/C_6)H^{-2}\log H\), and the six-to-eight baseline to \((A_0/(6C_6))H^{-4}\log H\). Multiplying pooled marginal rates introduces a second logarithm because the two individual log masses come from opposite faces.

A conditional rate requires specifying the seven denominator. Counting each scaffold with at least one hit once gives symbolic denominator \(J_A+J_B-J_8\). Counting labelled successful arms gives denominator \(J_A+J_B\) and counts each double hit twice in the numerator. The corresponding baselines are
\[
 \frac{J_8}{J_A+J_B-J_8}\sim \frac{1}{6H^2},
 \qquad
 \frac{2J_8}{J_A+J_B}\sim \frac{1}{3H^2}.
\]
The same leading pair holds on the overall core-capped selection whenever the common logarithm in (2) tends to infinity. For the ratio based on the single logarithmic seven mask in its own face, the angular coefficient cancels as well. These comparisons concern the weight model over one pre-test selection. The joint exact cube events require a separate arithmetic estimate. [Radial integrals, ratios and denominator identity in Lean](../lean/WholeSquareRarityMaskedCohorts.lean)

## What the archive identifies

The frozen paired census under its original order, distinctness and cap selection has \(51\,587\,511\) primitive pre-test exposures for \(K=180\) and observed height at most \(700\). Both candidate values entered that height before either test. The arm counts are \(16\,317\) and \(11\,055\), their union has \(27\,370\) and their intersection has two. Thus the original six-to-eight rate is exactly \(2/51\,587\,511\), the seven-union-to-eight rate is \(2/27\,370\), and the labelled-arm rate is \(4/27\,372\). Completeness of the original cap and paired flags was proved by its existing Lean census. [Original population and mask](WholeSquareRarityCalibration.md#population-and-shape) · [Frozen exact totals](../lean/WholeSquareRarityCalibration.lean) · [Frozen audit](../evidence/WholeSquareRarityCalibration.kernel.log)

Intersect that frozen cap with the present outer-order and unit-spacing selection. Of the two archived joint hits, one remains, with observed height \(678\). Its two outer values satisfy \(4L>R\) and \(4R>L\). Hence neither logarithmic face has a joint hit in this capped reconditioned archive. The new Lean proof uses only the supplied eight roots, proves their eligibility for the original mask, and uses the frozen total of two to certify that filtering the joint roster is exhaustive. The published contingency totals do not tabulate the new order and spacing flags for the other records. For the reconditioned full cap, the six denominator is at most \(51\,587\,510\) and the seven union at most \(27\,369\), since one archived double hit is excluded. Both are at least one, so the reconditioned rates are bounded respectively between \(1/51\,587\,510\) and one, and between \(1/27\,369\) and one. These are bounds from the reported totals and the masked joint roster. The number of reconditioned exposures in either face is unknown from those totals, so a zero numerator there supplies a zero conditional rate only if its denominator is positive. [Masked filter and completeness in Lean](../lean/WholeSquareRarityMaskedCohorts.lean)

The saved positive and signed six-root seeds use complete strips and a third-start event. The seven-root chart controls have selection on their construction, and the saved eight-root forms have both arm successes selected. Their masked projections therefore cannot provide the common pre-test denominators. In addition, (1) shows directly that the fixed-core paired population has no high-height support after requiring observable spacing.

The compact positive Euler branch gives a contrasting exact family. Its eight supplied roots are quadratic homogeneous functions of two parameters, with a fixed positive distinct order on a compact slope interval. On a closed interior subinterval each observed root is comparable to the maximum observed root. Its eight-root primitivity and parameter recovery use only supplied roots. The published parameter congruence and coprimality argument yields \(\gg H\) such primitive shapes in each sufficiently large observed-height shell. To use the observed height, write the maximum as \(n^2 f(m/n)\) on that interval with positive continuous \(f\). Choose a small rectangle in \((n/\sqrt H,m/\sqrt H)\) inside \(1<(n/\sqrt H)^2 f(m/n)<2\). For the prescribed residues modulo the fixed \(M\), the number of coprime pairs in this rectangle is a positive constant times \(H\) plus \(O(\sqrt H\log H)\) by the usual divisor inclusion-exclusion. The given parameter recovery ensures injectivity. This branch is contained in the common uncapped selection, and masking it to six roots keeps its successful arm data selected. Its normalized minimum value stays bounded below, so it misses every sufficiently thin face neighborhood. It supplies actual mass far above the symbolic eight-mask baseline on the full shell, while giving no calibration as \(\rho\) tends to zero. [Positive eight-root order, primitivity and parameter recovery](WholeSquareRarityEulerDensity.md#homogeneous-roots-and-exact-primitive-normalization)

These coverage restrictions leave the all-height discrete conditional rates in the two logarithmic sectors unidentified by the existing cohorts. Formula (2) gives the matched model target down to those sectors. A discrete comparison there would require a common pre-test exposure and arm flags resolved jointly by height, spacing and radius. The explicit charts, finite profiles, archival masked filtering, cubic divisibility and coefficient arithmetic are checked in Lean. The changes of variables, weighted tail bounds and parameter count are written arguments. [Lean](../lean/WholeSquareRarityMaskedCohorts.lean) · [Pinned audit](../evidence/WholeSquareRarityMaskedCohorts.kernel.log)
