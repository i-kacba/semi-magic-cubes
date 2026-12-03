# The common cubic reciprocity kernels for the two axial descents

For each signed chart \(C:u^3=t(t+h)/(t+k)\), write \(J\xrightarrow{\pi}J'\xrightarrow{\phi}J\) for the audited pair of degree-nine isogenies. The dimension identity is \(r+2=d_\pi+d_\phi\), where \(d_\pi,d_\phi\) are the dimensions of the two rational Kummer images. For upper bounds one can replace each image by the kernel that imposes all its local conditions on a single global class. [Isogenies and index identity](WholeSquareSexticIsogenyRankAudit.md)

## Local symbols in global coordinates

Take a finite set \(P\) of rational primes containing \(3\) and the branch support. Use \(\mathbf b_p=(b_{p,1},b_{p,2})\in\mathbb F_3^2\) for the exponents of \(p\) in the two multiplicative cube classes. The classes are determined by these exponents. The signed collision constraints restrict \(\mathbf b\) to a subspace of the full product. For the constant-kernel classes use pairs \(\mathbf a_q\in\mathbb F_3^2\) of coefficients of the cubic conductor character \(\chi_q\). The character is chosen modulo \(q\) at permitted split primes and modulo \(9\) at \(3\). On other primes set the corresponding coefficient to zero. Set \(\chi_p(p)=0\) in the matrix since \(\chi_p\) is a character of local units.

At \(p\), an arithmetic Frobenius convention gives unramified value \(\sum_{q\ne p}\chi_q(p)\mathbf a_q\) on the uniformizer. Local reciprocity has the inverse convention on the units for the conductor at \(p\). Accordingly the local pairing, with the two coordinate pairs combined by the dot product, is
\[
 B_p(\mathbf b,\mathbf a)=
 \sum_{q\ne p}\chi_q(p)\,\mathbf b_p\cdot\mathbf a_q
 -\sum_{q\ne p}\chi_p(q)\,\mathbf b_q\cdot\mathbf a_p.
\]
At inert primes only the first term survives. The sum over all places vanishes by transposing the two prime indices. This is a dependency of the matrix rows. In particular testing only the sum contributes no equation. The two global vectors localize with opposite cross-coefficient arrays, and the same vector of columns is used at every place. [Checked symbol identities](../lean/WholeSquareSexticReciprocityMatrix.lean) · [Local Tate pairing for the two isogenies](https://people.maths.ox.ac.uk/flynn/arts/art32.pdf)

The \(\pi\) matrix has a row for each element of a chosen basis of the local \(\phi\)-image, using its valuation and unit coordinates at that prime. Interchanging the roles gives the \(\phi\) matrix, using the local uniformizer and ramified coordinates of the \(\pi\)-image. Any certified subspaces of these images give upper bounds. With their full local images as inputs, the two kernels are the respective Selmer groups in these global coordinates, by perfect local duality. At good primes outside the finite support the isogenies are étale and the local images impose just the unramified conditions already used to define the domains. The real place has trivial cubic character group. Equality with the rational Mordell–Weil images would require the corresponding Tate–Shafarevich kernels to vanish.

Lean takes the rational Kummer maps with their two stated kernels and the row equations as explicit inputs. If the nullities are \(D_\pi,D_\phi\), it proves \(r+2\le D_\pi+D_\phi\), so the rank-one cutoff is \(D_\pi+D_\phi\le3\). For the \((h,k)=(56,-7)\) example, the torsion classes \((1,7)\) and \((7,9)\) at the two primes \(3,7\) give the simultaneous conditions \(B_2=0,\ B_1=2A_2\), with \(\mathbf B\) the coefficients at 3 and \(\mathbf A\) those at 7. The finite check exhibits a single two-dimensional kernel for those rows. The rows here come from the two torsion probes. [Rank from common nullities and the two-prime matrix](../lean/WholeSquareSexticReciprocityMatrix.lean) · [Arithmetic of the example](WholeSquareSexticIsogenyRankAudit.md#a-numerical-instance-of-the-coupled-restrictions)

## What changes when the last root is rational

On a rational additive perimeter the signed gap data on both axes are determined by complete parallel lines. The three Jacobians on each axis are already defined. Changing the normalization by a cube homothety gives an isomorphism of the same model. Their exact local images and the two common kernels for each model therefore depend on data already present on the perimeter.

For each fully cubical Abel mark on either axis the two evaluations of \(\delta_\phi\) are cubes, so adding this mark as a \(\phi\)-probe supplies only zero rows. The unfinished line differs at the rational-point step. With two cubes known, the sextic abscissa at the proposed start is rational if and only if the third value is a cube, in every denominator choice. The completion supplies the rational Abel mark and its unique rational \(\phi\)-lift in \(J'\). The \(\pi\)-class of that lift may be nonzero. Its evaluation could supply extra rows when only partial local \(\pi\)-images have been computed, or give information about the saturated lattice of actual marks. It already belongs to the exact local images used in a full Selmer calculation. The block-diagonal product of the horizontal and vertical matrices has the product kernel. A shared prime or a shared entry in a conductor basis supplies no relation between the two Abel lifts without a map comparing their classes. [Neutral cube evaluations and product kernel](../lean/WholeSquareSexticReciprocityMatrix.lean) · [Rational dual lifts](WholeSquareNinthFieldPair.md#saturation-and-rational-regulators)

## An infinite perimeter family with all six ranks at least two

Use the known fixed-corner family with roots
\[
 \begin{pmatrix}
 1&l&10\\
 h&*&k\\
 9&m&12
 \end{pmatrix},
 \qquad k^3-h^3=999,\qquad m^3-l^3=728.
\]
Select the reductions at \(5\) of the actual rational points \((h,k)=(-10,-1)\) and \((l,m)=(-12,-10)\) on the two elliptic curves. Both are of infinite order. The involution \((x,y)\mapsto(-y,-x)\) fixes the flex origin, and the positive originals \((1,10)\), \((10,12)\) are nontorsion. Both elliptic curves have good reduction at 5. Multiples in the residue progression of each point are dense in the connected real group. Choose \(1<h<9,\ 1<l<10\) in those progressions. With \(h\) fixed, the three moving values are \(l^3\) plus the distinct constants \(0,h^3-1,728\); all fixed values are distinct by the inequalities. There are finitely many collisions with the fixed values. Only finitely many of these choices of \(l\) have a cubical center. An infinite supply would give infinitely many rational points with distinct \(t=l^3\) on the fixed genus-two curve \(u^3=t(t+728)/(t+h^3-1)\), contradicting Faltings. The common clearing denominator is prime to 5, and the primitive reduction of the perimeters preserves the pattern at 5 up to common scaling by a cube unit. [Existing fixed-corner family](WholeSquareRungeTerminal.md#eight-cubes-with-all-six-primitive-line-heights-large) · [Nontorsion and real density](single_gap_limits.md)

The values before clearing denominators reduce to
\[
 \begin{pmatrix}1&2&0\\0&1&4\\4&0&3\end{pmatrix}\pmod5.
\]
Every line has distinct value residues. Both complete rows and both complete columns meet a zero value. Thus for each of the six signed quotient models, both complete starts reduce to branch disks. Their hyperelliptic partners also reduce to branch disks. On the \(t\)-line the reduced Möbius map \(t\mapsto-k(t+h)/(t+k)\) exchanges \(0,-h\) and exchanges \(-k,\infty\). Its determinant is a unit. The partners are rational and distinct from the starts, since their first values are the product of \(-k\) with a rational cube and \(k\) is a noncubic signed difference of positive cubes. Together with the four distinct rational branch points this gives eight distinct rational points in four good-reduction disks. The middle value itself reduces to 1 and has a cube root over \(\mathbb Q_5\). [Residue profile and all signed orderings](../lean/WholeSquareSexticFourDisks.lean) · [Hyperelliptic partners](WholeSquareTranslationDescentObstruction.md)

If \(r\le1\), a nonzero annihilating differential normalized to have nonzero reduction has total vanishing order at most 2. At \(p=5\), the local Coleman bound on a disk with reduction order \(m\) is at most \(m+1\) rational points. Therefore four disks contain at most six such points. All six models on this infinite family have \(r\ge2\), and every valid two-isogeny rank budget has sum at least four on each of them. The disk count uses the written smooth-model and Chabauty input. A proof for all full grids would need a consequence of the ninth equation that restricts the perimeter models, the common rational lifts, or the higher arithmetic. This result leaves open a method that works with rank two. [Localized Coleman implication and budget floor](../lean/WholeSquareSexticFourDisks.lean) · [Localized Chabauty bound, Stoll §6](https://arxiv.org/abs/math/0603557)

## Verification

The two Lean modules were checked in the original environment by Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) with formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The two source SHA-256 values are `effdf16594ea2c0126454a742f0e141d0c00b286d3bc1f79de571ef002dbc4f7` and `6e387e28524f152444c808ba370b0f8d7f50ccea21b4f2ddaf3d5a79c2e5e44c` in the order of the matrix and four-disk modules. All 17 `#print axioms` outputs use only `propext`, `Classical.choice` and `Quot.sound`.

The symbol formula's interpretation by local reciprocity, the equality with the Selmer kernels given the full local images, the Coleman theorem, and the infinitude of the rational perimeters remain written arguments with the above inputs. Lean verifies the matrix identities, rank implication, finite coupled kernel, residue profile for the perimeters, branch permutation and the consequence of the disk bound. [Kernel output](../evidence/WholeSquareSexticReciprocityMatrix.kernel.log)
