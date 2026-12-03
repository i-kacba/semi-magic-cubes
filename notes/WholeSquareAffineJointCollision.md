# A split prime colliding on both axes with six affine units

Use the notation of the six-affine-minor budget. For a selected set of complementary primes write \(G,S,M,d,a\) for the normalized logarithmic valuations of the six-gap product, the eighteen ordinary steps, the nine ordinary rectangle minors, the root determinant, and the six affine minors. All five quantities use the physical grid at each selected prime. Set \(T=S+M-G\). In the reduced comparisons the complement contributes
\[
 X=T/2-d,\qquad Y=T/2-a.
\]
Eliminating \(L\) gives \(4X+7Y\ge3+\tfrac92 I\), or \(11T-8d-14a\ge6+9I\). The two costs are therefore part of the score at every new place. [Earlier accounting](WholeSquareAdjugateCofactorBudget.md#what-an-unmodeled-prime-contribution-must-supply) · [Elimination in Lean](../lean/WholeSquareAffineJointCollision.lean)

There is an unconditional floor under the two reduced comparisons. The step product and the ordinary minor product each divide the cube of the gap product, before restricting to any selected primes. The first statement comes from the three ordinary-times-quadratic factorizations of every gap. The second follows from the rectangle cube-product identity. Thus \(S,M\le3G\) prime by prime, including the nonunit cases. Since \(d,a\ge0\), the comparisons require \(G\ge(6+9I)/55\) for any complementary mixture. This floor uses only the exact global factorizations and has no sharpness claim. [Whole-grid product identities](../lean/WholeSquareCrossNormHeight.lean) · [Unrestricted floor in Lean](../lean/WholeSquareAffineJointCollision.lean)

## One local lift on both axes

For \(s>0\) put \(t=31^s\). The positive, pairwise distinct integer values
\[
 X_{ij}=29+(0,1,t)_i+(0,3,2t)_j
\]
admit all nine cube roots in \(\mathbb Z_{31}\). Use the root residue table
\[
 \begin{pmatrix}
 11 & 1 & 11\\
 6 & 4 & 30\\
 11 & 5 & 24
 \end{pmatrix}.
\]
All residues are nonzero and their cubes agree entrywise with the displayed value table. Simple-root Hensel lifts the whole pattern with one common \(t\). The vertical gaps are \(1,t,t-1\) and the horizontal gaps are \(3,2t,2t-3\) in pair order \(01,02,12\). Thus precisely the pair \(02\) collides on each axis, with exact depth \(s\). The two ratio triples on the active pairs consist of \(1,5,5\), with \(5\) a primitive cube root of unity modulo \(31\). [Value and residue certificate](../lean/WholeSquareAffineJointCollision.lean)

Write \(u\) and \(v\) for the vertical and horizontal depths at an all-unit split prime of this pattern. Each pair pays its full depth on the single ordinary agreement. For a rectangle with gaps \(H,V\) and oriented minor \(m=bc-ad\), the identity \(mQ(ad,bc)=HV\) gives exact depth \(v_p(H)+v_p(V)\) when the two root products agree modulo \(p\). The quadratic factor then has unit residue \(3(ad)^2\). A mismatch gives a unit minor. Here the two agreeing rectangles are the vertical pair \(02\) with columns \(12\), and the horizontal pair \(02\) with rows \(12\). The rectangle where both gaps collide has mismatched root products and a unit minor. Both determinants and all six affine minors have unit residues in the same lift. Consequently
\[
 (G,S,M,d,a)=(2,2,2,0,0)s
\]
before logarithmic weighting. The integer table has entry \(29\) between two consecutive cubes, and furnishes a local model. [Exact valuations in Lean](../lean/WholeSquareAffineJointCollision.lean)

Writing \(w=s\log_Z 31\) for the mass of one collision in this profile gives \(X=Y=w\). For this type the least \(w\) satisfying the reduced budget is \(3/11\), so the least gap mass it supplies is \(6/11\). At \(I=0\) this meets both comparisons with \(L=9/11\). The remaining weights \(A=30/11\), \(B=39/11\), \(F=15/11\) make all three degree balances equal \(18\), the ordinary determinant budget equal \(3\), and the affine budget equal \(12\). These are degree balances for the augmented profile. The local certificate establishes the synchronized costs of the new place, and the degree calculation leaves simultaneous rational realizability open. [Boundary allocation](../lean/WholeSquareAffineJointCollision.lean)

## Sharpness when one gap collides on each axis

At an arbitrary all-unit split place of this stratum let \(r,c\) be the ternary vectors of relative phases for the two active pairs, with depths \(u,v\). Relabel the two active pairs as \(02\). For a ternary vector \(h\) let \(z(h)\) count its zero entries and \(e(h)\) count equal unordered pairs of entries. The exact gain is
\[
 T=u\bigl(z(r)+e(r)-1\bigr)+v\bigl(z(c)+e(c)-1\bigr).
\]
Indeed an ordinary step contributes its gap depth exactly when its phase is zero. A minor contributes the sum of its two gap depths exactly when the corresponding relative phases agree. In the box where both gaps are active the two tests are equivalent, and the sum of the depths is counted once for that box.

A constant phase vector forces the corresponding two root lines proportional modulo the relevant prime power. Thus its full depth goes into the root determinant and the affine minor of that line pair. Two zero entries in a phase vector force the full depth into the affine minor of those two perpendicular lines. For the latter claim, write that affine minor as the determinant of its two adjacent step vectors. With the long step selected, replace one adjacent step vector by the sum of the two, which preserves the determinant up to orientation. The existing affine divisibilities formalize these same two rules. When both rules mark one affine minor, charge the maximum of the two depths. Apply the same maximum for the determinant. [Physical affine rules](../lean/WholeSquareAdjugateCofactorBudget.lean)

These lower charges for \(d,a\) give
\[
 11T-8d-14a\le11(u+v)=11G
\]
for every pair of ternary vectors. One finite check on the three depth pairs \((1,0),(0,1),(1,1)\) proves the upper bound. The max charges are linear on each of \(u\ge v\ge0\) and \(v\ge u\ge0\). For example \((u,v)=(u-v)(1,0)+v(1,1)\) in the first region. The kernel checks the ternary cases and interpolation over the rationals. The finite homogeneous inequality also holds for nonnegative real weights by continuity. The check allows arbitrary phase vectors, so a restriction from the crossing phase identity can only further narrow it. Summing over complementary places in this stratum gives \(G\ge(6+9I)/11\). The local lift attains the upper score per unit gap mass and the augmented degree calculation attains the minimum at \(I=0\). The least mass over a mixture including nonunit places or places with three colliding gaps on an axis remains open. The exhibited crossing already supplies the required positive score in the unrestricted complement. [Sharp score cap and minimum](../lean/WholeSquareAffineJointCollision.lean)

The pinned audit checks the local cube lift, exact masks and all six affine units at arbitrary depth, the finite ternary cap, the least mass for this stratum and the augmented allocation. The identification of the ternary charge model on physical grids is as above. [Kernel transcript](../evidence/WholeSquareAffineJointCollision.kernel.log)
