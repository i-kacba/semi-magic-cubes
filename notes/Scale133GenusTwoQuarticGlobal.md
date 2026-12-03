# Global image of the explicit ordinary cubic unit

Put \(F=\mathbb Q(\tau)\), where \(\tau^3=152551\), \(k=257908/1147\), and \(E:y^2=x^3+(3x-k)^2\). In the cubic algebra \(L=F(\theta)\) with \(\theta^3+(3\theta-k)^2=0\), consider the class of the stored integer triple `CubicUnitData.u` in the basis \(1,\beta,\gamma\). The earlier local result supplies an affine point representing this class over every completion of \(F\), including all places above 67. [All-place theorem](../lean/Scale133GenusTwoGlobalUnitCompletions.lean)

## Reduction to one rational quartic

The arithmetic condition on the class is equivalent to existence of \(t,y\in\mathbb Q\) satisfying

\[
y^2=H(t)=1517481t^4+49506814t^3+81596433t^2+1720500t+40805672.
\]

The comparison uses \(\beta=-4588+(11840481\theta+1315609\theta^2)/257908\) and \(\gamma=-(1147\theta+\beta+3441)/4\). These are the established identities `CubicUnits.beta_elem` and `CubicUnits.gamma_elem` for the embedded integral basis. For `class_identification`, take `w = Units.map CubicUnits.inc.toMonoidHom (UnitBound.fieldUnit CubicUnits.K CubicUnits.unit)`, `B = CubicUnits.inc CubicUnits.beta`, and `C = CubicUnits.inc CubicUnits.gamma`. The remaining equality is the definition of `CubicUnits.value u` mapped through `CubicUnits.inc`. Thus the triple represents the previously marked-external class `CubicUnits.extend CubicUnits.gen`. [Embedded basis](../lean/Scale133GenusTwoGlobalOrdinaryCubicNorm.lean) · [Original unit](../lean/Scale133GenusTwoGlobalOrdinaryCubicUnit.lean) · [Field comparison](../lean/Scale133GenusTwoQuarticUnitField.lean)

The old exact identity \(s\,v^2=d^2u\) replaces the large ordinary unit by `UnitCover.small`, denoted by \(s\). The columns of the integer matrix \(M\) have nonzero determinant. If \(Q_x,Q_y,Q_z\) are the coordinates of \(s(M(A,B,C))^2\), the covering equations are \(1147Q_y=1\) and \(Q_z=4Q_y\). The checked polynomial identity \(Q_z-4Q_y=D(B^2-AC)\), with \(D\ne0\), gives \(B^2=AC\). On this conic \(1147Q_y=r^2(1517481A^2+49506814AB+81596433B^2+1720500BC+40805672C^2)\) for the nonzero integer \(r\) in the source. When \(C=0\), normalization would make 1517481 a square. Its nonsquareness persists over a cubic field by the norm. For \(C\ne0\), take \(t=B/C\) and \(y=1/(rC)\). Conversely, a quartic point gives \(C=1/(ry), B=tC,A=t^2C\). The homogenized \(H\) has only the zero-vector zero modulo 19, so \(H(t)\) never vanishes at a rational argument. [Matrix coefficients](../lean/Scale133GenusTwoQuarticUnitData.lean) · [Conic and normalization](../lean/Scale133GenusTwoQuarticUnitRational.lean)

For a quartic point over \(F\) with rational \(t\), taking the norm of \(y^2=H(t)\) descends its ordinate to \(\mathbb Q\). Otherwise \(t\) generates the cubic field and \(y=q(t)\) for a polynomial of degree at most two. The minimal cubic divides \(H-q^2\). Its cofactor is linear because the leading coefficient of \(H\) is a nonsquare. The root of the cofactor gives a rational quartic point, with ordinate evaluated from \(q\). [Cubic descent](../lean/Scale133GenusTwoQuarticCubicDescent.lean)

## Map to the rational elliptic curve

Write
\[
P(t)=99610630t^4+217752766t^3+305372529t^2-760163656t-452270473 .
\]
The homogenization of \(P\) also has only the zero-vector zero modulo 19. At each rational quartic point, \(x=4P(t)/H(t)\) and \(Y=J(t)/(1147y^3)\) give a point of \(E(\mathbb Q)\) with \(x\ne0\). The source contains the integer sextic \(J\) and the polynomial identity
\[
J^2=1147^2(4P)^3+(3\cdot1147\cdot4P-257908H)^2 H .
\]
[Map and residue certificates](../lean/Scale133GenusTwoQuarticUnitMap.lean)

## Rank and torsion

PARI/GP 2.17.4 applied to `ellinit([0,9,0,-6*k,k^2])` returns the following.

```text
ellrank(E) = [0, 0, 2, []]
Cassels Pairing = [0, 1; 1, 0]
elltors(E) = [3, [3], [[0, 257908/1147]]]
```

The upper rank bound is zero. PARI documents unconditional computation of the 2-Selmer rank, rational 2-torsion rank and rank of the indicated Cassels pairing. These determine the upper bound. The resulting rational group consists of infinity and the two points \((0,\pm k)\). Consequently the explicit class is globally insoluble if one accepts this PARI computation. [PARI transcript](../evidence/Scale133GenusTwoQuarticRank_pari.log) · [PARI ellrank documentation](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ellrank)

The remaining Lean premise of `excluded_if_only_zero_abscissa` is exactly \(\forall x,Y\in\mathbb Q,\ Y^2=x^3+(3x-k)^2\ \Longrightarrow x=0\). A kernel proof of that premise would complete the formal global exclusion. The existing all-place theorem applies independently. The larger upper bound on the Mordell–Weil rank over \(F\) and the original exact square problem remain open here. [Global equivalence and conditional exclusion](../lean/Scale133GenusTwoQuarticUnitGlobal.lean) · [Kernel transcript](../evidence/Scale133GenusTwoQuarticGlobal_kernel.log)
