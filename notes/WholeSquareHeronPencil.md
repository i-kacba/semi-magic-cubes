# Six line products and the Heron discriminant

Write the sorted additive cube array as \(g_{ij}^3=P_i-Q_j\). With integer roots take \(P_i=g_{i0}^3\), \(Q_j=g_{00}^3-g_{0j}^3\). For the two triples let \(S,e_2,e_3\) denote the differences of their elementary symmetric functions (the \(P\)-value minus the \(Q\)-value). Each transversal in this additive arrangement has cube sum \(S\). In particular \(S=g_{00}^3+g_{11}^3+g_{22}^3>Z^3\) for the largest root \(Z=g_{22}\). [Physical reading and height](../lean/WholeSquareHeronPencil.lean)

The monic cubic difference is
\[
 h(t)=\prod_j(t-Q_j)-\prod_i(t-P_i)=St^2-e_2t+e_3,\qquad D=e_2^2-4Se_3 .
\]
In the original semi-magic square order its Heron expression is \(J=-D\). The identity holds over the rationals for arbitrary triples. For nonzero integral cube entries the existing Fermat argument gives \(D\ne0\). [Discriminant identity](../lean/WholeSquareHeronPencil.lean) · [Fermat argument](WholeSquareUnitaryCubes.md)

Each of the three row nodes and three column nodes gives \(h(t)=u^3\), where \(u\) is the corresponding product of three roots. At a column node the sign from reversing three differences cancels the subtraction of the monic cubic. Completing the square gives integral points
\[
 (x,y)=(4Su,\,4S(2St-e_2)),\qquad y^2=x^3+K,\qquad K=16S^2D .
\]
Their nine cross differences satisfy \(y(P_i)-y(Q_j)=8S^2g_{ij}^3\). For primitive roots their gcd is exactly \(8S^2\). Dividing the differences by this gcd recovers all nine cube values. More generally, if integral ordinates give differences \(c g_{ij}^3\), their absolute gcd is \(\lvert c\rvert\). The raw coefficient satisfies \(16 Z^6<\lvert K\rvert\). The six line marks belong to the curve with coefficient \(16S^2D\); the nine rectangle marks from the Heron construction have coefficient \(16D\). [Physical marks, height inequality and primitive content](../lean/WholeSquareHeronPencil.lean)

A uniform bound on the absolute coefficient of this integral line model would give an effective bound on every root. A bound on its sextic twist class leaves the scale in \(K\) free. A uniform bound on the largest cross difference divided by their gcd would also give an effective height bound, since this quotient equals \(Z^3\). Both uniform bounds remain open. The ten declarations in the pinned kernel audit cover the displayed algebra, integral specialization, coefficient inequality and primitive gcd. [Pinned audit](../evidence/WholeSquareHeronPencil.kernel.log)
