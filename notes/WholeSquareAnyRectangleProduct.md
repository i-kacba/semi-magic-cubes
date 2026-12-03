# One product from two chosen rectangles

Work in the sorted additive arrangement of the nine cube values. Write the positive integer roots in a rectangle as $a,b,c,d$ in row order. Its two oriented ratios are $u=ad/(bc)$ and its inverse. Choose any two different rectangles, allowing either orientation independently, and call their ratios $u,v$. They may share an entire edge. The omitted row and column distinguish the nine rectangles. This gives $\binom{9}{2}\cdot 4=144$ choices before coincident values.

Set
\[
 q=(1-u^3)(1-v^3),\qquad
 D(q)=\frac{(1+q)(2-q)}{(4+q)(5-q)}.
\]

The primitive grids on which at least one choice gives a level in a supplied finite rational set form a finite family. More generally, suppose there is a fixed finite set of nonzero rationals $d$ such that each grid admits a choice with $D(q)=d w^3$ for some rational $w$, or with $q\in\{-4,-1,2,5\}$. Then the whole family is finite. Conversely any finite family satisfies this condition. The four named levels are finite fibres in their own right. In Lean, division is total and $w=0$ includes all four, avoiding any use of a multiplicative class at zero. The only external finiteness input is `SmoothSexticFiniteness`, the rational-point case of Faltings for the stated smooth sextics. [Lean declarations](../lean/WholeSquareAnyRectangleProduct.lean) · [Genus-two input](../lean/WholeSquareShiftFinitenessBridge.lean)

## Proof

The cube identity $d^3+a^3=b^3+c^3$ gives $(bc)^3-(ad)^3=(b^3-a^3)(c^3-a^3)\ne0$. Thus every oriented ratio is positive and different from one. The level $q=0$ is excluded. If $q=1$, then $u^3+v^3=(uv)^3$, contradicting Fermat's theorem at exponent three for nonzero rational numbers. This also covers choices with one or both ratios above one.

For fixed $q\ne0,1$, the map
\[
 (u,v)\longmapsto (x,y)=\bigl(u/v,\;2u^3-(x^3+1)\bigr)
\]
puts each marked pair on $y^2=x^6+(4q-2)x^3+1$. Its sextic is smooth because $(4q-2)^2-4=16q(q-1)\ne0$. The image recovers $u^3$ and then $v$, so there are finitely many oriented pairs. Taking the two projections and their inverses gives a finite set of rectangle ratios. Two distinct marked rectangles in this set imply finiteness of primitive grids by the existing rectangle and line-fibre results. [Two different rectangles](../lean/WholeSquareTwoRectangleLines.lean) · [Rectangle finiteness](../lean/WholeSquareScoreSexticLift.lean)

For the class statement put $r=(q+1)/3$. Then $D(q)=r(1-r)/((1+r)(2-r))$. Away from its poles, $D(q)=d w^3$ cuts out the previously proved four-branch sextic for each $d\ne0$. Its potentially missing chart $d w^3=1$ never occurs because $(1+r)(2-r)-r(1-r)=2$. The two poles are added as individual levels. This argument works over the entire rational line. [Four-branch reduction](../lean/WholeSquareFourBranchParameter.lean)

## Two pivots on the same row

Here $a,b,a+s,b+s,a+t,b+t$ denote **cube values** in two complete columns. The affine intercept relating the two pivot parameters is
\[
 \beta=(1-b/a)^2\frac{st}{(b+s)(b+t)}
 =\left(1-\frac{b(a+s)}{a(b+s)}\right)
  \left(1-\frac{b(a+t)}{a(b+t)}\right).
\]
The fractions are cubes of the two oriented rectangle ratios. Thus a finite set of intercepts suffices even as the slope varies. Reversing both orientations gives the same conclusion for the reverse intercept. The identity `intercept` is checked over the rationals. [Pivot coefficients](../lean/WholeSquarePivotPairClasses.lean)

There is no uniform list of classes or explicit height cutoff in these implications. The remaining arithmetic target is to control the support modulo three for at least one admissible choice on every full grid.
