# Cyclotomic classes for an arbitrary pair of rectangles

Fix a nonnegative integer $k$ once for the whole family. For each primitive grid choose any two distinct rectangles in its additive arrangement, with either orientation of each diagonal product. Write the resulting level $(1-u^3)(1-v^3)$ as $a/b$ in lowest terms with $b>0$. Put $h=3^k$ and
\[
  L_k(a,b)=a^{12h}-a^{6h}b^{6h}+b^{12h}.
\]
It is the homogenization of $\Phi_{36\cdot3^k}$. Every prime of this positive integer is $1\bmod (36\cdot3^k)$. Even $2$ and $3$ are absent. An infinite family of primitive grids exists only if, for every fixed $k$ and every fixed finite list of cubic classes, all 144 choices avoid the list outside a finite subfamily. Equivalently a finite list meeting at least one choice on every grid suffices for finiteness. [Rectangle choices](WholeSquareAnyRectangleProduct.md) · [Lean](../lean/WholeSquareCyclotomicRectangleProduct.lean)

## Rational points for a fixed class

Let $q=a/b$, $z=q^{2h}$ and write $z^6-z^3+1=d w^3$. Homogenization changes the value by the rational cube $b^{12h}$. For $z\ne0$ take
\[
 X=w/z,\qquad Y=(z^3-z^{-3})/d .
\]
Then $1+dX^3=z^3+z^{-3}$, and
\[
 Y^2=X^6+(2/d)X^3-3/d^2,\qquad
 2z^3=1+dX^3+dY .
\]
For every $d\ne0$ the sextic is smooth. Its constant coefficient is nonzero and the discriminant of the quadratic in $X^3$ equals $16/d^2$. The Faltings input for smooth sextics gives finitely many $z$ and hence finitely many $q$. The exceptional $z=0$ contributes only $q=0$, which cannot be the level of a physical rectangle pair. The fixed-level grid theorem then handles all orientations and all edges, including ties. [Sextic finiteness input](../lean/WholeSquareShiftFinitenessBridge.lean) · [Transfer to primitive grids](../lean/WholeSquareAnyRectangleProduct.lean)

The index may also be chosen separately on each grid, with no upper bound. In fact the finite set of possible values from a fixed menu of twists at the level of the sextic already bounds the height of every rational root of every positive integral order. Explicitly, if $z=q^{2\cdot3^k}$, then the ordinary multiplicative height satisfies $H(q)\le H(z)$. Northcott's theorem over the rationals, or the elementary bounds on reduced numerators and denominators, now gives one finite set for all indices together. The same choice of rectangle pair and index must realize the class on that grid.

## Support of the integer form

If $p\mid b$, the form reduces to $a^{12h}\ne0\bmod p$. At any prime divisor put $x=a/b\bmod p$ and $t=x^{6h}$. We have $t^2-t+1=0$. Direct reduction rules out $p=2,3$. Thus $t^3=-1$ and $t^2\ne1$, the latter because $t^2=1$ would give $t=2$ and $3=0$. The element $x^4$ has order $3^{k+2}$: its $3^{k+1}$th power is $t^2$, and its $3^{k+2}$th power is $t^6=1$. The square of $x^{3^{k+2}}$ is $t^3=-1$, so this element has order four. The coprime orders both divide $p-1$.

For $k=0$ the only support to control in the cube-free part of $a^{12}-a^6b^6+b^{12}$ consists of primes $1\bmod36$. Increasing a fixed $k$ narrows this progression and raises the degree of the integer form. No bound on those primes or their cube-free product on full rational grids follows from the congruence. Faltings supplies no numerical height bound.
