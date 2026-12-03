# The trivial cubic class of the cyclotomic rectangle value

For a rational number \(q\) and an index \(k\ge 0\), put \(t=q^{3^k}\). The rational cyclotomic value satisfies
\[
  t^{12}-t^6+1=(t^6-1)^2+t^6 .
\]
If this is \(w^3\) and \(t\ne 0\), then
\[
  X=w/t^2,\qquad Y=(t^6-1)/t^3,\qquad Y^2=X^3-1 .
\]
The only affine rational point on this curve is \((1,0)\), so \(t^6=1\) and \(q=\pm1\). Together with \(q=0\) these give exactly the three possibilities, with cyclotomic value \(1\) in each case. For \(q=a/b\) in lowest terms, homogenization multiplies the rational value by \((b^{4\cdot3^k})^3\). A rational cube that is integral has an integral cube root. In coprime integer coordinates the solutions are \((a,b)=(0,\pm1),(\pm1,0),(\pm1,\pm1)\), with cube root \(c=1\) in each case. [Cyclotomic identities and classification](../lean/WholeSquareCyclotomicCube.lean)

## The Mordell equation

The curve is Cremona 144a1, with rank zero and torsion order two. Its rational 2-torsion point is \((1,0)\). The elementary proof in Lean uses rational halving and divisibility at 2. On putting \(x=X-1>0\) and \(s=Y/x\), the equation reads \(x^2+3x+3=xs^2\). Coprime square extraction shows that one of \(x,3/x\) is a square. The same calculation on the isogenous model \(v^2-6v-3=vt^2\) gives a signed square among \(v,-3/v\). A negative square is excluded modulo 9. The two inverse isogenies then give \(u>0\) on the first model such that
\[
 x\ \text{or}\ 3/x
   =\frac{(u^2-3)^2}{4u(u^2+3u+3)} .
\]
Write \(u=A/B\) with \(A,B\) not both even. They cannot both be odd since \(AB(A^2+3AB+3B^2)\) is a square and would be \(3\bmod 4\). The displayed doubling formula therefore has odd numerator and a denominator divisible by \(4AB\), while \(x\mapsto3/x\) preserves the power of 2 in a primitive numerator-denominator product. Repeated halving forces arbitrarily high powers of 2 in the product of the reduced numerator and denominator of \(x\), which contradicts \(x>0\). [Lean descent](../lean/WholeSquareMordellMinusOne.lean) · [Cremona data, row 144 a 1](https://raw.githubusercontent.com/JohnCremona/ecdata/master/allcurves/allcurves.00000-09999)

## Both orientations

For a physical rectangle ratio \(u\), positivity and distinctness give \(u>0\) and \(u\ne1\). Thus a pair has nonzero level \(q=(1-u^3)(1-v^3)\). Level \(+1\) yields \(u^3+v^3=(uv)^3\), excluded by FLT3. With mixed orientations the level may be negative. If \(q=-1\), write \(u=A/B\) in lowest terms. Then
\[
  v^3=\frac{A^3-2B^3}{A^3-B^3}.
\]
This fraction is reduced since any common prime divides both \(A^3\) and \(B^3\). Consequently \(|A^3-B^3|\) is the cube of the denominator of \(v\). The sign gives a nonzero Fermat triple since \(A,B,A^3-B^3\ne0\). These cases rule out the cube class for every physical pair and every \(k\). [Lean grid application](../lean/WholeSquareCyclotomicCube.lean)

For a fixed finite menu, represent each positive class by its positive cube-free integer \(d\). If the homogeneous integer is in that class, its quotient by \(d\) is an integral cube. Every prime \(p\mid d\) therefore divides the homogeneous value, so \(4\cdot3^{k+2}\mid p-1\). For \(d>1\) this gives \(k\le v_3(p-1)-2\), and the class \(d=1\) has just been excluded on all physical pairs. This bounds the index for a given finite menu. [Prime-support theorem](../lean/WholeSquareCyclotomicRectangleProduct.lean)

[Mordell kernel and SHA-256](../evidence/WholeSquareMordellMinusOne.kernel.log) · [Cyclotomic kernel and SHA-256](../evidence/WholeSquareCyclotomicCube.kernel.log)
