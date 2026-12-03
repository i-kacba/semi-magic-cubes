# Disjoint translates of rational cubes

For any rational roots a,b,c,

```
a³+c³=2b³   ⇔   a=b=c  or  (b=0 and a=−c).
```

In particular, three distinct nonzero rational cubes cannot form an arithmetic progression, for any choice of signs. The integer assertion follows by casting into ℚ. The zero-middle solutions include every scaling of (−1,0,1). [Lean proof](../lean/CubeProgressions.lean)

## Why differently translated triples are disjoint

Let the two lists have bases x≠y and the same offsets. If x+u=y+v, then

```
x+v,    x+u=y+v,    y+u
```

are cubes in arithmetic progression with common difference y−x. The difference is nonzero, so the signed classification forces the shared value to be zero. Thus lists of nonzero cubes are disjoint. The argument works for every pair of indices, for any offset family. With three distinct bases and common offsets 0<p<q, the entries within each row are distinct as well, so the three lists contain precisely nine distinct cells. [Theorems `shared_value_zero`, `disjoint_translates`, `translated_cells_injective` and `nine_distinct_cells`](../lean/CubeProgressions.lean)

## The descent

Write the elliptic equation y²=x(x²−3x+3) as x²−3x+3=x t² for x≠0. We prove that its only positive rational abscissae are 1 and 3. The proof uses two elementary isogeny formulas and an integer divisible by arbitrarily large powers of two. [Theorem `descent_abscissae`](../lean/CubeProgressions.lean)

1. On either curve x²+A x+B=x t² with (A,B)=(−3,3) or (6,−3), the substitution x↦B/x preserves the equation. At least one of x,B/x is a signed rational square. Indeed, for x=a/b in lowest terms with 3∤a, the integers ab and N=a²+Aab+Bb² are coprime. Their product equals (abt)², an integer square. Thus ab is a signed square. If 3 divides a, then B/x=b/(a/B) has coprime numerator and denominator with 3∤b. On the second curve x=−r² would give (rt)²=−r⁴+6r²+3. Clearing denominators and reducing modulo 9 forces both numerator and denominator of r to be divisible by 3. Thus on the second curve one of x,−3/x is a square.
2. On the first curve choose X=r² from x,3/x. The roots u,v of Z²+(6−4X)Z−3 are 2X−3±2rt. Their product is −3 and both give points on the second curve with parameter 2r. Choose the root s² that is a square. Set w=(s²+3+2rs)/2 and w′=(s²+3−2rs)/2. Then ww′=3, w+w′=s²+3, and w−w′=2rs. Thus w is another positive abscissa on the first curve, and (w²−3)²=4Xw(w²−3w+3). Every positive abscissa is the double of another, up to x↦3/x.
3. For w=a/b with at least one of a,b odd, put H(a,b)=ab(a−b)(a−3b), P=a²−3b² and Q=a²−3ab+3b². The doubling formula gives X=C/D with C=P², D=4abQ and C−D=(a−b)(a−3b)(a²+3b²). If a,b have opposite parities, C is odd and 4H(a,b) divides H(C,D). If both are odd, divide C and D by 4. The resulting C,D are odd, D=abQ, and C−D=(a−b)(a−3b)(a²+3b²)/4 with the final quotient integral. Now C−3D is even, so 2H(a,b) divides H(C,D). Inversion replaces (C,D) by (3D,C) and multiplies H by 9. Consequently every abscissa has, for each n, a representation primitive at 2 with 2ⁿ dividing H. Every such representation is an odd integral multiple of its reduced coordinates, and H is homogeneous of degree four. Hence 2ⁿ divides H of the same reduced coordinates for every n. It follows that H=0, forcing x=1 or 3.

For the transfer from cubes, suppose a+c≠0 and put r=2b/(a+c), s=(c−a)/(a+c). The progression equation becomes r³=1+3s². If s≠0 then r>1. Set u=(r³−4)/(3r²) and y=s(r³+8)/(3r³). Direct substitution gives y²=u³+1. Therefore x=u+1=(r−1)(r+2)²/(3r²)>0 lies on the curve of the descent. Its two possible values force r³=4 or r³−6r²=4. Neither homogeneous cubic has a nonzero solution modulo 7, so both are impossible over ℚ. Thus s=0 and a=b=c. If a+c=0 the original equation gives b=0.

The formalization imports the pinned Mathlib. It uses its elementary results on coprime square factors, rational denominators, and divisibility by prime powers. The isogeny formulas, descent and congruence checks are proved in the module. Monsky gives a separate exponent-three proof over ℚ(ω), with the rational progression theorem as a corollary. [Monsky, arXiv:2309.00162](https://arxiv.org/abs/2309.00162)

Pinned Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) accepted the module without warnings. All nine public theorem axiom reports contain exactly `propext`, `Classical.choice`, and `Quot.sound`.
