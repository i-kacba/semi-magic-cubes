# Nine shifted rectangle classes and transversal ties

Let \(g\) be a primitive sorted positive integer root grid whose nine cubes form an additive matrix. Label the row and column pairs \((1,2),(0,2),(0,1)\) by \(0,1,2\). Write \(q_{ij}=a_{ij}/b_{ij}\) for the corresponding reduced cross ratio and \(d_{ij}\) for the positive cubefree representative of \(q_{ij}^3+2\). Every \(q_{ij}\) lies strictly between 0 and 1. The previous classification gives two independent classes on each of the six bands. Here rank means the dimension of the span of all nine valuation vectors \((v_p(d_{ij})\bmod 3)_p\) over \(\mathbb F_3\). In Lean, \(\mathtt{Plane}\) expresses a factorization of their matrix through two coordinates. [Six-band classification](WholeSquareSixShiftArithmetic.md) · [Lean source](../lean/WholeSquareSixShiftGlobal.lean)

**Every grid with both transversal triples untied has rank at least three.** If the rank is two, Lean proves one of the following two exact equalities on the original integer grid.

| Equal short cross ratios | Equal transversal products |
|---|---|
| \(q_{20}=q_{02}\) | \(g_{02}g_{10}g_{21}=g_{20}g_{01}g_{12}\), the even tie \(b=c\) |
| \(q_{22}=q_{00}\) | \(g_{01}g_{10}g_{22}=g_{00}g_{12}g_{21}\), the odd tie \(x=y\) |

The four rectangles in the middle row or column excluding the center have class 3. Their unordered pairs of rational cross ratios coincide, \(\{q_{10},q_{12}\}=\{q_{01},q_{21}\}\) with multiplicity. Canceling a positive short ratio gives the two alternatives in the table. The existence of a full rational grid on either remaining branch is open. [Theorems **center_arms**, **plane_tie**, **repeated_ratio**](../lean/WholeSquareSixShiftGlobal.lean)

## How the ninth entry restricts prime support

Set \(x=q_{22}^3,\ y=q_{20}^3,\ z=q_{02}^3,\ t=q_{00}^3\). The additive cube equations imply
\[
  (1-x)(1-t)yz=(1-y)(1-z).
\]
The three entries on every row and column satisfy \(q_0q_2=q_1\). If a prime \(p\nmid6\) divides \(d_{ij}\), the reduced cubed ratio is \(-2\bmod p\) with unit denominator. Two such readings determine the third entry of the band, including its denominator being a unit. Five hits would determine two whole rows and one further reading. Checking the determinant and that reading on the finite templates forces \(p\mid4608\). Thus every good prime occurs at most four times. No unit assumption on the initial nine grid entries is needed. [Theorems **rectangle_relation**, **complete_line**, **four_hits**](../lean/WholeSquareSixShiftGlobal.lean)

Suppose the rank is two. The complements of the masks of two active good primes overlap because \(4+4<9\). The shared cell has a nonzero class annihilated by both prime coordinates. Nonzero linear functionals on a plane with a common nonzero kernel vector have the same kernel. All active good primes therefore occupy the same mask \(S\). Off \(S\), all the classes equal a single value 3 or 6. The product relations propagate the 3-adic information from at least five such entries to all nine, giving \(v_3(d_{ij})=1\). Any nonconstant prime coordinate now distinguishes all the classes, so at most three different classes occur.

The class 6 off \(S\) gives \(q\equiv7\bmod9\). If present, an odd class has the only other 2-digit. The six product laws modulo 9 would then make every short-short corner even. This contradicts the additive determinant modulo 2. Hence all cells off \(S\) have class 3. Every band meets \(S\). The determinant leaves six permutation masks, five pairs of opposite stars, and two masks consisting of the center and three corners. [Theorems **plane_menu**, **exclude_six**, **fixed_three**](../lean/WholeSquareSixShiftGlobal.lean)

For the last reduction, form a bipartite graph on three row and three column indices, with \(S\) as its edges. A cut separating components gives a signed multiplicative identity involving only off-mask entries. A class-3 cubed cross ratio is an elliptic reading at an index \(n\equiv1\bmod3\). At the largest \(|n|\ge16\) with nonzero net multiplicity, the previously proved isolating-prime lemma contradicts the identity. Of the original ten signed indices with \(|n|\le15\), only \(n=-14\) has reading strictly between 0 and 1. Its nonunit denominator likewise detects nonzero multiplicity. Every distinct reading thus has zero net multiplicity in the cut. In particular every component has equal sums of \(+1,-1,+1\) over its row and column vertices. The only possible masks are the main diagonal, the anti-diagonal, or the center together with three short-short corners, omitting \((0,0)\) or \((2,2)\). The center is isolated in all four, giving the arm equality above. [Theorems **old_interval**, **signed_readings**, **cut_arithmetic**, **plane_four**](../lean/WholeSquareSixShiftGlobal.lean)

## Exact common divisor

Let \(P\) be the product of the distinct primes \(p\nmid6\) dividing the center class \(d_{11}\). In rank two, \(P>1\) and these are all the active good primes of the grid. The four off-center arms have odd numerators. Their products show that the center numerator is odd, so \(d_{11}\) is odd. It differs from the odd arm class 3. A nonconstant 2-digit would distinguish those two classes, hence every class is odd.

A band representative is the cubefree part of the product of the three class radicals. The factor 3 occurs three times and cancels. A band with \(k=1\) or \(2\) marked positions has representative \(P^k\). Consequently all nine crossing gcds are \(P\) or \(P^2\), and each of the five crossings on the center row or column equals \(P\). The minimum over the six bands of their largest crossing gcd is exactly \(P\). An absolute bound on the three crossings of some band in rank two is therefore equivalent to an absolute bound on this single radical.

The representative equation gives \(3P\le d_{11}<3b_{11}^3\). The reduced denominator divides the product of two grid roots, hence \(P<b_{11}^3\le Z^6\) for \(Z=g_{22}\). This bounds the radical in terms of the grid height. A uniform bound for \(P\) or \(Z\) on the tied branches remains open. [Theorems **plane_odd**, **line_power**, **exact_crossings**](../lean/WholeSquareSixShiftGlobal.lean)

## What one prime can see

For arbitrarily large \(p\equiv2\bmod3\), the additive integer table
\[
 W_{ij}=p+u_i+v_j,\qquad
 (u_0,u_1,u_2)=(-105,-210,-70),\quad (v_0,v_1,v_2)=(0,126,90)
\]
consists of units and has cube roots for all nine entries at every prescribed precision \(p^n\). The shifted rectangle numerators have valuation exactly one on the center and the three short-short corners other than \((0,0)\), and zero elsewhere. Thus the six product laws and the ninth additive equation at the moving prime allow one arbitrarily large prime to hit every band. This local construction establishes neither the rational class-3 conditions on the arms nor a rational grid. [Theorem **local_diagonal**](../lean/WholeSquareSixShiftGlobal.lean)

## Kernel audit

verification machine used Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The complete source has SHA-256 `259e7c43d33b2d7533fb5975e30b643522cf1b5d99366eb656431f0917f23dc2`. The audit checks all 55 named theorems with `#print axioms`. The union consists of `propext`, `Classical.choice`, and `Quot.sound`. The transcript includes two style warnings about a conditional index witness outside a cut and a tactic sequence. [Kernel transcript](../evidence/WholeSquareSixShiftGlobal.kernel.log)

