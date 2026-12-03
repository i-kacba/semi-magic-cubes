# Inert section digits and the determinant numerator

Let \(D=\det(g)\), \(K=\mathrm{minor}(g)\), \(\Delta\) be the six-gap product, and \(E=\mathrm{afterInert}(g,S)\) with \(S\) eligible. Write \(Z=g_{22}\) and \(N=DK/\gcd(\Delta,DK)\). The determinant budget gives \(4Z^4N<E\) on every sorted primitive integral grid.

## Transfer with the local exceptions

For \(p>3\), \(p\equiv2\bmod3\), and a gap \(H\), its digit is \(v_p(H)\bmod3\). The packet factor \(i_H\) is the product over this support. Put \(I=\prod_H i_H\) over all six packets, and write \(d_p=v_p(I)\). Then
\[
 v_p(N)=(v_p(D)+v_p(K)-v_p(\Delta))_+,\qquad
 v_p(I)\le v_p(\Delta).
\]
The transferred factor has depth \(\min(d_p,v_p(N))\) and divides \(N\). The lost factor \(L\) has depth \((d_p-v_p(N))_+\), with \(I/L\) the transferred factor. The Lean formulas allow any finite set of inert primes, so they also apply to any selected prime support in the six packets.

If the nonunits occupy a partial matching, every gap depth enters **both** determinants. Thus \(v_p(N)\ge v_p(\Delta)\ge d_p\), and the digits also divide \(K\). This includes nine units and also isolated nonunits. Every prime of \(L\) must divide two roots on a common row or column. The existing support classification then limits it to a whole line, a pair on a line with a possible isolated cell, the four arms, a nonunit rectangle, or two parallel lines. The exact formula allows partial transfer on those supports. [Isolated credit](../lean/WholeSquareIsolatedNonunits.lean) · [Support classification](../lean/WholeSquareInertDoubleLineSupport.lean)

There is actual local loss of a nonzero digit. At \(p=5\), use the cube values
\[
  5^3(1,6,8)_i+(0,5^3,1)_j.
\]
There are two nonunit columns. The three vertical gaps have depths \(4,3,3\), and the three horizontal depths are \(3,0,0\). The six-gap depth is \(13\) and both determinants have depth \(3\), so the single digit has depth \(1\) and \(N\) has depth zero. The roots exist over \(\mathbb Z_5\) by lifting the units after extracting the column scale. Lean checks the cube congruences modulo \(5^5\), the digit and the determinant depths. This is a local loss example.

## What the actual upper estimates can close

Since \(E\) avoids the inert support, \(EI\mid\Delta\), including at exceptional primes. Thus the exact transfer gives \(4Z^4 I^2<\Delta L\). Suppose every pair on the first axis has product at least \(A\), and every pair on the other has product at least \(B\). Each packet occurs twice in the product of the three pair products on its axis. Consequently \((AB)^3\le I^2\), and an independent bound \(E\le U\) would give
\[
 16Z^8(AB)^3 < U^2L^2 .
\]
If only a factor \(E_0\le U_0\) is controlled, the remaining factor must satisfy \(4Z^4 I < U_0(E/E_0)L\). Keeping any additional lower bound on \(N/(I/L)\) strengthens the left side by that factor.

For pair lower exponents \(\theta_v,\theta_h\), loss bound \(L\ll Z^\ell\), and upper exponent \(u\) for the full \(E\), the comparison gives a cutoff when \(u<4+\tfrac32(\theta_v+\theta_h)-\ell\). At the necessary elliptic thresholds even perfect transfer gives only \(4+2/27\) for the spectral test, and \(4+8\rho/1161\) for mixed absorption. The unconditional full-gap upper estimate has exponent \(18\). If the marked support is entirely isolated, \(I\mid K\) gives the separate extreme ceiling \((AB)^3<Z^4\). It would exclude growth with \(\theta_v+\theta_h>4/3\), far above the two absorption thresholds. Removing the inert digits before using that upper bound adds a second copy of their exponent, which still leaves a strict gap. The split estimates apply to their stipulated pieces. The cubic centered estimate and the subquartic unit-band estimate close the corresponding branches if their support covers enough of \(E\). Neither of their support hypotheses follows from the two large packet minima. [Support split](../lean/WholeSquareCofactorContentSplit.lean) · [Centered phase](../lean/WholeSquareCofactorStepPhase.lean) · [Unit bands](../lean/WholeSquareCofactorCenterMaskBudget.lean)

The geometry statement has one implication relevant here. Large inert packets force the corresponding absorption tests to fail, even before adding slope denominators. A failed absorption test can instead come from slope denominators, signs or other twists, so the current estimates therefore leave both \(I\) and the part of \(I\) dividing \(N\) uncontrolled on the failure branch. [Six layout budgets](WholeSquareAllAxisSecantBudget.md)

## A profile passing the two calculations

Use logarithmic exponents relative to \(Z\), dropping fixed multiplicative constants. All nine roots and their ordinary steps have exponent \(1\), and all six cube gaps have exponent \(3\). This is the separated comparable real chamber. Place six double-line contributions at distinct inert primes, one for each choice of unit column and unit row. Give each a nonunit depth of size \(Z^{1/8}\) in multiplicative terms. Its four deep gaps have exponent \(3/8\) each. The two determinants have exponent \(2/8\) each at that prime. It leaves no cube-free digit because the four gap depths are multiples of three.

These six local patterns have a simple construction. Use cube offsets \(t^3(1,8,27)_i+(0,t^3,1)_j\) with \(t=p^s\). The first two root columns are \(t a,t b\), and the last is \(1+t^3 w\). The leading terms of \(D\) and \(K\) are the same \(t^2\det[a,b,1]\). Lean checks the polynomial factorization and unit leading residues at six distinct inert primes, so row and column permutations supply the six positions separately.

Put a private inert unit digit of exponent \(1/20\) on each gap. At that prime only that gap collides and both determinants receive the gap depth. To obtain unit local phases away from finitely many primes, duplicate the lower row of the fixed integer strip and shift its cube values by the marked prime power. The first-order row vector is proportional to the inverse squares of its three roots. Lean verifies both nonzero leading determinant coefficients on the supplied strip. The six pairs have exponent \(1/10\), exceeding both elliptic thresholds even at \(\rho=1\). Their total exponent \(3/10\) all transfers. The full inert depth on each gap has exponent \(31/20\). Its contribution to each ordinary step there has exponent \(4/5\).

On each gap put exponent \(3/5\) on split primes with three distinct phases. Allocate \(1/5\) to each of the three possible ordinary edges. Put exponent \(17/20\) on split primes with no ordinary agreement and two equal nontrivial phases, with exactly one colliding gap. The same strip gives the two split templates. Choose the root phases in the shifted row to be either the three distinct phases or two equal nontrivial phases and the other nontrivial phase. The determinant polynomials in a primitive cube root of unity are both nonzero, as checked at 43. Only finitely many split primes divide their norms, and Hensel then supplies the two templates at every other good split prime. There are no eligible two-agreement or dense common-residue contributions among these split factors. Thus each ordinary step has exponent \(4/5+1/5=1\), and each gap has exponent \(31/20+3/5+17/20=3\). The removed and retained exponents are
\[
 \log_Z G=33/10,\qquad
 \log_Z R=6,\qquad
 \log_Z N=17/10,\qquad
 \log_Z E=87/10 .
\]
The determinant exponents \(3,2\) use \(9/5\) on the specified inert places in each, with the respective \(6/5\) and \(1/5\) budgets off the gap support. Then \(E\) has room above \(4Z^4N\), below the full-gap upper bound and within the width and step constraints. The common gap content has exponent zero.

The selected split upper bounds also leave room. On each axis the three-distinct piece has exponent \(9/5\), and the no-agreement piece has \(51/20\). They lie below the existing exponent \(9\) for the ordinary-step carrier, \(6\) for the norm carrier and \(15\) for the joint transverse norm bound. The cleaned row secant has degree six, and the known inert overlaps with \(DK\) cost at most \(18/5\), leaving \(12/5\) for its selected piece. The equal-phase cross minors can use disjoint assignments on the two axes. Each marked cross minor pays \(8/8+2/20\) for the double lines and private inert digits, then \(17/20\) for the repeated phase, below degree two. The numerical certificate includes these allowances. [Phase size estimates](../lean/WholeSquareSplitPhaseHeight.lean) · [Joint transverse norm](../lean/WholeSquareTransverseNorm.lean) · [Cleaned secants](../lean/WholeSquareRowProductCredit.lean) · [Repeated phases](../lean/WholeSquareRepeatedPhase.lean) The arithmetic comparison therefore leaves this exponent profile even when all marked digits transfer. It is a feasibility profile for the stated inequalities and prime patterns. The exact degrees of the nine ordinary minors exclude this allocation, which supplies exponent 15 to their product where 18 is required. [Rectangle degree balances](WholeSquareRectangleCofactorCover.md)
