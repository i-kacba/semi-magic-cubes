# The reduced numerator from the three ordinary steps in each gap

Let \(g\) be a sorted positive integral root array satisfying the additive cube equations and having nine distinct entries. Write \(Z=g_{22}\), \(\Delta\) for the product of the six axial cube gaps, \(J\) for the product of the eighteen ordinary root differences, \(K\) for the mixed minor and \(D=\det(g)\). The quantity controlling height is \(N=N_1\), where \(N_b=\Delta^2/\gcd(\Delta^2,b(KD)^2J)\). The equalities below apply on both axes with arbitrary gap ratios. Only the power saving and its cutoff require primitivity.

## Three ordinary differences for one gap

For each cube gap \(H\), let \(d_j=y_j-x_j\) and \(q_j=x_j^2+x_jy_j+y_j^2\) in its three parallel representations \(H=d_jq_j\). Write \(u=\gcd_j d_j\), \(l=\operatorname{lcm}_j d_j\), and let \(c\) be the lcm of the three pairwise gcds of the \(d_j\). At each prime \(u,c,l\) carry the minimum, median and maximum step exponents. Put \(n=\gcd_j q_j\) and \(s=l/c\). Then \(d_0d_1d_2=ucl\), \(H=nl\), and
\[
 H^2u=d_0d_1d_2\,n^2s,\qquad
 q_0q_1q_2\,n=(n^2s)^2(c/u).
\]
The two identities retain the intermediate step depths even when several primes give different orderings of the three steps. [One-gap and six-gap proofs](../lean/WholeSquareNumeratorNormMedian.lean)

## The actual numerator on both axes

Let \(P=\prod_H n_H,\ F=\prod_H n_H^2s_H,\ U=\prod_H u_H,\ M=\prod_H(c_H/u_H)\), and let \(\mathcal Q\) be the product of all eighteen quadratic norms. Multiplication over the six gaps gives \(\Delta^2U=JF\) and \(\mathcal QP=F^2M\). For any integer \(V\ne0\) put \(G_V=\gcd(F,U(KDV)^2)\). Full reduction of the fraction gives
\[
 N_{V^2}=\frac{N}{\gcd(N,V^2)}=\frac{F}{G_V},
 \qquad (N_{V^2}G_V)^2 M=\mathcal QP .
\]
In particular a prime shared between several gaps contributes with its total multiplicity before the gcd is taken. [Reduced numerator and residual](../lean/WholeSquareNumeratorNormSaving.lean)

## A uniform upper estimate

For a primitive grid the joint norm bound gives \(16ZP^5<27^{10}Z^{60}\). Each of the eighteen norms is at most \(3Z^2\). Taking the fifth power of the displayed norm identity and combining these inequalities yields
\[
 16 (N_{V^2}G_V)^{10} M^5 < 3^{120} Z^{239}.
\]
Thus \(16N^{10}<3^{120}Z^{239}\), an upper exponent \(239/10\). Bounding \(P\) by six separate factors of \(3Z^2\) in the same calculation would give exponent \(24\). The joint primitive bound accounts for this difference. [Joint norm bound](../lean/WholeSquareRootPairSieveNormBudget.lean) · [Uniform inequality](../lean/WholeSquareNumeratorNormCutoff.lean)

For \(V=1\) set \(X=G_1^2 M\). The lower bound \(16Z^8<N\) now implies \(16^{11}X^5<3^{120}Z^{159}\). A uniform estimate \(Z^{32}\le C X\) with an explicit positive integer \(C\) would give \(16^{11}Z<3^{120}C^5\), an integer search ceiling for every primitive grid. Establishing such a lower estimate for \(X\), or an upper exponent below eight for \(N\), remains open. [Cutoff](../lean/WholeSquareNumeratorNormCutoff.lean) · [Kernel audit](../evidence/WholeSquareNumeratorNormCutoff.kernel.log)
