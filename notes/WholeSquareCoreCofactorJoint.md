# Common cancellation between opposite cores and the after-inert cofactor

Write \(g_{ij}=d_i e_j c_{ij}\), with row content \(d_i\), column content \(e_j\), and core \(c_{ij}\). Put \(D=\operatorname{lcm}_i d_i\), \(H=\operatorname{lcm}_j e_j\), \(L=DH\), and \(F=(\prod_i d_i)(\prod_j e_j)/L\). By primitivity at least one content on each axis has valuation zero at each prime, so \(F\) is the product of the six pairwise content gcds.

Let \(N_{ij}\) be the positive cubic defect of the core rectangle omitting row \(i\) and column \(j\). It is the product of the normalized row gap times the cube of the omitted row's private excess and the analogous column expression. Hence \(N_{ij}N_{kl}=N_{il}N_{kj}\). In particular the other pair in the complementary two-by-two subtable gives the same product \(N_{00}N_{11}=N_{01}N_{10}\). The individual minors can carry different factors.

## Exact residual

Set \(N=N_{00}N_{11}N_{22}\). Scaling these three choices of omitted row and column back to raw roots gives the six axial cube gaps in pairs. Each line content occurs twice, giving \(\Delta=(LF)^6N\).

The root determinant is \(LF\det c\). Each ordinary cofactor of \(g\) contains the contents of the two remaining rows and columns. The mixed minor \(K\) is the sum of those signed cofactors, so \(K=F K_0\), where
\[
  K_0=\sum_{i,j}\frac D{d_i}\frac H{e_j}\operatorname{cof}(c)_{ij}.
\]
Thus \(\det g\cdot K=LF^2 A\) for \(A=\det(c)K_0\). Write \(P\) for the projection retaining primes congruent to \(0\) or \(1\bmod 3\) outside the eligible set, and \(\rho(a,b)=a/\gcd(a,b)\) for positive \(a\). The common factor of the unprojected dividend and divisor is \(LF^2\), giving
\[
  E=\rho\!\left(P(L^5F^4N),A\right).
\]

For \(U=d_2e_2\), \(S_*=S_rS_c\) and \(\Lambda=\lambda_{01}\mu_{01}\), the opposite carrier is \(X=U^3\Lambda=S_*^3N_{22}\), with \(S_*\mid U\mid L\). Since \(\rho(\rho(P(XY),A),X)=\rho(P(Y),A)\) for positive \(X,Y\), the exact quotient after taking out the overlap with this carrier is
\[
  R_X=\rho(E,X)
      =\rho\!\left(P\!\left(L^2 F^4 (L/S_*)^3 N_{00}N_{11}\right),A\right).
\]
Removing only the overlap with \(U^3\) gives
\[
  R_U=\rho(E,U^3)
      =\rho\!\left(P\!\left(L^2 F^4 (L/U)^3 N\right),A\right)
      >4Zc_{22}^3.
\]
The lower bound follows from \(E>4Z^4\), \(E\le U^3R_U\), and \(Z=Uc_{22}\).

The exact cubic-cap condition is
\[
  E\le MZ^3 \quad\Longleftrightarrow\quad
  \Lambda R_X\le M c_{22}^3\,\rho(X,E).
\]
The quartic floor also gives \(4Zc_{22}^3\rho(X,E)<\Lambda R_X\). The factor \(\rho(X,E)\) accounts for powers of the opposite carrier absent from the actual cofactor. A global bound requires joint control of the gcd with the weighted \(A\) and the unused carrier, or other information implying this inequality. The identity of opposite products supplies no second independent bound on that gcd.

## Local test for shared and private content

Take \(p=7\) and any \(m\ge1\). In \(\mathbb Z_p\) use the bottom root row \(3p^{3m}(1,p,-1-p)\). Let \(h_j\) be its cubic increments from the first column and prescribe the other two rows of cube values by \(p^{3m}+h_j\) and \(1+h_j\). After extracting \(p^m\) in the top row, Hensel at the unit root 1 gives all six remaining roots. Every horizontal gap has depth \(9m\), since the three normalized bottom cubes are distinct modulo 7. The three vertical gaps, in the order \(01,02,12\), have depths \(0,3m,0\). The row contents have depths \(m,0,3m\), and each column has a unit. Consequently all six normalized gap quotients are units. The shared content at row 2 has depth \(m\), its private excess has depth \(2m\), and \(N_{2j}\) has depth \(6m\) for each \(j\). All \(N_{ij}\) for \(i=0,1\) are units, including both complementary pairs.

For a normalized cubic perturbation \(u\in p\mathbb Z_p\), the Hensel root is \(1+u/3\) modulo \(p^{2v_p(u)}\). Thus the vectors of adjacent root differences in rows 0 and 1 are proportional to the vector of adjacent cubic gaps, up to errors divisible by \(p^{13m}\) and \(p^{18m}\), respectively. The bottom difference vector is also proportional over \(\mathbb Q_p\) to that cubic gap vector. For a triple \(a+b+c=0\) the quadratic factor \(a^2+ab+b^2\) of each cubic difference is the same for all pairs. The bottom root differences have depth \(3m\), the top have depth \(7m\), and the middle have depth \(9m\). Every two-row area of the two adjacent difference columns therefore has depth at least \(16m\). Their sum gives \(K\), and their linear combination with the first column gives \(\det g\). Hence \(v_p(\det g\cdot K)\ge32m\), while \(v_p(\Delta)=30m\). Even with the eligible set empty, \(p\) contributes nothing to the cofactor.

The Lean certificate for \(m=1\) uses the fourth-order binomial polynomial for \((1+27t)^{1/3}\) and verifies the nine cube congruences modulo \(7^{31}\), the exact depths of the shared and private contents, the units in both complementary pairs, and the determinant and gap divisibilities. The model over \(\mathbb Z_7\) supplies all nine cube roots at one prime. Combining its conditions with real ordering and all local conditions on a single rational grid remains open.
