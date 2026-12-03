# Split primes in the denominator of a doubled positive mark

Let \(D=d m^3=Y^3-X^3\), where \(d,m,X,Y\) are positive integers, \(d\) is cube-free and \(X<Y\). Put \(g=\gcd(X,Y)\), \(x=X/g\) and \(y=Y/g\). The coordinates \(X/m,Y/m\) on \(C_d\) both have reduced denominator \(\gamma=m/g\). Suppose their marked point is \(2Q\) for \(Q\in C_d(\mathbb Q)\). There is an integer \(B>1\) such that
\[
 B\mid \gamma,\qquad B^3\mid x^2+xy+y^2,\qquad y\le48 B^2,\qquad
 p\mid B,\ p\text{ prime}\ \Longrightarrow\ p\equiv1\pmod3.
\]
In particular a prime \(p\ge7\) divides both reduced coordinate denominators. On an ordered grid the exceptional middle relation \(P_0+2P_2=2P_1\) forces this condition on the smallest mark and hence on the common denominator of its strip. The same test applies separately on each strip where the relation occurs. [Actual marked points and strip theorem](../lean/WholeSquareAxialDoubleSplit.lean) · [Equality of the two coordinate denominators](../lean/WholeSquareAxialDenominatorHeight.lean)

## Proof

Choose a primitive integral pair \([a:b]\) representing the two Fermat coordinates of \(Q\). Set \(F(a,b)=a(a^3-2b^3)\). The actual duplication law gives \(F(b,a)=kx\) and \(F(a,b)=ky\) with \(k\ne0\) and \(k\mid3\). To see the proportionality is integral, apply a Bézout identity for the coprime pair \(x,y\) to the projective proportionality from the group law. Two polynomial identities then give
\[
 k(y-x)=(a-b)(a+b)^3,\qquad
 k^2(x^2+xy+y^2)=(a^2+ab+b^2)L^3,\quad L=a^2-ab+b^2.
\]
Here \(L>3\). Otherwise \(3a^2,3b^2\le4L\) gives \(|a|,|b|\le2\). The finite list contains no two distinct duplication coordinates with positive product and \(L\le3\). [Duplication forms and their common divisor](../lean/WholeSquareAxialSecantHeight.lean) · [Rational group law](../lean/WholeSquareAxialHeightBridge.lean)

A zero of the primitive norm \(L\) modulo an inert prime \(p\equiv2\bmod3\) would force \(p\mid a,b\). A zero modulo 9 would force \(3\mid a,b\), by the norm residue table modulo 9. Both contradict primitivity. Take \(B=L/3\) if \(3\mid L\) and \(B=L\) otherwise. Then \(B>1\), \(B\) has only split prime divisors and \(\gcd(B,k)=1\). The norm identity gives \(B^3\mid x^2+xy+y^2\). Multiplying by \(y-x\) gives \(B^3\mid d\gamma^3\), hence \(B\mid\gamma\) since \(d\) is cube-free. Finally \(|k|y\le3\max(|a|,|b|)^4\) and \(3\max(|a|,|b|)^2\le4L\le12B\), giving the stated height bound. [Inert norm](../lean/WholeSquareBlackboard.lean) · [Cube-free division](../lean/WholeSquareIntegralTwistContent.lean)

The least possible prime is attained. On \(C_9\) the group law gives \(2(-2,1)=(17/7,20/7)\). The integer pair has \(20^3-17^3=9\cdot7^3\) and \(17^2+17\cdot20+20^2=3\cdot7^3\). The doubling criterion at a single gap therefore allows positive marks.

For two doubled physical pairs sharing a root \(u\), let \(v,w\) be the other roots and \(B,C\) the corresponding split factors. Each norm divisibility survives multiplication of its pair by its original gcd. Subtracting the two physical norms yields
\[
 \gcd(B,C)^3\mid (w-v)(u+v+w).
\]
The size of the split factors on rational grids remains open. The result gives no absolute height bound for a strip with a double, or for grids without the middle relation. [Kernel transcript](../evidence/WholeSquareAxialDoubleSplit.kernel.log)
