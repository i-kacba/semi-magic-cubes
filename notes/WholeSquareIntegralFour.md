# An explicit 3-isogeny rank bound for integral Hesse parameters

Let \(s=S/M\) be the normalized sum of an eligible additive cube grid. For each integer \(s>3\) with \(3\nmid s\), set \(D=s^3-27\) and let \(k\) be the number of rational primes \(\ell\equiv1\bmod3\) dividing \(D\). The rank of the Hesse curve and its discriminant model is at most \(k-1\). This excludes every physical grid in this parameter range with \(k=1\). In particular \(s=4,7,8,11\) are excluded. The rank calculation uses the two explicit descent maps and includes the place over three.

## The isogeny models

The ordered value cubic is the Tate model
\[
E_s:\quad Y(Y+sX+1)=X^3.
\]
Complete the square with \(Y_0=Y+(sX+1)/2\). This gives \(Y_0^2=X^3+(aX+b)^2\) with \(a=s/2,\ b=1/2\). Cohen–Pazuki's dual model uses \(-3\) and coefficient \((27b-4a^3)/9=-D/18\). On the discriminant model \(D_s\) its coordinates are
\[
 x=U+s^2/3,\quad y=V/2,\quad c=(s/2)x-D/18,\qquad
 y^2=x^3-3c^2.
\]
For the integral normalization of the descent theorem one can multiply the abscissae by four and the ordinates by eight. This gives source coefficients \(a'=s,b'=4\), and multiplies both descent functions by a cube. Proposition 2.2 gives \(|\operatorname{im}\alpha|\,|\operatorname{im}\widehat\alpha|=3^{r+1}\) in this rational-kernel case. This uses the same cyclic quotient and discriminant coordinates as the earlier Hesse comparison. [Cohen–Pazuki, Definition 1.3 and Propositions 1.4 and 2.2](https://arxiv.org/abs/0903.4963) · [Hesse comparison](WholeSquareDiscriminantPair.md#two-degree-three-maps)

## Trivial source class and the split-prime classes

The source function is \(Y\), with the exceptional point \((0,0)\) evaluated as \((2b)^{-1}=1\). The other point over \(X=0\) has value \(-1\), also a cube. For nonzero \(X,Y\), at any prime where \(v_\ell(X)<0\) the terms of \(Y+sX+1\) other than \(Y\) have valuation at least \(v_\ell(X)\). If \(v_\ell(Y)\ge v_\ell(X)\), the product on the left has valuation at least \(2v_\ell(X)>3v_\ell(X)\), impossible. So \(Y\) is the unique lowest term and \(2v_\ell(Y)=3v_\ell(X)\). Where \(X\) is integral, \(Y\) is also integral by the same comparison. If \(v_\ell(Y)>0\), the equation gives \(v_\ell(X)>0\), hence \(Y+sX+1\) is a unit and \(v_\ell(Y)=3v_\ell(X)\). Thus \(Y\) is a rational cube by unique factorization.

Put \(K=\mathbb Q(\zeta_3)\), \(\lambda=\sqrt{-3}=1+2\zeta_3\) and \(\delta=y+\lambda c\). This is the conjugate of the dual descent function, with the same image cardinality because \(\delta\overline\delta=x^3\). On the affine rational points \(x\ne0\), since \(x=0\) would give \(y^2=-D^2/108<0\).

At an inert or ramified prime ideal of \(K\), conjugation preserves the valuation, and the norm identity gives \(2v_{\mathfrak p}(\delta)=3v_{\mathfrak p}(x)\). The valuation of \(\delta\) is therefore a multiple of three. This includes the primes over 2 and 3. At a split prime \(\ell\ne3\) outside \(D\), the coefficients \(s/2,-D/18\) are integral. For \(v_\ell(x)<0\), the term \(x^3\) uniquely dominates \(3c^2\), so \(2v_\ell(y)=3v_\ell(x)\) and \(y\) uniquely dominates \(\lambda c\). For integral \(x\), all of \(y,c,\delta\) are integral. If both \(\delta\) and \(\bar\delta\) vanish at the same prime ideal, then \(x,y,c\) vanish there. This is impossible because \(c=(s/2)x-D/18\) and \(\ell\nmid D\). Each valuation of \(\delta\) above this split prime is a multiple of three.

The Eisenstein integers are Euclidean. Thus, writing \(\pi_\ell,\bar\pi_\ell\) for the two prime factors at a split prime of \(D\), the only classes left are
\[
   \zeta_3^j\prod_{\substack{\ell\mid D\\\ell\equiv1\pmod3}}
           (\pi_\ell/\bar\pi_\ell)^{a_\ell},\qquad j,a_\ell\in\{0,1,2\}.
\]
The exponents in each pair are opposite by the norm. The real unit \(-1\) is already a cube.

## The ramified local condition removes the unit choice

Use \(v_3\) on rationals and normalize the valuation of \(K_\lambda\) by \(v_\lambda(\lambda)=1\). Assume \(3\nmid s\), so \(D\) is a unit at three. The discriminant equation gives one of three alternatives \(U=0\), \(v_3(U)\ge0\), or \(v_3(U)=-2n\) for \(n\ge1\). In the first two alternatives \(V\) is integral. In the pole alternative the cubic term \(4U^3\) uniquely dominates the other terms, so \(v_3(V)=-3n\).

If \(U\) is integral, then
\[
 c=(9sU+2s^3+27)/18,\qquad
 \lambda^3\delta=9c-3\lambda(V/2).
\]
Here \(9c\) is a rational 3-adic unit and \(3V/2\) is 3-divisible. If \(U\) has pole depth \(2n\), multiply \(\delta\) by \(3^{3n}\). Its rational coefficient \(3^{3n}V/2\) is a unit and its coefficient of \(\lambda\) has valuation at least \(n\). In both branches a cube multiple of \(\delta\) is a unit with rational residue modulo \(\lambda^2=(3)\).

In \(\mathbb Z_3[\zeta_3]/(\lambda^2)\simeq\mathbb F_3[\lambda]/(\lambda^2)\), every unit cube has constant residue. Multiplying any unit by \(\zeta_3=1-\lambda\) cycles its normalized \(\lambda\)-coefficient through all three possibilities. Consequently at most one \(j\) is allowed for each vector \((a_\ell)\), and \(|\operatorname{im}\widehat\alpha|\le3^k\). With the trivial source image this proves \(r\le k-1\).

## The rational and physical exceptions

At \(s=4\), \(D=37=(7+3\zeta_3)(7+3\zeta_3^2)\). The two factors are coprime since their difference has norm 27. Both factors are 1 modulo \(\lambda^2\), so \(j=0\) in this case. The allowed nontrivial class is attained by \(U=7,V=37\), since
\[
 \lambda^3\delta=(7+3\zeta_3)(7+3\zeta_3^2)^2.
\]
Its conjugate gives the other class. Thus the dual image has exactly three classes and \(r=0\).

The normalized Tate equation of \(D_4\) is \(y^2+4Uy+y=U^3-20U-71\), with Weierstrass discriminant \(37^3\). Each good reduction at 2 and 3 has two affine points and the point at infinity. Prime-to-characteristic torsion injection at these two primes bounds all rational torsion by three. Hence \(D_4(\mathbb Q)\) consists of infinity and \((7,\pm37)\) in the \((U,V)\) chart. The two affine points share an abscissa, and a positive triple would require \(U=-e_2<0\). There is no physical exceptional point, including on a tie.

For any integer \(s>3\) of rank zero, a positive Hesse point would be torsion on the nonidentity component of the real locus, so its order would be even. In the Hesse chart the nonzero rational 2-torsion satisfies \(a=b\) because negation swaps these two coordinates. With \(t=c/a\) the equation is \(t^3-st+2=0\). The rational-root rule leaves \(t=\pm1,\pm2\), of which only \(t=2,\ s=5\) has \(s>3\). The full grid at \(s=5\) is already excluded. Hence \(k=1\) suffices to exclude a grid. Besides 4 and 5 this includes \(7,8,11\), where \(D=2^2\cdot79,\ 5\cdot97,\ 2^3\cdot163\), respectively. A necessary condition on every eligible integral \(s>3\) coprime to three is therefore \(k\ge2\).

For larger \(k\), the remaining split-prime exponent vectors may give a nonzero Mordell–Weil rank. The two physical discriminant points already lie in the tripling image, so their ordinary 3-descent classes are trivial and do not by themselves relate the preimages of the two marks. The full nine-root lift over the resulting score pairs supplies a further rational-point problem. This rank calculation gives neither a bound on the eligible split supports nor an unconditional finiteness statement for all integral parameters.

Lean checks the trivial source descent function, the two model changes and norm, both valuation branches at three for \(s=4\), the ramified residue calculations, the explicit factorization and class of the marked point, the two finite-field counts, and the integer 2-torsion calculation. The \(s=4\) exclusion is assembled in Lean from the rational affine point count. Its rank and torsion-reduction inputs, and the moving-\(s\) extension, are proved above using the cited isogeny theorem. [Lean](../lean/WholeSquareIntegralFour.lean) · [Pinned kernel audit](../evidence/WholeSquareIntegralFour.kernel.log)
