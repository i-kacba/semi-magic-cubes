# Additive grids with four disjoint pairs sharing a root ratio

Take a positive additive grid with nine distinct entries and sort its rows and columns by their offsets. In this slice, four disjoint pairs have a common ratio \(t>1\) of larger cube root to smaller cube root. Set \(T=t^3\). The values in pair \(i\) are \(B_i,TB_i\), and the singleton is \(B_4\). The four identities \(A_{ij}+A_{00}=A_{i0}+A_{0j}\) for \(1\leq i,j\leq2\) are linear in the five \(B_i\). [Additive-grid equivalence](README.md)

## Elimination over the ratio

There are 2,202 oriented matchings compatible with the sorted rows and columns. Enumerate the singleton, then match the smallest unused index with any other unused index. Both orientations are available for incomparable cells. Use the signed maximal minors \(K_i(T)\) of the resulting four-by-five matrix. In every pattern at least one minor, after removing its power of \(T\), has a nonzero constant term of absolute value below 8. The reduced numerator of any rational cube \(T>1\) is at least 8, so the rational root theorem gives rank four at every admissible \(T\). The values \(B_i\) are proportional to \(K_i(T)\).

- Zero entries, identical entries, and incompatible signs eliminate 1,946 patterns. Sign tests use coefficients in \(T-1\) for both individual inequalities and products of two inequalities. All entries and all ordered differences must have the same sign before choosing the sign of the common scale.
- Three-term polynomial identities eliminate 30 patterns. After allowing signed powers of \(T\) as cube factors, the identities require a nonzero rational solution of \(x^3+y^3=z^3\) or \(x^3+y^3=3z^3\).
- In 24 more patterns, two minors have ratio \((T^2+1)/(T+1)\) times a signed power of \(T\). For \(t=a/b\) in lowest terms, this requires \((a^6+b^6)/(a^3+b^3)\) to be a cube. The gcd of numerator and denominator divides 2. For opposite parities, the denominator would be a cube, contrary to Fermat for exponent 3. For odd \(a,b\), the numerator has valuation 1 at 2 and must be twice a cube. Then \((a^2)^3+(b^2)^3=2z^3\) forces \(a=b\).
- For another 32 patterns, the cube conditions on the minors force \(r^2-r+1\) or \(r^2+r+1\) to be a cube for a positive cube \(r\ne1\). Here \(r\) is \(T\) or a ratio of distinct grid values. Compute the class of each of these functions in \(\mathbb Q(T)^*/\mathbb Q(T)^{*3}\) using the valuations of monic polynomial factors and the prime valuations of the leading coefficient. Ignore powers of \(T\), which is known to be a rational cube, and test membership in the span of the classes of \(K_i/K_0\). At any allowable solution the minors and test ratios are nonzero, so a class relation specializes to a relation of rational cube classes. The genus-two calculation excludes \(r^2-r+1\) for \(r\ne0,1\), and applying it to \(-r\) excludes \(r^2+r+1\) for \(r>0\). [Genus-two point calculation](varying_elliptic_exclusion.md)

The 170 patterns left are each described by adjoining cube roots of \(K_i(t^3)/K_0(t^3)\) for \(1\le i\le4\). Compute the valuation vectors of these four functions modulo 3 at the distinct nonzero roots of the minors in the \(T\)-line. If their matrix has rank \(r\) and \(b\) distinct roots have a nonzero vector, the geometric cover of the \(t\)-line has degree \(3^r\) and \(3b\) branch points with inertia order 3. The points over \(T=0,\infty\) are unramified because substitution multiplies the valuations by 3. Over algebraically closed constants the valuation vectors determine the cube classes on the projective line. Riemann–Hurwitz gives geometric genus \(1+3^r(b-1)\), which ranges from 217 to 1,135 in the 170 patterns. Thus a nonconstant rational-parameter family of normalized grids cannot arise in this slice. A constant \(T\) fixes the normalized grid by rank four.

## A family with two varying gap ratios

An excluded genus-190 pattern uses pairs \((0,1),(3,2),(6,5),(7,8)\) in row-major order starting at 0, and singleton 4. Write \(U=T^3-T^2+1\), \(V=T^3-T+1\), \(W=T^3-T^2+T\). The grid normalized at the first cell is

```text
1   T    TU
U   W    TV
V   T³   T⁴
```

The large-to-small gap ratios along the axes are \(T^3+1\) and \((T+1)/T\). The matrix is additive by substitution. At \(T=8\) its entries are positive and distinct, so this shape has a nonempty positive open interval. For a rational cube grid in this family, \(T,U,V,W\) must all be rational cubes. The three nontrivial polynomials in the Kummer cover are \(U,V,W/T=T^2-T+1\). They are squarefree with disjoint roots, giving \(r=3,b=8\).

The cube condition on \(W/T\) gives an elliptic quotient \(y^2+y=x^3-1\) by \(y=T-1\), \(x=\sqrt[3]{W/T}\). The additional equation \(T=t^3\) forces \(T=0\) or \(T=1\) by the genus-two calculation, excluding the entire family for \(T>1\). [Genus-two point calculation](varying_elliptic_exclusion.md)

## Diagonal identities used in the elimination

For \(x^3+y^3=3z^3\), suppose a primitive nonzero integer solution has minimal \(|z|\). Modulo 9 gives \(3\mid z\) and \(x,y\) are units at 3. In the Euclidean ring \(\mathbb Z[\zeta_3]\), the three factors of \(x^3+y^3\) have no shared primes outside \(\lambda=1-\zeta_3\), and \(x+\zeta_3 y\) has valuation 1 at \(\lambda\). Thus \(x+\zeta_3 y=\epsilon\lambda(a+b\zeta_3)^3\) with \(a+b\not\equiv0\pmod3\). Taking norms gives \(x+y=c^3\) for the integer \(c=z/N(a+b\zeta_3)\), with \(3\mid c\). In the expansion \((a+b\zeta_3)^3=A+B\zeta_3\), one has \(B=3ab(a-b)\) and \(3\nmid A\). For the three unit types up to sign, the sum of coefficients of \(\epsilon\lambda(A+B\zeta_3)\) is \(3B,3(A-B),-3A\), respectively. The last two have valuation 1 at 3. Hence \(\pm c^3=9ab(a-b)\). The factors \(a,b,a-b\) are pairwise coprime. Exactly one is divisible by 3, so that one is three times a signed cube and the other two are signed cubes. Their linear relation yields another solution of the diagonal equation with \(0<|z'|\le |c|/3<|z|\).

For \(x^3+y^3=2\), the short model is \(v^2=u^3-1728\) via \((u,v)=(24/(x+y),72(x-y)/(x+y))\). Shift \(u\) by 12 to get the 2-isogeny model with \((a,b)=(36,432)\) and dual \((-72,-432)\). The quartics \(N^2=dR^4+aR^2S^2+(b/d)S^4\), with coprime \(R,S\), compute the two descent images. In the first image only positive classes occur by the real equation, the images contain 3 and \(-3\) respectively, and the only possible classes up to sign divide 6. In the first image, \(d=2\) is impossible modulo 4 for odd \(R\) or modulo 16 for even \(R\). This also excludes 6 by multiplying by 3. In the dual, the same congruences exclude \(d=\pm2\), and \(d=-1\) forces \(3\mid R\) and then odd valuation 3 on the right. Both images have order 2, so the rank is zero by the 2-isogeny rank formula. Group orders 6 and 12 at 5 and 7 bound the torsion order by 6. The 3-division polynomial is \(3u(u^3-6912)\), with no rational 3-torsion point. The only affine rational point is \((12,0)\), giving \(x=y=1\).

## Reproduction

Run from the repository root with Python 3. The enumeration uses exact rational polynomial arithmetic.

```sh
python3 -B varying_gaps_ratio_pairs.py
```

The rational points on the 170 remaining curves still need to be determined.
