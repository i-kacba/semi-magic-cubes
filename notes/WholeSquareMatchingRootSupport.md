# Prime support of a physical matching of rectangle classes

For a primitive positive nine-root grid, the least possible largest squarefree mark on a matching is the minimum over the three physical rows and three physical columns of the maximum of the three costs in (2) below. A uniform bound for this number is equivalent to finiteness of primitive full grids, by the three-mark matching theorem. The criterion uses ordinary roots and axial gaps and permits a separate direction on each edge. Whether it is uniformly bounded on global nine-root lifts remains open. [Three-mark theorem](WholeSquareStrictSquareMarks.md) · [Lean](../lean/WholeSquareMatchingRootSupport.lean) · [Pinned kernel replay](../evidence/WholeSquareMatchingRootSupport.kernel.log)

There is an obstruction even one root short of the target. For every bound and every finite list of local nine-root tests, there are positive additive tables with **exactly eight rational cube roots** that pass the tests and exceed the bound on **all eighteen** marks. The two positive axial Vandermondes can simultaneously be sixth powers at the primes forcing this escape. On the rational additive base all eighteen can escape with both individual global axial square classes prescribed. The eight-root construction controls those classes locally.

## The exact minimum

Let the physical cube values be \(A_{ij}=x_{ij}^3=A_{00}+s_i+t_j\), with \(s_0=t_0=0\). Index cyclically modulo three. The native even permutation \(c=r+i\) and odd permutation \(c=-r+j\) meet in the cell with row \(i-j\) and column \(-i-j\). Every permutation of the three score indices is \(j=i+a\) or \(j=-i+a\). Fixing the former gives a physical row and fixing the latter gives a physical column. In either case the three common cells exhaust the line.

For a physical cell \((i,j)\), use the complementary row pair \(u=i+1,v=i+2\) and column pair \(w=j+1,z=j+2\). Put \(V_i=s_v-s_u\), \(H_j=t_z-t_w\), \(b=x_{uw}x_{vz}\), \(c=x_{uz}x_{vw}\). The corresponding scores are \(x_{ij}b,x_{ij}c\). Expanding the determinant gives \(c^3-b^3=V_iH_j\). Hence for \(f(x)=x(1-x^3)\) the two marks in \(\mathbb Q^\times/\mathbb Q^{\times2}\) are
\[
 [f(b/c)]=[V_iH_j\,x_{uw}x_{vz}],\qquad
 [f(c/b)]=[-V_iH_j\,x_{uz}x_{vw}].                                      \tag{1}
\]
The product of one horizontal and one vertical gap in each expression matters. Along either one of their collision divisors at a generic point, the other gap and all ordinary roots are units. The corresponding factor has order one. Adjoining cube roots of these units is étale there in characteristic zero and preserves this order. A common rescaling of the roots multiplies the displayed representatives by an eighth power.

Clear denominators and set \(g=\gcd(b,c)\), \(B=b/g,\ C=c/g,\ K=|V_iH_j|/g^3=|C^3-B^3|\). The three positive integers \(B,C,K\) are pairwise coprime. Writing \(\operatorname{sf}\) for the positive squarefree part, the two absolute representatives are \(\operatorname{sf}(K)\operatorname{sf}(B)\) and \(\operatorname{sf}(K)\operatorname{sf}(C)\). Their gcd is exactly \(\operatorname{sf}(K)\). The cost of the cell is
\[
 m_{ij}=\operatorname{sf}(K)\min\{\operatorname{sf}(B),\operatorname{sf}(C)\}.
                                                                            \tag{2}
\]
For a line \(L\) the minimum over its eight directional choices is \(\max_{(i,j)\in L}m_{ij}\), since each edge can achieve its own minimum. Signs contribute at most two choices to any finite menu.

The same labels make sense before a rational nine-root lift exists. Form the two products of **cube values** in the complementary rectangle and reduce their ratio to \(P/Q\) in lowest positive terms. Over any field carrying the nine roots, \(P/Q=(b/c)^3\). The identity \(f(x)=x^3(1-x^3)/x^2\) descends the marks to the rational classes \([P(Q-P)]\) and \([Q(P-Q)]\). The common absolute squarefree divisor is \(\operatorname{sf}(|Q-P|)\). With global roots \(P=B^3,\ Q=C^3\), giving precisely (2).

## Quantifiers over primes

A family of primitive full grids is finite if and only if one **finite set of primes** \(S\) works for the whole family. Each grid must have a physical line whose three complementary rectangles satisfy both conditions below.

1. Outside \(S\), each valuation of \(K\) is even.
2. Either every prime of odd valuation in \(B\) belongs to \(S\), or every prime of odd valuation in \(C\) belongs to \(S\).

Indeed the allowed squarefree parts are products of subsets of \(S\). Conversely, a bound gives a finite union of prime supports. Finiteness of grids implies such a bound directly. For the other implication, choose the successful matching, its directions and its three signed representatives from finite menus, and apply the matching theorem. On the projective score variety the matching theorem first gives finitely many ratio triples. A fixed triple can still have an infinite diagonal cubic fibre. Finiteness of primitive full grids uses the rational nine-root lift. The criterion applies to a fixed-\(D\) subfamily as well.

In ordinary root valuations let \(\tau_k=v_p(x_{uk}/x_{vk})\) across the complementary row pair. Then \(v_p(B)=(\tau_w-\tau_z)^+\) and \(v_p(C)=(\tau_z-\tau_w)^+\), where \(a^+=\max(a,0)\). The forced parity is
\[
 v_p(K)\equiv v_p(V_i)+v_p(H_j)+\min(v_p(b),v_p(c))\pmod2 .
\]
Thus an edge fails precisely when there is one prime outside \(S\) with odd forced parity, or a pair outside \(S\) with respectively positive and negative odd values of \(\tau_w-\tau_z\). Both witnesses concern a fixed direction across all primes. A grid fails exactly when its failed edges meet all six lines.

## Two different obstructions at fixed global square class on the base

**One prime can meet every line.** At unit roots the common parity of the two marks is \(v_p(V_i)+v_p(H_j)\) modulo two. If both triples of bits are nonconstant then no row or column is all zero. Fix any positive squarefree \(D\) and a prime \(p>3\) outside \(D\). In the additive chart \(1+U r_i+V s_j\), \(r=(0,\alpha,1), s=(0,\beta,1)\), put \(F(x)=x(1-x)\) and take
\[
 \alpha=\frac{p}{p+1},\quad \beta=\frac{2p}{2p+1},\quad
 U=F(\alpha)h^2,\quad V=D F(\beta)j^2,\quad v_p(h)=v_p(j)=1 .
\]
The two positive axial Vandermondes have global classes \(1,D\). Their three gaps on either axis have orders \(4,3,3\) up to ordering. Every cube value is near 1 and has a unit cube root over \(\mathbb Q_p\). Positive \(h,j\) may avoid the finitely many cell collisions. Replacing \(p\) by a squarefree product in \(\alpha,\beta\) imposes this at arbitrarily many prescribed primes \(>3\) outside \(D\). [Signed chart](WholeSquareVandermondeCover.md)

**All eighteen marks can escape with both individual global axis classes prescribed.** Fix positive \(d,D\), and take two coprime squarefree products \(M_1,M_2\) of primes away from \(6dD\) (and their denominators if needed). In the same chart use \(\alpha=M_1/(M_1+M_2),\ \beta=1/3,\ U=dF(\alpha)h^2,\ V=DdF(\beta)j^2\). The individual axis classes at the rational root pivot 1 are \(d,Dd\). At \(p\mid M_1\) only \(\alpha\) has order one among \(\alpha,1-\alpha\); at \(p\mid M_2\) only \(1-\alpha\) does. In either case \(U\) has odd order. Thus of the three vertical gaps \(U\alpha,U,U(1-\alpha)\), the first is even throughout the first set and the last is even throughout the second. The other depths are odd. All horizontal gap depths are even. Take \(h,j\) sufficiently divisible for unit local roots at these and any additional test primes. Every mark is divisible in its absolute squarefree representative by \(M_1\) or \(M_2\). Both products can be arbitrarily large. The two positive scales may avoid cell coincidences and score ties for these fixed shapes. The nonconstant cell values are distinct affine linear factors in \(U,V\), so the permutation products are distinct polynomials. At unit roots, if a prime is unramified in \(D\), the numbers \(r,s\) of odd vertical and horizontal gaps have the same parity. It hits \(3r+3s-2rs\) cells, which is exactly one of \(0,4,6\). Thus one such prime can force at most twelve of the eighteen marks. Two can force all eighteen. [Kernel count and split gaps](../lean/WholeSquareMatchingRootSupport.lean)

**Two primes can force contrary directions with all six gaps units.** Choose distinct \(p,q\equiv5\bmod12\), arbitrarily large, and form
\[
 A_{ij}=Y+i+t^2j\quad(0\le i,j\le2).
\]
Choose \(t^2\equiv-1\bmod p^4,\ t^2\equiv1\bmod q^4\) and \(Y\equiv p^3\bmod p^4,\ Y\equiv -2+q^3\bmod q^4\). Hensel and CRT give positive \(t,Y\). The axes have Vandermondes \(2,2t^6\), so \(\Delta=4t^6\) is a square globally. One can even require the physical pivot \(A_{01}=s^6\) by choosing \(s^6\equiv-1+p^3\bmod p^4\) and \(s^6\equiv-1+q^3\bmod q^4\) and setting \(Y=s^6-t^2\). At these primes \(-1\) is a sixth power and its unit roots are simple. A square pivot root preserves the individual axial square classes under normalization. The congruence classes leave a Zariski-dense choice of \(t,s\), so one may avoid coincidences and score ties. For example, the six score products cubed are distinct in the polynomial chart at \(t=3,Y=10\).

Each unit is a cube at \(p,q\). The three cube values on the main diagonal at \(p\), respectively the antidiagonal at \(q\), have order three. The others are units. All axial gaps and all \(K\)'s are units at both places. At \(p\) every even-source direction works and the odd-source direction works only for even permutation index zero. At \(q\) every odd-source direction works and the even-source direction works only for odd permutation index two. For both primes at once the eligible edges comprise one star at each of these two indices. Any matching would send both remaining even indices to the same odd index. This model allows every matching at each prime separately. It precludes every matching once each edge must keep its direction.

## Eight rational roots with arbitrarily large marks

Let \(T\) be a nonempty finite set of primes away from \(6\cdot728\). A further finite set of places may be prescribed for local solubility of the ninth root. Use two new rational points \((d,e),(h,i)\) on \(e^3-d^3=i^3-h^3=728=9^3-1\). Write \(D_1=d^3-1,\ D_2=h^3-1\). On the second difference cubic choose \((c,f)\) with \(f^3-c^3=D_1\) and set \(t=c^3-1\). The additive table of cube values is
\[
 \begin{pmatrix}
 1 & 9^3 & c^3\\ d^3 & e^3 & f^3\\ h^3 & i^3 & 1+t+D_2
 \end{pmatrix}.
\]
Thus the vertical gaps are \(D_1,D_2,D_2-D_1\), and the horizontal gaps are \(H=728,t,t-H\).

We use the following elementary approximation on each difference cubic \(b^3-a^3=L>0\). Take its elliptic origin at infinity and a rational positive pair \(P_0=(a_0,b_0)\), which has infinite order. In the neighbourhood of \(P_0\), \(a^3-a_0^3\) has a simple zero because \(a\) is a local coordinate at the point and \(3a_0^2\ne0\). The coordinate assertion follows from \(3b_0^2\ne0\). At each prescribed prime evaluate this function at \(P_0+\exp(z)\) in a sufficiently small formal logarithm chart. Its leading term is \(c_p z,\ c_p\ne0\). Choose a common nonzero multiple \(Q\) of \(P_0\) deep in these identity neighbourhoods, using compactness and their finite index. For integers \(m\ne0\), the order at \(P_0+[m]Q\) is \(e_p+v_p(m)\). Its first unit is a fixed unit times \(m/p^{v_p(m)}\bmod p\). Shrinking the neighbourhood first makes the higher terms strictly smaller throughout. The CRT therefore prescribes any sufficiently large depths and any nonzero first residues independently at finitely many primes. This is local analysis on a smooth elliptic curve over \(\mathbb Q_p\), including primes of bad reduction. Each surviving arithmetic progression of multiples remains dense in the single real elliptic circle. Hence there are infinitely many candidates meeting the choices in any open real arc. [Infinite order and connected real locus](single_gap_limits.md) · [Elliptic formal groups, Chapter IV](https://doi.org/10.1007/978-0-387-09494-6)

Apply this first near \((1,9)\) for both new rows and then near \((1,d)\) for the third column.

* **One common escaping divisor.** At each \(p\in T\), give \(D_1,D_2\) the same large odd depth and first residues \(u,2u\), respectively. Their difference has the same depth. Give \(t\) large even depth, so \(H,t-H\) are units. All roots at \(p\) are units, since the extra coordinate \(1+t+D_2\) is near 1. The three vertical gaps are odd and all horizontal gaps even. Therefore \(\prod_{p\in T}p\) divides every one of the eighteen absolute squarefree representatives. In this version \(\Delta\) has odd order at these primes.
* **Locally sixth-power Vandermondes.** Partition \(T=T_1\sqcup T_2\) into two nonempty parts. At \(p\in T_1\) give \(D_1,D_2\) large depths \(n,n+3\), with \(n\) odd. At \(p\in T_2\) interchange these depths. The difference has depth \(n\). Give \(t\) sufficiently large depth divisible by six. The valuation of the vertical product is \(3n+3\) and the horizontal product has valuation \(v_p(t)\). Both are divisible by six. Writing \(u,v\) for the leading residues of the shallower and deeper gaps, the vertical leading residue is \(-u^2v\) at \(T_1\), \(+u^2v\) at \(T_2\). Choose \(v=\mp u^{-2}\) respectively to make it 1. The horizontal leading residue is \(-H^2\) times that of \(t\), and choosing the latter as \(-H^{-2}\) makes it 1. Since \(p\nmid6\), Hensel gives two local sixth powers. Each vertical gap is odd throughout at least one of \(T_1,T_2\). The horizontal gaps have even depth throughout. Every absolute representative is divisible by one entire part-product. Both part-products can exceed any prescribed bound. The global square class of \(\Delta\) in this construction is unrestricted.

Choose the rows with \(1<d<h\) and the column with \(c>9\). The connected real circle permits small open intervals for \(d,h,c\), successively, avoiding equal values and score ties. More explicitly, on the three-parameter additive chart with fixed \(1,H\) the products for different permutations are distinct polynomials because their nonconstant row-labelled affine factors distinguish the selected columns. One may choose a real open box off the finitely many equalities before imposing the local conditions. At additional test primes choose \(D_1,D_2,t\) sufficiently close to zero to make \(1+t+D_2\) a local cube, including at 3. Once \(d,h\) are fixed there are only finitely many possible \(c\) yielding a rational ninth cube. Indeed a completed third column puts \(t\) on the fixed genus-two shift quotient \(y^3=(t+1)(t+d^3)(t+h^3)^2\). Faltings gives a finite set and \(c\mapsto c^3-1\) is injective. Deleting these finitely many \(c\)'s leaves infinitely many ordered positive tables with exactly eight rational roots. Scaling all cube values by a common rational cube clears denominators without changing any label and preserves local sixth-power classes of axial Vandermondes when the scale on roots is a square. One can choose a square common denominator. [Shift curve and finiteness bridge](../lean/WholeSquareShiftFinitenessBridge.lean) · [Faltings](https://doi.org/10.1007/BF01388432)

## Arithmetic certificate and proof status

For a concrete ordered table use the top-left root rectangle \((1,9;10,12)\) and
\[
 (h,i)=\frac{(384234031,389010439)}{14329251},\qquad
 (c,f)=\frac{(994003001,1002994001)}{29970030}.
\]
After scaling the roots by \(143149360782510\), the missing cube value is
\[
 Z=163575115673822232681040437575006616515312060713.
\]
At 61 all eight roots are units and \(Z\equiv28^3\bmod61\) is a simple unit cube. In the scaled table the gaps from the third row to the first and second rows are \(2809,2074\bmod61^2\), and the corresponding column gaps are \(2283,183\bmod61^2\). Exactly one gap on each axis has odd order, so 61 obstructs all six matchings. Modulo 97 the entry \(Z\) is 2, outside the image of cubing. This proves it has no rational cube root.

The Lean module checks (1), the six physical lines, the coprime support split and cost, the finite-prime reduction with the finite-matching theorem as input, the two-prime incompatibility, and the scaled example including impossibility over \(\mathbb Q\). It also checks the arithmetic of simultaneous odd depths, the staggered valuation and a conditional composition of the eight-root family from one-curve approximation and the fixed-shift theorem. The formal-logarithm approximation, Mordell–Lang and Faltings are used in the written argument. The global nine-root bound and finiteness at fixed \(D\) on the general strict chamber remain open. The matching criterion is an intermediate research result.
