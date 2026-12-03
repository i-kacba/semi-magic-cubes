# Joint 3-isogeny descent of the two parity twists

Let \(a,b,c\) and \(x,y,z\) be the even and odd transversal root products in the physical labels. Write \(A=(a^3,c^3,b^3)\), \(B=(y^3,x^3,z^3)\) in cyclic order. The horizontal and vertical gap products are \(\Pi_H,\Pi_V>0\), with \(\Delta=\Pi_H\Pi_V\). Set \(\rho=\Pi_H/\Pi_V\). The choice of common scaling of the nine roots cancels in \(\rho\). Write \(V_e,V_o\) for the signed Vandermondes with the pivots \(a^3,z^3\), taking the two other entries in physical order \(b^3,c^3\) and \(x^3,y^3\). Use \(K_e=4\Delta V_e,\ K_o=-4\Delta V_o\) and \(h_i=2K_i\). [Parity Mordell construction](../lean/WholeSquareParityMordell.lean) · [Earlier edge formula](../lean/WholeSquareTwistMenuDescent.lean)

## A shared descent class

For one parity choose \(p,q\) as the nonpivot differences, \(J=\pm\Delta\), \(t=s^3-A_0\) at an opposite root score \(s\), and \(C=4pqJ\). The mark on \(E_K:Y^2=X^3+K^2\) has
\[
 X=Cs/t,\qquad Y=C(2pq/t-p-q),\qquad
 m=Y-K=-2Cp(t-q)/t,\qquad m(m+2K)=X^3.
\]
Let \(D_{ij}=B_j-A_i\). The two ratios of marked values are exactly
\[
 \frac{m_e(x)}{m_e(y)}=\frac{D_{00}D_{11}}{D_{01}D_{10}},
 \qquad
 \frac{m_o(c)}{m_o(a)}=\frac{D_{02}D_{10}}{D_{00}D_{12}}.
\]
Every cyclic cross ratio of \(D\) on the right is \(\rho\) times a rational cube. The same computation for the other cyclic choices puts the three values of each parity in one coset of \(\langle[\rho]\rangle\), visiting each class once when \([\rho]\ne1\). If \(b=c\), two rows of \(D\) coincide. If \(x=y\), two columns coincide. In either tie one cross ratio is 1, so \(\rho\) is a rational cube. This gives a necessary condition on every tied grid. It allows arbitrary common cube class of the two axis products. [Checked marked ratios and tie](../lean/WholeSquareParityJointDescent.lean) · [Axes with equal cubic character](WholeSquareTwistCoupling.md)

For \(K\ne0\) the function \(m=Y-K\) has divisor \(3(T)-3(O)\), \(T=(0,K)\). It gives the connecting map \(\alpha_K:E_K(\mathbf Q)\to\mathbf Q^\times/\mathbf Q^{\times 3}\) for the dual of the isogeny with kernel \(\langle T\rangle\), up to a common inversion convention. Its kernel is the image of the dual isogeny \(\widehat\phi_K:E'_K\to E_K\), \(E'_K:Y^2=X^3-27K^2\). The class of rational torsion at \(\pm T\) generates \(\langle[h]\rangle\). Thus the two oriented differences of marked points have connecting class \([\rho]\). When both twists are nonsingular, the pair of differences lifts rationally under
\[
 (E'_e\times E'_o)/\operatorname{diag}\mu_3 \longrightarrow E_e\times E_o.
\]
Indeed the kernel of this last map is the quotient of \(\mu_3^2\) by its diagonal, with connecting class given by the quotient of the two individual classes. Each individual difference lifts under the full dual isogeny exactly where \(\rho\) becomes a cube. The diagonal lift is a global consequence even when the two twists are nonisogenous. The connecting-map description also follows from the connected étale cover obtained by adjoining a cube root of \(m\). The fibre at \(O\) includes a rational point because \(m\) has leading coefficient \(-1\) for the parameter \(-X/Y\). Choosing that point as origin gives an isogeny. Pullback kills the class \(T-O\), identifying its dual kernel. [Isogeny and form of the cover](https://arxiv.org/html/1610.05759#S3)

The ratio and product of the original twist classes simplify to \([K_e/K_o]=[V_e/V_o]\) and \([K_eK_o]=[16\Delta^2 V_eV_o]\). Using \(h=2K\), the individual classes are \([h_i]=[\Delta V_i]\) since signs are cubes. If \([\rho]\) and \([h_i]\) are independent, their two classes give dimension at least two in the \(i\)-th isogeny image. There is only one dimension of rational 3-primary torsion in that image when \(K_i\) is noncube, so a marked difference then has nonzero image on the free part of the corresponding quotient. This gives a joint test on both free parts when both independence conditions hold. The positive-rank conclusion for all nonsingular sides follows from the positive marks and the torsion argument. [Torsion and its range](WholeSquareParityMordell.md)

The sum of the three opposite marks on each nonsingular side lies in the dual image, since their three descent classes multiply to 1. This sum is nonzero even when an opposite score is repeated. In the plane cubic \(t(t-pw)(t-qw)=Js^3\) the pivot \((0:0:1)\) is a flex and corresponds to \(O\). If the sum were zero, the three marked points would be collinear with multiplicities. At least two of the positive root scores are distinct, so the line in \(w=1\) would have the form \(t=\lambda s+\mu\). At a repeated opposite score, differentiating the equality of characteristic cubics gives \((t(t-p)(t-q))'=J\) there. Thus the cubic has tangent \(dt/ds=3s^2\) at that mark. Collinearity would give three roots with multiplicities of \(s^3-\lambda s-\mu-A_0\). Their sum would be zero, contradicting positivity. With \([K]\ne1\) and \([2K]\ne1\), the rational torsion is \(\langle T\rangle\) and it meets the dual image trivially, so the sum and any dual-isogeny preimage have infinite order. [Characteristic cubic and torsion](WholeSquareParityMordell.md)

## Local restrictions at every prime

For \(m(m+h)=X^3\) with both factors nonzero, if \(v_\ell(h)=0\bmod3\), then \(v_\ell(m)=0\bmod3\). If the two valuations of \(m,h\) differ, the valuation of \(m+h\) is their minimum and the product valuation is a multiple of three. If their valuations are equal, the claim follows directly. Apply this to both marks and to their ratios. For every prime, including \(2,3\),
\[
 \operatorname{supp}_3(\rho)\ \subseteq\
 \operatorname{supp}_3(h_e)\cap\operatorname{supp}_3(h_o),\qquad
 \operatorname{supp}_3(u)=\{\ell:v_\ell(u)\not\equiv0\bmod3\}.
\]
Here \(\operatorname{supp}_3(0)=\varnothing\) by convention. A neutral valuation for either twist forces the two axis product valuations to agree modulo three. On the singular locus the tie result gives \(\operatorname{supp}_3(\rho)=\varnothing\). [Checked valuation and physical transfer](../lean/WholeSquareParityJointDescent.lean)

For \(\ell\ne3\) and nonzero valuation digit \(v_\ell(h)\bmod3\), the exact local image is \(\langle[h]\rangle\). To see this, compare \(v(m)\) with \(v(h)\).

- If \(v(m)<v(h)\), then \(m+h=m(1+h/m)\), with \(1+h/m\) a cube by Hensel. Since \(m(m+h)\) is a cube, the class of \(m\) is trivial.
- If \(v(m)>v(h)\), then \(m+h=h(1+m/h)\) has class \([h]\), so \([m]=[h]^{-1}\).
- If \(v(m)=v(h)\), then \(v(m+h)>v(h)\). Equality of all three valuations would contradict \(3\mid v(m)+v(m+h)\). Now \(m=-h(1-(m+h)/h)\), of class \([h]\).

The torsion points realize the two nontrivial classes. If \(v_\ell(h)=0\bmod3\), scale to a unit \(h\) in the model \(m^2+hm=X^3\), whose discriminant is \(-27h^4\). Both curves have good reduction. Their finite-field groups have equal order, and the dual kernel has three rational points exactly at split primes. The local image is therefore the unit subgroup. It is trivial at inert primes. At any \(\ell\ne3\) where \(v_\ell(\rho)\not\equiv0\bmod3\), both \(h_e,h_o\) lie on the same local cubic-class line as \(\rho\). In particular
\[
 h_e^{\,v_\ell(h_o)} / h_o^{\,v_\ell(h_e)} \ \in\ \mathbf Q_\ell^{\times3}.
\]
At a split prime where \(\rho\) is a noncube unit class, both twist valuations must be neutral modulo three. These assertions compare local classes even when the global classes of the two twists are independent. [Hensel and finite-field proof above]

At \(3\), normalize \(v_3(h)\in\{0,1,2\}\) by a cube scale. At digit two, each of the corrective ratios in the three cases has valuation at least two, using the product condition modulo three. The principal cube group contains \(1+9\mathbf Z_3\), so the image is again \(\langle[h]\rangle\). At digit one, take \(X=3\) and the root \(m\) close to zero of \(m^2+hm=27\). Its discriminant is \(h^2(1+12/(h/3)^2)\), a square with the unit square root congruent to 1 modulo 3. Then \(v_3(m)=2\). The unit \((m+h)/h\) lies in \(1+3\mathbf Z_3\) outside \(1+9\mathbf Z_3\). This gives a unit class independent of \([h]\), hence the full two-dimensional local image. At digit zero the image is contained in the unit classes. It contains the torsion class \([h]\). If \(h\) is itself a local cube, then negative valuations or a positive valuation on either factor give principal correction terms of valuation at least three. In the remaining case \(m/h\) and \(m/h+1\) are units, giving \(m(m+h)\equiv 2h^2=2\bmod9\), which is impossible for a cube. Hence at digit zero the image equals \(\langle[h]\rangle\), trivial when \(h\) is a cube. The sizes of these local images also follow from Proposition 28 and \(c_3([3])=3\). [Local Selmer ratios for Mordell curves](https://arxiv.org/html/1610.05759#S4.SS1)

## Consequences for both Selmer groups

Let \(N_-(u)\) count the primes \(\ell\equiv2\bmod3\) in \(\operatorname{supp}_3(u)\), and let \(d_3(h)\) be the dimension of the local image at 3 just computed. For each nonsingular parity, the product of local cokernel-to-kernel ratios for \(\widehat\phi\) is \(3^{N_-(h)+d_3(h)}\). At a split prime the kernel and the image each have size three. At an inert prime the kernel has size one, and the image has size three exactly when the valuation digit is nonzero. The real ratio is one. Cassels' isogeny formula has a global kernel correction of \(1/3\), since \(\widehat\phi\) has kernel \(\mu_3\) and \(\phi\) has kernel \(\mathbf Z/3\). Thus
\[
 \dim\operatorname{Sel}_{\widehat\phi_i}(E_i')-
 \dim\operatorname{Sel}_{\phi_i}(E_i)
 =N_-(h_i)+d_3(h_i)-1
 \ \ge\ N_-(\rho)+d_3(h_i)-1.
\]
The two inequalities hold simultaneously when both sides are nonsingular. On a tie \(\rho\) is a cube, and the formula still applies on the distinct side with \(N_-(\rho)=0\). The quantities here are Selmer dimensions, with possible Tate–Shafarevich contributions. [Cassels' formula used in Bhargava–Elkies–Shnidman](https://arxiv.org/html/1610.05759#S7.SS4)

There is a common restriction on the opposite Selmer groups as well. Identify each \(\operatorname{Sel}_{\phi_i}\) with a group of cyclic cubic characters by using the rational 3-torsion. Local Tate duality makes each character orthogonal to the local class of \(\rho\), since that class is the image of a point on each \(E_i\). Hence for either parity, and for sums of its characters with those from the other parity, \(\rho\) is a norm locally everywhere from the cyclic extension cut out by the character. It is a global norm by the Hasse norm theorem. In particular every inert prime with \(v_\ell(\rho)\not\equiv0\bmod3\) splits in all these cyclic extensions. At such a prime an unramified cubic field extension would require valuations of norms to be multiples of three. The Cassels–Tate pairing itself vanishes on the global point images used to produce \([\rho]\). [Earlier reciprocity argument and local pairing convention](WholeSquareJointReciprocity.md)

The local valuation rule puts \(\operatorname{Sel}_{\widehat\phi}(E')\) in the space of cubic classes supported on \(S=\operatorname{supp}_3(h)\), of dimension \(|S|\). The exact sequence for \(\widehat\phi\circ\phi=[3]\) has trivial rational dual kernel. Thus the sum of the two rational isogeny cokernel dimensions is \(r+1\), where \(r\) is the Mordell–Weil rank and the one dimension is \(E(\mathbf Q)[3]\). Combining this with the Selmer formula gives the unconditional upper bound
\[
 r\ \le\ 2|S|-N_-(h)-d_3(h).
\]
The positive marks give \(r\ge1\) on each nonsingular side of a full grid. In particular \(S=\{\ell\}\) with \(\ell\equiv2,5\bmod9\) is impossible for either twist, as is \(S=\{3\}\) with \(v_3(h)\equiv1\bmod3\). A single-prime support on one side also confines \([\rho]\) to the line generated by its twist class. These restrictions allow arbitrarily large prime support in both twists. [Rational torsion and positive marks](WholeSquareParityMordell.md)

## Independent twist classes in simultaneous local grids

The local grid conditions allow \([h_e],[h_o],[\rho]\) to be independent as classes of rational parameters. Take cube values \(T+\{0,m,m+2\}+\{0,4,9\}\) on the additive base. The following CRT conditions allow \(m>9\) and \(T>0\).
\[
\begin{array}{c|cc}
 \ell & m\bmod\ell^2 & T\bmod\ell^2\\ \hline
 101 & 1 & -19+101\\
 107 & 1 & 8+107\\
 113 & 113 & 1
\end{array}
\]
All values are units at the indicated primes, which are inert modulo three, so they have \(\mathbf Q_\ell\) cube roots. Their real cube roots are positive and distinct. At \(m=1\) the two even pivot differences are \(19T+63,22T+120\), with tie at \(-19\), and the odd pivot distances are \(23T+87,17T+135\), with tie at 8. The indicated shifts by \(\ell\) give exactly one factor of the selected prime, with the opposite Vandermonde a unit. At \(113\), the even differences reduce to 10 and 90 and the odd distances to 90 and 80. Only the horizontal gap \(m\) contributes valuation, equal to one. The resulting three valuation rows \((v_\ell(h_e),v_\ell(h_o),v_\ell(\rho))\) are \((1,0,0),(0,1,0),(1,1,1)\). This rules out a fixed class relation obtained from these simultaneous local lifts. A rational nine-root lift is additional arithmetic data. [Affine difference formulas](WholeSquareParityDirectionHeight.md)

An absolute support bound and a height cap on the physical grids remain open. Lean checks the marked representatives, the tie implication and the valuation containment. The connecting map, diagonal isogeny, exact local images, Selmer consequences and local example are written proofs. [Lean](../lean/WholeSquareParityJointDescent.lean) · [Pinned kernel audit](../evidence/WholeSquareParityJointDescent.kernel.log)
