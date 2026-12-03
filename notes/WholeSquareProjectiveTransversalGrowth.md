# The two factors of the minimum projective transversal score

Write the ordered root grid as
$$
\begin{pmatrix}
a&b&e\\c&d&f\\h&i&Z
\end{pmatrix}.
$$
Let $k^*=T_{\rm id}/G_T$ and $p,q$ be the two adjacent-transposition scores $T_\sigma/G_T$. Strict rectangle comparisons give $k^*<p,q$, and both $p,q$ are smaller than each of the other three nonidentity scores. Thus $S=\min(p,q)$ is the exact nonidentity minimum. [Projective finiteness](WholeSquareProjectiveTransversalFiniteness.md)

## Reduced ratios and relative gcds

Put $r_1=ad/(bc)=n_1/d_1$ and $r_2=dZ/(fi)=n_2/d_2$ in lowest terms, with $0<n_i<d_i$. Cancellation of the complementary cell gives $r_1=k^*/p$ and $r_2=k^*/q$. In particular
$$
D_1=\gcd(k^*,p)=\frac{\gcd(T_{\rm id},T_{(01)})}{G_T},
\qquad
D_2=\gcd(k^*,q)=\frac{\gcd(T_{\rm id},T_{(12)})}{G_T}.
$$
These satisfy $p=D_1d_1,\ q=D_2d_2$ and $k^*=D_1n_1=D_2n_2$.
Set $m=\gcd(D_1,D_2)$ and $t=\gcd(n_1,n_2)$. The exact formulas are
$$
\begin{aligned}
 k^*&=m\,\operatorname{lcm}(n_1,n_2),\\
 D_1&=m\,n_2/t,\qquad D_2=m\,n_1/t,\\
 S&=m\,\min(d_1 n_2/t,d_2 n_1/t).
\end{aligned}
$$
In particular, $m=\gcd(T_{\rm id},T_{(01)},T_{(12)})/G_T$. If $d_1\le D,\ n_2\le C,\ m\le M$ then $S\le DCM$ and the projective finiteness theorem applies. This uses only one bounded reduced denominator. For bounded $d_1$, the precise quantity to bound is $m n_2/t=D_1$, comparable to $k^*$ with constants depending on $D$. The symmetric criterion uses $d_2$ and $m n_1/t$. [Lean identities and finiteness](../lean/WholeSquareProjectiveTransversalGrowth.lean)

Both bounded reduced denominators also give a qualitative bound on $S$. They give finite lists of the two ratios, hence finite lists of projective shapes for both consecutive diagonal rectangles by the genus-four fibres. Match the shared centre $d$ to put the rectangles on the same scale. The two missing entries satisfy $e^3=f^3-d^3+b^3$ and $h^3=i^3-d^3+c^3$, so the normalized grid is determined and its primitive representative is unique. This argument supplies finiteness of the shape lists, with no numerical bound for the relative gcds.

## Real separations

Set $L=\min(b,c)$, $U=\min(f,i)$, and $A=\min(L/a,U/d)$. The first rectangle gives $\max(b,c)^3\le d^3<2\max(b,c)^3$, and the last gives $\max(f,i)^3\le Z^3<2\max(f,i)^3$. Consequently
$$
2^{-1/3} k^* A < S \le k^* A.
$$
This compares $S$ with the product of the arithmetic scale $k^*$ and the geometric separation $A$. On any sequence of primitive grids with height tending to infinity, projective finiteness forces $S\to\infty$.

- If $k^*$ stays bounded, then both reduced denominators tend to infinity, because $1\le n_1,n_2\le k^*$. Both $L/a$ and $U/d$ tend to infinity. A uniform bound on either separation, or either reduced denominator, therefore suffices in this regime.
- If $k^*\to\infty$, then $S\to\infty$ already since $S>k^*$. The ratio $S/k^*$ tends to infinity exactly when both separations tend to infinity. With either $d_i\le D$, one has $k^*<S\le Dk^*$, and any additional control must address the arithmetic scale.

The real separations can vary independently on positive sorted additive grids of real cubes. Take cube entries $1+r_i+c_j$ with $r=(0,x,Y)$, $c=(0,2x,3Y)$ and $Y>3x>0$. The nine entries are distinct. The cubes of the two separations are $1+x$ and $(1+2x+Y)/(1+3x)$. Keeping $x$ fixed, or letting it grow, and independently keeping $Y/x$ fixed or letting it grow realizes every bounded or diverging combination. When both parameters are fixed, a common scaling makes the height grow while preserving the separations. These are real controls. [Lean separation bounds and finiteness](../lean/WholeSquareProjectiveTransversalSeparation.lean)

## What can cancel at a fixed shape

Fix the first rectangle projectively and use the notation
$$
\begin{pmatrix}
s\alpha&s\beta&U_0\\ s\gamma&s\delta&V_0\\ X_0&Y_0&e_0
\end{pmatrix}
$$
with fixed positive integral $\alpha,\beta,\gamma,\delta$. Let $L_0=\operatorname{lcm}(\alpha,\beta,\gamma,\delta)$ and $C_0=L_0(\beta^3-\alpha^3)(\gamma^3-\alpha^3)$. Put $h_0=\gcd(s,X_0,Y_0)$, $j_0=\gcd(s,U_0,V_0)$, and
$(X',Y',H)=(X_0,Y_0,s)/h_0,\ (U',V',J)=(U_0,V_0,s)/j_0$.
The ninth equation gives $N=e_0s/(h_0j_0)>0$ integral. Each of the six products is divisible by $s h_0 j_0$. The four exterior products also give $G_T\mid sL_0\gcd(X_0,Y_0)\gcd(U_0,V_0)$. Combining the two divisibilities and removing the two pair gcds yields
$$
G_T=s h_0 j_0 R,\qquad R\mid C_0,\qquad
R k^*=\alpha\delta N,\quad R p=\beta\gamma N,\quad R q=\alpha Y'V'.
$$
The second reduced numerator is therefore $\delta N/\gcd(\delta N,Y'V')$. Away from primes dividing $C_0\alpha\delta$, the common depth $m$ records exactly the part of $N$ canceled by $Y'V'$, and $n_2$ records the rest. Indeed $n_1$ and $R$ have valuation zero there. This identifies the arithmetic factors within the same full grid. [Lean fixed-shape identities](../lean/WholeSquareProjectiveTransversalCofactor.lean)

The two primitive cubic equations and the ninth equation also give
$$
N^3+\delta^3 H^3J^3=Y'^3J^3+V'^3H^3.
$$
Primitivity of each triple and its cubic equation give $\gcd(Y',H)=\gcd(V',J)=1$. Thus
$$
\gcd(N,Y')^3\mid V'^3-(\delta J)^3,\qquad
\gcd(N,V')^3\mid Y'^3-(\delta H)^3,\qquad
\gcd(N,Y',V')\mid\delta .
$$
For example, the first cube divides $H^3(V'^3-(\delta J)^3)=N^3-Y'^3J^3$ and is coprime to $H$. The simultaneous factor is coprime to $HJ$ and its cube divides $(\delta HJ)^3$. Hence outside fixed primes the opposite cancellation splits between two disjoint prime supports. It is charged to two variable cube differences, which vary with the two exterior pairs. These identities leave the size and prime support of the unmatched factors open. [Lean opposite section and cancellation](../lean/WholeSquareProjectiveTransversalCofactor.lean)

There is a qualitative saving on the remaining cofactor. With one reduced denominator bounded, Faltings gives a finite list of first shapes, and $R\mid C_0$ on each. If the primes dividing $k^*$ lie in one fixed finite set, then all primes of $N$ lie in that set together with the primes of $C_0$. The ninth section is $N^3$, a unit over a fixed ring after adding the bad reduction primes of the two elliptic curves. The integral-points theorem on the complement of the ample section gives finiteness of the normalized grid on each shape. For bounded $d_1$, fixed prime support of $m n_2$ is equivalent to fixed support of $k^*$ up to the finitely many primes of $n_1$. In particular, bounded $d_1,n_2$ and fixed prime support of $m$ suffice, even when $m$ has unbounded exponents. The arithmetic transfer of prime support is checked in Lean. The fixed-ring application uses the external Faltings theorem as in the previous section argument. [Fixed-ring argument](WholeSquareCanonicalAbelianIntegral.md) · [Lean prime-support transfer](../lean/WholeSquareProjectiveTransversalCofactor.lean) · [Kernel output](../evidence/WholeSquareProjectiveTransversalGrowth.kernel.log)
