# A sixth power from a common residue of the nine roots

Let $g$ be a sorted primitive grid of positive integer roots with additive cubes. Suppose $g_{ij}\equiv r\bmod D$ for all nine cells. For each adjacent rectangle let $s_{ij}=g_{i,j+1}+g_{i+1,j}-g_{ij}-g_{i+1,j+1}$, and write $K=s_{00}s_{11}-s_{01}s_{10}$. Then

$$D^6\mid 729^2 K.$$

The residue $r$ may be any integer representative. Primitivity gives $\gcd(r,D)=1$, since a prime common to them would divide every entry. This makes it possible to remove the powers of $r$ without excluding any prime dividing $D$. [Lean](../lean/WholeSquareAffineMinorCredit.lean)

Set $u=(r+t)^3-r^3$ and
$$F_r(u)=729r^{15}+243r^{12}u-81r^9u^2+45r^6u^3-30r^3u^4+22u^5.$$
The coefficients through degree five in $t$ agree with $729r^{14}(r+t)$. The proof exhibits an integral polynomial quotient of their difference by $t^6$. Consequently $F_r(g_{ij}^3-r^3)\equiv729r^{14}g_{ij}\pmod{D^6}$.

Write $g_{ij}^3-r^3=A_i+B_j$, where $A_i=g_{i0}^3-r^3$ and $B_j=g_{0j}^3-g_{00}^3$. All six coordinates are multiples of $D$. For any integral polynomial evaluated on such an additive grid, the two axis Vandermonde products divide the mixed minor. There are three differences on each axis, so $D^6$ divides the mixed minor of the evaluations of $F_r$. The congruence transfers that divisibility to $(729r^{14})^2K$, and the offset coprimality gives the stated result. [Vandermonde divisibility](../lean/WholeSquareMixedVandermonde.lean) · [Kernel audit](../evidence/WholeSquareAffineMinorCredit.kernel.log)

The resulting estimate for $Z=\max g_{ij}$ still depends on the width $(Z-g_{00})/D$, including when $D=1$. [Height estimate](WholeSquareAffineMinorHeight.md)
