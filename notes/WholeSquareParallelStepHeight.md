# Height from opposite edge increments

Let $a,b$ and $c,Z$ be the two rows of roots of an ordered rectangle of cubes. Let $M$ and $P$ be the numerators in lowest terms of $(b-a)/(Z-c)$ and $(c-a)/(Z-b)$, respectively. Write $w=MP$ and $G=\gcd(a,b,c,Z)$. Then

$$Z<2G w.$$

Put $A=\gcd(b-a,Z-c)$ and $B=\gcd(c-a,Z-b)$. Since $G=\gcd(A,B,Z)$, dividing all four roots by $G$ makes $\gcd(A/G,B/G)$ coprime to $Z/G$. On the divided rectangle $(A/G)(B/G)$ divides the positive mixed difference $s$. Also $(Z/G)s$ is strictly less than twice the product of the two increments from $a/G$. Cancelling the step divisors and restoring the scale gives the displayed inequality. [Product divisibility](../lean/WholeSquareRootStepProduct.lean) · [Mixed difference bound](../lean/WholeSquareCoupledSecants.lean)

For $i,j<2$, let $w_{ij}$ use rows $i,2$ and columns $j,2$, where $Z=g_{22}$. Two such rectangles with different row and column indices cover both complete axes through $Z$. Any prime common to their two contents divides both axes, then every cube by additivity, so primitivity makes the two contents coprime. Their product divides $Z$. Multiplying both rectangle bounds gives

$$Z<4\min(w_{00}w_{11},w_{01}w_{10}).$$

A second estimate uses divisors $A,B$ of every horizontal and vertical root difference, respectively. Their product divides each of the four positive adjacent mixed differences. These telescope to the outside mixed difference, so $2ZAB<(g_{02}-g_{00})(g_{20}-g_{00})$. For any positive common divisor $D$ of all root differences and $N=(Z-g_{00})/D$, this gives $2Z<N^2$.

The estimates apply in the strict chamber and on either score tie. An explicit uniform bound on the smaller product of weights or on the normalized width would yield a searchable interval for all primitive heights. Both upper bounds remain open. [Lean declarations](../lean/WholeSquareParallelStepHeight.lean) · [Kernel audit](../evidence/WholeSquareParallelStepHeight.kernel.log)
