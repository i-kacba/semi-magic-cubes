# A third row requires two split denominator primes

For the normalized offsets $0,1147,65624$ in the denominator class of the two known bases, a third compatible base requires **two distinct primes congruent to $1\bmod 3$** in its reduced root denominator $w$. If $w$ has at most one such prime divisor, the compatible bases are exactly $13824/133$ and $1520875/3591$. The exponents of all primes, including 3, are unrestricted. [Classification](../lean/ThirdRowOneSplit.lean)

Write the three positive roots as $a/w,b/w,c/w$ at scale 133. The reduced coordinates satisfy $\gcd(a,w)=1$, $T.\mathrm{den}=133w^3$, and
\[
 b^3=a^3+152551w^3,\qquad c^3=a^3+8727992w^3.
\]
The existing small-denominator and prime-power theorems handle $w\le101$ and $w=p^e$. The non-split case is already excluded for a third base. It remains to take $w=IP>101$ with $P=p^e$, $p\equiv1\bmod 3$, $e>0$, $I>1$, and no split prime dividing $I$. [Primitive coordinates](../lean/ThirdRowDenominator.lean) · [Small denominators](../lean/ThirdRowSmallDenominator.lean) · [Prime powers](../lean/ThirdRowPrimePower.lean)

## Bounding the mixed part

Let $d=b-a$, let $C=3$ if $3\mid I$ and $C=1$ otherwise, and put $K=I^3/C$. The inert congruence gives $K\mid d$, so $I^3\le3d$. The first gap gives $d<54IP$ and $3da^2\le152551 I^3P^3$. Consequently $I^2<162P$ and $a^2\le152551P^3$. [Inert divisibility](../lean/OneGapDenominator.lean) · [Numerator and cofactor bounds](../lean/ThirdRowOneSplitBounds.lean)

The three unit cubes agree modulo $P^3$. The prime-power congruence theorem gives $P^3\le a+b+c$. Also $b<a+54IP$ and $c<a+206IP$. Squaring and using $(3a+260IP)^2\le18a^2+135200I^2P^2$ yields
\[
 P^6\le (18\cdot152551+135200\cdot162)P^3=24648318P^3.
\]
Thus $P\le291$, $I\le217$, and $w\le63147$. [Three-root congruence](../lean/ThreeRootPrimePower.lean) · [Uniform bounds](../lean/ThirdRowOneSplitBounds.lean)

## The finite first-gap search

Write $d=Kk$. For each of the 30 possible split prime powers $P\le291$, the search visits $I\le\lfloor\sqrt{162P}\rfloor$ and $k\le\lfloor54IP/K\rfloor$. It discards the pure and small branches and tests $d\mid152551w^3$ directly. This handles split primes that also divide 152551 with their full multiplicities. With $N=152551w^3/d$, the identity $3(4N-d^2)=(6a+3d)^2$ recovers $a$ by an exact integer square-root test. The five surviving reduced pairs all satisfy the first equation. [One-gap square test](../lean/OneGapDenominator.lean) · [Search coverage and controls](../lean/ThirdRowOneSplit.lean)

| Split power $P$ | Non-split part $I$ | $w$ | $a$ | $b$ |
|---:|---:|---:|---:|---:|
| 37 | 20 | 740 | 46699 | 54699 |
| 67 | 10 | 670 | 4829 | 35829 |
| 73 | 9 | 657 | 2792 | 35111 |
| 109 | 16 | 1744 | 254567 | 258663 |
| 193 | 30 | 5790 | 363899 | 426899 |

For each row, $a^3+8727992w^3$ is a noncube modulo 97. This removes every mixed candidate. Denominators with two or more distinct split primes remain open for these offsets, as does the semi-magic square conjecture. [Modulo-97 certificate and third-base theorem](../lean/ThirdRowOneSplit.lean)

Lean 4.33.1 checked both modules against `formal-conjectures` at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. All eight axiom reports contain exactly `propext`, `Classical.choice` and `Quot.sound`. The search uses kernel reduction. [Bounds](../lean/ThirdRowOneSplitBounds.lean) · [Classification](../lean/ThirdRowOneSplit.lean)
