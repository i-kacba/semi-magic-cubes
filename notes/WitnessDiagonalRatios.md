# Reflected secants at six new diagonal-sum ratios

Take pairs of equal cubic differences from the existing triple
catalogue and order the seed rectangle as $(x_0,y_0;u_0,v_0)$.
Its diagonal sums $A=x_0+v_0$ and $B=y_0+u_0$ are fixed within a
chart. Both root steps can change. The ratios below are distinct
and differ from R59–R60's $12:13$.
[Triple catalogue](../lean/SparseGapCompletion.lean) · [R60 cover](WitnessDiagonalCover.md)

| Seed rectangle | Reduced ratio $A:B$ | Positive trials with distinct values |
|---|---:|---:|
| $(2,9;15,16)$ | $3:4$ | 311 |
| $(9,16;33,34)$ | $43:49$ | 402 |
| $(17,54;225,226)$ | $27:31$ | 342 |
| $(24,55;225,226)$ | $25:28$ | 359 |
| $(3,22;59,60)$ | $7:9$ | 305 |
| $(23,60;95,102)$ | $25:31$ | 371 |

## Conic and common scale

Set $K=B^3-A^3$, $t_0=v_0-x_0$ and $b_0=u_0-y_0$.
The rectangle identity is $3At^2-3Bb^2=K$, where $t=v-x$ and
$b=u-y$. For a line of slope $m/n$ through $(t_0,b_0)$ put
\[
 H=Bm^2-An^2,\quad J=2(At_0n-Bb_0m),\quad
 T=t_0H+nJ,\quad U=b_0H+mJ.
\]
The residual point has $t=T/H$ and $b=U/H$. The two reflected
secants with direction $(-B,-A)$ give roots with common denominator
$D=2KH$. Their four numerators are
\[
 R,C=3A^2BT\mp(2B^3+A^3)U,\qquad
 S,E=(2A^3+B^3)T\mp3AB^2U.
\]
With $X=K(AH-T)$, the forced value is
$W=N/D^3$ for $N=R^3+C^3-X^3$. Hence a rational cube $W$
requires an integer cube $N$. Lean verifies the two perpendicular
arm identities, the rectangle identity and all six common sums
at the shared scale.
[Construction and sums](../lean/WitnessDiagonalRatios.lean)

## Complete small boxes

For each seed take every coprime pair with $-32\le m\le32$ and
$1\le n\le32$, plus the vertical parameter $(1,0)$. There are
1,296 parameters per chart and 7,776 in total, with 2,090 positive
trials whose values are distinct. All denominators are nonzero. Each numerator $N$
fails one of the 20 R60 cube residue tests, which excludes every
rational ninth cube in those boxes.
[Range and exclusion](../lean/WitnessDiagonalRatiosCertified.lean)
· [Scan](../evidence/WitnessDiagonalRatios.scan.jsonl)

## Simultaneous local cube tests

The small boxes suggest a concrete hypothesis to test across
diagonal ratios. Every positive distinct shape with both steps
changed might fail a local cube test at one of the R60 primes.
Use the $25:31$ chart to look directly for shapes surviving all
those local tests. At each of the 19 primes above 3 choose a class
$m\equiv a_p$ and $n\equiv1$ with $D$ a unit and $N$ a nonzero
cube residue. At 3 use a class modulo $3^6$ with $v_3(N)=3$ and
$N/27\equiv\pm1\pmod9$. The unit lifts at the other primes follow
from Hensel's lemma. The unit test modulo 9 gives a cube in
$\mathbb Q_3$, and division by $D^3$ preserves each local cube class.

Combine the classes to get $m\equiv a$, $n\equiv1\pmod M$.
For $k\in\{8,16,32,64\}$ put $n=1+kM$. Take $m=a+M(j+i)$
where $j$ is nearest to $((395/217)n-a)/M$ and
$i\in\{-2,-1,0,1,2\}$. This targets the seed's positive tangent
neighborhood. All 20 resulting rational points give eight
distinct positive roots with the simultaneous local cubes.
Exact integer cube testing excludes every one in this finite set.

The retained control adds a class at 223 where $D$ stays a unit
and $N$ is a noncube. At its recorded slope both steps change,
the eight roots are distinct and positive, and each of the six
rational sums is equal. This disproves sufficiency of the fixed
R60 local list across the new ratio charts. The roots, forced value
and common sum are recorded exactly in the scan.
[Twenty-point scope and control](../lean/WitnessDiagonalRatiosCertified.lean)
· [Exact slope, roots and sums](../evidence/WitnessDiagonalRatios.scan.jsonl)

## Reproduction

Run with the R60 dependencies in the original environment under the shared slot.

See the [Lean replay instructions](../LEAN.md).

[Lean version, SHA-256 and `#print axioms`](../evidence/WitnessDiagonalRatios.kernel.log)
