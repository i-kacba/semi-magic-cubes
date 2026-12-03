# Fixed-sum trades of cube triples

**1 December 2026.** An exhaustive representation scan of 71 named sums found 1,186 unordered triples of distinct positive cube roots and no square. Every representation list peeled to the empty hypergraph. The largest list had 42 triples at `S = 970299000000`. The largest selected sum was `10^12`. These are results for the 71 named sums, with no restriction on the roots beyond the bound implied by each sum. [Seed manifest](../evidence/WholeSquareTradesSeeds.txt) · [Complete scan output](../evidence/WholeSquareTradesScan.log)

## Selection and coverage

The seed file records the 1 December OEIS b-file snapshot. It uses terms with index at least six and sum at most `10^12`. A347362 and A025419 supply sums directly. A385354, A385565 and A385566 supply a base whose square, fourth or sixth power is the sum. The A025419 comments supply three additional values, at indices 36, 37 and 42. The manifest deduplicates sums and keeps every applicable source label. The recomputed representation counts matched every selected label. [A347362](https://oeis.org/A347362/b347362.txt) · [A025419](https://oeis.org/A025419) · [A385354](https://oeis.org/A385354/b385354.txt) · [A385565](https://oeis.org/A385565/b385565.txt) · [A385566](https://oeis.org/A385566/b385566.txt)

For each sum `S`, the scanner computes `B = floor(cuberoot(S))` by exact integer comparisons. It tries each possible smallest root `a` and enumerates `a < b < c ≤ B` with a monotone two-pointer loop on `b³ + c³ = S − a³`. If the pair sum is too small, no smaller `c` can work for that `b`. If the pair sum is too large, no larger `b` can work for that `c`. Equality yields the only match at the current indices. Since all three roots are positive, no root above `B` can occur. The sum ceiling only selects the input sums. It supplies no coverage of unlisted sums under the ceiling.

The scanner deletes edges containing a degree-one root and repeats to stability. A trade uses each of its roots twice across its six distinct edges, so a deleted edge cannot participate. The scanner compares the sorted nine-root supports of all three-edge matchings of the surviving hypergraph and reconstructs and checks any square at a collision. [Scanner](../evidence/WholeSquareTrades.cpp)

## Controls

- Lo Shu gives eight first-power triples on the support `1,…,9` at sum 15. Two disjoint-edge matchings have that support, giving one trade. Both directions use the same common-sum incidence condition over the identity weight.
- At `S = 5401404`, the only six cubic triples are `(9,51,174)`, `(15,117,156)`, `(21,32,175)`, `(57,60,171)`, `(71,82,165)` and `(78,91,161)`. They have disjoint supports and peel in one pass. [A347362(6)](https://oeis.org/A347362)
- Boyer's near-square at `S = 241801435` gives four complete cubic triples. The complete scan at this sum found exactly those four, which peel to the empty graph. The ninth entry of the published array is `235788435`. [Boyer's 3×3 section](http://www.multimagie.com/English/SquaresOfCubes.htm#3x3)

[Control output](../evidence/WholeSquareTradesControls.log)

## Lean certificates

The main certificate expresses each partition as three pairwise disjoint three-element finsets with a common support, equal weighted line sums, positive roots and six distinct edges. Its two-common-roots lemma cancels the shared weights and uses injectivity of the weight map to recover the third root. Each row partitions into three intersections of size at most one, so all three have size one. This reconstructs the cube square by unique intersections. The forward proof takes the row and column images. The final equivalence uses `type_of% @MagicSquares.exists_semi_magic_square_cubes`. [Reduction](../lean/WholeSquareTrades.lean)

The control module tests Lo Shu in Lean, exhausts the two smallest roots at `S = 5401404` and checks Boyer's missing entry. The roster module takes the 1,186 computed triples, checks their validity and checks each supplied deletion order. It proves there is no trade using those lists. The compiled scanner supplies representation completeness for the other 70 seed sums and for Boyer's sum. The finite computations leave sums outside the manifest open. [Control module](../lean/WholeSquareTradesControls.lean) · [Roster module](../lean/WholeSquareTradesRoster.lean)

The scanner and Lean jobs use the shared verification machine slot. To reproduce the scanner inside that slot, compile with `xcrun clang++ -std=c++17 -O3 -Wall -Wextra -Werror WholeSquareTrades.cpp -o trades` and run `./trades --controls` and `./trades < WholeSquareTradesSeeds.txt`. The Lean modules are compiled with the shared `build-module` command against Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. [Lean control and reduction log](../evidence/WholeSquareTradesLean.log) · [Lean roster log](../evidence/WholeSquareTradesRoster.log)
