# Mixed Fermat denominators and rational fixed-sum rosters

## Mixed denominators at the fixed Fermat edge

For `3∤k` with at most one distinct prime congruent to 1 modulo 3,
pick a common pair of signed roots at the split prime, if present.
The same pair is congruent at every inert prime. The four signed
roots are units there by minimality of the denominator. The quadratic
cofactor is therefore coprime to `k`, and `k³` divides the root difference.

If a split prime is present then `k≥7`. R18 covers `k≡1 (mod 6)`.
The new six certificates cover every remaining `k≥7` prime to 3
under the root-gap divisibility hypothesis. For each fixed gap `D`
they check every positive divisor `s` of `D` and every
`7≤k≤⌊√(⌊∛(4D)⌋/s)⌋` with `k mod 6 ∈ {2,4,5}`.
R17 covers inert-only support. With R19 the combined theorem excludes
every least denominator `9979560k` for the marked edge when `k>0`
has at most one distinct split prime, with arbitrary powers of 3 and
arbitrary inert support. [Proof](../lean/WitnessFermatCoprime.lean)
[Coverage](../lean/WitnessFermatCoprimeArithmetic.lean)
[Six certificates](../lean/WitnessFermatCoprimeData.lean)
[Axiom audit](../evidence/WitnessFermatCoprimeR20.kernel.log)

## Nine-root supports on three new rational rosters

The 71 integer sums in `WholeSquareTrades` were already scanned.
The new input uses two rounds of exact rational moves on these seeds.

- `S=549215659`. The four complete lines of the rank-two example with
  rows `(72,678,619)`, `(178,618,675)`, and `(?,115,165)`.
- `S=241801435`. The four complete lines of Boyer's example with
  rows `(?,72,178)`, `(115,162,618)`, and `(165,619,51)`.
- `S=1`. The three triples `(1/9,2/3,8/9)`, `(1/2,2/3,5/6)`,
  and `(3/19,10/19,18/19)`.

At each root `z` of each current roster, use every complementary
pair as a point on the section of cube sum `S−z³`. For `S=1` also
use the signed section `(1,−z)`. Each round tests `[2]P`, `[3]P`
for each base and `P±Q`, `[2]P±Q`, `P±[2]Q` for every distinct
pair of bases. It retains all previous triples and all new positive
distinct triples. Exact rational equality deduplicates the roster.

The two rounds grew the rosters from `4,4,3` through `15,12,25` to
`48,32,245` triples. Every roster peeled to empty. Lean checks the
325 stored triples and all three deletion orders, which exclude any
full nine-root grid with all six lines in one stored roster. The
move generation and four-cycle traversal ran in exact Python
arithmetic. The traversal checks every cycle with disjoint opposite
lines and found only the two seed cycles. Lean checks the six line
sums and the rational noncube obstruction for each seed.
These results concern the stored rosters and the stated two rounds.
[Search](../evidence/WitnessRationalSupport.py) [Results](../evidence/WitnessRationalSupport.search.jsonl)
[Peeling proof](../lean/WitnessRationalSupport.lean) [Exact rosters](../lean/WitnessRationalSupportData.lean)
[Seed controls](../lean/WitnessRationalSupportControls.lean) [Axiom audit](../evidence/WitnessRationalSupportR20.kernel.log)

Next, intersect the shared-root projections of two enlarged stars at
the rank-two seed. At pivot 619 use `(72,678)` and `(165,675)`.
At pivot 618 use `(178,675)` and `(115,678)`. The known intersection is
`675`. A new common root would give a direct test of the fourth line
and forced ninth value, with no need to expand the entire roster.
