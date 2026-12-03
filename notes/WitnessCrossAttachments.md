# Additional R24 representations in the two crossed sections

Use the 12 crossed placements of R28, four for each of the three
retained R24 rational controls. At each of the two section anchors,
take every additional line through that anchor in the enriched R24
roster. A line supplies its unordered pair of complementary roots.
The certificate checks equality with the full set of additional
lines at each of the 24 anchor occurrences.
[Input crosses and original section lists](WitnessCrossSections.md)
[R24 roster construction](WitnessVaryingTrades.md)

For each section retain its R28 list, both orders of each additional
pair, and the affine third point through each ordered additional pair
and each of the four original ordered core seeds. Remove duplicate
points. Keep positive roots and exclude the two already checked
shared first coordinates, the pivot and the opposite intersection
of the input grid. The scope consists of these one-step mixed
chords and the retained points, with the denominators they produce.

The inexpensive comparison uses
`(|num(x)| mod 65521, den(x) mod 65519)` for a reduced rational
`x`. Equal values have equal keys, including when a denominator
is divisible by either modulus. The scan compares exact coordinates
inside each common key and then checks eight distinct positive
roots, all six sums, and the exact missing cube.

| Family | Placements | Additional pairs per side | Expanded points per side | Eligible points per side | Common key pairs |
|---|---:|---:|---:|---:|---:|
| `fresh` | 4 | 11 | 124 | 42 | 0 |
| `p193` | 4 | 4 | 96 | 40 | 0 |
| `r12` | 4 | 5 | 100 | 38 | 0 |
| Total | 12 | 20 | 320 | 120 | 0 |

Point counts are summed over the placements on each side.
The 24 lists have no eligible shared coordinate at a tested
placement, so the exact diagonal stage has zero candidates.
The search yields no witness or new eight-root configuration.
Lean checks all counts, the exact generator membership, the two
section identities, and the necessity of the residue comparison.
[Search output](../evidence/WitnessCrossAttachments.search.jsonl)
[Generator and screening proofs](../lean/WitnessCrossAttachments.lean)
[Aggregate certificates](../lean/WitnessCrossAttachmentsCertified.lean)
[Pinned toolchain, SHA-256, and axiom audit](../evidence/WitnessCrossAttachments.kernel.log)

## Next experiment

Generate off-diagonal pairs directly on `y³−z³=a³−c³`. For each
cross, use the two R28 matched pairs in `(y,z)` together with
the anchor pair `(a,c)). Mixed chords involving the anchor
pair preserve the equality of the two forced values for `x³`.
Test that shared cube first, then test the diagonal.

## Reproduce

From `src` in the original environment with the shared lease active and the
Formal Conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1). The scan uses `WitnessVaryingTrades.enriched.jsonl`,
SHA-256 `d038b2c9308e5c1adbfeb2f60f8798f734f14faed2a11ea3c3abdfae3fc2321b`.

See the [Lean replay instructions](../LEAN.md).
