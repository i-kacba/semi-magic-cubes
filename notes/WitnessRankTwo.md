# Direct intersection at 618 and 619

The cube sum is `S=549215659`. On the section at root 618 the
two ordered bases are `(178,675)` and `(115,678)`. At root 619 they
are `(72,678)` and `(165,675)`. If `e` is a common positive first
coordinate and `r,h` its respective partners, the marked root
placement is

```text
72  678  619
r   618  e
z   115  h
```

The remaining value must be `z³=S−r³−72³=S−115³−h³`. The two
known intersections are 675 with partners 178 and 165, and 678 with
partners 115 and 72. At 675 the forced value is the rational noncube
`543202659`. At 678 there is a repeated marked root. A new eight-cube
control would refute the claim that 675 is the only nonrepeating
positive intersection in the stated box.
[Section equations](../lean/WitnessRankTwo.lean)
[Known control](../lean/WitnessRationalSupportControls.lean)

## Kernel coverage

For each section the kernel checks all 625 pairs `(m,n)∈[−12,12]²`
under the exact Weierstrass secant and tangent formulas. The list
membership proof covers both endpoints and both signs. The code
uses the numerator and denominator residues of a positive rational
coordinate as a signature. Equal coordinates necessarily have equal
signatures. After removing 675 and 678 on the left, its signature
list is disjoint from the entire right list. This proves that the
only common positive coordinates in the box are 675 and 678, and
neither gives nine distinct positive cubes in the marked placement.
[Signature data](../lean/WitnessRankTwoData.lean)
[Completeness proof](../lean/WitnessRankTwoBox.lean)
[Axiom audit](../evidence/WitnessRankTwoR21.kernel.log)

## Larger exact computation

The exact Python run used each of the 2401 pairs per section in
`[−24,24]²`. It found 804 distinct positive first coordinates at 618
and 806 at 619. Only 675 and 678 were common. There was no new
eight-cube control or full witness. The radius-24 counts and
intersection are computational results. The kernel result above
covers radius 12.
[Search](../evidence/WitnessRankTwo.py) [Results](../evidence/WitnessRankTwo.search.jsonl)

## Next experiment

Eliminate `e³` and use the single gap curve `r³−h³=619³−618³`.
It contains the signed pairs `(178,−165)`, `(115,−72)`, and
`(619,−618)` for the corresponding sum-of-two-cubes equation.
New rational pairs on that curve can be tested directly for
`e³=S−618³−r³`. This bypasses the need to generate the same
coordinate in both bounded sets.
[Gap reduction and marked points](../lean/WitnessRankTwoBox.lean)

## Reproduce

From `src` in the original environment.

See the [Lean replay instructions](../LEAN.md).
