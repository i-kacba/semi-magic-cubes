# Cubic Fermat-field pilot

**CHECKED.** The input has 222 sextic classes with \(200<|d|\le1000\). There are 183 forced classes, 38 non-forced classes with \(a_E=2\), and one with \(a_E=3\). They give 348 projective directions. The original reports and every file outside `pilot` were read only. [Input census](../extend/survivors.csv) · [Direction inputs](directions.csv)

**CHECKED.** The copied verifiers reproduced the 41 direction rows of the earlier census, including both descents and its 35 decisive one-line reductions. They then replayed the second-stage certificates, including the independent points in the two forced rank-two fields. Of the 33 forced controls, six were excluded by rank zero, 20 by one-line certificates and five by two-line certificates. The two remaining forced classes were 181 and 199. The 68 and 117 controls also replayed. [First certificates](zerorow/certificates.csv) · [Second certificates](zerorow2/certificates.csv) · [Replay log](replay.log)

## Results

**PROVEN / CHECKED.** The pilot excludes 137 of the 222 input classes. The 85 remaining candidates comprise 52 forced and 33 non-forced classes. All 89 forced classes with certified Fermat rank one are excluded. [One row per class](classes.csv) · [Remaining classes](remaining.csv) · [Per-direction fields, bounds and residues](direction-results.csv) · [Coverage and paired projection check](verify-results.log)

| Status | Forced classes | Non-forced classes |
|---|---:|---:|
| Excluded by rank zero | 42 | |
| Excluded by one-line sieve | 86 | |
| Excluded by two-line sieve | 3 | |
| Excluded in every direction | | 6 |
| Rank one and the sieves remain inconclusive | 0 | |
| Rank one expected, point search unsuccessful | 36 | |
| Rank interval unresolved | 10 | |
| Rank two certified | 3 | |
| Bound not certified | 3 | |
| At least one direction still open | | 33 |

**PROVEN / OPEN.** The three certified rank-two forced classes are 469, 604 and 916. The ten unresolved forced intervals have upper bound two and sign +1. Three of those intervals have lower bound one from an exact point. The 36 unsuccessful rank-one searches have upper bound one and sign −1. Nine non-forced directions of certified rank one survived the one-line test. Their local orders and absolute index residue sets are in the direction CSV. [Certified lower and upper bounds](direction-results.csv)

**OPEN.** The degree-six 3-descent for \(d=-949\) and the degree-nine 2-descent for direction 1 of 978 exceeded the PARI stack allowance even on retry. The degree-nine 2-descent at \(d=-814\) and direction 4 of 846 reached the 45-second retry limit. Their other descent bounds are recorded. The three forced classes and 846 remain candidates. [−949](jobs/three/-949.1.json) · [978](jobs/two/978.1.json) · [−814](jobs/two/-814.1.json) · [846](jobs/two/846.4.json)

**CHECKED.** The sign agreed with parity in all 258 directions with an exact rank. The root number was used only as a check and a predictor. [Signs and exact rank intervals](direction-results.csv)

## Cost

**CHECKED.** Arithmetic subprocesses consumed 43.3 CPU minutes for the pilot, including descent retries and unsuccessful searches. The table gives mean CPU seconds per input class, counting zero for stages that the class did not reach. Forced classes had a 5.65-second median and a 24.33-second 90th percentile. The corresponding non-forced figures were 16.00 and 45.24 seconds. The 25-direction field sample attributes 0.384 seconds per direction to the root number and under 1 ms combined to field setup and the torsion and isomorphism checks. The full per-class measurements include process startup. [Per-class costs](class-timings.csv) · [Per-attempt costs](timings.csv) · [Field timing sample](field-timing-sample.csv)

| Stage | Forced | Non-forced |
|---|---:|---:|
| Field and root number | 0.39 | 1.59 |
| Certified 3-descent | 0.20 | 0.44 |
| Certified 2-descent | 2.89 | 8.76 |
| Point search and independence tests | 4.76 | 7.07 |
| One-line sieve and witness division | 1.33 | 3.80 |
| Two-line sieve | 0.03 | 0.00 |
| Total | 9.59 | 21.66 |

**CHECKED.** The original balanced cover boxes yielded 36 points on 77 forced-direction attempts. The larger three-coordinate box yielded zero on 41 attempts and took 197 CPU seconds. The finite-place two-coordinate search yielded four on 31 attempts and took 167 CPU seconds. The generalized CM search recovered 19 forced-direction points in 28 attempts and took 40 CPU seconds. Simon’s bounded search yielded zero on 46 forced-direction attempts and took 291 CPU seconds. [Search costs by stage](cost-summary.csv)

**CHECKED / OPEN.** The census has 999 forced and 212 non-forced candidates with 1000 < |d| ≤ 5000, yielding 1,865 directions. Applying the measured rates gives about 2.7 CPU hours for the forced classes and 1.3 CPU hours for the non-forced work at the scope used here. The forced mean rose to 10.50 seconds over 500 < |d| ≤ 1000, corresponding to 2.9 CPU hours at that rate. These are projections from the pilot. Degree-nine certification is the main size-dependent cost observed so far. [Census](../extend/survivors.csv) · [Per-class costs](class-timings.csv)

## Paired obstructions and non-forced classes

**PROVEN.** In class 621 the only surviving pair at 211 is \((5,5)\) with modulus 15. At 223 the only surviving pair is \((21,21)\) with modulus 42. Their absolute projections are \((1,1)\) and \((0,0)\) modulo 3. The second row retains a double collision. All decisive rows of the earlier paired certificates had empty double and triple lists. The double branch is included exactly as prescribed by the refereed paired sieve. [Raw rows](jobs/pair/621.1.json) · [Paired method](../zerorow2/REPORT.md)

**PROVEN / CHECKED.** The obstruction for \(d=-751\) uses exponents 6, 63, 114 and 399 at primes 43, 523, 643 and 1249. The corresponding pair sets have 3, 1, 52 and 198 entries. Direct enumeration found no tuple of pair choices whose projections agree at every gcd of the exponents. Deleting any one of these four rows leaves a compatible choice among the remaining three. This extends the two-prime projection pattern used for \(-182\) below 200. [Raw rows](jobs/pair/-751.1.json) · [Refereed projection example](../zerorow2/REPORT.md)

**PROVEN.** The decisive paired primes for 762 are 673 and 2767. All three new paired certificates also replayed directly through the copied GP arithmetic. [Raw rows for 762](jobs/pair/762.1.json) · [GP replay](paired-replay.log)

**PROVEN.** The non-forced classes 260, 516, 525, 868, 954 and 981 are excluded in every direction. For 868 the rank-zero obstruction suffices in all four fields. In each of the other five classes, rank zero eliminates at least one direction and the one-line sieve eliminates the rest. Every positive distinct grid has a scalene transversal, so these directionwise obstructions eliminate the six classes without a shared-mark hypothesis. [Direction data](direction-results.csv) · [Refereed shape result](../shapes/REPORT.md) · [Nontorsion theorem](../lines/REPORT.md)

## Proof and scope

**PROVEN.** The complete rational isogeny-image dimensions and exact rational points in the `extend` census determine all projective directions. A representative \(a+b\sqrt{16d}\) of norm \(n^3\) gives \(y^3-3ny-2a\) in the nonsquare cases. For the square class 900, the split cube classes give the pure cubics \(y^3-m\). A positive scalene transversal gives a nontorsion Fermat point in its direction's field. Every direction ruled out by rank zero or the one-line test thus rules out a scalene line of that direction. [Census and image proof](../extend/REPORT.md) · [Field construction](../zerorow/REPORT.md) · [Nontorsion, including pure cubic fields](../lines/REPORT.md) · [Square classes](../shapes/REPORT.md)

**PROVEN.** A forced class has six scalene transversals and a full zero axis. The paired test uses two of these transversals at a shared zero mark. For non-forced classes, at least five transversals are scalene. The elimination criterion used here is that every direction excludes a single scalene line. The square cases can also exclude a direction by vanishing of one of its two rational CM twist ranks. [Forced shape](../zerorow/REPORT.md) · [Shared mark and injectivity](../zerorow2/REPORT.md) · [Non-forced shapes](../shapes/REPORT.md) · [Square-twist certificates](../extend/line-fields.csv)

**PROVEN.** Each accepted 3- or 2-descent used the verbatim refereed rank routines, including flag-zero `bnfcertify` and equality with the required local image sizes. The worked exception is direction \([2]=[4]\) of 900. Its field is \(\mathbb Q(\sqrt[3]2)\), where the irreducibility hypothesis of the copied 2-descent fails. Its certified 3-descent and the earlier square-twist calculation both give the rank-zero obstruction. The 2-descent column for this direction is blank. [Rank methods](../zerorow/REPORT.md) · [3-descent replay](jobs/three/900.9.json) · [Square case](../lines/REPORT.md)

**CHECKED.** Point searches used primitive signed lines through coefficient size 110, the original direct and isogenous point searches, the balanced diagonal 3-isogeny cover search, the finite-place two-coordinate cover search, the original CM trace search and the same CM search with the ring class character selected by splitting data. Simon’s 2-cover search was used to seek further exact points. Each accepted point passed the curve equation and the non-torsion test. Rank two or more requires an independence certificate using mod-2 combinations and good degree-one reductions. The sieve may use any nontorsion rank-one witness. Exact division by 2, 3, 5 and 7 was attempted to raise its reduction order. [Search driver](search.py) · [Point checks](pointsearch.gp) · [Independence criterion](../zerorow2/REPORT.md)

**PROVEN.** The order tests use the same local cyclicity and valuation conditions, and the same maximal-exponent residues. For two usable moduli the absolute residues of a common index must project to the same absolute residue modulo their gcd. For two lines the sorted pair of projections must agree. Intersecting these necessary conditions can certify an obstruction. The paired run uses primes split completely, as in the decisive refereed paired examples. An empty set after these intersections is the exclusion certificate. [One-line proof](../zerorow/REPORT.md) · [Paired proof and projection example](../zerorow2/REPORT.md) · [Intersections](sieve.py)

**CHECKED.** `ellrootno` supplies an exact global sign. The sign is recorded as a check when rank is exact, and an odd sign with upper bound one or two can flag a rank-one search. The exact rank interval controls the proof and no exclusion depends on the sign. [Parity discussion](../lines/REPORT.md)

## Reproduction

**CHECKED.** Run commands in `vectors/pilot`. Each job has one GP thread, runs at nice level 19, and saves an atomic JSON record with its stdout, stderr, wall time and CPU time. The default two workers keep at most three active processes including the Python driver. Independent supervisors were run with one worker each. Restrict a command with `--lo` and `--hi` to resume in short ranges. `--retry` on `run.py` repeats failed descent jobs with its larger stack allowance and a new seed, retaining the previous attempt. [Descent driver](run.py) · [Search and sieve driver](batch.py)

```sh
bash verify.sh
nice -n 19 python3 -B directions.py > directions.csv
nice -n 19 python3 -B -c 'from search import definitions; definitions()'
nice -n 19 c++ -O3 -std=c++17 zerorow2/cubicbox.cpp -o cubicbox
nice -n 19 c++ -O3 -std=c++17 zerorow2/bitbox.cpp -o bitbox
nice -n 19 python3 -B run.py field
nice -n 19 python3 -B run.py three --seconds 25
nice -n 19 python3 -B run.py two --seconds 25
nice -n 19 python3 -B run.py three --retry --seconds 45 --workers 1
nice -n 19 python3 -B run.py two --retry --seconds 45 --workers 1
nice -n 19 python3 -B batch.py cheap
nice -n 19 python3 -B batch.py deep --hi 500 --seconds 12
nice -n 19 python3 -B batch.py deep --lo 500 --forced --seconds 12
nice -n 19 python3 -B batch.py extra --forced --seconds 12
nice -n 19 python3 -B batch.py extra --non-forced --seconds 10
nice -n 19 python3 -B batch.py sieve --prime 5000 --seconds 18
nice -n 19 python3 -B field_timing.py
nice -n 19 python3 -B export.py
nice -n 19 python3 -B verify_results.py
```
