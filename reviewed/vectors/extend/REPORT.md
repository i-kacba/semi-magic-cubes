# Sextic-class census and cyclic packets

**CHECKED.** The census covers all **9,832** signed sixth-power-free integers \(0<|d|\le5,000\). It reproduces the previous 394 class rows through \(|d|=200\) in rank, both image dimensions, class exclusion, and the final list of 34 rank-two classes and one rank-three class. The new rank-one certificates use the refined height cap, so their index caps and first-prime counts can differ from the original certificates. [Census](classes.csv) · [Baseline certificates](packets-baseline.csv) · [Prior table](../packet/REPORT.md#6-consequences-and-remaining-range)

**PROVEN using the refereed packet cap.** The filters leave **1,468** certified higher-rank candidate classes. Every rank-one class with a witnessed rank and a computed generator is excluded as the class of a physical grid. Among the 35 candidates through \(|d|=200\), **every physical scalene packet has marked rank at least two**. All 607 primitive directions allowed by the refined generator cap gave zero two-prime hits. [Candidate classes](survivors.csv) · [Direction certificates](packets-cyclic.csv) · [Height-cap review, §§4–5 and 8](../cap-review/REVIEW.md)

**OPEN.** 89 classes are unresolved. PARI gives the interval \([0,2]\) on 66 classes and \([1,1]\) without a rational witness on 23 classes. The latter have no rank-one packet certificate. Through \(|d|=2,000\), all 1,922 reported rank-one rows have witnesses and certificates, and 17 classes are unresolved. The class and packet results give necessary conditions for a grid. Existence in the candidate classes and cyclic packets in higher-rank classes above \(|d|=200\) remain open here. [Unresolved classes](unresolved.csv)

## 1. Class filters and certification

**PROVEN, independent of the packet cap.** Local solubility excludes no whole sextic class. The local projections at 2, 3, 7, 13, 19, and 37, the residue rank floors, and the 3-isogeny image restrictions can force divisibility of the multiplier \(v\) in \(D=dv^6\). The CSV records those primes and the rank floor for \(3\nmid v\) where the residue is permitted. Rank zero and a zero full \(E\)-image exclude an entire class. The existing phase obstruction at \(-3\), the prior multiplier conditions at \(49,169\), and the scale-one rank floor are retained. An image of dimension \(a_E=1\) forces a full zero-class row or column. [Local projections and rank](../ranksieve/REPORT.md) · [Image and residue rules](../shapes/REPORT.md#5-ranks-and-sextic-classes) · [Zero-axis and scale rules](../zeroaxis/REPORT.md#5-rank-floors-and-sextic-classes)

**CHECKED.** PARI/GP 2.17.4 ran `ellrank` on \(E:y^2=x^3+16d\) and \(F:y^2=x^3-432d\). The individual PARI intervals and their combined interval are recorded separately from `rank_lo`, which counts independent rational points. `rank_hi` is the minimum certified upper bound. Rows where PARI reports \([1,1]\) without finding a point remain open until a witness is found. Efforts 8, 12, and 20 were used on rank-one rows with no witness. The two isogeny images are certified by explicit points and the exact trace-cubic cube test. In exact positive rank the attained dimensions sum to \(r+\mathbf{1}_{d\text{ square}}+\mathbf{1}_{-3d\text{ square}}\). In unresolved rows each image upper bound comes from the rank upper bound and the opposite image lower bound. [Rank script](ranks.gp) · [Rank witnesses](rank-witnesses.tsv) · [Image algorithm](../shapes/images.py) · [PARI bounds review](../packet-review/REVIEW.md)

**PROVEN / CHECKED, independent of the packet cap.** The same Fermat-line tests exclude six additional square and nine additional cyclic classes above \(|d|=200\). For a square class the code tests both cubic twists of every projective \(E\)-image direction, and a direction is impossible if either twist has rank upper bound zero. For a cyclic class the code forms the cyclic trace cubic of each direction. The square root of the field discriminant gives the conductor. The primitive cubic character is determined up to conjugation by splitting at unramified primes. A nonzero exact central modular-symbol sum, together with the nonzero untwisted central value and the abelian rank-zero theorem used in the original exclusion, rules out that direction. A class is excluded when all its directions are ruled out. [Line certificates](line-fields.csv) · [Original square and cyclic arguments](../shapes/REPORT.md#5-ranks-and-sextic-classes)

## 2. Generators, lattice bounds and modular certificates

**PROVEN.** Here \(\widehat h\) is the half-abscissa canonical height, half of PARI's `ellheight`. For \(W=x^3/(4k)\) with \(k=16d\), the refereed uniform duplication argument gives \(h(W(2P))\ge4h(W(P))-3\log18\). The homogeneous duplication formula \([A:B]\mapsto[A(A-2B)^3:B(4A+B)^3]\) gives the upper inequality with additive \(\log125\). Telescoping brackets \(6\cdot4^s\widehat h(P)\) between \(h(W(2^sP))-3\) and \(h(W(2^sP))+2\). The implementation encloses the latter rational coordinate height with its bit length and outward rational bounds for \(\log 2\). [Exact height code](common.py) · [Duplication and the uniform height floor](../packet/REPORT.md#3-the-exceptional-word-and-a-uniform-multiplier-cutoff) · [Independent check](../packet-review/REVIEW.md)

**PROVEN / CHECKED.** The packet height floor \(\widehat h>0.074\) bounds the saturation index independently of the two cyclic-packet caps. In rank one the free lattice covolume is at least \(\sqrt{0.074}\). In ranks two and three, disjoint balls of radius \(\sqrt{0.074}/2\) in the height metric give covolume lower bounds \(3(0.074)/4\) and \((0.074)^{3/2}/2\), using \(\pi>3\). Hadamard gives an upper bound on the starting subgroup covolume from the product of the individual height upper bounds. The ratio bounds its index. PARI `ellsaturation` is called with one more than the integer upper bound, so every possible index prime is tested. `elltors` supplies the torsion points. [Saturation bound](saturate.py) · [Saturated bases for the 35 classes](saturation-cyclic.tsv) · [Refereed height floor](../packet-review/REVIEW.md)

**PROVEN using the refereed packet cap.** For a direction represented by \(G\) of certified height lower bound \(l\), the index window is \(0<|n|\le\lfloor\sqrt{386576/\max(l,0.074)}\rfloor\), and every torsion translate is included. At good primes splitting \(k\), the Cayley coordinate \((y-\sqrt{k})/(y+\sqrt{k})\) turns the trace relation into a product of three values equal to one. The prime search tests finite, nonzero and injective Cayley values on the entire list before using pair lookup. Modulo both primes, any rational packet in the window must survive. The implementation uses the prior finite-field point code and an exact C++ lookup. [Sieve driver](packets.py) · [Pair lookup](sieve.cpp) · [Two-prime method](../packet-review/REVIEW.md) · [Refined cap](../cap-review/REVIEW.md#8-strongest-established-statement-and-remaining-scope)

**CHECKED.** Saturated generators and packet certificates were obtained for all 4,747 witnessed rank-one classes, including classes eliminated by an earlier filter. The packet test is the first class exclusion on 2,917 rows. The only raw two-prime hits were the two globally opposite triples in \(d=432\). Exact arithmetic recovers \((24,144),(-12,72),(-8,-80)\) up to simultaneous sign on the ordinates. Two abscissae are negative, which excludes a physical packet. The Python reference sieve agrees with the C++ scan on \(d=5,49,432\), including the torsion translates at \(49\) and both positive-control hits at \(432\). [Rank-one certificates](packets-rank1.csv) · [Recovered-witness certificates](packets-recovered.csv) · [Cross-check](verification.txt) · [Known exceptional triple](../packet/REPORT.md)

**PROVEN / CHECKED using the refereed generator cap.** The 35 higher-rank curves all have trivial torsion. Three distinct abscissae require three distinct nonzero absolute indices, so the bound from the packet sum alone is \(\widehat h(G)<386576/14\). That ellipsoid contains between **7,621,677 and 7,631,601** primitive directions up to sign across the 35 lattices, with **6,735,355 to 6,744,537** on \(d=-107\) alone. The code counts upper and lower ellipsoids by exact integer slices and Möbius inversion. The separate refereed generator inequality \(\widehat h(G)<15.047\) applies to the primitive generator of the saturated rational line of any physical cyclic packet. It reduces the exhaustive sieve to 607 directions up to sign, with counts from 5 to 86 per class. Polarization and outward interval bounds enclose the height Gram forms. Enumeration uses a certified lower positive-definite form, followed by direct height brackets, so every possible direction is covered. Across all directions 62 triples passed the first prime and zero passed the second. [Direction counts](direction-counts.csv) · [Enumerated directions](directions.csv) · [Enumeration](directions.py) · [Generator cap, §5](../cap-review/REVIEW.md#5-the-independent-bounds-for-the-generator-and-class)

## 3. Candidate statistics

**CHECKED.** At \(|d|\le5,000\) the 1,468 certified candidates have ranks 2, 3 and 4 in counts 1,311, 153 and 4. The 1,215 candidates with \(a_E=1\) all require a zero-class axis. The complete joint distribution is below. [Joint distribution at all cutoffs](distribution.csv)

| Rank | \(a_E\) | \(a_F\) | Classes |
| ---: | ---: | ---: | ---: |
| 2 | 1 | 1 | 1140 |
| 2 | 2 | 0 | 169 |
| 2 | 2 | 1 | 1 |
| 2 | 3 | 0 | 1 |
| 3 | 1 | 2 | 75 |
| 3 | 2 | 1 | 76 |
| 3 | 3 | 0 | 2 |
| 4 | 2 | 2 | 4 |

**CHECKED.** Candidate shares use all signed sixth-power-free classes as denominator. The retained share also counts unresolved classes. [Survival fractions](survival.csv)

| Cutoff | Classes | Certified candidates | Open | Candidate share | Retained share |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 200 | 394 | 35 | 0 | 8.88% | 8.88% |
| 500 | 986 | 114 | 1 | 11.56% | 11.66% |
| 1,000 | 1,968 | 257 | 6 | 13.06% | 13.36% |
| 2,000 | 3,934 | 537 | 17 | 13.65% | 14.08% |
| 3,000 | 5,900 | 843 | 40 | 14.29% | 14.97% |
| 4,000 | 7,866 | 1,155 | 62 | 14.68% | 15.47% |
| 5,000 | 9,832 | 1,468 | 89 | 14.93% | 15.84% |

## Reproduction

**CHECKED.** Run commands in this directory under Bash. `run_gp.sh` uses the requested GP executable by default, invokes it with `-fq` and `/dev/null`, appends `quit`, and uses one GP thread. The raw rank chunks and saturation inputs preserve the outputs of the bounded runs. The following commands rerun aggregation, the historical 35-class packet calculation, and the reference-sieve controls from the saved arithmetic inputs. [GP wrapper](run_gp.sh) · [Verification script](verify.py)

```bash
TMPDIR="$PWD" nice -n 19 c++ -O3 -std=c++17 -Wall -Wextra -o sieve sieve.cpp
nice -n 19 bash run_gp.sh saturation-cyclic.gp > saturation-cyclic.tsv
nice -n 19 python3 -B directions.py saturation-cyclic.tsv directions.csv direction-counts.csv
nice -n 19 python3 -B packets.py saturation-cyclic.tsv --directions directions.csv > packets-cyclic.csv
nice -n 19 python3 -B table.py 5000 classes.csv rank-witnesses.tsv --lines line-fields.csv \
  --packets packets-baseline.csv packets-rank1.csv packets-recovered.csv
nice -n 19 python3 -B summarize.py classes.csv 200 500 1000 2000 3000 4000 5000
nice -n 19 python3 -B verify.py
```

**CHECKED.** To regenerate a raw chunk, run `nice -n 19 bash run_gp.sh ranks -200 200 > ranks-200.tsv` with the signed endpoints for that chunk. Use `recover.py` on rows without witnesses and `merge_ranks.py` to overlay successful searches. Generate saturation inputs with `saturate.py` and the appropriate stage, then pass the input to `run_gp.sh` and its output to `packets.py`. Generate Fermat-line inputs with `line_fields.py`, run them with `run_gp.sh`, then call `line_fields.py` again with `--results` and `--output`. [Point recovery](recover.py) · [Rank merge](merge_ranks.py) · [Fermat-line driver](line_fields.py)
