# Reflected secants in the saved axial census

A positive triple means three distinct marks \((x,y)\) with \(0<x<y\) and the same \(D=y^3-x^3\), ordered by increasing \(x\). Its secant test is the exact equality
\[
 (x_2-x_1)(y_1+x_0)=(y_2-y_1)(x_1+y_0).
\]
The ordered chord law identifies this with the signed relation \(P_0=P_1+P_2\). The cube-free integral case also has the pair-saturation criterion of Fujita–Nara. [Chord and rank criteria](WholeSquareAxialSecantCount.md) · [Fujita–Nara](https://doi.org/10.4064/aa168-1-1)

## The two complete triples in each eight-cube record

The original-scale records come from replaying `eight_cube_grids` on `seeds-20000.txt`. The separate primitive roster uses the 4,315 lines of the saved round-13 archive. Convert those official square coordinates to additive coordinates and sort both axes by the cube values, including the forced noncube. For a hole in additive position \((i,j)\), the horizontal triple uses the two columns other than \(j\), and the vertical triple uses the two rows other than \(i\). This gives two complete triples even when the hole is interior. The raw record carries the seed label or source line number, the eight roots in sorted additive layout, the missing value, its integer cube-root floor, and the six marked pairs. Each archive record has weight one. [Seed replay](../evidence/axial_marked_rank.py) · [Primitive source](../evidence/witness_fixed_sum.eight_cube.jsonl) · [Layout conversion](../lean/AdditiveGrid.lean) · [Raw coordinates](../evidence/axial-secant-archive-data/)

| Archive | Both | H only | V only | Exactly one | Neither | H marginal | V marginal |
|---|---:|---:|---:|---:|---:|---:|---:|
| Original seed scale, 1,674 | 248 | 409 | 519 | 928 | 498 | 657/1674 | 767/1674 |
| Primitive shapes, 4,315 | 1,298 | 1,296 | 1,057 | 2,353 | 664 | 2594/4315 | 2355/4315 |

For the original-scale roster the observed both fraction is \(248/1674\), or 14.815%. The product of its labelled marginals is \(503919/2802276\), or 17.982%, and the difference is \(-88767/2802276\). The exact odds ratio is \(123504/212271\). For the primitive roster the observed fraction is \(1298/4315\), or 30.081%. The product of its labelled marginals is \(6108870/18619225\), or 32.809%, and the difference is \(-508000/18619225\). Its exact odds ratio is \(861872/1369872\).

The orientation-independent shorter/longer gap labels give 675 shorter-only and 253 longer-only original-scale records, with marginal product \(462423/2802276\). The primitive contingency table stays the same under those labels. Both rosters have fewer both-secants than their own marginal-product reference. These are associations within rosters selected by their construction. Archive construction determines the record weights and dependencies, so the comparisons are descriptive within each roster. [Generated counts](../evidence/axial-secant-archive-data/totals.json)

## Unordered triples in the gap scan

The saved scan log has aggregate counts. To recover the raw repeated-gap roster, replay the existing exact scan at its original inclusive cutoff \(10^{13}\). For a positive increment \(h=y-x\) the condition \(y^3-x^3\le L\) is equivalent to \(3(2x+h)^2\le4\lfloor L/h\rfloor-h^2\), and \(h^3<L\) is necessary. For each admissible \(h\) use the integer square-root formula in the scan to enumerate the full positive \(x\) range. All generated differences fit the signed 64-bit array. This recovers 407,323,533 pairs and the same 19,553 gaps with at least three representations as the log. For a repeated gap the exact divisor routine tries every positive divisor \(h\) of \(D\) with \(h^3<D\). The equality \(3(2x+h)^2=4D/h-h^2\) determines the only candidate positive start for that divisor, with parity and the cube identity checked. There is no separate root-height cutoff. Each unordered set of three starts contributes once. All 21,590 triples have six distinct endpoints, agreeing with the historical disjoint-pair total. [Scan method and saved total](../evidence/minimum_gap.py) · [Original log](../evidence/minimum-gap-1e13.log) · [Replayed raw marks](../evidence/axial-secant-archive-data/gap-marks.jsonl)

| Interval for \(D\) | Gaps with ≥3 marks | All triples | Secants | Nonsecants | Gaps with ≥1 secant | Mixed gaps |
|---|---:|---:|---:|---:|---:|---:|
| \([10^3,10^4)\) | 1 | 1 | 1 | 0 | 1 | 0 |
| \([10^4,10^5)\) | 2 | 2 | 2 | 0 | 2 | 0 |
| \([10^5,10^6)\) | 10 | 10 | 8 | 2 | 8 | 0 |
| \([10^6,10^7)\) | 29 | 32 | 22 | 10 | 22 | 1 |
| \([10^7,10^8)\) | 83 | 92 | 64 | 28 | 64 | 2 |
| \([10^8,10^9)\) | 248 | 275 | 190 | 85 | 190 | 8 |
| \([10^9,10^{10})\) | 664 | 736 | 504 | 232 | 504 | 20 |
| \([10^{10},10^{11})\) | 1,794 | 1,968 | 1,342 | 626 | 1,342 | 47 |
| \([10^{11},10^{12})\) | 4,708 | 5,212 | 3,571 | 1,641 | 3,570 | 131 |
| \([10^{12},10^{13})\) | 12,014 | 13,262 | 9,184 | 4,078 | 9,177 | 325 |
| **Total** | **19,553** | **21,590** | **14,888** | **6,702** | **14,880** | **534** |

The small intervals below \(10^3\) and the endpoint \(10^{13}\) produce no record. The comparison below \(10^{10}\) reproduces **791 secant and 357 nonsecant triples**, from 1,037 gaps. At that cutoff 760 gaps have only secant triples, 31 are mixed, and 246 have only nonsecant triples. The full roster has 14,346 secant-only gaps, 534 mixed and 4,673 nonsecant-only. The eight-unit excess of secant triples over gaps supporting them first occurs above \(10^{11}\).

For the exploratory slopes use unweighted ordinary least squares with an intercept against \(k\) for \([10^k,10^{k+1})\), using \(\log_{10}\) counts. The eight decades \(k=5,\ldots,12\) with both counts positive give secant and nonsecant slopes 0.438807 and 0.461021, so the log secant odds slope is −0.022214. Restricting to \(k=8,\ldots,12\) gives 0.421892 and 0.421168, with odds slope +0.000724. The change with the starting decade limits the interpretation to the observed range. Both fits describe the recorded gap range. [Exact count and fit script](../evidence/axial_secant_archive_audit.py)

## Independent rank checks and formal scope

Take the least \(D\) in each populated decade with a cube-free nonsecant and its first lexicographic nonsecant triple. The eight gaps are 152551, 1147627, 22910797, 442245349, 1066365937, 11313777601, 102708324901 and 1087744903687. The existing `rank_mod_m` reduced Tate pairing test with \(m=2\) gives rank three on every triple. An independent certificate records three rows obtained at good primes \(\ell\) from the square classes of \(X(P)-r\), where \((r,0)\) is a point of order two and \(X(P)=12(x^2+xy+y^2)\). Each recorded argument is nonzero and the matrix of square-class bits has odd determinant. These are the standard two-torsion Kummer maps, from the functions with divisors \(2(r,0)-2O\), so they kill doubles. On the torsion-free cube-free twist any nonzero integral relation can be divided to primitive coefficients, contradicting invertibility modulo two. Hence the sample certifies rank at least three. [Raw rank certificates](../evidence/axial-secant-archive-data/rank-sample.jsonl) · [Existing reduction test](../evidence/axial_marked_rank.py) · [Torsion argument](WholeSquareAxialSecantLattice.md)

The enumeration in Lean works on the supplied raw rows. It checks the integer cube values, the hole and the additive layout, both marked triples, and every gap record and decade interval. The library `sublistsLen` produces each length-three sublist once on a strictly ordered list. The arithmetic checker handles the sampled mod-two matrices. Lean also checks the arithmetic inequality that bounds each increment’s scan range. Coverage of the full numerical interval and transfer from the original source files to the supplied rows use the external replay described above. The seed results are scoped to the saved seed file at the original seed scales.

To regenerate these artifacts, run `axial_secant_archive_audit.py OUT --replay-gaps` in the shared slot in the original environment from the directory with the source datasets. The `--lean DEST` mode consumes the raw output and writes the generated Lean modules. Check `WholeSquareAxialSecantArchiveAudit` with `bin/slot bin/build-module`. [Source and artifact hashes](../evidence/axial-secant-archive-data/SHA256SUMS) · [Lean summary](../lean/WholeSquareAxialSecantArchiveAudit.lean) · [Pinned audit](../evidence/WholeSquareAxialSecantArchiveAudit.kernel.log)
