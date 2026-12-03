# Exact divisibility from the nine mixed differences

Use row pair order \(01,12,02\) on both axes. If the four adjacent mixed root differences are \(6(x,y,z,w)\), telescoping gives the full mixed-difference table

\[
6R(v)=6\begin{pmatrix}
x&y&x+y\\
z&w&z+w\\
x+z&y+w&x+y+z+w
\end{pmatrix},\qquad v=(x,y,z,w).
\]

For positive raw moduli \(M_{ij}\), put \(n_{ij}=M_{ij}/\gcd(M_{ij},6)\). Then \(M_{ij}\mid6R_{ij}(v)\) iff \(n_{ij}\mid R_{ij}(v)\). The nine normalized conditions define a rank-four lattice \(\Lambda\subseteq\mathbb Z^4\), since \(\operatorname{lcm}_{ij}(n_{ij})\mathbb Z^4\subseteq\Lambda\). For a full sorted integer cube grid, the nine `localDivisor` values supply the raw moduli. Every adjacent mixed difference is divisible by six, and the original mixed minor is \(36Q(v)\) for \(Q(v)=xw-yz\). [Lean theorems](../lean/WholeSquareMixedLattice.lean) · [Local divisors](../lean/WholeSquareMixedDivisors.lean)

## Exact fixed divisor

For an integral basis \(b_0,\ldots,b_3\) of \(\Lambda\), write \(P(u,v)=Q(u+v)-Q(u)-Q(v)\). The positive fixed divisor \(C\) is the gcd of the four \(Q(b_i)\) and the six \(P(b_i,b_j)\) for \(i<j\). Indeed,

\[
Q\bigl(\textstyle\sum_i t_i b_i\bigr)
=\sum_i t_i^2 Q(b_i)+\sum_{i<j}t_it_j P(b_i,b_j).
\]

Conversely, a divisor common to all lattice values divides \(Q(b_i)\) and \(Q(b_i+b_j)\), hence the polarizations. The exactness theorem quantifies over every divisor and every integral combination. The gcd is positive because for \(L=\operatorname{lcm}_{ij}(n_{ij})\) the lattice contains \((L,0,0,L)\), where \(Q=L^2\).

The original divisor for the normalized table is the lcm, over the nine choices of two rows and two columns, of the gcd of the two opposite modulus products. Every corresponding minor of \(R(v)\) is \(\pm Q(v)\). `original_dvd_content` shows that this lcm divides \(C\), and `original_raw_dvd_content` proves that the original raw lcm divides \(36C\) for arbitrary raw moduli. When each raw modulus is \(6n_{ij}\), the original raw lcm is 36 times the normalized lcm. For a full sorted integer grid, `grid_content_bound` combines \(36C\mid\mathrm{minor}(g)\) with the strict gap-product bound \(243\,g_{00}^{16}(36C)<5\Delta\). Exactness concerns the nine linear congruences alone. [Lean theorems](../lean/WholeSquareMixedLattice.lean)

## Compute and certify the basis

Start with the identity column basis \(B\) of \(\mathbb Z^4\). For each row form \(\ell\) of \(R\), with normalized modulus \(n\), compute \(r=\ell B\). Apply unimodular column operations to clear all but the first coordinate of \(r\). For a current pair \((a,b)\) and \(sa+tb=g=\gcd(a,b)>0\), the determinant-one block

\[
\begin{pmatrix}s&-b/g\\ t&a/g\end{pmatrix}
\]

sends \((a,b)\) to \((g,0)\). Replay the same operations on the columns of \(B\). The surviving coefficient \(u\) is subject to \(n\mid gu\), which is equivalent to \(n/\gcd(n,g)\mid u\). Multiply the first basis column by this period. When the row vanishes, \(g=0\) gives period one. Every column operation preserves the previous lattice and the period step cuts it down to the kernel of precisely the new congruence. Induction proves that the four final columns form an integral basis.

The script accepts nine raw moduli by default, or normalized moduli with `--normalized`. It prints the basis, charges and operations for every row. To replay a certificate, call `basis(moduli, certificate)` with the normalized table and the printed operations. It checks each two-column determinant, the cleared row, and recomputes the period. The script uses Python's standard library. [Implementation](../evidence/WholeSquareMixedLattice.py)

```sh
python3 WholeSquareMixedLattice.py --normalized 4 1 1 4 2 1 1 1 4
python3 WholeSquareMixedLattice.py 8 1 3 8 4 6 2 1 24
python3 WholeSquareMixedLattice.py --examples witness_search_eight_cube_examples.jsonl
```

## Synthetic control

For \(n=[[4,1,1],[4,2,1],[1,1,4]]\) the conditions are \(4\mid x,z,x+y+z+w\) and \(2\mid w\). An integral basis is \((4,0,0,0),(0,4,0,0),(0,0,4,0),(0,-2,0,2)\). All four diagonal values are zero. The nonzero cross values are \(8,-16,8\), hence \(C=8\) while the original lcm is 4. The strictly positive point \((8,2,4,2)\) is admissible and has \(Q=8\). For a raw table \(6n\), these imply a change from 144 to 288 for the unnormalized minor. [Lean control](../lean/WholeSquareMixedLattice.lean) · [Computation](../evidence/WholeSquareMixedLattice.compute.log)

For the example raw input `8 1 3 8 4 6 2 1 24`, normalization recovers the control table. The raw lcm is 24 and imposing all nine congruences together with the factor six gives 288 on the unnormalized minor. [Computation log](../evidence/WholeSquareMixedLattice.compute.log)

## Eight-cube data and finite local lifts

Each row of `witness_search_eight_cube_examples.jsonl` gives eight rational roots. Clear the denominators and divide by their common integer gcd. This gives a primitive eight-root array with a missing southeast corner. The five rectangles with four known roots have exact cube additivity, which the script checks before using \(M=r\operatorname{lcm}(6,P)\) with the full common inert-gap product \(P\). The four rectangles through the missing corner carry normalized modulus one. This defines a partial homogeneous module for the putative completion. [Source data](../evidence/witness_search_eight_cube_examples.jsonl) · [Divisor formula](WholeSquareLocalGapContent.md)

For the finite local experiment, keep the same eight roots and solve the southeast cube condition modulo \(2^{12}\) and modulo 3. Combine the two residues by CRT and verify all nine additive cube identities modulo \(3\cdot2^{12}=12288\). Use only the 2-primary part of the local charge, plus the universal factor of 3 for this precision. For each rectangle, let \(r\) be the minimum root valuation at 2, capped at 12. If \(k=12-3r\ge1\), divide the four roots by \(2^r\) and let \(h,v\) be the valuations of the two reduced cube gaps, capped at \(k\). When both are positive, all four reduced roots \(A,B,C,D\) are odd. Put \(S=B+C-A\). The identity

\[
(S-D)(S^2+SD+D^2) = 3(B-A)(C-A)(B+C)-(A^3+D^3-B^3-C^3)
\]

gives \(2^{\min(h+v,k)}\mid S-D\): the quadratic factor is odd, and the two differences between odd roots have the same valuations as their cube gaps. In the other reduced cases, cube additivity mod 2 gives the factor 2 alone. Restoring \(2^r\) and the factor of 3 yields the raw modulus. For \(k<1\) use the baseline 6. These caps use only the stated finite precision. The script checks the resulting constraints on representative root lifts. [Implementation](../evidence/WholeSquareMixedLattice.py)

- **Partial module.** All 60 inputs give \(C/\mathrm{lcm}=1\). The normalized original lcm is greater than one in all 60. For line 1 the original and exact normalized divisors are both 37, giving \(36\cdot37=1332\) on the unnormalized minor.
- **Complete finite local module.** All 59 completed residue arrays give \(C=\mathrm{lcm}=1\), or 36 on the unnormalized minor. Line 8 has no southeast cube residue: its required cube is \(1844553808\equiv16\pmod{32}\). [Eight-cube certificate](../lean/WitnessEightCubeCertificate.lean)

The data comparisons above concern the specified partial and finite local systems. The conditional full-grid inequality can use the stronger divisor whenever an actual grid's normalized table exhibits a gain. [Computation log](../evidence/WholeSquareMixedLattice.compute.log)

verification machine checked the nine printed declarations under the pinned Lean 4.33.1 toolchain. Each uses only `propext`, `Classical.choice` and `Quot.sound`. [Kernel log and source SHA-256](../evidence/WholeSquareMixedLattice.kernel.log)
