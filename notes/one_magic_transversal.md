# One magic diagonal and the six-cube maximum

Let the nine entries of a semi-magic square of order three be distinct positive integers, and let the common row and column sum be \(S\). A transversal chooses one cell from each row and column. Row and column permutations can move any transversal to the main diagonal. Write the resulting square as

```
a b c
d e f
g h i
```

Put \(D=a+e+i-S\). Removing the first row and first column leaves a block of sum \(S+a\), since the entire square sums to \(3S\) and the removed lines overlap at \(a\). Subtracting \(e+i\), and repeating at the other two diagonal cells, gives

\[
 f+h-2a=c+g-2e=b+d-2i=-D.
\]

The three triples of cells in these equations partition all nine cells. If \(D=0\), each triple is a nonconstant three-term arithmetic progression. Three distinct positive cubes cannot form such a progression, by the exponent-three case of the theorem on \(x^n+y^n=2z^n\). Each triple therefore contains at least one noncube. **With even one magic transversal, at most six of the nine entries can be cubes.** In particular a square with seven, eight or nine cubes already misses the target sum on all six transversals. [Darmon and Merel, Main Theorem, part 1](https://www.math.mcgill.ca/darmon/pub/Articles/Research/18.Merel/paper.pdf)

The six-cube bound for one prescribed magic transversal is sharp. Take the additive grid with row bases \(72^3,165^3,618^3\) and column offsets \(0,d,2d\), where

\[
 d=115^3-72^3=178^3-165^3=619^3-618^3=1\,147\,627.
\]

The three row intervals of length \(2d\) are disjoint. Each row starts with two cubes, so its last entry is a noncube. Apply the [Latin-square rearrangement](README.md) to these nine entries. In the rearranged square, the three entries with offset \(d\) form a transversal of sum \(72^3+165^3+618^3+3d=S\). This makes one magic transversal with exactly six cubes.

For arbitrary \(D\), every hypothetical nine-cube square gives three disjoint representations of the *same* nonzero integer \(-D\) as \(x^3+y^3-2z^3\), for each of its six transversals. In additive coordinates \(A_i+B_j\), the six defects are exactly \(3A_i-\sum A\) and \(3B_j-\sum B\). Within either group they sum to zero. Two defects from different groups cannot sum to zero: the two transversals intersect in one cell \(v=A_i+B_j\), and their defects sum to \(3v-S\). If this vanished, the two other entries in the row through \(v\) would average to \(v\). Thus the cubic progression theorem excludes zero and opposite defects but gives no upper bound on their absolute values.

In fact even the smallest absolute defect, and simultaneously every axial gap, can be arbitrarily large in **primitive eight-cube** examples. Normalize the least entry to \(1\). In the [eight-cube extension construction](multiplicative_normalization.md), fix one positive four-cube rectangle with strict distinct axis gaps, for example \(1^3,9^3,10^3,12^3\). Choose small bounded open intervals for the two new axis parameters away from the endpoints \(0,1\), cell collisions and zeros of the six defects. This is possible since the parameters vary independently over open intervals in the real shape space and none of those equalities is identically satisfied there. Shrink to closed subintervals with nonempty interior. All normalized entries stay bounded above, and every axial gap and absolute defect stays bounded away from zero. The construction gives infinitely many distinct rational grids there, each with exactly eight cubes. If the least common denominator \(L\) of the eight roots stayed bounded, the bounded roots could take only finitely many values. Thus \(L\) is unbounded. Clearing denominators multiplies all gaps and defects by \(L^3\). The eight integral roots are primitive because one root is \(L\), and for every prime dividing \(L\) at least one reduced denominator attains its full exponent. The ninth entry also becomes integral by additivity. Any uniform absolute upper bound for a full square therefore has to use the ninth cube condition.

## The six individual representation tests all pass on an eight-cube square

Use the secant example in its semi-magic arrangement

```
    72³     678³   619³
   178³     618³   675³
543202659   115³   165³
```

Every row and column sums to 549215659 and \(815^3<543202659<816^3\). For each transversal put \(m=S-\text{(transversal sum)}\). Each row below gives three triples \((x,y,z)\) with \(x^3+y^3-2z^3=m\), and the nine roots within each row are distinct positive integers. The first two triples in each row use the eight known cubes. The third is an independent arithmetic solution, found by exact integer search.

| \(m\) | First triple | Second triple | Third triple |
| ---: | --- | --- | --- |
| 308321254 | (115,675,72) | (178,678,165) | (493,579,141) |
| 239774661 | (165,618,72) | (178,619,115) | (39,1122,837) |
| 227418030 | (72,618,165) | (115,619,178) | (320,796,537) |
| −613199627 | (72,115,675) | (165,178,678) | (7343,8106,7745) |
| 304878373 | (72,675,115) | (165,678,178) | (304,653,94) |
| −467192691 | (72,165,618) | (115,178,619) | (2763,24636,19563) |

Thus the requirement of three disjoint representations at each of the six defects, tested separately even over the positive integers, does not exclude this primitive eight-cube square. A nine-cube witness must realize all six rows on the same nine entries with the required incidences.
