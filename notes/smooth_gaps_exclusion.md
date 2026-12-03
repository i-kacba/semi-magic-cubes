# Every gap of a positive distinct additive cube grid has a prime factor above 13

Let `S = {2, 3, 5, 7, 11, 13}`. A positive `S`-smooth integer has at most two
representations as `X³ − Y³` with integers `X > Y > 0`. Consequently, in an
additive grid `x_ij³ = A_i + B_j` of nine distinct positive integer cubes, each
of the six positive axis gaps has a prime factor greater than 13.

## Complete classification

Von Känel and Matschke's Theorem E certifies the completeness of their database
D4. Section 5.3.2 explicitly includes the form `f(u,v) = u³ + v³` with
`S` the first six primes. Table 2 on the authors' data page links the 171
primitive solutions of this equation with positive `z = f(u,v)`. The entries
with `u > 0 > v` give exactly the primitive differences
`x³ − y³ = z` through `(x,y) = (u,−v)`. [Paper] · [Data page] · [Table]

For each of those 39 pairs, write its gap as `k·n³`, with `k` the positive
cube-free part. Exact division by the six primes gives 36 classes. These are
the only classes with more than one pair.

| `k` | First `(x,y,n)` | Second `(x,y,n)` | Least gap with both representations |
| ---: | --- | --- | ---: |
| 65 | (88,43,21) | (191,146,39) | 1,322,517,105 |
| 91 | (6,5,1) | (9,1,2) | 728 |
| 126 | (71,23,14) | (127,121,13) | 759,599,568 |

Restricting instead to `{2,3,7,13}` leaves 22 primitive pairs in 20 classes.
Only classes 91 and 126 still have two pairs. This is the prime set from the
[local gap-product divisibility result](global_descent_determinant.md#prime-factors-forced-in-the-gap-product).

## Fixed-gap argument

For a fixed positive gap `L`, a representation `L = X³ − Y³` has
`g = gcd(X,Y)` and primitive pair `(x,y) = (X/g,Y/g)`. Its primitive gap
`L/g³` is supported on the same set of allowed primes and has the same
cube-free part as `L`. The primitive pair determines `g` uniquely by
`g³ = L/(x³ − y³)`. Thus the number of representations of `L` is at most
the size of its cube class in the table.

More precisely, writing `L = k·t³`, a primitive table entry `(x,y,n)`
of class `k` gives a representation exactly when `n` divides `t`, with
`(X,Y) = (t/n)·(x,y)`. For the three classes above, the double representations
occur exactly at the listed least gap times an `S`-smooth cube.

Sort the offsets on both axes. Each positive gap `B_l − B_j` must be
represented by the three ordered root pairs `(x_il,x_ij)` as `i` runs
over the rows. Distinctness gives three different pairs. Transposition applies
the same argument to each `A_k − A_i`. Every gap therefore has a prime
factor greater than 13.

## Reproduction

Run from the directory containing this note. [Verifier](../evidence/smooth_gaps_verify.py)

```bash
curl -fsSL 'https://bmatschke.github.io/solving-classical-diophantine-equations/thue-mahler-equation/thueMahler_1_0_0_1_m1_n6.txt' |
    python3 -B smooth_gaps_verify.py
```

The verifier pins the authors' text file by SHA-256, checks its rows and prints
all primitive differences grouped by cube-free part for both choices of
`S`. The authors' former Bordeaux site has an archived copy with the same
hash. Completeness comes from Theorem E and the specific case in Section 5.3.2.
[Archived table]

[Paper]: https://arxiv.org/abs/1605.06079
[Data page]: https://bmatschke.github.io/solving-classical-diophantine-equations/#thueMahler
[Table]: https://bmatschke.github.io/solving-classical-diophantine-equations/thue-mahler-equation/thueMahler_1_0_0_1_m1_n6.txt
[Archived table]: https://web.archive.org/web/20251008231214id_/https://www.math.u-bordeaux.fr/~bmatschke/data/thueMahler_1_0_0_1_m1_n6.txt
