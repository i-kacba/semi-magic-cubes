# Cube-class independence and finite local tests

The rank-zero line criterion excludes certain spans of the six
axial gap classes. Neither a multiplicative identity on the
solution variety nor a finite list of local cube tests forces
the gap classes to lie in a small span.

Normalize the first cube to 1. With four adjacent gaps `h,k,v,w`,
the cube values are the nine affine linear forms `L_ij=1+A_i+B_j`,
where `A=(0,v,v+w)` and `B=(0,h,h+k)`. The 36 pairwise differences
give 24 forms up to sign: the six axial gaps and the 18 forms
`H+V,H−V` with `H` an axial gap of `B` and `V` an axial gap of `A`.
These 24 homogeneous linear forms are pairwise nonproportional.

## On the generic solution

Over an algebraically closed field of characteristic zero let
`K` be the rational function field in `h,k,v,w`. The generic root
grid has field `F=K(cuberoot(L_ij): (i,j)≠(0,0))`. The eight
nonconstant `L_ij` are distinct irreducible affine linear forms.
Their valuations make their classes independent over `F_3` in
`K*/K*³`, so the Kummer extension has degree `3^8`.

For any one of the 24 gap forms `G`, the valuation along `G=0`
has all the `L_ij` as units. The extension is unramified there:
adjoining a cube root of a unit is étale over the valuation ring
in characteristic zero, since the derivative at the root is a
unit. At each extension of this valuation, `G` has valuation one
and every other gap form has valuation zero. Therefore all 24
gap classes remain independent in `F*/F*³`. In particular a
multiplicative identity in the root-grid equations cannot force
the six axial classes into a two-dimensional cube-class span.
Specialized rational solutions could still obey an arithmetic
restriction on those classes.

## Even with finitely many local checks

Fix any finite set `S` of rational primes. There are arbitrarily
large integer gap tuples with all 24 classes independent for
which the nine values `1+A_i+B_j` are distinct and positive, and
are cubes over `Q_p` for every `p` in `S`. They are also cubes
at 24 additional primes, each certifying one independent class.

Choose 24 distinct inert primes `q_G>32` outside `S`, one per
gap form, by Dirichlet's theorem. Over `F_(q_G)` choose a point
on `G=0` avoiding the other 23 gap hyperplanes and the eight
nonconstant cube-value hyperplanes `L_ij=0`. Each forbidden
intersection is proper and has at most `q_G²` of the `q_G³`
points on `G=0`. The cube-value hyperplanes do not contain it,
since they avoid the origin. Lift the chosen point modulo `q_G²`
so that `G` has valuation exactly one, using a coefficient of
`G` equal to `1` or `−1`. All other gap forms then have valuation
zero. All nine cube values are units at `q_G`, and every unit is
a cube there because `q_G≡2 mod 3`.

At each prime in `S` prescribe all four gaps to be zero modulo a
sufficiently large power. The resulting values are `1 mod p^e`,
so they are p-adic cubes by openness of the unit cube subgroup.
Combine all congruences by CRT. The positive representatives may
be taken arbitrarily large, and their 24 gap forms are nonzero
by the chosen valuations. Those valuations make the 24 classes
independent over `F_3`.

One can assign any fixed number of fresh primes to each gap
form, repeating the same construction. Thus the number of prime
divisors appearing to exponent one in each difference can also
be arbitrarily large while passing any prescribed finite list
of local cube tests.

This construction supplies local cubes and positive real cubes for
selected gap tuples. A common rational root grid is the remaining
global condition.
