# Rank-two Heron directions and free scalar quotients

Use the exact normalized root image on \(E^9\), where \(E:y^2=x^3+16\).
Let \(C\) be the smooth normalization of an irreducible matching curve
containing the normalized tuple of a rational physical grid on an
integer rank-two surface translate. Write \(H_C\le\mu_6\) for the
diagonal scalar stabilizer. Every
nonidentity element of \(H_C\) acts without fixed branches, and
\(g(C/H_C)\ge2\). This removes the entire low-genus torsion-offset catalogue
for both signs, including the nonzero flex offsets. The proof uses the
exact root inverse at the final divisor step.
[Root inverse](WholeSquareHeronAbelOrbit.md) · [Integer surfaces and torsion offsets](WholeSquareHeronTorsionCatalogue.md)

For a nontrivial stabilizer, all nine coordinate maps vary. A constant
coordinate would be fixed by a nontrivial scalar, but the physical marks
have \(x,y\ne0\) by Fermat at exponent three for the original rational
product roots. The curve spans its surface and has \(g(C)\ge2\) by the
packet exclusion of elliptic cosets. Every line of slopes has rank two
by the same exclusion. Saturate the integer plane and extend its basis
to an integral basis of the nine factors. This identifies the quotient
and a complementary lift with \(E^7\). The quotient offset \(q\) is fixed
by \(H_C\), since a scalar carrying \(C\) to itself must preserve its
surface translate. Use the complementary lift of \(q\) as the ambient
translation. For order two its nine coordinates lie in \(E[2]\), for
order three in \(\{O,F,-F\}\) with \(F=(0,4)\), and for order six they
are zero because a primitive sixth root minus one is a CM unit.
The lift uses the geometric stabilizer over algebraically closed
constants and allows nonzero 2-torsion offsets.
[Nonconstant projections](WholeSquareHeronLowGenus.md) · [Elliptic cosets and footprint test](WholeSquareHeronRankTwoMatching.md)

## Parallel directions and the Cayley function

Put \(\Phi(P)=(y(P)+4)/(y(P)-4)\). A packet equation is
\(\prod_{i=1}^3\Phi(P_i)=1\), and \(\Phi(-P)=\Phi(P)^{-1}\).
We use two physical restrictions on identities along the curve. Slots
off both axes cannot have the same ordinate. Within a packet no two have
opposite ordinates. More generally the finite pair in a row and the
finite pair in a column through the same mark cannot be identical as
unordered pairs of ordinates. These statements follow from off-axis
injectivity, positive pair sums on the rational twist, and the unique
multiset intersection of perpendicular packets. Their consequences for
equality and opposition persist under common normalization, also on the
negative twist. [Six-packet incidence](WholeSquareHeronPacketIncidence.md)

In a parallel direction write its marks as \([n]U+T\), for integer
\(n\). The parameter \(U\) varies and maps onto \(E\).
To analyze a constant product in one direction, fold negative \(n\) into
inverse factors, replacing \(T\) by \(-T\). For flex offsets and the
largest remaining \(n>0\), take lifts of \(\pm F\) under \([n]\) of exact
order \(3n\).
Such lifts exist by choosing primitive components in \(E[3n]\) at each
prime, with the required lift at three. No smaller multiplier has a zero
or pole there, since \([m]U=\pm F\) would give \(n\mid m\). The two
valuations force the three net exponents at offsets \(O,F,-F\) to be
equal. Descend on \(n\). Each balanced triple has constant product \(-1\):
its divisor vanishes, and at \(U\to O\) the principal coefficients of the
three factors have product \(1\cdot(1/8)\cdot(-8)=-1\).

A 2-torsion translate uses a different relation. Write
\(f_{n,T}(U)=\Phi([n]U+T)\) for \(T\in E[2]\). Pullback of the zero and
pole divisors of \(\Phi\) under doubling, using \([2]F=-F\), gives
\[
          f_{2m,O}\prod_{T\in E[2]}f_{m,T}=-1.
\]
The constant comes from \(U=O\), where each nonzero 2-torsion factor is
\(-1\). These generate all constant relations. At the largest remaining
multiplier \(n\), a lift of \(F-T\) of exact order \(6n\) isolates the
exponent of each nonzero \(T\) at \(n\). A smaller multiplier \(j\)
could hit a zero or pole there only if \(6n\mid6j\), and at \(n\) the
points \(F-T\) and \(-F-T'\) are distinct for all \(T,T'\in E[2]\).
If \(n\) is odd, exact-order \(3n\) isolates the unshifted exponent too,
since \(3n\mid6j\) would imply \(n\mid j\). If \(n\) is even, use the
displayed relation to replace the unshifted factor with factors at
\(n/2\) and descend. Each generator with coefficient \(c_m\) contributes
that exponent in three exclusive nonzero 2-torsion slots. A relation with
at most five signed factors has \(3\sum_m|c_m|\le5\). If the product is
one, \(\sum_m c_m\) is even, so every \(c_m=0\).

A direction class contains no full line by rank two. It cannot contain
all four arms of a crossing. Cancelling the central factor gives
equality of two products of two factors in one direction. In the flex
case the absolute net exponent mass is divisible by three, even and at
most four, hence zero. The 2-torsion argument likewise gives zero. The individual packets
have no opposite pair, so exact cancellation means the two pairs are
identical. The finite mask classification covers all \(2^9\) direction
supports. A class without a full line or an absent centre with all four
arms has size at most five, and a class of size five is a full \(2\times2\)
block plus its opposite cell. In that case two rows divided by the
through column give the Cayley factor of the opposite cell as the product
of the other four. In the flex case the odd signed total of five implies
an odd total balanced exponent, giving constant \(-1\). In the 2-torsion
case all net exponents must vanish, inconsistent with the odd total.
This eliminates size five.
Two complementary admissible masks are impossible. Thus there are
**at least three directions and at most four slots per direction**.

## Local logarithms and every pole footprint

Use invariant elliptic logarithms in the two surface coordinates. On a
branch their initial nonzero vector is \(v t^m\). A slope form
\(L_i\in\mathbb Q^2\) has order \(m\) if \(L_i(v)\ne0\). Call such a
form strong. Any other nonzero form belongs to the single tangent
annihilator and has the same larger order \(b\). Call it weak. None of the
nine individual logs is identically zero, since every mark varies.
Put \(K_0=\mathbb Q(\zeta_3)\).

At \(O\), write \(f_O(z)=\log\Phi(P(z))\) for its regular Cayley logarithm.
In invariant log \(x'=2y\), \(y'=3x^2\), and \(f_O'=-24/x\). Thus
\[
  x(z)=z^{-2}-16z^4/7+O(z^{10}),\qquad
  f_O(z)=-8z^3(1+16z^6/21+O(z^{12})).
\]
In a three-pole line, two weak slots give a unique leading cubic from the
strong slot, and all three weak contradict slope rank two. If there is
one weak slot, the other logs \(u,w\) have opposing leading cubes. For the
phase \(\xi\in\mu_3\) that cancels them, \(u+\xi w\) either vanishes
identically or has order \(b\), since the corresponding form kills \(v\).
Oddness and CM give
\[
     f_O(u)+f_O(w)=(u+\xi w)\,G(u,w)
\]
where \(G\) has exact order \(2m\) on the branch by the cubic divided
difference at opposing leading readings. The sum is zero or has order
\(b+2m<3b\), so the weak term cannot cancel it. **Every slot of every
three-pole line is strong.** Its leading cubic equation
\(\sum_i L_i(v)^3=0\) therefore excludes \(v\in\mathbb P^1(K_0)\) by
Eisenstein Fermat. In a one-pole line the prior transverse equation
\((L_j+\xi L_k)(v)=0\) comes from a nonzero form over \(K_0\), independent
of the pole form. Hence its pole is strong and its tangent lies in
\(\mathbb P^1(K_0)\). This excludes the mixed full line and mixed full
cross from the footprint classification. Every nonempty footprint other
than all origin is a partial matching.
[Earlier footprint classification and transverse equation](WholeSquareHeronRankTwoMatching.md)

At the all-origin tuple the six initial cubics have a common irreducible
factor over \(\mathbb Q\) of degree two or three. Each root of such a
factor is simple in each of the cubics, since a repeated factor of degree
at least two cannot occur in a cubic. On blowing up the tangent, any one
packet then determines a unique smooth branch there by the implicit
function theorem. Diagonal CM preserves the packet and fixes the
tangent, so it fixes that branch, and hence \(H_C=\mu_6\). The branch
itself is smooth on the surface, and all its mark logs have order one.
There are at most three such branches in total, bounded by the degree of
one initial cubic.

The next jet gives a further simultaneous constraint before the global
divisor argument. Write the tangent as \([1:\tau]\), let \(Q_\ell(t)\)
be the sum of the cubes of the three slope readings \(L_i(1,t)\) on line
\(\ell\), and write the branch in the blowup using first log coordinate
\(u\). The coefficient of \(u^6\) in its change of tangent is
\(-\frac{16}{21}\sum_i L_i(1,\tau)^9/Q_\ell'(\tau)\), the same for all six
lines. Since the cubes sum to zero, \(\sum_i L_i(1,\tau)^9\) is three
times the cube of their product. This exact condition works in the
residue field of the common factor.

## Six-cycle comparison for fixed branches

If inversion fixes an ambient point, every finite ordinate is zero,
so every line has a pole. Its mixed footprint must be a perfect
matching. For a mixed order-three fixed point, the finite marks are
\(\pm F\). A line with one pole has opposite flexes. Write the finite
logs as \(u,-w\) at \(F,-F\), respectively. The ratio
\(\Phi(F+u)/\Phi(F+w)\) tends to one and \(u,w\) have equal orders. If
both were weak, their forms would be proportional and the leading ratio
would imply \(w=\xi u\) for \(\xi\in\mu_3\) identically, making the ratio
one everywhere. The nonconstant pole rules this out. Both finite logs
are strong, and after one CM phase \(\operatorname{ord}(w-u)=b\), where
\(b-m=3m\) by the pole logarithm and the leading term of the ratio. In a
pole-free line the two majority signs must balance the one minority
sign in the Cayley valuation. The minority order is the sum of the
majority orders, so only the minority is weak and \(b=2m\). Therefore a
mixed order-three fixed point also has a perfect-matching footprint.

In a perfect matching of poles reindex them as the diagonal. The six
finite slots form a cycle, successive slots sharing a row or column.
For inversion, weak status propagates across this cycle by the
one-pole transverse equation, and all six cannot be weak by the bound
of four. The finite slots are therefore strong for either scalar.
In both cases neighboring finite tangent readings are opposite up to
\(\mu_3\). Write the readings as
\(\sigma_i \lambda_i a\), where \(\sigma_i\in\{1,-1\}\) alternates on the
cycle, \(\lambda_i\in\mu_3\), and \(a\ne0\) is common.
For inversion the label also determines the finite 2-torsion point,
since the transverse equation is \(x_i^2L_i(v)+x_j^2L_j(v)=0\)
and all finite \(x_i^3=-16\). For order three the sign determines the
finite flex, since adjacent finite slots have opposite signs.

If the tangent in \(K_0\) is nonrational, evaluation at it is injective
on rational forms. Two slots of the same alternating color with the
same label would give identical forms and the same finite point, hence
identical marks on the curve. They are off both axes. Two adjacent slots
with the same label would have opposite forms and opposite finite points,
hence opposite ordinates in a packet. Thus each alternating triple uses
all three labels, and each slot has the same label as its unique
nonneighbor of the other color. In the diagonal indexing these are the
transpose pairs. They give opposite ordinates at all three transpose
pairs along the curve. The pair sums in any row of two off-diagonal
entries and its corresponding column now have opposing signs on the
rational twist. This contradicts positivity. The tangent is rational.

On a rational tangent the adjacent phases are all one, and the six
finite readings are alternately \(a,-a\). For inversion all six finite
2-torsion points are the same \(T\). At \(T\) put
\(f_T(z)=\log(-\Phi(T+z))\), where \(T+z\) uses the local log. It is odd
because \(T=-T\), and its linear and cubic coefficients are
\(-24/x(T)\ne0\) and \(24\), since \(x(z)=x(T)+3x(T)^2z^2+O(z^4)\).
In the row and column through a pole, write the two sums of the finite
log forms as \(S_1,S_2\). Each kills the tangent and must balance the same
pole logarithm. Its leading coefficient is determined by the common
nonzero linear coefficient of \(f_T\), because the odd pair sum is
\(S_i\) times a unit. Thus \(S_1=S_2=S\ne0\) as forms. The two pair sums
are \(f_T(u)+f_T(S-u)\) and \(f_T(v)+f_T(S-v)\). Their difference in the
analytic ring in \(S,u,v\) is divisible by \(S(u-v)(u+v-S)\) by oddness
and symmetry. The cubic coefficient makes the quotient a unit.
Equality of the pair sums forces the two unordered pairs of logs, and
hence marks, to agree. This contradicts the unique perpendicular
packet intersection.

For order three orient the alternating colors by \(F,-F\). At a given
pole its row and column give the ratios \(f(u)/f(u+S_1)\) and
\(f(v)/f(v+S_2)\), where \(f(z)=\Phi(F+z)=\frac18 z^{-3}G(z)\) and
\(G(z)=1+O(z^3)\). The positive-flex logs \(u,v\) have the same tangent
reading. Comparing the leading \(3S_i/u\) or \(3S_i/v\) of the ratio
minus one in order \(3m\) gives \(S_1=S_2=S\ne0\) as forms. If \(u\ne v\),
the difference of the logarithms of the ratios has a pole-part term
from \(3\big(\log(1+S/u)-\log(1+S/v)\big)\) of exact order
\(\operatorname{ord} S+\operatorname{ord}(v-u)-2m\). The difference from
\(\log G\) is divisible by \(S(v-u)\) in the analytic ring and has higher
order. Hence equality forces \(u=v\), and again the two finite pairs
agree. This excludes every mixed fixed point of either scalar.

## The pole-free flex pattern

The only remaining possible order-three fixed configuration away from
all origin has nine flexes. Each line contains exactly one weak minority,
with common order \(b=2m\), as above. The weak slots are consequently a
perfect matching. The other six slots are a cycle of majority signs,
all equal by connectivity. Negate the tuple for this local argument if
needed to make the majority signs positive. The annihilator of the
weak form is now rational. Fix a rational surface basis of log forms
\(x,w\) with orders \(m,2m\), respectively.

At one shared minority mark, the row and column majority pairs are
both at \(F\), and their Cayley products agree. With four majority logs
\(u_1,u_2,v_1,v_2\), put \(p=u_1u_2\), \(q=v_1v_2\).
At \(F\) the series is
\[
 \Phi(F+z)=\tfrac18 z^{-3}(1+4z^3+O(z^6)).
\]
Indeed \(x=8z+32z^4+O(z^7)\) and \(y=4+64z^3+256z^6+O(z^9)\) by the
elliptic invariant derivatives. The leading tangent readings are
rational in a common scaling. Therefore equality of the two products
gives \(p/q=1+O(t^{3m})\); the initial ratio is a rational cube root of
one. The difference \(p-q\) is a quadratic in \(x,w\), whose three terms
have orders \(2m,3m,4m\). Its order at least \(5m\) forces equality as
binary forms. Comparing the first regular correction of the products
now gives equal sums of cubes of the two leading readings, and equality
of \(p,q\) gives equal products. The unordered pairs of leading cubes,
and then of rational readings, agree. Factorization of the equal binary
products now identifies the two forms with those readings, since each
reading is nonzero and fixes the proportionality. Thus the finite pairs
are identical, again contradicting incidence. This excludes the
pole-free order-three case even on nonzero flex translates.

## Global exclusion of low genus

The only possible branch fixed by any nonidentity scalar is now all
origin. Such a branch has \(H_C=\mu_6\) and all nine pole logs have order
one. On \(B=C/H_C\) let \(L\) be the pulled-back projective root bundle,
\(k\) the local order of its Heron section \(D\) in \(L^{12}\), and \(p_i\)
the local orders of the four-root products. At an all-origin branch the
inertia is six and
\[
       -2=\operatorname{ord}_{C}(x_i)=6(p_i-k/3).
\]
Thus all \(p_i\) are equal. Inverting the rectangle sum matrix makes all
nine root orders equal. The root sections have no common zero, so every
root order is zero and \(k=1\). Elsewhere on \(B\) the cover is unramified
and \(\delta^6=D\) makes the local order divisible by six. Since
\(\deg\operatorname{div}(D)=12\deg L\), the number of these simple
contacts is divisible by six. It is at most three and must be zero.
[Root divisor and Kummer inertia](WholeSquareHeronLowGenus.md#the-full-root-divisor-budget-on-the-quotient)

Riemann–Hurwitz now gives \(2g(C)-2=|H_C|(2g(B)-2)\), proving the claim
also when \(H_C=1\). The exact common-orbit inverse identifies \(B\)
with the normalized root image. For each fixed rational
\(\epsilon>0\), the finite height-derived surface family and Faltings
give qualitative finiteness of rank-two grids with
\(|d|\ge Z^\epsilon\), after the finite isolated and singular
exceptions. For the finite set of actual torsion-offset directions, a
normalized torsion offset is killed by six because its denormalized
offset is a rational torsion tuple on the twist. This supplies a fixed
finite offset menu, including those whose normalization needs a field
larger than \(K_0\). The same proof gives qualitative finiteness of the
torsion-offset sector across all signed twists. These conclusions
supply no effective height bound from Faltings. The moving full-span
nontorsion offsets outside the large-twist regime, and the higher-rank
loci, still need uniform control.
[Large-twist surface family](WholeSquareHeronRankTwoMatching.md) · [Torsion-offset descent](WholeSquareHeronTorsionCatalogue.md) · [Moving offsets](WholeSquareHeronOffsetDescent.md)

Lean checks the complete direction masks, remaining pole footprints and cycle-label implication,
the exponent, valuation and divided-difference algebra, and the final
divisor congruence and genus implication. The elliptic logarithm and
analytic-germ arguments, geometric quotient, and Faltings transfer are
written proofs. [Lean](../lean/WholeSquareHeronDirectionMatroid.lean) · [Pinned audit](../evidence/WholeSquareHeronDirectionMatroid.kernel.log)
