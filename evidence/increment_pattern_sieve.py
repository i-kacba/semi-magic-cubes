"""Exact congruence and square-ratio filters. Emit Magma for the rest."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt


def primes_through(limit):
    primes = []
    for n in range(2, limit + 1):
        if all(n % p for p in primes if p <= isqrt(n)):
            primes.append(n)
    return primes


def valuation(n, p):
    power = 0
    while n % p == 0:
        n //= p
        power += 1
    return power


def valuation_passes(hs, p):
    exponents = [valuation(h, p) for h in hs]
    # For split primes, all valuations above this cutoff are possible.
    cutoff = 3 * max(exponents)
    allowed = []
    for a in exponents:
        if p == 3:
            values = {a + 1 + 2 * j for j in range(a)} | {3 * a}
        elif p % 3 == 2:
            values = set(range(a, 3 * a + 1, 2))
        else:
            values = {a + 2 * j for j in range(a)} | set(range(3 * a, cutoff + 1))
        allowed.append(values)
    return bool(set.intersection(*allowed))


def gap(h, x):
    return h * (3 * x * x + 3 * h * x + h * h)


def roots(hs, H):
    xs = []
    for h in hs:
        if H % h:
            return None
        q, r = divmod(4 * (H // h) - h * h, 3)
        if r or q <= h * h:
            return None
        t = isqrt(q)
        if t * t != q or (t - h) % 2:
            return None
        xs.append((t - h) // 2)
    return tuple(xs)


def residue_passes(hs, limit, primes):
    for p in primes:
        modulus = p
        if p <= limit:
            while modulus * p <= 2048:
                modulus *= p
        if not hs:
            break
        images = {
            h: sum(1 << r for r in {gap(h, x) % modulus for x in range(modulus)})
            for h in {h for triple in hs for h in triple}
        }
        hs = [(a, b, c) for a, b, c in hs if images[a] & images[b] & images[c]]
    return hs


def square_pair_gaps(hs):
    for a, b in combinations(hs, 2):
        common = gcd(a, b)
        aa, bb = a // common, b // common
        u, v = isqrt(aa), isqrt(bb)
        if u * u != aa or v * v != bb:
            continue
        constant = Fraction(aa * (b**3 - a**3), 3 * a)
        if constant.denominator != 1:
            return []
        n = constant.numerator
        found = set()
        for left in range(1, isqrt(n) + 1):
            right, remainder = divmod(n, left)
            if remainder or (right + left) % (2 * u) or (right - left) % (2 * v):
                continue
            ta = (right + left) // (2 * u)
            if ta <= a or (ta - a) % 2:
                continue
            H = gap(a, (ta - a) // 2)
            xs = roots(hs, H)
            if xs is not None:
                found.add((H, xs))
        return sorted(found)
    return None


def curve(hs):
    a, b, c = hs
    d = b * c
    for p in primes_through(c):
        while d % (p * p) == 0:
            d //= p * p
    offsets = [Fraction(d * (h**3 - a**3), 3 * a) for h in (b, c)]
    scale = 1
    for p in primes_through(3 * a):
        power = max(valuation(e.denominator, p) for e in offsets)
        scale *= p ** ((power + 1) // 2)
    offsets = [scale**2 * e for e in offsets]
    assert all(e.denominator == 1 for e in offsets)
    return d * scale**2, *(e.numerator for e in offsets)


def print_magma(cases):
    from cypari2 import Pari

    pari = Pari()
    print('''Q := Rationals();
Z := Integers();
R<X> := PolynomialRing(Q);
function PositiveRoot(h, H)
    q := (4*H-h^3)/(3*h);
    if q le h^2 or Denominator(q) ne 1 then return 0; end if;
    square, t := IsSquare(Z!q);
    if not square or (t-h) mod 2 ne 0 then return 0; end if;
    return (t-h) div 2;
end function;
function FullBasis(E, b, c, coords)
    lo, hi := RankBounds(E);
    if hi eq 0 then return [ E | ]; end if;
    G := [E![p[1],p[2],1] : p in coords];
    assert #G eq hi and IsLinearlyIndependent(G);
    // Move only the height calculation to the model with common squares removed.
    w := &*[Z | p[1]^(p[2] div 2) : p in Factorization(GCD(b,c))];
    w2 := w^2;
    B := b div w2;
    C := c div w2;
    D := [B,C,C-B];
    losses := 0;
    for prime in Factorization(&*D) do
        p := prime[1];
        e := Min([Valuation(z,p) : z in D | z mod p eq 0]);
        if e gt 1 then
            assert #[z : z in D | z mod p eq 0] eq 1;
            losses +:= (2*e+Valuation(4,p))*(1+Ilog(2,p));
        end if;
    end for;
    k := 0;
    while 2^k*(C-B) lt C do k +:= 1; end while;
    lower := (Ilog(2,C) - (2*k+losses)/3) / 4;
    assert lower gt 0;
    M := Max([ (1+B*C)^2, 4*(1+B)*(1+C) ]);
    upper := [];
    for P in G do
        W := (4*P)[1]/w2;
        naive := 1+Ilog(2, Max(Abs(Numerator(W)), Denominator(W)));
        Append(~upper, (naive+(1+Ilog(2,M))/3)/16);
    end for;
    boundSquared := (hi/lower)^hi * &*upper;
    bound := Isqrt(Floor(boundSquared));
    print "Rank and saturation prime bound", hi, bound;
    return Saturation(G, Max(2,bound) : TorsionFree:=true);
end function;
procedure CheckCase(hs, d, b, c, coords)
    print "Start", hs, [d,b,c];
    E := EllipticCurve(X*(X-b)*(X-c));
    G := FullBasis(E, b, c, coords);
    if IsEmpty(G) then
        A, m := TorsionSubgroup(E);
        points := [m(g) : g in A | g ne A!0 and Denominator(m(g)[1]) eq 1];
    else
        points := IntegralPoints(E : FBasis:=G);
    end if;
    output := [];
    for P in points do
        assert P[3] eq 1 and Denominator(P[1]) eq 1;
        H := (3*hs[1]*P[1]/d+hs[1]^3)/4;
        if Denominator(H) eq 1 then
            xs := [PositiveRoot(h,H): h in hs];
            if 0 notin xs then
                assert &and[(xs[i]+hs[i])^3-xs[i]^3 eq H : i in [1..3]];
                Append(~output, <Z!H,xs>);
            end if;
        end if;
    end for;
    print "Done", hs, #points, output;
end procedure;''')
    for hs in cases:
        d, b, c = curve(hs)
        E = pari.ellinit([0, -b - c, 0, b * c, 0])
        pari.setrand(1)
        _, _, _, points = pari.ellrank(E, 3)
        print(f"CheckCase({list(hs)}, {d}, {b}, {c}, {points});")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    parser.add_argument("--from", dest="lower", type=int, default=1)
    parser.add_argument("--case", type=int, nargs=3)
    parser.add_argument("--magma", action="store_true")
    args = parser.parse_args()

    assert [gap(h, x) for h, x in zip((1, 13, 43), (618, 165, 72))] == [1147627] * 3
    primes = primes_through(max(997, args.limit))
    all_hs = list(combinations(range(1, args.limit + 1), 3))
    valuation_primes = [p for p in primes if p <= args.limit]
    after_valuation = [hs for hs in all_hs if all(valuation_passes(hs, p) for p in valuation_primes)]
    survivors = residue_passes(after_valuation, args.limit, primes)
    if args.limit >= 43:
        assert (1, 13, 43) in survivors
    remaining = []
    if not args.magma:
        print(f"{len(all_hs)} triples, {len(after_valuation)} after valuations, {len(survivors)} after residues")
    for hs in sorted(survivors, key=lambda hs: (hs[-1], hs)):
        if hs[-1] < args.lower:
            continue
        if args.case is not None and hs != tuple(args.case):
            continue
        square_gaps = square_pair_gaps(hs)
        if square_gaps is None:
            remaining.append(hs)
        if not args.magma:
            print(hs, "elliptic" if square_gaps is None else square_gaps)
    if args.magma:
        print_magma(remaining)


if __name__ == "__main__":
    main()
