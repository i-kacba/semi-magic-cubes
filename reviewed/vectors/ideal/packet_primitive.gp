\\ For which indices n does the generator G of a rank-one class curve E_16d have a prime p = 2 mod 3 (p >= 5,
\\ p not dividing d) with exact order r_p(G mod p) = n ?  Such a prime is a primitive divisor of the n-th term of
\\ the elliptic divisibility sequence of G whose annihilator in Z[omega] is (n); the packet argument then
\\ excludes n as the largest index on a scalene transversal.
default(parisize, 400000000);
NMAX = 120; PMAX = 3000000;
scan(d) = {
  my(E = ellinit([0,0,0,0,16*d]), R = ellrank(E), G, seen = vector(NMAX), miss);
  G = ellsaturation(E, R[4], 200)[1];
  forprime(p = 5, PMAX,
    if(p % 3 != 2 || (16*d) % p == 0 || denominator(G[1]) % p == 0, next);
    my(Ep = ellinit(E, p), o = ellorder(Ep, G));
    if(o <= NMAX, seen[o] = 1));
  miss = select(n -> !seen[n], [1..NMAX]);
  print("d=", d, "  indices n <= ", NMAX, " without such a prime below ", PMAX, ": ", miss);
}
{ foreach([3, 5, 7, 8, 12, 13, -18, -28], d, scan(d)); }
quit
