"""Audit of the global inputs of the four Mordell-Weil class exclusions (needs cypari2).

For each class: the Weierstrass model used by the README, the stated generators, PARI's rank bounds,
torsion, independence (regulator), and saturation of the stated subgroup at primes up to 200."""
import cypari2
pari = cypari2.Pari()
pari.allocatemem(10 ** 9)
CASES = [
    ("(7,1,8)  README (7,1,1)", 784, [("-7", "21")]),
    ("(1,151,26)", 16 * 3926 ** 2, [("-520", "10296"), ("7420/9", "-767008/27")]),
    ("(37,1,38)", 16 * 1406 ** 2, [("-148", "5328"), ("-588596/2025", "242335792/91125")]),
    ("(4921,1,8) README (4921,1,1)", (4 * 4921) ** 2, [("-703", "-6327"), ("-136", "-19620"), ("777", "29267")]),
]
for name, D, gens in CASES:
    E = pari.ellinit([0, 0, 0, 0, D])
    pts = [pari(f"[{x},{y}]") for x, y in gens]
    on = all(int(pari.ellisoncurve(E, P)) for P in pts)
    lo, hi, _, _ = pari.ellrank(E)
    tors = pari.elltors(E)
    reg = pari.ellheightmatrix(E, pts)
    det = pari.matdet(reg)
    sat = pari.ellsaturation(E, pts, 200)
    index = (float(det) / float(pari.matdet(pari.ellheightmatrix(E, sat)))) ** 0.5
    print(f"{name}: y^2 = x^3 + {D}; generators on curve: {bool(on)}; PARI rank bounds [{lo}, {hi}]; "
          f"torsion {tors[1]} gens {tors[2]}; regulator of stated points {float(det):.6f}; "
          f"index in the 200-saturation {index:.6f}")

