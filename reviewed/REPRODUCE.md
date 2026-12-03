# Reproduction

Run the commands from this directory using Bash, Python 3 and PARI/GP 2.17.4. The Python proof drivers use the standard library. The final cell sieve uses a C++17 compiler. The independent reimplementation of that sieve also uses NumPy. The archived reports give the inputs and expected outputs for each calculation. Compare output and inspect diagnostics, since GP may continue after an error in a loaded script.

```sh
GP=$(command -v gp)
export GP
```

## Gram identities

Replay on the saved sample of 1,087 primitive signed lines. The validator uses fully certified factorizations for the sample, checks the exact finite local corrections and independently compares the heights and pairings numerically. It should print `PASS` and 6,522 symmetric entries. The separate bitmask check enumerates the depth-pattern possibilities.

```sh
(cd vectors/gramproof-review && "$GP" -fq validate.gp < /dev/null)
(cd vectors/gramproof-review && python3 -B enumerate.py)
```

[Expected GP output](vectors/gramproof-review/validate.txt) · [Expected depth-pattern output](vectors/gramproof-review/enumerate.txt)

## Rank-one classification

The pure-word computation and the shifted-word audit use exact arithmetic. The first Python command certifies the real constants with rational inequalities and regenerates the small-word input for the symbolic replay. The large-word audit uses only rational parameter heights and reductions modulo primes. It regenerates the empty survivor list. Run these commands in a writable copy if you want to keep the archived input and output files untouched.

```sh
(cd vectors/packet && "$GP" -fq small_words.gp < /dev/null)
(cd vectors/rankone-review && python3 -B audit_words.py)
(cd vectors/rankone-review && "$GP" -fq audit_symbolic.gp < /dev/null)
(cd vectors/rankone-review && python3 -B audit_large.py)
```

The symbolic audit should print `PASS`. The final command should report zero survivors for both torsion orders. [Pure words](vectors/packet/small_words.txt) · [Exact constants and 457 words](vectors/rankone-review/audit_words.txt) · [Symbolic result](vectors/rankone-review/audit_symbolic.txt) · [Modular result](vectors/rankone-review/audit_large.txt)

## Small classes

```sh
(cd vectors/ranksieve && "$GP" -fq ranks.gp < /dev/null)
(cd vectors/shapes && python3 -B images.py)
(cd vectors/zerorow && python3 -B verify.py "$GP")
(cd vectors/zerorow2 && python3 -B verify.py "$GP")
(cd vectors/lastthree && python3 -B verify.py "$GP")
```

`ranks.gp` prints algebraic descent intervals. `images.py` checks the supplied rational witness coordinates and both isogeny images against those intervals. The first verifier certifies the cubic-field descents and relative-index obstructions, and prints the 41 direction rows. The next verifier checks the point catalogue and paired and single-line certificates. The last verifier checks the remaining class profiles and height bounds. These scripts also cover selected archived controls. [Rank result](vectors/ranksieve/ranks.csv) · [Isogeny images](vectors/shapes/sextic.csv) · [Direction result](vectors/zerorow/certificates.csv) · [Further exclusions](vectors/zerorow2/certificates.csv) · [Final profiles](vectors/lastthree/certificate.txt)

## Fixed descent data and background calculations

The finiteness arguments are written proofs from published theorems. Some inputs, including the Fermat charts and third jets, have independent exact checks. The archived eight-cube line data are available directly, including both permutations for each of the 400 incomplete grids. Some background controls describe how that input was originally generated. The seed-derived scripts for the earlier wildcard and uniformity reports expect the original seed catalogue. The principal replays above use the bundled certificate inputs. [Third-jet scripts](vectors/etale-review/REVIEW-section8.md#reproduction) · [Archived line pairs](vectors/lines/control_results.csv) · [Line input](vectors/lines/inputs.gp)
