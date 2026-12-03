"""Run PARI/GP scripts through cypari2 (bundles PARI 2.19, no gp binary needed).

    python3 -m venv /tmp/h2venv && /tmp/h2venv/bin/pip install cypari2
    /tmp/h2venv/bin/python h2_rank_run.py h2_rank_parity.gp
"""
import sys

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
for path in sys.argv[1:]:
    pari(f'read("{path}")')
