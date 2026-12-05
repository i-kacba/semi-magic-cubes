#!/usr/bin/env python3
"""Check the supplied D=3367 example and generate an exact six-cell control."""
from itertools import combinations
from pathlib import Path
import sys

from strata import secant

grid = (2, 9, 33, 15, 16, 34)
shift = (grid[1] ** 3 - grid[0] ** 3, grid[2] ** 3 - grid[0] ** 3)
assert shift == (721, 35929)
assert all(grid[i + 3] ** 3 - grid[i] ** 3 == 3367 for i in range(3))
assert (33 - 9) * (2 + 16) == (34 - 16) * (15 + 9) == 432
assert len(set(grid)) == 6 and all(x > 0 for x in grid)
seed_path = Path(sys.argv[1])
assert any(tuple(map(int, line.split())) == shift for line in seed_path.open())
print("D=3367: both sides of the type-0 quadric are 432.")
print(f"Seed offsets {shift} give rows {grid[:3]} and {grid[3:]}.")

variables = ("x00", "x01", "x02", "x10", "x11", "x12")
ring = ','.join(variables)
boundary = ','.join((*variables, *(f"{a}^3-{b}^3" for a, b in combinations(variables, 2))))
matrix = ','.join(map(str, grid))
text = f"""
ring r=0,({ring}),dp;
LIB "elim.lib";
ideal I=x11^3+x00^3-x10^3-x01^3,
        x12^3+x00^3-x10^3-x02^3,
        {secant(0, "0")};
ideal boundary={boundary};
map seed=r,{matrix};
"SEED_EQS",seed(I);
"SEED_BOUNDARY",seed(boundary);
ideal G=std(I);
for (int i=1;i<=size(boundary);i++)
{{
    G=sat(G,ideal(boundary[i]));
}}
"RESULT",dim(G)-1,mult(G),size(G);
"SEED_SATURATED",seed(G);
quit;
"""
Path(__file__).with_name("control-six.sing").write_text(text)
