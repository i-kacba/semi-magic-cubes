"""Exact check of the small Gaussian-integer square reported by the special-set track (S = 7, Y = i(11,-13,2)).
Run: python3 -I small_gaussian_square.py"""
A = [[49+77j, -71, 49-14j], [49+91j, 49+14j, -23], [94, 49-77j, 49-91j]]
def cube(z):
    a, b = int(z.real), int(z.imag)          # exact integer arithmetic on Gaussian integers
    return (a**3 - 3*a*b*b, 3*a*a*b - b**3)
C = [[cube(z) for z in row] for row in A]
rows = [tuple(sum(c[k] for c in row) for k in range(2)) for row in C]
cols = [tuple(sum(C[r][s][k] for r in range(3)) for k in range(2)) for s in range(3)]
cells = [c for row in C for c in row]
print("row sums   ", rows)
print("column sums", cols)
print("all six equal:", len(set(rows + cols)) == 1, "| nine cubes distinct:", len(set(cells)) == 9, "| none zero:", (0, 0) not in cells)
print("real cells:", [(int(z.real)) for row in A for z in row if z.imag == 0])
