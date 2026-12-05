import sys
path = sys.argv[1]
B = 20000
cubes = {n**3: n for n in range(1, 3*B)}
xs3 = [x**3 for x in range(1, B+1)]
def det(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
def secant(marks):
    for k in range(3):
        i, j = [m for m in range(3) if m != k]
        if det(marks[i], marks[j], (-marks[k][1], -marks[k][0])) == 0:
            return True
    return False
tot = sec = bad = 0
for line in open(path):
    p, q = map(int, line.split())
    tri = []
    for x3 in xs3:
        y = cubes.get(x3 + p)
        if y is None: continue
        z = cubes.get(x3 + q)
        if z is None: continue
        tri.append((cubes[x3], y, z))
    if len(tri) != 2:
        bad += 1; continue
    (x0, y0, z0), (x1, y1, z1) = sorted(tri)
    marks = [(x0, x1), (y0, y1), (z0, z1)]   # three points on the perpendicular gap curve
    tot += 1; sec += secant(marks)
print("seeds with exactly two triples:", tot, "skipped:", bad)
print("perpendicular gap triple is a secant triple:", sec, "share %.3f" % (sec / tot))
