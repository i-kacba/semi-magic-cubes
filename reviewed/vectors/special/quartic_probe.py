"""Explore the single binary residue orbit with six different cells."""
from itertools import product

from quartic_reduction import add_bits, cube, defects, displacement_system, strip_system


def solver(matrix, size):
    """Precompute row operations on all possible right hand sides."""
    pivots = {}
    constraints = []
    for i, row in enumerate(matrix):
        labels = 1 << i
        while row:
            j = (row & -row).bit_length()-1
            if j not in pivots:
                pivots[j] = row,labels
                break
            other,operations = pivots[j]
            row ^= other
            labels ^= operations
        if not row:
            constraints.append(labels)
    free = [j for j in range(size) if j not in pivots]

    def solve(rhs):
        h = sum((x&1)<<j for j,x in enumerate(rhs))
        if any((h&condition).bit_count()%2 for condition in constraints):
            return []
        result = []
        for assignment in product((0,1), repeat=len(free)):
            bits = sum(b << j for b,j in zip(assignment, free))
            for j in sorted(pivots,reverse=True):
                row,labels = pivots[j]
                bits |= (((h&labels).bit_count()+(row&bits).bit_count())%2)<<j
            result.append(bits)
        return result
    return solve


start,strip_matrix = strip_system()
strip_solver = solver(strip_matrix + [1<<2],30)
row_solver = solver(displacement_system(),15)
zero = ((0,)*5,)*3
initial = [add_bits(zero,bits,0) for bits in row_solver([0]*26) if bits]


def probe(s, precision):
    strip = start
    candidates = initial
    for k in range(1,precision):
        values = [cube(p) for p in strip]
        equations = [values[0][h]-values[j][h]-values[3][h]+values[3+j][h]
                     for j,h in product((1,2),range(13))]
        options = strip_solver([v>>k for v in equations]+[0]*4+[s>>k])
        if not options:
            return k,strip,candidates
        new = []
        for u in candidates:
            eq = defects(strip[3:],u,2)
            for bits in row_solver([v>>k for v in eq]):
                new.append(add_bits(u,bits,k))
        if not new:
            return k,strip,candidates
        assert len(options)==1
        strip = add_bits(strip,options[0],k)
        candidates = new
    return precision,strip,candidates


def follow(bits):
    s = 0
    for k in range(1,bits):
        tests = [probe(s+(j<<k),2*k+9)[0] for j in (0,1)]
        if tests[0] == tests[1]:
            raise RuntimeError((k,s,tests))
        s += int(tests[1]>tests[0])<<k
        if k%8==0: print('bits',k+1,'s',s,'depths',tests,flush=True)
    d,strip,u = probe(s,bits)
    assert d==bits
    return s,strip,u[0]


if __name__ == '__main__':
    s,strip,u = follow(32)
    print(s,strip,u)
