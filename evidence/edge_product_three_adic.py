"""Classify the nine rectangle products at 3 when each lies in class 9 or 27."""
from collections import Counter
from functools import cache
from itertools import combinations, product

ROWS = tuple(combinations(range(3), 2))
COLS = tuple(combinations(range(3, 6), 2))
RECTANGLES = tuple(product(ROWS, COLS))


def partitions(labels, blocks=()):
    """Unordered partitions into two or three nonempty children."""
    if not labels:
        if len(blocks) >= 2:
            yield blocks
        return
    head, *tail = labels
    for i, block in enumerate(blocks):
        yield from partitions(tail, blocks[:i] + (block | {head},) + blocks[i + 1:])
    if len(blocks) < 3:
        yield from partitions(tail, blocks + (frozenset([head]),))


@cache
def trees(labels):
    if len(labels) == 1:
        return (frozenset([labels]),)
    result = []
    for children in partitions(sorted(labels)):
        for subtrees in product(*(trees(child) for child in children)):
            result.append(frozenset([labels]).union(*subtrees))
    return tuple(result)


def constraints(tree):
    nodes = sorted((node for node in tree if len(node) > 1),
                   key=lambda node: (len(node), tuple(sorted(node))))
    bits = {node: 1 << i for i, node in enumerate(nodes)}

    def ball(marks):
        return next(node for node in nodes if set(marks) <= node)

    pattern, equations = [], []
    for rows, cols in RECTANGLES:
        row_ball, col_ball = ball(rows), ball(cols)
        equal_types = sum(i not in col_ball for i in rows) + sum(j not in row_ball for j in cols)
        odd = equal_types % 2
        depth_terms = bits[row_ball] ^ bits[col_ball]
        for i in rows:
            depth_terms ^= bits[ball((*cols, i))]
        for j in cols:
            depth_terms ^= bits[ball((*rows, j))]
        pattern.append(odd)
        equations.append((depth_terms, ((2 + odd + equal_types) // 2) % 2))
    return nodes, tuple(pattern), equations


def binary_marks(nodes, parity):
    """Separate the children by a base-3 digit at the assigned depth."""
    positions = [0] * 6
    tree = list(nodes) + [frozenset([i]) for i in range(6)]

    def place(node, minimum_depth):
        if len(node) == 1:
            return
        depth = minimum_depth
        while depth % 2 != (parity >> nodes.index(node)) & 1:
            depth += 3
        proper = [s for s in tree if s < node]
        children = sorted((s for s in proper if not any(s < t for t in proper)), key=min)
        assert len(children) == 2
        for leaf in children[1]:
            positions[leaf] += 3 ** depth
        for child in children:
            place(child, depth + 3)

    place(nodes[-1], 0)
    # Enforce real positivity, strict order and distinct differences while keeping all local digits.
    offset = 3**36
    return [a + (20 + 4*i)*offset if i < 3 else a - (i-3)*offset
            for i, a in enumerate(positions)]


def valuation(n):
    assert n
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def root_mod_power(value, precision):
    v = valuation(value)
    assert v % 3 == 0
    unit = value // 3**v
    root = 1 if unit % 3 == 1 else -1
    assert (root**3 - unit) % 9 == 0
    modulus = 3
    for _ in range(1, precision):
        root = next(root + digit*modulus for digit in (0, 1, 2)
                    if ((root + digit*modulus)**3 - unit) % (9*modulus) == 0)
        modulus *= 3
    return root * 3**(v//3)


def direct_pattern(marks):
    values = [[r-c for c in marks[3:]] for r in marks[:3]]
    assert len({v for row in values for v in row if v > 0}) == 9
    precision = 48
    roots = [[root_mod_power(v, precision) for v in row] for row in values]
    pattern = []
    for (i, k), (j, l) in RECTANGLES:
        a, b = roots[i][j-3], roots[i][l-3]
        c, d = roots[k][j-3], roots[k][l-3]
        edges = b-a, c-a, d-b, d-c
        assert all(valuation(edge) < precision for edge in edges)
        edge_product = (b-a)*(c-a)*(d-b)*(d-c)
        order = valuation(edge_product)
        assert order % 4 in (2, 3) and edge_product // (3**order) % 3 == 1
        pattern.append(order % 2)
    return tuple(pattern)


def expected_patterns():
    cells = tuple(product(range(3), repeat=2))
    subsets = [set()]
    for i, j in cells:
        subsets.extend([{cell for cell in cells if cell != (i, j)},
                        {(a, b) for a, b in cells if a != i and b != j}])
    for k in range(3):
        subsets.extend([{cell for cell in cells if cell[0] != k},
                        {cell for cell in cells if cell[1] != k}])
    return {tuple(int(cell in subset) for cell in cells) for subset in subsets}


def main():
    labels = frozenset(range(6))
    possible, realized = set(), set()
    for tree in trees(labels):
        nodes, pattern, equations = constraints(tree)
        parity = next((s for s in range(1 << len(nodes))
                       if all((mask & s).bit_count() % 2 == bit for mask, bit in equations)), None)
        if parity is None:
            continue
        possible.add(pattern)
        if len(nodes) == 5 and pattern not in realized:
            assert direct_pattern(binary_marks(nodes, parity)) == pattern
            realized.add(pattern)
    assert possible == realized == expected_patterns()
    print(f"{len(trees(labels))} trees; {len(possible)} patterns, all realized over Q_3")
    print("patterns by number of class-27 rectangles:", dict(sorted(Counter(map(sum, possible)).items())))


if __name__ == "__main__":
    main()
