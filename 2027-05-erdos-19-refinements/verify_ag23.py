"""Exact edge coloring of every intact/all-pairs refinement of AG(2,3).

Run with Python 3.10+. Bits are in slope/intercept order (vertical last).
The verifier constructs the affine group, partitions all masks, and solves
the intersection graph at each representative using exact backtracking.
"""
from collections import Counter
from itertools import combinations, product


def point(x, y):
    return x % 3 + 3 * (y % 3)


LINES = [sum(1 << point(x, s*x+b) for x in range(3))
         for s in range(3) for b in range(3)]
LINES += [sum(1 << point(b, y) for y in range(3)) for b in range(3)]


def edges(mask):
    result = []
    for i, line in enumerate(LINES):
        if mask >> i & 1:
            result.extend(a | b for a, b in combinations(
                [1 << p for p in range(9) if line >> p & 1], 2))
        else:
            result.append(line)
    return result


def affine_actions():
    actions = []
    for a, b, c, d in product(range(3), repeat=4):
        if (a*d-b*c) % 3 == 0:
            continue
        for u, v in product(range(3), repeat=2):
            perm = [point(a*(p%3)+b*(p//3)+u, c*(p%3)+d*(p//3)+v)
                    for p in range(9)]
            actions.append(tuple(LINES.index(sum(1 << perm[p] for p in range(9)
                                                 if line >> p & 1))
                                 for line in LINES))
    if not (len(set(actions)) == len(actions) == 432): raise AssertionError('Assertion failed')
    return actions


def orbits():
    actions = affine_actions()
    seen = set()
    for m in range(4096):
        if m in seen:
            continue
        orbit = {sum(1 << dest for i, dest in enumerate(action) if m >> i & 1)
                 for action in actions}
        if not (m == min(orbit) and seen.isdisjoint(orbit)): raise AssertionError('Assertion failed')
        seen.update(orbit)
        yield m, orbit
    if not (len(seen) == 4096): raise AssertionError('Assertion failed')


def coloring(blocks, k):
    # Select the block with fewest available colors. Unused colors are
    # interchangeable, so try only the first such color.
    palette = (1 << k)-1
    occupied = [0]*9
    result = [-1]*len(blocks)
    points = [[p for p in range(9) if b >> p & 1] for b in blocks]
    degrees = [sum(bool(b & c) for c in blocks) for b in blocks]

    def search(todo, used):
        if not todo:
            return True
        best = None
        for i in todo:
            forbidden = 0
            for p in points[i]:
                forbidden |= occupied[p]
            choices = palette & ~forbidden
            if not choices:
                return False
            key = (choices.bit_count(), -degrees[i])
            if best is None or key < best:
                best, selected, available = key, i, choices
        available &= (1 << (used+1))-1
        rest = [i for i in todo if i != selected]
        while available:
            bit = available & -available
            available ^= bit
            result[selected] = bit.bit_length()-1
            for p in points[selected]:
                occupied[p] |= bit
            if search(rest, max(used, bit.bit_length())):
                return True
            for p in points[selected]:
                occupied[p] ^= bit
        return False

    if search(list(range(len(blocks))), 0):
        if not (all(result[i] != result[j] or not (blocks[i] & blocks[j])
                   for i, j in combinations(range(len(blocks)), 2))): raise AssertionError('Assertion failed')
        return result
    return None


def basic_bound(blocks):
    degree = max(sum(b >> p & 1 for b in blocks) for p in range(9))
    return max(degree, (len(blocks)+3)//4)


# Representatives on which the point-degree and cardinality bounds need one
# additional color. Derived by solve(), these are regression expectations.
EXCEPTIONS = {1, 3, 78, 750}
DISTRIBUTION = {4: 1, 5: 4, 6: 390, 7: 2079, 8: 1609, 9: 13}


def index_formula(mask):
    """Evaluate the geometric formula directly, without orbit lookups."""
    split = [line for i, line in enumerate(LINES) if mask >> i & 1]
    s = len(split)
    through = [sum(line >> p & 1 for line in split) for p in range(9)]
    extra = (s == 1 or (s == 2 and max(through) == 1)
             or (s == 4 and through.count(2) == 5)
             or (s == 7 and min(through) == 0))
    base = max(4 + max(through), (12 + 2*s + 3)//4)
    return base + extra


def solve():
    """Yield exact results, searching upwards from two elementary bounds.

    A color meets any point at most once and contains at most four blocks
    (every block uses at least two of the nine points).
    """
    counts = Counter()
    geometry = [pair for line in LINES for pair in combinations(
        [p for p in range(9) if line >> p & 1], 2)]
    if not (sorted(geometry) == list(combinations(range(9), 2))): raise AssertionError('Assertion failed')
    orbit_count = 0
    for m, orbit in orbits():
        orbit_count += 1
        blocks = edges(m)
        lower = basic_bound(blocks)
        for k in range(lower, len(blocks)+1):
            colors = coloring(blocks, k)
            if colors is not None:
                break
        else:
            raise AssertionError("Every block can receive its own color")
        for labeled in orbit:
            if not (k == basic_bound(edges(labeled)) + int(m in EXCEPTIONS)): raise AssertionError('Assertion failed')
            if not (k == index_formula(labeled)): raise AssertionError('Assertion failed')
        counts[k] += len(orbit)
        yield m, orbit, lower, k, colors
    if not (orbit_count == 51 and counts == DISTRIBUTION): raise AssertionError('Assertion failed')


def edge_label(line_id, block):
    """Labels 4i (intact), 4i+1..3 (pairs 01,02,12 in coordinate order)."""
    if block == LINES[line_id]:
        return 4*line_id
    s, b = divmod(line_id, 3)
    triple = [point(t, s*t+b) if s < 3 else point(b, t) for t in range(3)]
    pairs = [(1 << p) | (1 << q) for p, q in combinations(triple, 2)]
    return 4*line_id+1+pairs.index(block)


def optimal_partitions():
    for m, _, _, k, colors in solve():
        groups = [[] for _ in range(k)]
        for block, color in zip(edges(m), colors):
            i = next(i for i, line in enumerate(LINES) if line & block == block)
            groups[color].append(edge_label(i, block))
        yield m, groups



if __name__ == '__main__':
    print("representative orbit_size elementary_lower exact_index")
    for m, orbit, lower, k, _ in solve():
        print(m, len(orbit), lower, k)
    print("Orbit count: 51; labeled masks: 4096")
    print("Labeled distribution:", sorted(DISTRIBUTION.items()))
