"""Verify an optimal coloring for every binary split of the cyclic plane on 13 points."""
from collections import Counter, deque
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def members(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def permute(mask, image):
    return sum(1 << image[i] for i in members(mask))


def verify_fixed_template(lines, pairs):
    # choice flags in each parent line: intact=1, all pairs=2, designated triple=4
    starter = [(0, 3), (1, 9), (4, 8), (5, 11), (6, 7), (10, 12)]
    pair_color = {}
    for c in range(13):
        for x, y in starter:
            pair = (1 << ((x+c) % 13)) | (1 << ((y+c) % 13))
            require(pair not in pair_color, 'repeated translated pair')
            pair_color[pair] = c
    require(len(pair_color) == 78, 'incomplete pair coloring')
    choices = []
    for i, line in enumerate(lines):
        triple = sum(1 << ((x+i) % 13) for x in (0, 1, 9))
        require(triple & line == triple, 'triple parent')
        choices.extend([(i, 1, line, i), (i, 4, triple, (i+7) % 13)])
        for pair in pairs[i]:
            flags = 2 if pair & triple == pair else 2 | 4
            choices.append((i, flags, pair, pair_color[pair]))
    for (i, a, e, c), (j, b, f, d) in combinations(choices, 2):
        if i != j or a & b:
            require(c != d or not e & f, 'fixed template conflict')
    print(f'fixed_template_choices {3**13} supported_triples 13')


def verify_50_line_example():
    triples = [{i, (i+1) % 13, (i+4) % 13} for i in range(13)] + [{0, 2, 7}]
    covered = [pair for t in triples for pair in combinations(sorted(t), 2)]
    require(len(set(covered)) == len(covered) == 42, 'triple packing')
    remaining = set(combinations(range(13), 2)) - set(covered)
    edges = sorted(sum(1 << v for v in e) for e in [*triples, *remaining])
    colors = '34530401677286654218875324306857151074362672531048'
    require(len(edges) == len(colors) == 50, 'example size')
    require(max(sum(e >> x & 1 for e in edges) for x in range(13)) == 9, 'degree bound')
    require(all(sum(bool(e & f) for f in edges)-1 >= 13 for e in edges), 'core')
    occupied = [0]*9
    for e, c in zip(edges, map(int, colors)):
        require(0 <= c < 9 and not occupied[c] & e, 'nine-color witness')
        occupied[c] |= e
    print('outside_plane_example lines 50 triples 14 exact_index 9')


def main():
    template, = (list(map(int, row.split())) for row in
                 (ROOT / 'plane-templates.txt').read_text().splitlines() if row.startswith('3 '))
    lines = [sum(1 << ((x + i) % 13) for x in template[1:5]) for i in range(13)]
    pairs = [[(1 << x) | (1 << y) for x, y in combinations(members(line), 2)] for line in lines]
    require(len(set().union(*map(set, pairs))) == 78, 'plane pair coverage')
    actions = []
    for perm in (tuple(range(1, 13)) + (0,), (0, 1, 5, 3, 8, 2, 10, 12, 4, 9, 6, 11, 7)):
        require(sorted(perm) == list(range(13)), 'point permutation')
        line_map = [lines.index(permute(line, perm)) for line in lines]
        actions.append((line_map, {e: permute(e, perm) for e in [*lines, *set().union(*map(set, pairs))]}))

    def instance(mask):
        return sorted(e for i, line in enumerate(lines)
                      for e in (pairs[i] if (mask >> i) & 1 else [line]))

    counts = [Counter() for _ in range(14)]
    visited = set()
    orbit_count = 0
    for row in (ROOT / 'plane_split_indices.txt').read_text().splitlines():
        mask, k, *colors = map(int, row.split())
        require(0 <= mask < 8192 and mask not in visited, 'duplicate or invalid orbit')
        edges = instance(mask)
        require(len(colors) == len(edges), 'color vector length')
        queue = deque([(mask, dict(zip(edges, colors)))])
        visited.add(mask)
        orbit_count += 1
        while queue:
            split, coloring = queue.popleft()
            edges = instance(split)
            require(sorted(coloring) == edges, 'transported edge set')
            occupied = [0] * k
            for edge in edges:
                c = coloring[edge]
                require(0 <= c < k and not occupied[c] & edge, 'color conflict')
                occupied[c] |= edge
            t = split.bit_count()
            degree = max(sum((e >> x) & 1 for e in edges) for x in range(13))
            lower = max(13-t, degree, (13+2*t+2)//3)
            require(k == lower, 'upper and lower bounds differ')
            counts[t][k] += 1
            for line_map, edge_map in actions:
                image = permute(split, line_map)
                if image not in visited:
                    visited.add(image)
                    queue.append((image, {edge_map[e]: c for e, c in coloring.items()}))

    require(visited == set(range(8192)), 'incomplete split family')
    print('split_lines index_9 index_10 index_11 index_12 index_13')
    for t, by_index in enumerate(counts):
        print(t, *(by_index[k] for k in range(9, 14)))
    print(f'certificates {orbit_count} verified_labeled_splits {len(visited)}')
    verify_fixed_template(lines, pairs)
    verify_50_line_example()


if __name__ == '__main__':
    main()
