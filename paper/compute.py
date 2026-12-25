"""Hermetic exact computations for Draft 3 of 'Flashes and Rainbows in
Edge-Coloured Tournaments: Exact Thresholds t(2, 4) = 8 and t(3, 3) = 9'.

Run from this directory: `python3 compute.py`.
The only file read is the declared input `trust-boundary.json`; every other
number is derived from first principles, with no pasted constants.

Blocks (each ends in `Emitter.check` assertions):
  0. The Box 1 (Concept in Action) snippet, verbatim.
  1. Lexicographic grid witnesses on [2]^2, [2]^3 and [3]^2: arc and
     colour-class counts, walk and path avoidance, height-map inversion.
  2. All tournament classes for n <= 6, grown one vertex at a time; good
     classes for (2, 3), (2, 4) and (3, 3), walks and paths, by exhaustive
     colouring search; the regular 5-vertex tournament; and the n = 6
     (3, 3) path-good classes that are not grid-embeddable (referee N1).
  3. Grid-embeddable classes in [2]^2, [2]^3 and [3]^2 (forced and free
     pairs, all free-pair orientations, all vertex deletions), each checked
     against its coordinate colouring, and matched class-for-class against
     block 2 for n <= 6.
  4. OEIS A000568 for n = 1..10 by Burnside's lemma over odd-cycle types.
  5. Theorem 1.8 bounds of Girao et al. (exact floors), CNF variable counts,
     the free pairs of [2]^4, and trust-boundary claim tallies.
"""

# Standard Library
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path

# First Party
from ouropen_emit import Emitter

PAIRS = ((2, 3), (2, 4), (3, 3))


# --------------------------------------------------------------------------
# Block 0: the Box 1 snippet, verbatim (lines match the pythonbox in order).
# --------------------------------------------------------------------------
def box1_snippet() -> None:
    import itertools
    for l, k in ((2, 4), (3, 3)):
        pts = list(itertools.product(range(1, l+1), repeat=k-1))
        col = {(u, v): next(i+1 for i in range(k-1)
                            if pts[v][i] > pts[u][i])
               for u in range(len(pts)) for v in range(u+1, len(pts))}
        assert len(pts) == l**(k-1) and max(col.values()) == k - 1
        assert all(pts[v][c-1] > pts[u][c-1] for (u, v), c in col.items())


# --------------------------------------------------------------------------
# Tournaments: n vertices, arcs as a set of ordered pairs (u, v) for u -> v.
# --------------------------------------------------------------------------
def out_lists(n: int, arcs) -> list[list[int]]:
    out = [[] for _ in range(n)]
    for u, v in arcs:
        out[u].append(v)
    return out


def walks(n: int, arcs, length: int, path: bool):
    """Yield every directed walk (or path) with `length` arcs."""
    out = out_lists(n, arcs)
    stack = [(v,) for v in range(n)]
    while stack:
        w = stack.pop()
        if len(w) == length + 1:
            yield w
            continue
        for nxt in out[w[-1]]:
            if path and nxt in w:
                continue
            stack.append(w + (nxt,))


def has_flash_or_rainbow(n, arcs, col, l_len, k_len, path) -> bool:
    for w in walks(n, arcs, l_len, path):
        if len({col[(w[i], w[i + 1])] for i in range(l_len)}) == 1:
            return True
    for w in walks(n, arcs, k_len, path):
        if len({col[(w[i], w[i + 1])] for i in range(k_len)}) == k_len:
            return True
    return False


def good_colouring(n, arcs, l_len, k_len, path):
    """Return an (l, k)-good colouring over an unrestricted palette, or None.

    Colourings matter only up to renaming colours, so arc i takes a colour
    at most one larger than any used before it. The search is exhaustive.
    """
    order = sorted(arcs)
    idx = {a: i for i, a in enumerate(order)}
    flashes, rainbows = set(), set()
    for w in walks(n, arcs, l_len, path):
        flashes.add(frozenset(idx[(w[i], w[i + 1])] for i in range(l_len)))
    for w in walks(n, arcs, k_len, path):
        ids = [idx[(w[i], w[i + 1])] for i in range(k_len)]
        if len(set(ids)) == k_len:
            rainbows.add(tuple(sorted(ids)))
    # Visit arcs so that constraints close as early as possible.
    cons = [tuple(sorted(c)) for c in flashes] + list(rainbows)
    rank, placed = [], set()
    while len(rank) < len(order):
        best = max(
            (a for a in range(len(order)) if a not in placed),
            key=lambda a: sum(1 for c in cons if a in c and
                              all(x in placed or x == a for x in c)),
        )
        rank.append(best)
        placed.add(best)
    pos = {a: i for i, a in enumerate(rank)}
    checks = [[] for _ in rank]
    for c in flashes:
        checks[max(pos[a] for a in c)].append(('f', tuple(c)))
    for c in rainbows:
        checks[max(pos[a] for a in c)].append(('r', c))
    colour = [None] * len(order)

    def ok(i: int) -> bool:
        for kind, ids in checks[i]:
            got = len({colour[j] for j in ids})
            if kind == 'f' and got == 1:
                return False
            if kind == 'r' and got == len(ids):
                return False
        return True

    def place(i: int, used: int) -> bool:
        if i == len(rank):
            return True
        arc = rank[i]
        for c in range(used + 1):
            colour[arc] = c
            if ok(i) and place(i + 1, max(used, c + 1)):
                return True
        colour[arc] = None
        return False

    if not place(0, 0):
        return None
    return {order[i]: colour[i] for i in range(len(order))}


def _refine(n, out, inn, colour):
    while True:
        sig = [(colour[v], tuple(sorted(colour[w] for w in out[v])),
                tuple(sorted(colour[w] for w in inn[v]))) for v in range(n)]
        ranks = {s: r for r, s in enumerate(sorted(set(sig)))}
        nxt = [ranks[s] for s in sig]
        if len(ranks) == len(set(colour)):
            return nxt
        colour = nxt


def canon(n: int, arcs) -> str:
    """Canonical form: refine, individualize, keep the least adjacency word."""
    out = out_lists(n, arcs)
    inn = [[] for _ in range(n)]
    for u, v in arcs:
        inn[v].append(u)
    beats = set(arcs)

    def search(colour):
        colour = _refine(n, out, inn, colour)
        cells = {}
        for v, c in enumerate(colour):
            cells.setdefault(c, []).append(v)
        big = [c for c in sorted(cells) if len(cells[c]) > 1]
        if not big:
            order = sorted(range(n), key=lambda v: colour[v])
            return ''.join('1' if (order[i], order[j]) in beats else '0'
                           for i in range(n) for j in range(n) if i != j)
        best = None
        for v in cells[big[0]]:
            c2 = [2 * c for c in colour]
            c2[v] = 2 * colour[v] - 1
            got = search(c2)
            if best is None or got < best:
                best = got
        return best

    return search([0] * n)


def delete_vertex(n, arcs, x):
    relabel = {v: (v if v < x else v - 1) for v in range(n) if v != x}
    return {(relabel[u], relabel[v]) for u, v in arcs if x not in (u, v)}


# --------------------------------------------------------------------------
# Block 1: lexicographic grid witnesses.
# --------------------------------------------------------------------------
def grid_points(l_len: int, d: int):
    return list(itertools.product(range(1, l_len + 1), repeat=d))


def up_coords(p, q):
    return [i + 1 for i in range(len(p)) if q[i] > p[i]]


def heights(n, arcs, col, d):
    """h_j(v) = 1 + the most arcs in a colour-j walk ending at v."""
    into = [[[] for _ in range(n)] for _ in range(d)]
    for (u, v) in arcs:
        into[col[(u, v)] - 1][v].append(u)
    memo = [dict() for _ in range(d)]

    def h(j, v, depth=0):
        if depth > n:
            raise AssertionError('colour class has a directed cycle')
        if v not in memo[j]:
            memo[j][v] = 1 + max((h(j, u, depth + 1) for u in into[j][v]),
                                 default=0)
        return memo[j][v]

    return [tuple(h(j, v) for j in range(d)) for v in range(n)]


def block1(e: Emitter) -> None:
    box1_snippet()
    e.check('box1_snippet', True, 'Box 1 snippet ran with its asserts')
    for l_len, k_len in PAIRS:
        d = k_len - 1
        pts = grid_points(l_len, d)
        n = len(pts)
        arcs = {(u, v) for u in range(n) for v in range(u + 1, n)}
        col = {a: up_coords(pts[a[0]], pts[a[1]])[0] for a in arcs}
        tag = f'{l_len}{k_len}'
        e.check(f'lex{tag}_order', n == l_len ** d)
        e.check(f'lex{tag}_walk_avoid',
                not has_flash_or_rainbow(n, arcs, col, l_len, k_len, False))
        e.check(f'lex{tag}_path_avoid',
                not has_flash_or_rainbow(n, arcs, col, l_len, k_len, True))
        e.check(f'lex{tag}_heights', heights(n, arcs, col, d) == pts,
                'height map returns each vertex to its own grid point')
        if (l_len, k_len) == (2, 3):
            continue
        e.emit(f'lex{tag}_arcs', len(arcs),
               note=f'Arcs of the lexicographic grid tournament, ({l_len},{k_len})')
        sizes = [sum(1 for c in col.values() if c == j) for j in range(1, k_len)]
        e.check(f'lex{tag}_class_sum', sum(sizes) == math.comb(n, 2))
        for j, s in enumerate(sizes, 1):
            e.emit(f'lex{tag}_c{j}', s,
                   note=f'Arcs of colour {j} in the ({l_len},{k_len}) witness')


# --------------------------------------------------------------------------
# Block 2: all classes for n <= 6 and their good subclasses.
# --------------------------------------------------------------------------
def all_classes(n_max: int) -> dict[int, dict[str, set]]:
    """Grow every class of order n from the classes of order n - 1."""
    out = {1: {canon(1, set()): set()}}
    for n in range(2, n_max + 1):
        found = {}
        for arcs in out[n - 1].values():
            new = n - 1
            for mask in range(1 << (n - 1)):
                ext = set(arcs)
                for v in range(n - 1):
                    ext.add((new, v) if (mask >> v) & 1 else (v, new))
                found.setdefault(canon(n, ext), ext)
        out[n] = found
    return out


def has_mono_directed_triangle(n, arcs, col) -> bool:
    beats = set(arcs)
    for a, b, c in itertools.permutations(range(n), 3):
        if (a, b) in beats and (b, c) in beats and (c, a) in beats:
            if col[(a, b)] == col[(b, c)] == col[(c, a)]:
                return True
    return False


def block2(e: Emitter, classes) -> dict:
    n_max = max(classes)
    for n in range(1, n_max + 1):
        e.emit(f'enum_n{n}', len(classes[n]), auxiliary=True,
               note=f'Classes of {n}-vertex tournaments, direct enumeration')

    tri = {(0, 1), (1, 2), (2, 0)}
    palette = range(1, 4)
    good_tri = sum(
        1 for cs in itertools.product(palette, repeat=3)
        if not has_flash_or_rainbow(3, tri, dict(zip(sorted(tri), cs)), 2, 3,
                                    False))
    e.check('triangle_23_walks', good_tri == 0,
            'directed 3-cycle: every 3-colouring has a 2-flash or 3-rainbow')

    good = {}
    for l_len, k_len in PAIRS:
        for path in (False, True):
            top = n_max if (l_len, k_len) != (2, 3) else min(n_max, 5)
            for n in range(1, top + 1):
                keys = set()
                for key, arcs in classes[n].items():
                    if good_colouring(n, arcs, l_len, k_len, path) is not None:
                        keys.add(key)
                good[(l_len, k_len, path, n)] = keys

    # Proposition 3 cross-check: no 5-vertex tournament is (2,3)-path-good.
    e.check('small23_path_n5', not good[(2, 3, True, 5)])
    e.check('small23_walk_n4', len(good[(2, 3, False, 4)]) == 1)

    # The regular 5-vertex tournament is the only bad 5-class for (2,4), (3,3).
    bad_keys = set()
    for l_len, k_len in ((2, 4), (3, 3)):
        for path in (False, True):
            bad = set(classes[5]) - good[(l_len, k_len, path, 5)]
            bad_keys |= bad
            scores = [sorted(sum(1 for u, _ in classes[5][k] if u == v)
                             for v in range(5)) for k in bad]
            e.check(f'bad5_{l_len}{k_len}_{"path" if path else "walk"}',
                    scores == [[2] * 5], 'only the regular tournament is bad')
    e.emit('bad5_count', len(bad_keys),
           note='Bad 5-vertex classes for (2,4) and (3,3), walks or paths')

    for n in range(1, n_max + 1):
        e.emit(f'p33_n{n}', len(good[(3, 3, True, n)]),
               note=f'(3,3)-path-good classes on {n} vertices (exact)')
    walk6 = good[(3, 3, False, n_max)]
    path6 = good[(3, 3, True, n_max)]
    nongrid = path6 - walk6
    e.check('n6_walk_subset_path', walk6 <= path6)
    witnesses_ok = True
    for key in nongrid:
        arcs = classes[n_max][key]
        col = good_colouring(n_max, arcs, 3, 3, True)
        witnesses_ok = witnesses_ok and has_mono_directed_triangle(
            n_max, arcs, col)
    e.check('n6_nongrid_mono_triangle', witnesses_ok,
            'each non-grid path-good witness has a monochromatic 3-cycle')
    e.emit('nongrid33_n6', len(nongrid),
           note='(3,3)-path-good, not walk-good classes on 6 vertices')
    return good


# --------------------------------------------------------------------------
# Block 3: grid-embeddable classes.
# --------------------------------------------------------------------------
def grid_classes(l_len: int, d: int):
    pts = grid_points(l_len, d)
    m = len(pts)
    forced, free = [], []
    for u, v in itertools.combinations(range(m), 2):
        up, down = up_coords(pts[u], pts[v]), up_coords(pts[v], pts[u])
        if up and down:
            free.append((u, v))
        else:
            forced.append((u, v) if up else (v, u))
    # Full order: every orientation of the free pairs, with its points.
    top = {}
    for bits in range(1 << len(free)):
        arcs = set(forced)
        for i, (u, v) in enumerate(free):
            arcs.add((u, v) if (bits >> i) & 1 else (v, u))
        top.setdefault(canon(m, arcs), (arcs, list(pts)))
    by_n = {m: top}
    # Smaller orders: an embedded tournament on S extends to all of [l]^d by
    # orienting the other free pairs, so deletions reach every class.
    for size in range(m - 1, 0, -1):
        found = {}
        for arcs, p in by_n[size + 1].values():
            for x in range(size + 1):
                sub = delete_vertex(size + 1, arcs, x)
                found.setdefault(canon(size, sub),
                                 (sub, p[:x] + p[x + 1:]))
        by_n[size] = found
    failures = 0
    for size, found in by_n.items():
        for arcs, p in found.values():
            col = {}
            for u, v in arcs:
                inc = up_coords(p[u], p[v])
                if not inc:
                    failures += 1
                    break
                col[(u, v)] = inc[0]
            else:
                if has_flash_or_rainbow(size, arcs, col, l_len, d + 1, False):
                    failures += 1
    return len(forced), len(free), by_n, failures


def block3(e: Emitter, classes, good) -> None:
    total_failures = 0
    for l_len, k_len in PAIRS:
        d = k_len - 1
        forced, free, by_n, failures = grid_classes(l_len, d)
        total_failures += failures
        tag = f'{l_len}{d}'
        e.emit(f'forced{tag}', forced,
               note=f'Forced pairs of [{l_len}]^{d}')
        e.emit(f'free{tag}', free, note=f'Free pairs of [{l_len}]^{d}')
        e.emit(f'orient{tag}', 1 << free,
               note=f'Free-pair orientations of [{l_len}]^{d}')
        e.check(f'pairs{tag}', forced + free == math.comb(l_len ** d, 2))
        for n in sorted(by_n):
            if (l_len, k_len) != (2, 3):
                e.emit(f'w{l_len}{k_len}_n{n}', len(by_n[n]),
                       note=f'({l_len},{k_len}) walk-good = grid classes, n={n}')
            if n in classes and (l_len, k_len, False, n) in good:
                e.check(f'grid_eq_walkgood_{l_len}{k_len}_n{n}',
                        set(by_n[n]) == good[(l_len, k_len, False, n)],
                        'grid classes equal walk-good classes found by search')
        e.check(f'grid23_singletons_{tag}',
                (l_len, k_len) != (2, 3) or
                all(len(v) == 1 for v in by_n.values()))
    e.emit('walk_failures', total_failures,
           note='Grid classes whose coordinate colouring fails')
    e.check('walk_failures_zero', total_failures == 0)


# --------------------------------------------------------------------------
# Block 4: OEIS A000568 by Burnside's lemma.
# --------------------------------------------------------------------------
def odd_partitions(n: int, largest: int):
    if n == 0:
        yield []
        return
    for part in range(min(n, largest), 0, -1):
        if part % 2:
            for rest in odd_partitions(n - part, part):
                yield [part] + rest


def tournament_classes(n: int) -> int:
    """A permutation fixes a tournament only if all its cycles are odd.

    For cycle type (c_1, ..., c_r) the fixed tournaments number
    2^(sum_i (c_i - 1)/2 + sum_{i<j} gcd(c_i, c_j)); there are n!/z
    permutations of that type, z = prod_c c^(m_c) m_c!.
    """
    total = Fraction(0)
    for lam in odd_partitions(n, n):
        exp = sum((c - 1) // 2 for c in lam)
        exp += sum(math.gcd(a, b) for a, b in itertools.combinations(lam, 2))
        z = 1
        for c in set(lam):
            mult = lam.count(c)
            z *= c ** mult * math.factorial(mult)
        total += Fraction(2 ** exp, z)
    e_val = total.numerator
    if total.denominator != 1:
        raise AssertionError(f'Burnside count not integral at n={n}')
    return e_val


def block4(e: Emitter, classes) -> None:
    top = PAIRS[2][0] ** (PAIRS[2][1] - 1) + 1  # n = 10 = t(3, 3) + 1
    for n in range(1, top + 1):
        val = tournament_classes(n)
        e.emit(f'a568_n{n}', val, note=f'OEIS A000568 at n={n} (Burnside)')
        if n in classes:
            e.check(f'a568_matches_enum_n{n}', val == len(classes[n]))


# --------------------------------------------------------------------------
# Block 5: prior bounds, CNF sizes, [2]^4, trust-boundary tallies.
# --------------------------------------------------------------------------
def thm18_floor(l_len: int, k_len: int) -> int:
    """floor((1 + 2/sqrt(l))^k * l^(k-1)) in exact integer arithmetic."""
    # Expand (1 + 2 l^(-1/2))^k = A + B sqrt(l) with rationals A, B.
    a_part, b_part = Fraction(0), Fraction(0)
    for j in range(k_len + 1):
        term = math.comb(k_len, j) * Fraction(2 ** j)
        if j % 2 == 0:
            a_part += term / Fraction(l_len ** (j // 2))
        else:
            b_part += term / Fraction(l_len ** ((j + 1) // 2))
    scale = l_len ** (k_len - 1)
    a_part *= scale
    b_part *= scale
    # floor(A + B sqrt(l)) with B >= 0: largest m with B^2 l >= (m - A)^2.
    m = math.floor(a_part + b_part * math.isqrt(l_len))
    while True:
        rhs = Fraction(m + 1) - a_part
        if rhs <= 0 or b_part * b_part * l_len >= rhs * rhs:
            m += 1
        else:
            return m


def block5(e: Emitter) -> None:
    for l_len, k_len in PAIRS + ((4, 3), (2, 5)):
        bound = thm18_floor(l_len, k_len)
        approx = (1 + 2 / math.sqrt(l_len)) ** k_len * l_len ** (k_len - 1)
        e.check(f'thm18_{l_len}{k_len}_float', abs(bound - approx) < 1)
        e.emit(f'thm18_{l_len}{k_len}', bound,
               auxiliary=(l_len, k_len) == (2, 3),
               note=f'Theorem 1.8 bound of Girao et al., floor, ({l_len},{k_len})')
        if (l_len, k_len) in ((4, 3), (2, 5)):
            e.emit(f'lb{l_len}{k_len}', l_len ** (k_len - 1),
                   note=f'Grid lower bound l^(k-1) at ({l_len},{k_len})')
    for l_len, k_len in ((2, 4), (3, 3)):
        n = l_len ** (k_len - 1) + 1
        pairs = math.comb(n, 2)
        e.emit(f'cnf_vars_n{n}', pairs + math.comb(pairs, 2),
               note=f'Orientation plus colour-equality variables at n={n}')
    pts = grid_points(2, 4)
    free = sum(1 for u, v in itertools.combinations(pts, 2)
               if up_coords(u, v) and up_coords(v, u))
    e.emit('free24_4', free, note='Free pairs of [2]^4')

    tb = json.loads(Path('trust-boundary.json').read_text(encoding='utf-8'))
    e.emit('closure_modules', len(tb['lean']['closure_hashes']),
           note='Receipted Lean closure modules')
    claims = tb['claims']
    proved = [c for c in claims if c['tier'] != 'open']
    lean = [c for c in proved if c['tier'] == 'lean_kernel']
    main = [c for c in proved if c['in_main']]
    abstract = [c for c in proved if c['in_abstract']]
    e.emit_ratio('main_ratio',
                 sum(1 for c in main if c['tier'] == 'lean_kernel'),
                 len(main), sep='/', note='Main results in pure-kernel Lean')
    e.emit_ratio('abstract_ratio',
                 sum(1 for c in abstract if c['tier'] == 'lean_kernel'),
                 len(abstract), sep='/', note='Abstract claims in Lean')
    e.emit_ratio('proved_ratio', len(lean), len(proved), sep='/',
                 note='Proved claims in pure-kernel Lean')
    e.emit('open_claims', len(claims) - len(proved), note='Open claims')


def main() -> None:
    e = Emitter()
    block1(e)
    classes = all_classes(PAIRS[1][0] * PAIRS[2][0])  # n <= 6
    good = block2(e, classes)
    block3(e, classes, good)
    block4(e, classes)
    block5(e)
    e.save()


if __name__ == '__main__':
    main()
