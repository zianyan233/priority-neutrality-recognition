"""Independent direct-definition tests, with no third-party dependencies."""
from itertools import permutations, product
from random import Random
import sys

from priority import recognize, _square, _sweep, _da, _graph, _scc, _inverse


def assignments(n, m):
    # Do not delete assignments below the outside option from the oracle.
    for x in product([None] + list(range(m)), repeat=n):
        used = [h for h in x if h is not None]
        if len(set(used)) == len(used):
            yield x


def facts(pref, prio, x):
    owner = {h: i for i, h in enumerate(x) if h is not None}
    scores, bad = [], []
    for d, row in enumerate(pref):
        ix = row.index(x[d])
        scores.append(ix)
        for h in row[:ix]:
            if h is not None and (h not in owner or
                                  prio[h].index(d) < prio[h].index(owner[h])):
                bad.append(d)
                break
    return scores, bad


def correct(before, after):
    u, v = before
    a, b = after
    return any(a[d] < u[d] for d in v) and all(a[d] <= u[d] for d in b)


def check(pref, prio, x, answer, table=None):
    ok, y = answer
    before = facts(pref, prio, x)
    if table is not None:
        assert ok == (not any(correct(before, z) for z in table)), (pref, prio, x, answer)
    if ok:
        assert y is None
    else:
        assert len(y) == len(x)
        used = [h for h in y if h is not None]
        assert len(set(used)) == len(used)
        assert all(row.index(h) <= row.index(None) for h, row in zip(y, pref))
        assert correct(before, facts(pref, prio, y)), (pref, prio, x, answer)
    return int(ok), int(ok and bool(before[1]))


def exhaustive(n, m, square=False):
    labels = tuple(range(m))
    choices = tuple(permutations(labels if square else labels + (None,)))
    orders = tuple(permutations(range(n)))
    alternatives = tuple(assignments(n, m))
    total = neutral = unstable = 0
    for raw in product(choices, repeat=n):
        pref = tuple(row + (None,) for row in raw) if square else raw
        for prio in product(orders, repeat=m):
            table = [facts(pref, prio, x) for x in alternatives]
            for x in ([labels] if square else alternatives):
                answer = recognize(pref, prio, x)
                ok, atypical = check(pref, prio, x, answer, table)
                if square:
                    witness = _square(raw, prio, x)
                    assert (witness is None) == answer[0]
                    if witness is not None:
                        check(pref, prio, x, (False, witness), table)
                total += 1
                neutral += ok
                unstable += atypical
    print(f"{n}x{m} {'complete, identity' if square else 'all partial'}:"
          f" proposals={total}, alternatives/instance={len(alternatives)},"
          f" neutral={neutral}, unstable-neutral={unstable}", flush=True)


def random_partial():
    rng = Random(370194)
    count = neutral = atypical = 0
    for n, m, rounds in [(3, 4, 320), (4, 3, 320), (4, 4, 320), (5, 5, 80)]:
        alternatives = tuple(assignments(n, m))
        for _ in range(rounds):
            pref = [tuple(rng.sample([None] + list(range(m)), m + 1)) for i in range(n)]
            prio = [tuple(rng.sample(range(n), n)) for h in range(m)]
            table = [facts(pref, prio, x) for x in alternatives]
            for x in rng.sample(alternatives, 6):
                ok, wild = check(pref, prio, x, recognize(pref, prio, x), table)
                count += 1
                neutral += ok
                atypical += wild
    print(f"seeded partial: proposals={count}, neutral={neutral}, unstable-neutral={atypical}")


def probes(k, edit=None):
    n = 3*k
    d, h, fillers = list(range(k)), list(range(k, 2*k)), list(range(2*k, 3*k))
    pref, prio = [], []
    for j in range(n):
        top = (h if j < k else d if j < 2*k else []) + [j]
        pref.append(top + [i for i in range(n) if i not in top] + [None])
        if j in h:
            prio.append(fillers + [j] + d + [i for i in h if i != j])
        else:
            prio.append([j] + [i for i in range(n) if i != j])
    if edit is not None:
        j, i = edit
        order = prio[k+j]
        order[i], order[k+1+i] = order[k+1+i], order[i]
    return pref, prio, tuple(range(n))


def lower():
    for k in [1, 2, 3, 5, 8]:
        args = probes(k)
        assert recognize(*args) == (True, None)
        for cell in product(range(k), repeat=2):
            args = probes(k, cell)
            ans = recognize(*args)
            assert not ans[0]
            check(*args, ans)
    print("disjoint-slot lower-bound families: k=1,2,3,5,8; every single swap checked")


def reach(adj, i):
    # Positive-length reachability, including a possible return to i.
    work = adj[i][:]
    seen = set()
    while work:
        x = work.pop()
        if x not in seen:
            seen.add(x)
            work.extend(adj[x])
    return seen


def audit_graph(pref, prio, cap, base):
    n = len(pref)
    a = [list(map(row.index, range(n))) for row in pref]
    b = [list(map(row.index, range(n))) for row in prio]
    events = list(_sweep(a, prio, base, cap))
    rows = [base[:]]
    for ev in events:
        old = rows[-1]
        new = old[:]
        for h, i, d in ev:
            assert old[i] == h
            assert d == next(x for x in prio[h] if a[x][cap[x]] <= a[x][h] < a[x][old[x]])
            new[d] = h
        assert sorted(new) == list(range(n))
        rows.append(new)
    assert rows[-1] == list(cap)
    sparse = _graph(pref, prio, a, b, base, cap, events)
    dense = [[] for _ in sparse]

    def hit(d, h):
        if a[d][h] < a[d][cap[d]]:
            return d
        for r, (old, new) in enumerate(zip(rows, rows[1:]), n):
            if a[d][new[d]] <= a[d][h] < a[d][old[d]]:
                return r
        return None

    for r in range(len(dense)):
        for i in range(n):
            if r < n:
                if r != i:
                    continue
                h, end = cap[i], len(events)
            else:
                end = r - n
                h = rows[end][i]
                if h == rows[end+1][i]:
                    continue
            for t in range(end):
                if rows[t][i] != rows[t+1][i]:
                    dense[r].append(n+t)
            for d in range(n):
                if r < n or b[h][d] < b[h][rows[end+1].index(h)]:
                    x = hit(d, h)
                    if x is not None:
                        dense[r].append(x)
    comp, sizes, _ = _scc(sparse)
    for j in range(len(sparse)):
        s = reach(sparse, j)
        assert s == reach(dense, j)
        assert (j in s) == (sizes[comp[j]] > 1 or j in sparse[j])
    assert sum(map(len, sparse)) <= 3*n*n
    return len(events), sum(map(len, sparse))


def networks():
    rng = Random(24124)
    count = cycles = arcs = flagged = 0
    for n, trials in [(4, 1500), (6, 1000), (10, 400), (24, 60)]:
        for _ in range(trials):
            p = [rng.sample(range(n), n) for _ in range(n)]
            q = [rng.sample(range(n), n) for _ in range(n)]
            a = [_inverse(row) for row in p]
            base = _da(a, q)
            cap = base[:]
            # Mix caps on and off the stable chain by Pareto exchanges.
            for _ in range(n * n):
                d, e = rng.sample(range(n), 2)
                if a[d][cap[e]] < a[d][cap[d]] and a[e][cap[d]] < a[e][cap[e]]:
                    cap[d], cap[e] = cap[e], cap[d]
            r, l = audit_graph(p, q, cap, base)
            count += 1
            cycles += r
            arcs += l
            alt = _square(p, q, cap)
            full = [row + [None] for row in p]
            table = None
            if n <= 6:
                table = [facts(full, q, y) for y in permutations(range(n))]
            check(full, q, cap, (alt is None, alt), table)
            flagged += int(alt is not None)
    print(f"dense/sparse reachability: profiles={count}, rotations={cycles},"
          f" sparse arcs={arcs}, component rejections={flagged}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parts = sys.argv[1:] or ["tiny", "rectangular", "complete", "random", "graphs", "lower"]
    for part in parts:
        if part == "tiny":
            for n, m in product(range(3), repeat=2):
                exhaustive(n, m)
        elif part == "rectangular":
            exhaustive(2, 3)
            exhaustive(3, 2)
        elif part == "complete":
            exhaustive(3, 3, square=True)
        elif part == "random":
            random_partial()
        elif part == "graphs":
            networks()
        elif part == "lower":
            lower()
        else:
            raise SystemExit("Unknown test group: " + part)
