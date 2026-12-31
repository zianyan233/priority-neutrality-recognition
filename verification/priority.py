"""Priority-neutrality recognition. Standard library only.

Lists are best first. Schools and applicants are numbered from zero on
their respective sides. None is the outside option. The public entry
point is recognize(preferences, priorities, proposal). A negative answer
comes with an actual priority-correcting assignment.
"""
from collections import deque


def _inverse(order):
    r = [-1] * len(order)
    for pos, x in enumerate(order):
        if type(x) is not int or not 0 <= x < len(order) or r[x] != -1:
            raise ValueError("not a permutation")
        r[x] = pos
    return r


def _da(a, priorities):
    n = len(a)
    held = [-1] * n
    cursor = [0] * n
    free = list(range(n))
    while free:
        h = free.pop()
        d = priorities[h][cursor[h]]
        cursor[h] += 1
        k = held[d]
        if k == -1 or a[d][h] < a[d][k]:
            held[d] = h
            if k != -1:
                free.append(k)
        else:
            free.append(h)
    return held


def _sweep(a, priorities, base, cap):
    """Generate cycles of triples (school, departing owner, arriving owner)."""
    n = len(a)
    seat = base[:]
    owner = _inverse(seat)
    end = _inverse(cap)
    cursor = [0] * n
    stack = []
    pos = [-1] * n
    for start in range(n):
        while owner[start] != end[start]:
            if not stack:
                stack.append(start)
                pos[start] = 0
            h = stack[-1]
            while True:
                d = priorities[h][cursor[h]]
                if a[d][cap[d]] <= a[d][h] < a[d][seat[d]]:
                    break
                cursor[h] += 1
            g = seat[d]
            if pos[g] == -1:
                pos[g] = len(stack)
                stack.append(g)
                continue

            # The suffix is a cycle. Only the last surviving pointer
            # can be stale: all other stored successors are in the prefix.
            cycle = stack[pos[g]:]
            del stack[pos[g]:]
            event = [(h, owner[h], owner[cycle[(j + 1) % len(cycle)]])
                     for j, h in enumerate(cycle)]
            for h, _, d in event:
                pos[h] = -1
                owner[h] = d
                seat[d] = h
            yield event
        assert not stack
    assert seat == list(cap)


def _graph(prefs, priorities, a, b, base, cap, events):
    n = len(a)
    hit = [[-1] * n for _ in range(n)]
    for d in range(n):
        for h in prefs[d][:a[d][cap[d]]]:
            hit[d][h] = d
    seat = base[:]
    for r, event in enumerate(events, n):
        for h, _, d in event:
            for k in prefs[d][a[d][h]:a[d][seat[d]]]:
                hit[d][k] = r
            seat[d] = h

    adj = [[] for _ in range(n + len(events))]
    last = [-1] * n
    for r, event in enumerate(events, n):
        for h, i, d in event:
            if last[i] != -1:
                adj[r].append(last[i])
            last[i] = r
            assert b[h][i] < b[h][d]
            for j in priorities[h][b[h][i]:b[h][d]]:
                if hit[j][h] != -1:
                    adj[r].append(hit[j][h])
    for i, h in enumerate(cap):
        if last[i] != -1:
            adj[i].append(last[i])
        adj[i].extend(hit[j][h] for j in range(n) if hit[j][h] != -1)
    return adj


def _scc(adj):
    n = len(adj)
    rev = [[] for _ in adj]
    for i, row in enumerate(adj):
        for j in row:
            rev[j].append(i)
    seen = [False] * n
    order = []
    for root in range(n):
        if seen[root]:
            continue
        seen[root] = True
        stack = [(root, 0)]
        while stack:
            i, k = stack[-1]
            if k < len(adj[i]):
                j = adj[i][k]
                stack[-1] = (i, k + 1)
                if not seen[j]:
                    seen[j] = True
                    stack.append((j, 0))
            else:
                order.append(i)
                stack.pop()
    comp = [-1] * n
    sizes = []
    for root in reversed(order):
        if comp[root] != -1:
            continue
        comp[root] = len(sizes)
        sizes.append(0)
        todo = [root]
        while todo:
            i = todo.pop()
            sizes[-1] += 1
            for j in rev[i]:
                if comp[j] == -1:
                    comp[j] = comp[root]
                    todo.append(j)
    return comp, sizes, rev


def _distance(adj, start):
    dist = [-1] * len(adj)
    q = deque([start])
    dist[start] = 0
    while q:
        i = q.popleft()
        for j in adj[i]:
            if dist[j] < 0:
                dist[j] = dist[i] + 1
                q.append(j)
    return dist


def _extract(a, priorities, base, cap, events, adj, comp, rev, anchor):
    n = len(a)
    reachable = _distance(adj, anchor)
    distance = _distance(rev, anchor)
    inside = [c == comp[anchor] for c in comp]
    below = [r >= 0 and not inside[j] for j, r in enumerate(reachable)]
    seat = base[:]
    pool = inside[:n]
    for r, event in enumerate(events, n):
        if below[r]:
            for h, _, d in event:
                seat[d] = h
        elif inside[r]:
            for _, i, _ in event:
                pool[i] = True
    active = [x != y for x, y in zip(seat, cap)]
    nxt = [-1] * n
    for i in range(n):
        if not pool[i]:
            continue
        h = seat[i]
        # Never ignore a possible loser in favor of a lower-priority
        # applicant. Only stationary-to-stationary ties in the rule
        # are routed by distance, not by the school's ranking.
        fallback = -1
        for d in priorities[h]:
            if below[d] or a[d][h] >= a[d][seat[d]]:
                continue
            if active[i] or active[d]:
                nxt[i] = d
                break
            if inside[d] and (i == anchor or distance[d] < distance[i]):
                if fallback == -1 or distance[d] < distance[fallback]:
                    fallback = d
        if nxt[i] == -1:
            nxt[i] = fallback
        assert nxt[i] != -1 and pool[nxt[i]]

    path = []
    pos = [-1] * n
    i = anchor
    while pos[i] < 0:
        pos[i] = len(path)
        path.append(i)
        i = nxt[i]
    witness = seat[:]
    for j in path[pos[i]:]:
        witness[nxt[j]] = seat[j]
    return witness


def _square(prefs, priorities, cap):
    a = [_inverse(row) for row in prefs]
    b = [_inverse(row) for row in priorities]
    base = _da(a, priorities)
    if any(a[d][h] > a[d][base[d]] for d, h in enumerate(cap)):
        return base
    events = list(_sweep(a, priorities, base, cap))
    adj = _graph(prefs, priorities, a, b, base, cap, events)
    comp, sizes, rev = _scc(adj)
    owner = _inverse(cap)
    for d, g in enumerate(cap):
        if sizes[comp[d]] == 1 and d not in adj[d]:
            continue
        if any(b[h][d] < b[h][owner[h]] for h in prefs[d][:a[d][g]]):
            return _extract(a, priorities, base, cap, events, adj, comp, rev, d)
    return None


def _complete(preferences, priorities, proposal):
    n, m = len(preferences), len(priorities)
    if len(proposal) != n or any(len(row) != n for row in priorities):
        raise ValueError("wrong profile dimensions")
    for row in priorities:
        _inverse(row)
    full = n + m
    pref, cap, owner = [], [], [-1] * m
    for i, raw in enumerate(preferences):
        row = []
        used = [False] * m
        outside = m + i
        for h in raw:
            if h is None and outside not in row:
                row.append(outside)
            elif type(h) is int and 0 <= h < m and not used[h]:
                used[h] = True
                row.append(h)
            else:
                raise ValueError("duplicate or invalid preference")
        if outside not in row:
            row.append(outside)
        row.extend(h for h in range(m) if not used[h])
        row.extend(m + j for j in range(n) if j != i)
        pref.append(row)
        h = proposal[i]
        if h is None:
            cap.append(outside)
        elif type(h) is int and 0 <= h < m and owner[h] == -1:
            owner[h] = i
            cap.append(h)
        else:
            raise ValueError("infeasible assignment")
    for h in range(m):
        g = h if owner[h] < 0 else m + owner[h]
        cap.append(g)
        pref.append([s for s in range(full) if s != g] + [g])
    hold = _inverse(cap)
    prio = []
    for h, row in enumerate(priorities):
        extras = [i for i in range(n, full) if i != hold[h]]
        if hold[h] >= n:
            extras.insert(0, hold[h])
        prio.append(list(row) + extras)
    for h in range(m, full):
        prio.append([hold[h]] + [i for i in range(full) if i != hold[h]])
    return pref, prio, cap


def _normalize(a, priorities, cap, alternative):
    m = len(priorities)
    seats = [h if h < m and a[i][h] < a[i][m + i] else m + i
             for i, h in enumerate(alternative[:len(a)])]
    empty = [True] * m
    for h in seats:
        if h < m:
            empty[h] = False
    free = [h for h in range(m) if empty[h]]
    cursor = [0] * m
    while free:
        h = free.pop()
        while cursor[h] < len(a):
            d = priorities[h][cursor[h]]
            cursor[h] += 1
            old = seats[d]
            if a[d][cap[d]] < a[d][old] and a[d][h] < a[d][old]:
                seats[d] = h
                if old < m:
                    free.append(old)
                break
    return tuple(h if h < m else None for h in seats)


def recognize(preferences, priorities, proposal):
    """Return (True, None), or (False, a priority-correcting assignment).

    Rankings are sequences. Missing schools go below None, in index order.
    If None is omitted it comes immediately after all the listed schools.
    The returned correction uses only acceptable seats or None.
    """
    pref, prio, cap = _complete(preferences, priorities, proposal)
    alt = _square(pref, prio, cap)
    if alt is None:
        return True, None
    a = [_inverse(row) for row in pref[:len(preferences)]]
    return False, _normalize(a, priorities, cap, alt)
