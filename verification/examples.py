"""Two worked instances: a non-objected seat and a necessary loss."""
from priority import recognize, _da, _sweep, _graph, _inverse, _square
from check import facts, correct, check, assignments


def show(p, q, x, proposed):
    n = len(x)
    a, b = [[_inverse(row) for row in z] for z in (p, q)]
    base = _da(a, q)
    events = list(_sweep(a, q, base, x))
    graph = _graph(p, q, a, b, base, x, events)
    prefs = [row+[None] for row in p]
    table = [(t, facts(prefs, q, t)) for t in assignments(n, n)]
    before = facts(prefs, q, x)
    witness = _square(p, q, x)
    answer = recognize(prefs, q, x)
    print("preferences:", p)
    print("priorities:", q)
    print("base:", base, "proposal:", x, "violated:", before[1])
    print("rotations (school, old, new):", events)
    print("sparse adjacency (terminals first):", graph)
    print("correction (square):", witness, "correction (private seats):", answer[1])
    for alt in [proposed, witness, answer[1]]:
        assert alt is not None
        check(prefs, q, x, (False, alt), [z for _, z in table])
    adjustments = [(t, z) for t, z in table if correct(before, z)]
    pareto = [t for t, z in adjustments if all(a <= u for a, u in zip(z[0], before[0]))]
    print("feasible:", len(table), "corrections:", len(adjustments),
          "no-loss corrections:", len(pareto))
    return adjustments, pareto


if __name__ == "__main__":
    _, pure = show([[0,3,1,2], [1,0,2,3], [3,0,2,1], [0,2,1,3]],
                   [[2,3,0,1], [0,2,3,1], [1,2,0,3], [0,3,2,1]],
                   (0,2,3,1), (0,1,3,2))
    assert (0,1,3,2) in pure
    all_moves, pure = show([[2,3,1,4,0], [1,2,4,3,0], [3,1,0,2,4], [0,1,4,2,3], [1,0,3,2,4]],
                           [[0,1,2,3,4], [2,1,4,3,0], [4,1,2,3,0], [1,4,2,3,0], [2,3,4,1,0]],
                           (0,2,3,4,1), (2,1,3,4,0))
    assert all_moves and not pure
    assert all(t[1] == 1 and t[4] != 1 for t, _ in all_moves)
