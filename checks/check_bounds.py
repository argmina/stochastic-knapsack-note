"""Exact checks for Sections 5 and 6 of the note (upper bounds, and d capacities).
All arithmetic is in fractions. Run:  python check_bounds.py [seed]
1. Theorem 3 on random instances: V(J,r) <= a(J) + r (ALG + max w) for every room r.
2. Theorem 4 on the same instances: V(J,r) <= a(J) + 1.69 r ALG for every room r.
3. Theorem 5: in the example with d capacities the policy has the value of the formula,
   and the best fixed order (all orders, small cases) is at most d + q/(1-q).
4. Theorem 6 on random instances with 2 capacities: V(J,r) <= a(J) + (r_1 + r_2)(ALG + max w).
"""
import itertools, random, sys
from fractions import Fraction as F
from functools import lru_cache

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)


# ---------- one capacity, sizes are integers, capacity C ----------
def rand_item(C):
    sizes = random.sample(range(0, C + 3), random.randint(1, 3))      # sizes may exceed the capacity
    ws = [random.randint(1, 5) for _ in sizes]
    return F(random.randint(1, 9)), [(s, F(w, sum(ws))) for s, w in zip(sizes, ws)]


def val(order, items, x):
    """expected value of a fixed order in capacity x"""
    def rec(pos, room):
        if pos == len(order):
            return F(0)
        v, law = items[order[pos]]
        return sum((p * (v + rec(pos + 1, room - s)) for s, p in law if s <= room), F(0))
    return rec(0, x)


def adaptive(items):
    n = len(items)

    @lru_cache(None)
    def V(mask, room):
        best = F(0)
        for i in range(n):
            if not mask >> i & 1:
                v, law = items[i]
                best = max(best, sum((p * (v + V(mask | 1 << i, room - s)) for s, p in law if s <= room), F(0)))
        return best
    return lambda room: V(0, room)


def check_one_capacity(trials):
    worst = F(0)
    for _ in range(trials):
        n, C = random.randint(2, 4), random.choice([4, 6, 8])
        items = [rand_item(C) for _ in range(n)]
        orders = list(itertools.permutations(range(n)))
        G = max(val(o, items, C) for o in orders)
        if G == 0:
            continue
        W = max(v * sum(p for s, p in law if s <= C) for v, law in items)
        # val(o, .) is a step function, so the integral over [0,1] is the mean over x = 0..C-1
        a = max(sum(val(o, items, x) for x in range(C)) / C for o in orders)
        V = adaptive(items)
        for r in range(C + 1):
            assert V(r) <= a + F(r, C) * (G + W), "Theorem 3 fails"
            assert V(r) <= a + F(169, 100) * F(r, C) * G, "Theorem 4 fails"
        assert V(C) <= 2 * G + W and V(C) <= F(269, 100) * G
        worst = max(worst, V(C) / G)
    return worst


# ---------- the example with d capacities ----------
def family(d, n):
    """items 1..N, N = (d+1) n; item i has class ceil(i/n) and t_i = 3^-i"""
    items = []
    for i in range(1, (d + 1) * n + 1):
        j = (i - 1) // n + 1
        t = F(1, 3 ** i)
        small = tuple(t if c <= min(j, d) else F(0) for c in range(1, d + 1))
        if j <= d:
            big = tuple(1 - t if c == j else small[c - 1] for c in range(1, d + 1))
        else:
            big = tuple(F(2) if c == 1 else small[c - 1] for c in range(1, d + 1))     # never fits
        items.append((small, big))
    return items


def best_order_family(d, n, q):
    items = family(d, n)
    N = len(items)

    def value(order):
        def rec(pos, load):
            if pos == N:
                return F(0)
            tot = F(0)
            for size, p in zip(items[order[pos]], (q, 1 - q)):
                new = tuple(a + b for a, b in zip(load, size))
                if max(new) <= 1:
                    tot += p * (1 + rec(pos + 1, new))
            return tot
        return rec(0, (F(0),) * d)
    return max(value(o) for o in itertools.permutations(range(N)))


def policy_family(d, n, q):
    items = family(d, n)

    def rec(phase, left, load):          # left = number of items of this phase not yet inserted
        if phase > d + 1:
            return F(0)
        if left == 0:
            return rec(phase + 1, n, load)
        i = (phase - 1) * n + left       # decreasing index inside the class
        tot = F(0)
        for size, p, is_big in ((items[i - 1][0], q, False), (items[i - 1][1], 1 - q, True)):
            new = tuple(a + b for a, b in zip(load, size))
            if max(new) <= 1:
                tot += p * (1 + (rec(phase + 1, n, new) if is_big else rec(phase, left - 1, new)))
            else:
                assert phase == d + 1 and is_big, "the policy overflows before the last phase"
        return tot
    return rec(1, n, (F(0),) * d)


# ---------- two capacities, random instances ----------
def check_two_capacities(trials):
    C = 4
    for _ in range(trials):
        n = random.randint(2, 3)
        items = []
        for _ in range(n):
            k = random.randint(1, 3)
            sizes = [(random.randint(0, C + 1), random.randint(0, C + 1)) for _ in range(k)]
            ws = [random.randint(1, 4) for _ in sizes]
            items.append((F(random.randint(1, 9)), [(s, F(w, sum(ws))) for s, w in zip(sizes, ws)]))

        def val2(order, room):
            def rec(pos, rm):
                if pos == len(order):
                    return F(0)
                v, law = items[order[pos]]
                return sum((p * (v + rec(pos + 1, (rm[0] - s[0], rm[1] - s[1])))
                            for s, p in law if s[0] <= rm[0] and s[1] <= rm[1]), F(0))
            return rec(0, room)

        @lru_cache(None)
        def V(mask, room):
            best = F(0)
            for i in range(n):
                if not mask >> i & 1:
                    v, law = items[i]
                    best = max(best, sum((p * (v + V(mask | 1 << i, (room[0] - s[0], room[1] - s[1])))
                                          for s, p in law if s[0] <= room[0] and s[1] <= room[1]), F(0)))
            return best

        orders = list(itertools.permutations(range(n)))
        G = max(val2(o, (C, C)) for o in orders)
        W = max(v * sum(p for s, p in law if max(s) <= C) for v, law in items)
        a = max(sum(val2(o, (x, x)) for x in range(C)) / C for o in orders)
        for r1 in range(C + 1):
            for r2 in range(C + 1):
                assert V(0, (r1, r2)) <= a + F(r1 + r2, C) * (G + W), "Theorem 6 fails"
        assert V(0, (C, C)) <= 3 * G + 2 * W


if __name__ == "__main__":
    worst = check_one_capacity(1500)
    print("1-2. Theorems 3 and 4: 1500 random instances, all rooms, no violation; largest ADAPT/ALG = %.4f" % worst)
    print("3.   d  n   q     policy    formula   best order   d + q/(1-q)")
    for d, n, q in [(1, 3, F(3, 4)), (2, 2, F(3, 4)), (2, 2, F(9, 10)), (3, 2, F(4, 5))]:
        pol = policy_family(d, n, q)
        formula = (1 - q ** n) * (d + q) / (1 - q)
        alg = best_order_family(d, n, q)
        bound = d + q / (1 - q)
        assert pol == formula and alg <= bound
        print("     %d  %d  %-5s %.4f    %.4f    %.4f       %.4f" % (d, n, q, pol, formula, alg, bound))
    sys.setrecursionlimit(20000)
    for d, n, q in [(2, 40, F(19, 20)), (3, 30, F(19, 20))]:
        pol = policy_family(d, n, q)
        assert pol == (1 - q ** n) * (d + q) / (1 - q)
        print("     d = %d, n = %d, q = %s: policy / (d + q/(1-q)) = %.3f, a lower bound on the gap (limit %d)"
              % (d, n, q, pol / (d + q / (1 - q)), d + 1))
    check_two_capacities(300)
    print("4.   Theorem 6: 300 random instances with 2 capacities, all rooms, no violation")
    print("all checks passed")
