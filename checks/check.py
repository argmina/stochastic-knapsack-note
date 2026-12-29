"""Exact checks for the note "A lower bound of 2 on the adaptivity gap of the stochastic knapsack".
All arithmetic is in fractions. Run:  python check.py
1. Lemma 1 (which sets fit) on every outcome of every subset, k <= 9.
2. Every fixed order has the same value 1 + q + ... + q^(k-1) (all orders, k <= 6).
3. The hold-back policy: exact value by enumeration of all outcomes, against the closed formula.
4. The optimal adaptive value by dynamic programming (k <= 9): it is at least the policy value,
   and at most twice the best fixed order (Theorem 2).
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product, combinations

def instance(k, d=F(1)):
    s = [d * F(1, 3) ** (k - j) for j in range(k)]          # s_1 < ... < s_k
    assert all(s[j] > sum(s[:j]) for j in range(k)) and sum(s) < F(1, 2)
    b = [1 - sum(s[:j]) for j in range(k)]
    return s, b

def check_lemma(k):
    s, b = instance(k); n = 0
    for m in range(1, k + 1):
        for S in combinations(range(k), m):
            for big in product([0, 1], repeat=m):
                total = sum(b[j] if g else s[j] for j, g in zip(S, big))
                fits = total <= 1
                bigs = [j for j, g in zip(S, big) if g]
                claim = (not bigs) or (len(bigs) == 1 and bigs[0] == max(S))
                assert fits == claim, (S, big); n += 1
    return n

def run_order(order, small, s, b):
    load, val = F(0), 0
    for j in order:
        load += s[j] if small[j] else b[j]
        if load > 1: break
        val += 1
    return val

def expect(policy, k, q, s, b):
    tot = F(0)
    for small in product([1, 0], repeat=k):
        p = F(1)
        for x in small: p *= q if x else 1 - q
        tot += p * run_order(policy(small), small, s, b)
    return tot

def holdback(k, L):
    def pol(small):
        seq = []
        for j in range(L, k):
            seq.append(j)
            if not small[j]:
                return seq + list(range(L))
        return seq + list(range(L))   # no big item among L+1..k: the held-back items go last
    return pol

def adapt_opt(k, q, s, b):
    @lru_cache(maxsize=None)
    def V(rem, load):
        best = F(0)
        for i in rem:
            rest = tuple(x for x in rem if x != i); v = F(0)
            for size, pr in ((s[i], q), (b[i], 1 - q)):
                if load + size <= 1: v += pr * (1 + V(rest, load + size))
            best = max(best, v)
        return best
    return V(tuple(range(k)), F(0))

if __name__ == "__main__":
    print("1. Lemma 1:", sum(check_lemma(k) for k in range(1, 10)), "outcomes checked, k = 1..9")
    for k in (3, 4, 5, 6):
        q = F(2, 3); s, b = instance(k)
        vals = {expect(lambda sm, o=o: o, k, q, s, b) for o in permutations(range(k))}
        assert vals == {sum(q ** m for m in range(k))}
    print("2. all orders have value 1 + q + ... + q^(k-1): k = 3..6, q = 2/3")
    print("3-4.  k   L    q     ALG      policy   formula  ADAPT    policy/ALG  ADAPT/ALG")
    for k, L, q in [(4, 2, F(2, 3)), (6, 3, F(3, 4)), (8, 4, F(4, 5)), (9, 4, F(4, 5)), (9, 4, F(9, 10))]:
        s, b = instance(k)
        alg = sum(q ** m for m in range(k))
        pol = expect(holdback(k, L), k, q, s, b)
        first = (1 - q ** (k - L)) / (1 - q); second = q * (1 - q ** L) / (1 - q)
        # the held-back items fit as long as they are small, whether or not a big item showed up
        formula = first + second
        opt = adapt_opt(k, q, s, b)
        assert pol == formula and pol <= opt <= 2 * alg
        print("     %d   %d  %-5s %.4f   %.4f   %.4f   %.4f   %.4f      %.4f" % (k, L, q, alg, pol, formula, opt, pol / alg, opt / alg))
    print("all checks passed")
