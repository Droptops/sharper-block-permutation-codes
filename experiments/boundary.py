"""Independent exact checks, including a real m=256 boundary.

Run with Python 3.9+ and assertions enabled. No sampling or floating point.
"""
from collections import Counter
from itertools import permutations, product
from math import comb, factorial


def ball_histogram(m, r):
    # Inclusion-exclusion for a single block, indexed by Hamming distance.
    der = [sum((-1)**j * (factorial(d) // factorial(j)) for j in range(d+1))
           for d in range(m+1)]
    block = [comb(m, d)*der[d] for d in range(m+1)]
    hist = [1]
    for _ in range(r):
        nxt = [0] * (len(hist)+m)
        for d, u in enumerate(hist):
            for e, v in enumerate(block):
                nxt[d+e] += u*v
        hist = nxt
    assert sum(hist) == factorial(m)**r
    return hist


def verify_centered_balls(m, r):
    """Enumerate actual maps, every ordered pair and greedy deletion."""
    group = [sum(blocks, ()) for blocks in product(permutations(range(m)), repeat=r)]
    n = m*r
    hist = ball_histogram(m, r)
    distance = lambda a, b: sum(x != y for x, y in zip(a, b))
    for a in group:
        actual = Counter(distance(a, b) for b in group)
        assert [actual[d] for d in range(n+1)] == hist
    chosen = []
    for a in group:
        if all(2*distance(a, b) > n for b in chosen):
            chosen.append(a)
    assert all(any(2*distance(a, b) <= n for b in chosen) for a in group)
    assert len(chosen)*sum(hist[:n//2+1]) >= len(group)
    return len(group)**2


def verify_half_distance(code):
    n = len(code[0])
    for a, b in permutations(code, 2):
        if 2*sum(x != y for x, y in zip(a, b)) <= n:
            raise ValueError("pair is too close")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are effective")
    # Swapping exactly two of four points is a forbidden equality.
    try:
        verify_half_distance([(0, 1, 2, 3), (1, 0, 2, 3)])
    except ValueError:
        print("Rejected a pair at exactly half distance.")
    else:
        raise AssertionError("strict threshold lost")
    verify_half_distance([(0, 1, 2, 3), (1, 2, 0, 3)])
    print("Accepted a pair at distance 3 of 4.")
    cases = [(1,0), (1,3), (2,2), (3,1), (3,2), (4,1), (4,2), (5,1)]
    print("Ordered pairs checked across all centers:", sum(verify_centered_balls(*c) for c in cases))
    # Full count via exact coefficients, without enumerating 256! permutations.
    for r in range(4):
        n, m = 2, 256
        N = m*r
        hist = ball_histogram(m, r)
        ball = sum(hist[:N//2+1])
        size = factorial(m)**r
        bound = 2**((2*n-2)*N)
        assert ball*bound <= size
        assert ball*factorial(N//2) <= size*r**(N//2)
        if not r:
            assert ball == bound == size == 1
        print(f"m={m} r={r} N={N}: ball * 2^{(2*n-2)*N} <= (m!)^r; "
              f"floor(log2(group size / ball)) = {(size//ball).bit_length()-1}")
    for n in (2, 3, 4):
        for r in (1, 2, 5):
            N = r * 2**(4*n)
            assert factorial(N//2) >= r**(N//2) * 2**((2*n-2)*N)
            if n >= 3:
                assert (2*n-2)*N > n*N
    print("Exact factorial inequalities passed for n=2,3,4 and r=1,2,5.")


if __name__ == "__main__":
    main()
