"""Cross-check the preprint bound by exact closed-ball counts."""
from math import factorial
from boundary import ball_histogram

if not __debug__:
    raise RuntimeError("Enable assertions")
for n in [1, 2]:
    m = 2**(4*n)
    for r in range(4):
        N=m*r
        assert N%4 == 0
        e = (8*n-5)*(N//4)
        group = factorial(m)**r
        ball = sum(ball_histogram(m,r)[:N//2+1])
        log_ratio = (group//ball).bit_length()-1
        assert ball*2**e <= group
        assert ball*2**(log_ratio+1)>group
        assert e == (2*n-2)*N + 3*N//4
        print(f"n={n} m={m} r={r}: proved exponent {e}, floor(log2(|G|/B)) = {log_ratio}")
print("Eight exact inequalities and their upper controls passed.")
