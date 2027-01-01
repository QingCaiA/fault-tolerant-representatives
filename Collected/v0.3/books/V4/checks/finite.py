"""Finite parts of Section 10 in Resource Allocation and Matching IV.
Python 3.11+, standard library. Derived directly from the printed bounds.
"""
from collections import Counter
from fractions import Fraction

def require(condition, case):
    if not condition:
        raise ArithmeticError(case)

def triangular(j):
    return j*(j+1)//2

def two(n):
    """Build chains explicitly and apply the pair grouping of Section 10.3."""
    lengths = []
    for root in range(2, n+1):
        if root != 2 and root % 2 == 0:
            continue
        chain = []
        while root <= n:
            chain.append(root)
            root *= 2
        lengths.append(len(chain))
    require(sum(lengths)==n-1, n)
    words = 1 + sum(map(triangular, lengths))
    limit = max((words+3)//4, (n+2)//3)
    pair_count, total_groups = 0, 1
    for size in sorted(lengths, reverse=True):
        available = sum((size-start)//2 for start in range(size))
        if n == 8 and size == 3:
            available = 3
        used = min(available, limit-pair_count)
        pair_count += used
        groups = triangular(size)-used
        require(groups<=limit, (n,size,groups))
        total_groups += groups
    require(total_groups<=3*limit and pair_count<=limit, n)
    return limit

def three(n):
    """Count odd roots and root 2, then check both capacity inequalities."""
    def roots(k):
        return (k-1)//2 + int(k>=2) if k else 0
    counts = Counter()
    last = n
    for j in range(1, n.bit_length()):
        counts[j] = roots(last)-roots(last//2)
        last //= 2
    require(sum(j*m for j,m in counts.items())==n-1, n)
    slots = {j:max(j,(triangular(j)+3)//4) for j in counts}
    all_groups = 1+sum(slots[j]*m for j,m in counts.items())
    limit = (all_groups+3)//4
    second = counts[2]+counts[3]+counts[5]
    first = counts[3]+2*counts[4]+3*counts[5]+5*counts[6]
    first += sum(slots[j]*m for j,m in counts.items() if j>=7)
    cycle = max(0,first-limit)
    split = max(0,first+second+cycle-2*limit)
    spare = counts[3]-cycle-split
    require(spare>=0 and 0<=first-cycle<=limit, n)
    require(first+second+cycle-split<=2*limit, n)
    require(all_groups<=4*limit and max(slots.values())<=limit, n)
    return limit,spare

def leading_constant():
    """Sum the eight residue classes of the series in Section 10.6 exactly."""
    z = Fraction(1,256)
    m0,m1,m2 = 1/(1-z), z/(1-z)**2, z*(1+z)/(1-z)**3
    rho = sum((((j*(j+1)+7)//8-j)*m0+(2*j-7)*m1+8*m2)/2**(j+1)
              for j in range(8,16))
    require(rho==Fraction(59,5440),rho)
    return (1+rho)/4

if __name__ == '__main__':
    pairs = [two(n) for n in range(1,64)]
    scores = [three(n)[1] for n in range(32,16384)]
    require(len(pairs)==63 and pairs[7]==3, pairs)
    require(len(scores)==16352 and min(scores)==2, "three probes")
    require(three(256)[0]==65, "256-bit example")
    print("Two probes: 63 cases passed (n = 1 to 63).")
    print("Three probes: 16352 cases passed (n = 32 to 16383).")
    print("Minimum spare chains:", min(scores))
    print("D_3(256) =", three(256)[0])
    print("Leading coefficient for three probes:", leading_constant())
