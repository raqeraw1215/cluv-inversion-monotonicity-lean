"""Validate the profile table with a separate generator and partition formulas."""
import csv
from collections import Counter
from math import comb
from pathlib import Path
from verify_two import add, parts, prod, marks, generate, L

if not __debug__:
    raise SystemExit("Run without -O.")
with (Path(__file__).resolve().parents[1]/'logs/counts.csv').open() as file:
    rows = [tuple(map(int,row)) for row in list(csv.reader(file))[1:]]
counts = {(m,i,k):c for m,i,k,c in rows}
assert len(counts) == len(rows)
N = max(m for m,i,k in counts)
assert N == 16
def c(m,i,k):
    return counts[m,min(i,max(0,m-2)),k]

direct = recurrence = exact = pairs = 0
for m in range(N+1):
    if m <= 11:
        ref = Counter((a,k) for _,k,a,_ in generate(m))
        for k in range(comb(m,2)+1):
            total = 0
            for i in range(max(0,m-2)+1):
                total += ref[i,k]
                assert total == c(m,i,k), (m,i,k)
                direct += 1
    if m==N:
        break
    for i in range(max(0,m-1)+1):
        for k in range(comb(m,2)+1):
            gap=c(m+1,i,k)-c(m,i,k)
            assert gap>=0 and (k>m-2 or gap==0)
            pairs += 1
        if i<2:
            continue
        a = add(add(Counter(),parts(i-1),0,2),parts(i-1),1)
        main = prod(parts(L),add(a,parts(i),1,2))
        ell = m-i-2
        corr = add(add(add(parts(L),parts(L),1,-1),marks(ell+1),1),marks(ell),0,-1)
        pred = add(main,prod(parts(i-2),corr))
        for k in range(2*m-6):
            gap = c(m+1,i,k)-c(m,i,k)
            assert gap==pred[k-m+1], (m,i,k)
            recurrence += 1
            if k<2*m-4-i:
                assert gap==main[k-m+1]
                exact += 1
print(f"Table contains {len(rows)} counts for lengths 0..{N}.")
print(f"Independent generator agrees at all {direct} entries for lengths 0..11.")
print(f"Compared {pairs} consecutive-length coefficients, no failures.")
print(f"Verified {exact} leading and {recurrence} corrected coefficients at depths 2..n-1.")
print("All checks passed.")

