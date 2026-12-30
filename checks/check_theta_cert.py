"""Standalone exact checker for archived theta certificates (Hall paper, Prop. 3.8).
Rebuilds the clause-literal graph X(G) from the clauses, checks A_vv = 1 and A_uv = 1 on every edge of X(G), and checks
t*I - A is positive semidefinite exactly over the rationals, with t = t_num/t_den < m.  Accept => G is unsatisfiable.
    python3 -I -B check_theta_cert.py certs/G_W5.json.gz [...]"""
import gzip, json, sys
from fractions import Fraction
def graph(F):
    have = {frozenset(c) for c in F}
    V = [(j, l) for j, c in enumerate(F) for l in sorted(set(c))]
    E = {(a, b) for a in range(len(V)) for b in range(a + 1, len(V))
         if V[a][0] != V[b][0] and V[a][1] != -V[b][1] and frozenset({-V[a][1], -V[b][1]}) not in have}
    return V, E
def psd(M):
    A = [r[:] for r in M]; n = len(A)
    for k in range(n):
        if A[k][k] < 0: return False
        if A[k][k] == 0:
            if any(A[k][j] != 0 for j in range(k + 1, n)): return False
            continue
        for i in range(k + 1, n):
            if A[k][i] != 0:
                f = A[k][i] / A[k][k]
                for j in range(k + 1, n):
                    if A[k][j] != 0: A[i][j] -= f * A[k][j]
    return True
def check(path):
    c = json.load(gzip.open(path, "rt")); F, D = c["clauses"], c["D"]; m = len(F)
    t = Fraction(c["t_num"], c["t_den"]); V, E = graph(F); N = len(V); DA = c["DA"]
    if m < 1 or t >= m or len(DA) != N: return False, "shape/threshold"
    if any(DA[i][j] != DA[j][i] for i in range(N) for j in range(N)): return False, "not symmetric"
    if any(DA[i][i] != D for i in range(N)) or any(DA[a][b] != D for a, b in E): return False, "constraint"
    M = [[(t if i == j else 0) - Fraction(DA[i][j], D) for j in range(N)] for i in range(N)]
    return psd(M), "m=%d N=%d t=%s" % (m, N, t)
if __name__ == "__main__":
    res = {p: check(p) for p in sys.argv[1:]}
    for p, (ok, info) in res.items(): print("ACCEPT" if ok else "REJECT", p, info)
    sys.exit(0 if all(ok for ok, _ in res.values()) else 1)
