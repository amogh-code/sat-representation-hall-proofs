"""Search for exact rational theta certificates (Paper B, table of theta instances).

A numerical SDP solver (SCS through cvxpy) is used only as an untrusted oracle: it proposes a matrix A minimising
lambda_max(A) subject to A_vv = 1 and A_uv = 1 on every edge of the clause-literal graph X(G).  The constrained entries
are reset exactly, the free entries are rounded to multiples of 1/D (D = 10^4), and t*I - A with t = m - 1/2 is checked
positive semidefinite exactly over the rationals.  Only the exact check is trusted.

    pip install numpy cvxpy scs        # optional dependencies, only for this script
    python3 -I -B checks/theta_search.py data/instances/*.cnf [out.json]
"""
import json, os, sys
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import verify_all as V  # noqa: E402
import numpy as np, cvxpy as cp  # noqa: E402


def read_cnf(p):
    F = []
    for line in open(p):
        s = line.split()
        if not s or s[0] in ("c", "p"):
            continue
        F.append([int(x) for x in s[:-1]])
    return F


def exact_cert(F, D=10 ** 4):
    Vx, adj = V.clause_literal_graph(F); N = len(Vx); m = len(F)
    M = np.eye(N)
    for a in range(N):
        for b in range(a + 1, N):
            if adj[a][b]:
                M[a, b] = M[b, a] = 1
    A = cp.Variable((N, N), symmetric=True)
    pr = cp.Problem(cp.Minimize(cp.lambda_max(A)), [cp.multiply(M, A) == M])
    pr.solve(solver=cp.SCS, eps=1e-8, max_iters=400000)
    val = pr.value
    r = dict(m=m, N=N, theta_numeric=None if val is None else round(val, 4))
    if val is None or val > m - 0.5 - 1e-6:
        return dict(r, fires=False, exact=False)
    t = Fraction(2 * m - 1, 2)
    Aq = [[Fraction(1) if M[i, j] else Fraction(round(A.value[i, j] * D), D) for j in range(N)] for i in range(N)]
    for i in range(N):
        for j in range(i):
            Aq[i][j] = Aq[j][i]
    B = [[(t if i == j else 0) - Aq[i][j] for j in range(N)] for i in range(N)]
    return dict(r, fires=True, exact=V.psd_exact_sym(B), t="m-1/2", denominator=D)


if __name__ == "__main__":
    files = [a for a in sys.argv[1:] if a.endswith(".cnf")]
    outp = next((a for a in sys.argv[1:] if a.endswith(".json")), None)
    out = {}
    for p in files:
        F = read_cnf(p); r = exact_cert(F); r["sat"] = V.sat_assign(F) is not None
        out[os.path.basename(p)[:-4]] = r; print(os.path.basename(p), r)
    if outp:
        json.dump(out, open(outp, "w"), indent=1)
