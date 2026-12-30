"""Finite checks for the two papers (algebraic representation; Hall certificates and theta).

Self-contained, Python 3.10+ standard library only: own CNF evaluation and DPLL, own reduction builder,
own Hall decider, own clause-literal graph, own exact PSD test.  Hall certificates are validated by
hall_check.py, written directly from the definition of a Hall certificate in Paper B.

    python3 -I -B checks/verify_all.py [out.json]

Finite checks only.  Nothing here proves a universal statement; the proofs are in the papers.
"""
import itertools, json, os, random, sys, time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from hall_check import check_hall  # noqa: E402
REFEREE = "hall_check.py"


RES = {}


def rec(key, ok, **info):
    RES[key] = dict(ok=bool(ok), **info)
    print(("PASS " if ok else "FAIL ") + key, json.dumps(info)[:200])


# ---------------- generic CNF utilities ----------------
def nvars(F):
    return max((abs(l) for c in F for l in c), default=0)


def sat_assign(F, n=None):
    """Tiny DPLL; returns a satisfying dict or None."""
    F = [list(c) for c in F]

    def go(F, a):
        changed = True
        while changed:
            changed = False
            G = []
            for c in F:
                if any(a.get(abs(l)) == (l > 0) for l in c):
                    continue
                r = [l for l in c if abs(l) not in a]
                if not r:
                    return None
                if len(r) == 1:
                    a[abs(r[0])] = r[0] > 0; changed = True
                G.append(r)
            F = G
        if not F:
            return a
        v = abs(F[0][0])
        for b in (True, False):
            r = go(F, {**a, v: b})
            if r is not None:
                return r
        return None
    return go(F, {})


def unit_prop_refutes(F):
    a = {}
    changed = True
    while changed:
        changed = False
        for c in F:
            if any(a.get(abs(l)) == (l > 0) for l in c):
                continue
            r = [l for l in c if abs(l) not in a]
            if not r:
                return True
            if len(r) == 1:
                a[abs(r[0])] = r[0] > 0; changed = True
    return False


# ---------------- A1: scalar collapse ----------------
def qmul(a, b):
    r, i, j, k = a; s, x, y, z = b
    return (r*s - i*x - j*y - k*z, r*x + i*s + j*z - k*y, r*y - i*z + j*s + k*x, r*z + i*y - j*x + k*s)


def qadd(a, b): return tuple(p + q for p, q in zip(a, b))
def qsub(a, b): return tuple(p - q for p, q in zip(a, b))


Q0, Q1 = (0, 0, 0, 0), (1, 0, 0, 0)
def qb(b): return Q1 if b else Q0
def qor(a, b): return qsub(qadd(a, b), qmul(a, b))


def cnfq(F, asg):
    v = Q1
    for c in F:
        cv = Q0
        for l in c:
            cv = qor(qb(asg[abs(l)] == (l > 0)), cv)
        v = qmul(cv, v)
    return v


def check_A1():
    lits3 = [1, -1, 2, -2, 3, -3]
    clauses = [list(c) for w in (1, 2, 3) for c in itertools.combinations(lits3, w)
               if not any(-l in c for l in c)]
    n_f = n_ev = bad = 0
    for k in range(0, 4):
        for F in itertools.combinations(clauses, k):
            n_f += 1
            for bits in itertools.product((False, True), repeat=3):
                asg = {1: bits[0], 2: bits[1], 3: bits[2]}
                truth = all(any(asg[abs(l)] == (l > 0) for l in c) for c in F)
                n_ev += 1
                if cnfq(F, asg) != qb(truth):
                    bad += 1
    # idempotents in a box, with the norm argument as the proof
    box = range(-3, 4)
    idem = [q for q in itertools.product(box, repeat=4) if qmul(q, q) == q]
    rec("A1_scalar_collapse_3vars", bad == 0, formulas=n_f, evaluations=n_ev, mismatches=bad)
    rec("A1_idempotents_box3", sorted(idem) == [Q0, Q1], box_size=7**4, idempotents=sorted(idem))


# ---------------- A2: dimension theorem, tightness, Hall fooling family ----------------
def rank_Q(rows):
    M = [[Fraction(x) for x in r] for r in rows]; rk = 0; cols = len(M[0]) if M else 0
    for c in range(cols):
        p = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c] / M[rk][c]
                M[i] = [x - f*y for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk


def check_A2():
    # Tight model: A = Q^{2^n}, E(F) = indicator vector of the models of F (pointwise product).
    out = {}
    ok = True
    for n in range(1, 5):
        pts = list(itertools.product((0, 1), repeat=n))
        def E(F): return [int(all(any((p[abs(l)-1] == 1) == (l > 0) for l in c) for c in F)) for p in pts]
        rnd = random.Random(n)
        lits = [s*v for v in range(1, n+1) for s in (1, -1)]
        for _ in range(300):
            F = [rnd.sample(lits, rnd.randint(1, min(3, n))) for _ in range(rnd.randint(0, 3))]
            G = [rnd.sample(lits, rnd.randint(1, min(3, n))) for _ in range(rnd.randint(0, 3))]
            prod = [x*y for x, y in zip(E(F), E(G))]
            ok &= prod == E(F + G)
            ok &= (any(E(F)) == (sat_assign(F) is not None))
        U = [[[v if a[v-1] else -v] for v in range(1, n+1)] for a in pts]
        ok &= rank_Q([E(u) for u in U]) == 2**n
        out[n] = 2**n
    rec("A2_tight_model_Qpow2n", ok, dims=out)

    # Hall fooling family: variables p_i = i, q_i = n+i.  F_a: a_i=1 -> {p_i}; a_i=0 -> {q_i}, {-p_i,-q_i}.
    tot = okc = 0; good = True
    for n in range(1, 6):
        def Fa(a): return [c for i in range(n) for c in (([[i+1]]) if a[i] else ([[n+i+1], [-(i+1), -(n+i+1)]]))]
        fam = list(itertools.product((0, 1), repeat=n))
        for a in fam:
            good &= sat_assign(Fa(a) + Fa(a)) is not None
            for b in fam:
                if a == b:
                    continue
                G = Fa(a) + Fa(b); tot += 1
                i = next(i for i in range(n) if a[i] != b[i])
                pi = G.index([i+1]); qi = G.index([n+i+1])
                cert_ok = check_hall(G, [pi, qi], {i+1: "h", n+i+1: "h"})
                okc += cert_ok and unit_prop_refutes(G) and sat_assign(G) is None
    rec("A2_hall_fooling_family", good and okc == tot, pairs_checked=tot, checker_valid=okc,
        note="F_a & F_b (a!=b) has a 2-pigeon checker-valid Hall certificate and is UP-refutable; F_a & F_a SAT")

    # Counterexample 1: scalar E(F)=[F SAT] is multiplicative on variable-disjoint pairs, not on overlapping ones.
    ok1 = True
    rnd = random.Random(7)
    for _ in range(2000):
        F = [[rnd.choice((1, -1)) * rnd.randint(1, 3) for _ in range(rnd.randint(1, 2))] for _ in range(rnd.randint(0, 3))]
        G = [[rnd.choice((1, -1)) * rnd.randint(4, 6) for _ in range(rnd.randint(1, 2))] for _ in range(rnd.randint(0, 3))]
        s = lambda H: int(sat_assign(H) is not None)
        ok1 &= s(F + G) == s(F) * s(G)
    overlap_fails = int(sat_assign([[1], [-1]]) is not None) != 1 * 1
    rec("A2_counterexample_disjoint_only_dim1", ok1 and overlap_fails, random_disjoint_pairs=2000)

    # Counterexample 2 (equality-to-one readout, syntax-dependent, unit clauses): dim 2n+2 nilpotent algebra.
    cases = mism = 0
    for n in range(1, 5):
        for counts in itertools.product(range(3), repeat=2*n):
            a, b = counts[:n], counts[n:]
            readout = 1 + sum(x*y for x, y in zip(a, b))
            F = [[i+1] for i in range(n) for _ in range(a[i])] + [[-(i+1)] for i in range(n) for _ in range(b[i])]
            cases += 1
            mism += (readout == 1) != (sat_assign(F) is not None)
    rec("A2_counterexample_unit_nilpotent", mism == 0, cases=cases, mismatches=mism)


# ---------------- B: Hall reduction from 3-COL with a given 4-colouring ----------------
def colour(vs, edges, k):
    """Backtracking proper k-colouring of the graph on vertex list vs; returns dict or None."""
    nb = {v: set() for v in vs}
    for u, v in edges:
        if u in nb and v in nb:
            nb[u].add(v); nb[v].add(u)
    order = sorted(vs, key=lambda v: -len(nb[v])); col = {}

    def go(i):
        if i == len(order):
            return True
        v = order[i]
        for c in range(k):
            if all(col.get(w) != c for w in nb[v]):
                col[v] = c
                if go(i + 1):
                    return True
                del col[v]
        return False
    return dict(col) if go(0) else None


def build_GX(nv, E):
    """Own builder.  Returns (clauses, classes) for G(X); X' = X + 4 triangles on the class triples."""
    c4 = colour(list(range(nv)), E, 4)
    cls = [[v for v in range(nv) if c4[v] == i] for i in range(4)]
    V = nv; Ep = [tuple(e) for e in E]
    for tri in itertools.combinations(range(4), 3):
        new = list(range(V, V + 3)); V += 3
        for t, x in zip(tri, new):
            cls[t].append(x)
        Ep += [(new[0], new[1]), (new[0], new[2]), (new[1], new[2])]
    cl_of = {v: i for i, c in enumerate(cls) for v in c}
    es = {frozenset(e) for e in Ep}
    F = [[v + 1 for v in c] for c in cls]
    for u, v in itertools.combinations(range(V), 2):
        if cl_of[u] != cl_of[v] and frozenset((u, v)) not in es:
            F.append([-(u + 1), -(v + 1)])
    return F, cls, Ep, V


def hall0_decide(F):
    """Generic HALL-REC_0 decider (no flips): returns (pigeons, labels) or None."""
    pos = [i for i, c in enumerate(F) if c and all(l > 0 for l in c) and len(set(c)) == len(c)]
    have = {frozenset(c) for c in F}
    for r in range(2, len(pos) + 1):
        for Q in itertools.combinations(pos, r):
            vs = [l for i in Q for l in F[i]]
            if len(set(vs)) != len(vs):
                continue
            owner = {l: i for i in Q for l in F[i]}
            conflict = [(x, y) for x, y in itertools.combinations(vs, 2)
                        if owner[x] != owner[y] and frozenset((-x, -y)) not in have]
            col = colour(vs, conflict, r - 1)
            if col is not None:
                return list(Q), {v: str(c) for v, c in col.items()}
    return None


def has_k4(nv, E):
    es = {frozenset(e) for e in E}
    return any(all(frozenset(p) in es for p in itertools.combinations(q, 2)) for q in itertools.combinations(range(nv), 4))


def check_B():
    graphs = []
    for nv in (4, 5):
        pairs = list(itertools.combinations(range(nv), 2))
        for mask in range(1 << len(pairs)):
            E = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
            if colour(list(range(nv)), E, 4) is not None:
                graphs.append((nv, E))
    rnd = random.Random(2026)
    while len(graphs) < 1088 + 40:
        nv = rnd.choice((6, 7)); E = [p for p in itertools.combinations(range(nv), 2) if rnd.random() < 0.5]
        if colour(list(range(nv)), E, 4) is not None:
            graphs.append((nv, E))
    agree = certs = sat_agree = posonly = 0; t = time.time()
    for nv, E in graphs:
        F, cls, Ep, V = build_GX(nv, E)
        three = colour(list(range(nv)), E, 3) is not None
        d = hall0_decide(F)
        agree += (d is not None) == three
        if d is not None:
            certs += check_hall(F, d[0], d[1])
            assert len(d[0]) == 4, "certificate with <4 pigeons would contradict the triangle argument"
        sat_agree += (sat_assign(F) is not None) == has_k4(nv, E)
        posonly += all(all(l > 0 for l in c) or all(l < 0 for l in c) for c in F) and \
            all(len(c) == 2 for c in F[4:])
    n = len(graphs)
    yes = sum(1 for nv, E in graphs if colour(list(range(nv)), E, 3) is not None)
    rec("B1_reduction_vs_3COL", agree == n, graphs=n, three_colourable=yes, seconds=round(time.time() - t, 1))
    rec("B1_certificates_valid", certs == yes, valid=certs)
    rec("B2_GX_sat_iff_K4", sat_agree == n, graphs=n)
    rec("B3_flip_lemma_premise", posonly == n, note="every non-class clause of G(X) is an all-negative binary clause")
    return graphs


# ---------------- C: clause-literal graph and exact theta certificates ----------------
def clause_literal_graph(F):
    have = {frozenset(c) for c in F}
    V = [(j, l) for j, c in enumerate(F) for l in sorted(set(c))]
    adj = [[False]*len(V) for _ in V]
    for a in range(len(V)):
        for b in range(a + 1, len(V)):
            (j, l), (k, h) = V[a], V[b]
            if j != k and l != -h and frozenset({-l, -h}) not in have:
                adj[a][b] = adj[b][a] = True
    return V, adj


def psd_exact_sym(M):
    A = [[Fraction(x) for x in r] for r in M]; n = len(A)
    for k in range(n):
        if A[k][k] < 0:
            return False
        if A[k][k] == 0:
            if any(A[k][j] != 0 for j in range(k + 1, n)):
                return False
            continue
        p = A[k][k]
        for i in range(k + 1, n):
            if A[k][i] != 0:
                f = A[k][i] / p
                for j in range(k + 1, n):
                    if A[k][j] != 0:
                        A[i][j] -= f * A[k][j]
    return True


def theta_cert_from_colouring(F, V, adj, colour_of):
    """A = J - kP + kI, k = number of colours; check A_vv = 1, A_uv = 1 on X-edges, and kI - A = kP - J PSD."""
    cls = sorted(set(colour_of)); k = len(cls); N = len(V)
    same = lambda a, b: colour_of[a] == colour_of[b]
    for a in range(N):
        for b in range(a + 1, N):
            if adj[a][b] and same(a, b):
                return k, False  # not a proper colouring
    M = [[(k if same(a, b) else 0) - 1 for b in range(N)] for a in range(N)]  # kI - A = kP - J
    return k, psd_exact_sym(M)


def colouring_from_hall(F, Q, lab, V):
    """Colours: pigeon vertices by label; every other clause gets its own fresh colour."""
    col = []
    for (j, l) in V:
        col.append(("L", lab[l]) if j in Q else ("C", j))
    return col


def php(h):
    p = lambda i, j: i*h + j + 1
    F = [[p(i, j) for j in range(h)] for i in range(h + 1)]
    F += [[-p(i, j), -p(k, j)] for j in range(h) for i, k in itertools.combinations(range(h + 1), 2)]
    return F, list(range(h + 1)), {p(i, j): str(j) for i in range(h + 1) for j in range(h)}


def check_C(graphs):
    inst = []
    for h in (2, 3, 4, 5):
        F, Q, lab = php(h); inst.append(("PHP(%d,%d)" % (h + 1, h), F, Q, lab))
    named = {"K3": (3, [(0, 1), (0, 2), (1, 2)]), "C5": (5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)])}
    for nm, (nv, E) in named.items():
        F, *_ = build_GX(nv, E); d = hall0_decide(F); inst.append(("G(%s)" % nm, F, d[0], d[1]))
    W = [[1], [-2], [-1, 2], [1, -2, 3], [1, 2, 3]]
    rows = []; allok = True
    for name, F, Q, lab in inst:
        assert check_hall(F, Q, lab)
        V, adj = clause_literal_graph(F)
        col = colouring_from_hall(F, Q, lab, V)
        k, ok = theta_cert_from_colouring(F, V, adj, col)
        ok = ok and k <= len(F) - 1
        rows.append(dict(instance=name, m=len(F), N=len(V), colours=k, exact_cert_theta_le=k, ok=ok))
        allok &= ok
    rec("C1_explicit_integer_theta_certificates", allok, instances=rows)

    # (a) direction: SAT => clique of size m, built from a satisfying assignment, checked in own graph.
    rnd = random.Random(11); tested = okc = 0
    for _ in range(200):
        n = rnd.randint(3, 7)
        F = [[rnd.choice((1, -1)) * v for v in rnd.sample(range(1, n + 1), rnd.randint(1, 3))] for _ in range(rnd.randint(1, 10))]
        a = sat_assign(F)
        if a is None:
            continue
        tested += 1
        V, adj = clause_literal_graph(F)
        idx = {v: i for i, v in enumerate(V)}
        pick = [idx[(j, next(l for l in sorted(set(c)) if a.get(abs(l), True) == (l > 0)))] for j, c in enumerate(F)]
        okc += all(adj[x][y] for x, y in itertools.combinations(pick, 2))
    rec("C2_sat_gives_m_clique", okc == tested and tested > 0, satisfiable_formulas=tested)

    # Fooling family: theta certificate with k = m-1 for every F_a & F_b (n <= 3).
    good = tot = 0
    for n in range(1, 4):
        def Fa(a): return [c for i in range(n) for c in (([[i+1]]) if a[i] else ([[n+i+1], [-(i+1), -(n+i+1)]]))]
        for a, b in itertools.permutations(list(itertools.product((0, 1), repeat=n)), 2):
            G = Fa(a) + Fa(b); i = next(i for i in range(n) if a[i] != b[i])
            Q = [G.index([i+1]), G.index([n+i+1])]; lab = {i+1: "h", n+i+1: "h"}
            V, adj = clause_literal_graph(G)
            k, ok = theta_cert_from_colouring(G, V, adj, colouring_from_hall(G, Q, lab, V))
            tot += 1; good += ok and k == len(G) - 1
    rec("C3_fooling_family_theta_certificates", good == tot, pairs=tot)



if __name__ == "__main__":
    t0 = time.time()
    check_A1(); check_A2(); g = check_B(); check_C(g)
    RES["_meta"] = dict(seconds=round(time.time() - t0, 1), python=sys.version.split()[0], referee=REFEREE)
    out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "evidence.json")
    with open(out, "w") as f:
        json.dump(RES, f, indent=1, default=str)
    bad = [k for k, v in RES.items() if k != "_meta" and not v["ok"]]
    print("ALL PASS" if not bad else "FAILED: %s" % bad)
    sys.exit(1 if bad else 0)
