"""Hall-certificate checker written from Definition 2.1 of the Hall paper (standalone)."""
def check_hall(clauses, pigeons, label, flips=()):
    fs = set(flips)
    G = [[-l if abs(l) in fs else l for l in c] for c in clauses]
    if not pigeons or len(set(pigeons)) != len(pigeons):
        return False
    owner = {}
    for p in pigeons:
        if not (isinstance(p, int) and 0 <= p < len(G)):
            return False
        c = G[p]
        if not c or any(l <= 0 for l in c) or len(set(c)) != len(c):
            return False
        for v in c:
            if v in owner or v not in label:
                return False
            owner[v] = p
    if len(pigeons) <= len({label[v] for v in owner}):
        return False
    have = {frozenset(c) for c in G}
    vs = list(owner)
    for i in range(len(vs)):
        for j in range(i + 1, len(vs)):
            x, y = vs[i], vs[j]
            if label[x] == label[y] and owner[x] != owner[y] and frozenset((-x, -y)) not in have:
                return False
    return True
