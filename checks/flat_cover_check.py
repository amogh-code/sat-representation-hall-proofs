"""Independent exhaustive check (r<=3) of the affine-flat covering statement: every affine flat inside
S_r={(x,y): x.y=1} in F_2^{2r} has dim <= r-1, and the 2^r-1 flats {x=a, a.y=1} partition S_r.
    python3 -I -B flat_cover_check.py
"""
import itertools, json
def run(r):
    n = 2*r; N = 1 << n
    q = lambda v: bin((v & ((1 << r)-1)) & (v >> r)).count("1") & 1
    S = {v for v in range(N) if q(v)}
    def span(gs):
        sp = {0}
        for g in gs: sp |= {s ^ g for s in sp}
        return frozenset(sp)
    maxdim = -1
    for d in range(0, r+1):
        subs = {span(gs) for gs in itertools.combinations(range(1, N), d)}
        subs = {W for W in subs if len(W) == 1 << d}
        if any(all((a ^ w) in S for w in W) for W in subs for a in S):
            maxdim = d
    cover = [{(a | (y << r)) for y in range(1 << r) if bin(a & y).count("1") & 1} for a in range(1, 1 << r)]
    part = set().union(*cover) == S and sum(map(len, cover)) == len(S)
    return dict(r=r, size=len(S), max_flat_dim_inside=maxdim, cover_flats=len(cover), partition=part,
                ok=(maxdim == r-1 and part and len(S) == (2**r-1)*2**(r-1)))
res = [run(r) for r in (1, 2, 3)]
print(json.dumps(res)); print("ALL PASS" if all(x["ok"] for x in res) else "FAIL")
