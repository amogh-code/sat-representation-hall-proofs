# Proofs, certificates and checks: algebraic representation and Hall certificates for SAT

Companion repository for two technical notes by Amogh Sai Krishnan (not peer reviewed), referred to below as
Paper A and Paper B:

- **Paper A.** *Algebra Does Not Shortcut Satisfiability: Exact Composition Forces Exponential Dimension.*
- **Paper B.** *Easy to Check, Hard to Find: Hall Certificates and a Lovász Theta Separation in the Setting of P versus NP.*

It holds the Lean proofs, the exact certificates, the problem instances, the finite checks and the logs behind every
table and figure in the two papers. Everything here runs on its own: the Python checks need only the standard
library, and the Lean files need only Lean 4.19.0 and Mathlib v4.19.0.

## Scope

The results concern specific representations of satisfiability (multiplicative zero-test encodings, explicit unions of
affine flats, a quaternion encoding) and one specific certificate system (one-step pigeonhole, or "Hall",
certificates). They do not resolve P versus NP and do not imply a resolution in either direction. Finite checks are
evidence for the stated finite cases only; the general statements are proved in the papers.

## What each part establishes

| Status | Content | Where |
|---|---|---|
| Lean-verified | Fooling-family bound, symmetric form: for any bilinear product (no associativity, unit or commutativity) the images of a fooling family are linearly independent, so `card ≤ finrank` (Paper A, Theorem `fool`, symmetric case) | `lean/Fooling.lean` |
| Lean-verified | Semantic variant: a multiplicative representation of Boolean functions on `n` variables with a separating readout needs dimension at least `2^n`; zero-test corollary; tightness by the diagonal algebra (Paper A, Proposition `weak` (c), Proposition `tight`) | `lean/Dimension.lean` |
| Lean-verified | Quaternion encoding of CNF evaluation is exact under every assignment and takes only scalar values; the only idempotents of the quaternions over an ordered field are 0 and 1 (Paper A, Proposition `collapse`) | `lean/QuaternionEncoding.lean`, Part I |
| Lean-verified | Elementary realisation equivalence: a language is in the polynomial class of a machine interface iff some correct model has a polynomial realisation; correct models always exist; an oracle interface puts every language in that class (Paper A, Proposition `realize`) | `lean/QuaternionEncoding.lean`, Parts II and III |
| Exact certificate | `G(W5)` and `G(W7)` are unsatisfiable: rational matrices `A` with `A_vv = 1`, `A_uv = 1` on every edge of the clause-literal graph, and `tI - A` positive semidefinite for `t = m - 1/2` (Paper B, Proposition `cert`) | `data/certs/`, `checks/check_theta_cert.py` |
| Finite check | 13 checks listed below (Papers A and B) | `checks/verify_all.py` |
| Finite check | Affine flats in `{x·y = 1}`: maximum dimension `r - 1` (exhaustive, `r ≤ 3`); the `2^r - 1` construction partitions the set (`r ≤ 8`) | `checks/flat_cover_check.py`, `data/results/` |
| Experimental | Numerical theta values of every instance in Paper B's theta table, with exact verification of each certificate found | `checks/theta_search.py`, `data/instances/`, `data/results/theta_*.json` |

All other results of the two papers have hand proofs in the papers and are not machine-checked here.

## Commands and expected output

```
python3 -I -B checks/verify_all.py out.json                     # about 5 s; last line: ALL PASS
python3 -I -B checks/flat_cover_check.py                        # last line: ALL PASS
python3 -I -B checks/check_theta_cert.py data/certs/*.json.gz   # a few minutes; ACCEPT for both files
sha256sum -c SHA256SUMS                                         # every file OK
```

`check_theta_cert.py` prints `ACCEPT data/certs/G_W5.json.gz m=103 N=216 t=205/2` and
`ACCEPT data/certs/G_W7.json.gz m=126 N=264 t=251/2`. It rebuilds the clause-literal graph from the clauses stored in
the certificate file and checks every condition in exact rational arithmetic; it trusts nothing else in the file.

Lean (needs `elan` or Lean 4.19.0 on `PATH`, and network access for the Mathlib cache):

```
lean/replay.sh
```

Expected: all three files compile with exit code 0 and no `sorry`, and every `#print axioms` line lists only `propext`,
`Classical.choice` and `Quot.sound`. Expected hashes: `Fooling.lean` `a1ba285e594e6101f70e1cc0e09d5695972299a48ff909c8b99b1fad6af9ad15`,
`Dimension.lean` `27ad6cf07480da584ce3c5bb9088118f54ec1b501c7752dd6e2ad0c9750cb062`,
`QuaternionEncoding.lean` `3dc28eacc2e419ae2c03e8f0d73fff3dc0fa3d2f93086ddda95386c13a109121`. The log of a replay is
`data/results/lean_replay.log`; `Fooling.lean` and `Dimension.lean` were also compiled on a second, independent machine
with the same hashes and the same axioms.

Optional, to regenerate the theta table (needs `numpy`, `cvxpy`, `scs`; a numerical solver proposes matrices and only
the exact check is trusted):

```
python3 -I -B checks/theta_search.py data/instances/*.cnf theta.json
```

## The finite checks in `verify_all.py`

| Key | Paper | What is checked | Size |
|---|---|---|---|
| A1_scalar_collapse_3vars | A | the quaternion encoding takes only the scalar values 0 and 1 (now also proved in Lean) | 2,952 formulas, 23,616 evaluations |
| A1_idempotents_box3 | A | the only idempotent integer quaternions in `[-3,3]^4` are 0 and 1 | 2,401 quaternions |
| A2_tight_model_Qpow2n | A | the model-indicator representation has rank `2^n` | `n ≤ 4` |
| A2_hall_fooling_family | A | `F_a ∧ F_b` (`a ≠ b`) has a valid 2-pigeon Hall certificate and is refuted by unit propagation; `F_a ∧ F_a` is satisfiable | 1,302 ordered pairs, `n ≤ 5` |
| A2_counterexample_disjoint_only_dim1 | A | the 1-dimensional representation of Proposition `weak` (a) | 2,000 random disjoint pairs |
| A2_counterexample_unit_nilpotent | A | the `(2n+2)`-dimensional algebra of Proposition `weak` (b) | 7,380 cases |
| B1_reduction_vs_3COL | B | `G(X)` has a Hall certificate iff `X` is 3-colourable | 1,128 graphs: all 1,087 4-colourable labelled graphs on 4 and 5 vertices, 41 sampled on 6 or 7 |
| B1_certificates_valid | B | every certificate for a yes-instance is accepted by `hall_check.py` | 1,056 |
| B2_GX_sat_iff_K4 | B | `G(X)` is satisfiable iff `X` contains `K4` | 1,128 graphs |
| B3_flip_lemma_premise | B | every clause of `G(X)` other than the four class clauses is an all-negative binary clause (the premise of the flip argument, whose proof is in Paper B) | same graphs |
| C1_explicit_integer_theta_certificates | B | the integer certificate `J - kP + kI` of Proposition `intcert` | PHP(h+1,h), h = 2..5; G(K3); G(C5) |
| C2_sat_gives_m_clique | B | a satisfiable formula gives an `m`-clique in the clause-literal graph | 159 formulas |
| C3_fooling_family_theta_certificates | A, B | integer theta certificates for the two-pigeon family of Paper A | 70 formulas |

## Files

```
lean/            Fooling.lean, Dimension.lean, QuaternionEncoding.lean, lakefile.toml, lean-toolchain, replay.sh
checks/          verify_all.py, hall_check.py, flat_cover_check.py, check_theta_cert.py, theta_search.py
data/certs/      exact theta certificates for G(W5) and G(W7): clauses, D = 10^4, the integer matrix D·A, t = (2m-1)/2
data/instances/  DIMACS files of every instance in Paper B's theta table
data/results/    finite_checks.json, theta_instances.json, theta_php.json, flats.csv, theta.csv,
                 flat_cover_r1-3.log, flat_construction_r1-8.log, lean_replay.log
SHA256SUMS       hashes of every file above
```

`flats.csv` is the data of Figure 1 of Paper A and `theta.csv` the data of Figure 1 of Paper B.

The scripts were written for this repository and depend on no other code. `hall_check.py` implements the definition
of a Hall certificate in Paper B directly. `QuaternionEncoding.lean` proves the exactness of the quaternion encoding and analyses the general method of transfer
through a correct model followed by a polynomial realisation. Its Part II and III results are statements about where
the computational obligation lies, not a route to any conclusion about P versus NP.

## Use of AI tools

AI tools assisted with developing the ideas and proofs, implementation and drafting; the author directed the research and takes responsibility for all claims.

## Licence and citation

MIT licence (see `LICENSE`). Citation metadata is in `CITATION.cff`.

## The notes

- [SWEEP: On the Elimination of Redundant Mathematical Search](https://doi.org/10.5281/zenodo.25789500)
- [Algebra Does Not Shortcut Satisfiability: Exact Composition Forces Exponential Dimension](https://doi.org/10.5281/zenodo.25803143)
- [Easy to Check, Hard to Find: Hall Certificates and a Lovász Theta Separation in the Setting of P versus NP](https://doi.org/10.5281/zenodo.25803521)
