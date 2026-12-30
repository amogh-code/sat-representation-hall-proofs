import Mathlib

/-!
# Quaternion encoding of CNF evaluation, and where the cost of deciding SAT goes

This file accompanies Paper A (*Algebra Does Not Shortcut Satisfiability*). It concerns the quaternion
encoding of Boolean evaluation attributed to K. A. Katayama: `false ↦ 0`, `true ↦ 1`,
`a ∧ b ↦ a b`, `a ∨ b ↦ a + b - a b`, over the integer quaternions `ℍ[ℤ]`.

Part I proves that the encoding evaluates every CNF exactly under every assignment, and that all values
lie in the scalar subring `ℤ ⊆ ℍ[ℤ]`: the imaginary coordinates are identically zero. It also proves that
the only idempotents of the quaternions over an ordered field are `0` and `1`.

Part II proves a cost-relocation statement on an abstract machine interface. An exact decider for any
language always exists classically, so exactness costs nothing; a language is in the class `InP` exactly
when some exact decider is realised by a polynomially bounded program. Hence any argument that first
obtains a correct extraction procedure and then assumes its polynomial realisation has assumed what it
set out to prove. Part III restates this for quaternion-valued models: `S ∈ InP C` holds exactly when some
correct model has a polynomial realisation. This is a statement about where the difficulty lies. It is not a route to P = NP and
says nothing about whether P equals NP.
-/

namespace QuaternionEncoding

open Quaternion

/-! ## Part I. Exactness and scalar collapse -/

/-- The encoding of a Boolean value as an integer quaternion. -/
def toQ (b : Bool) : ℍ[ℤ] := ((if b then 1 else 0 : ℤ) : ℍ[ℤ])

@[simp] lemma toQ_true : toQ true = 1 := by simp [toQ]
@[simp] lemma toQ_false : toQ false = 0 := by simp [toQ]

def orQ (x y : ℍ[ℤ]) : ℍ[ℤ] := x + y - x * y
def andQ (x y : ℍ[ℤ]) : ℍ[ℤ] := x * y

theorem orQ_toQ (a b : Bool) : orQ (toQ a) (toQ b) = toQ (a || b) := by
  cases a <;> cases b <;> simp [orQ]

theorem andQ_toQ (a b : Bool) : andQ (toQ a) (toQ b) = toQ (a && b) := by
  cases a <;> cases b <;> simp [andQ]

/-- A literal is a variable index with a sign; a clause is a list of literals; a CNF a list of clauses. -/
abbrev Lit := ℕ × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Assignment := ℕ → Bool

def evalLit (a : Assignment) (l : Lit) : Bool := if l.2 then a l.1 else !(a l.1)

def evalClause (a : Assignment) : Clause → Bool
  | [] => false
  | l :: ls => evalLit a l || evalClause a ls

def evalCNF (a : Assignment) : CNF → Bool
  | [] => true
  | c :: cs => evalClause a c && evalCNF a cs

def clauseQ (a : Assignment) : Clause → ℍ[ℤ]
  | [] => toQ false
  | l :: ls => orQ (toQ (evalLit a l)) (clauseQ a ls)

def cnfQ (a : Assignment) : CNF → ℍ[ℤ]
  | [] => toQ true
  | c :: cs => andQ (clauseQ a c) (cnfQ a cs)

theorem clauseQ_eq (a : Assignment) (c : Clause) : clauseQ a c = toQ (evalClause a c) := by
  induction c with
  | nil => rfl
  | cons l ls ih => simp only [clauseQ, evalClause, ih, orQ_toQ]

/-- Exactness: the quaternion value of a CNF is the encoding of its truth value. -/
theorem cnfQ_eq (a : Assignment) (F : CNF) : cnfQ a F = toQ (evalCNF a F) := by
  induction F with
  | nil => rfl
  | cons c cs ih => simp only [cnfQ, evalCNF, clauseQ_eq, ih, andQ_toQ]

/-- Scalar collapse: every value is the image of an integer under the scalar embedding. -/
theorem cnfQ_scalar (a : Assignment) (F : CNF) :
    cnfQ a F = (((if evalCNF a F then 1 else 0 : ℤ)) : ℍ[ℤ]) := by
  rw [cnfQ_eq]; rfl

theorem cnfQ_imaginary_zero (a : Assignment) (F : CNF) :
    (cnfQ a F).imI = 0 ∧ (cnfQ a F).imJ = 0 ∧ (cnfQ a F).imK = 0 := by
  rw [cnfQ_scalar]; cases evalCNF a F <;> simp

/-- The real coordinate reads off the truth value. -/
theorem cnfQ_re_eq_one_iff (a : Assignment) (F : CNF) :
    (cnfQ a F).re = 1 ↔ evalCNF a F = true := by
  rw [cnfQ_scalar]; cases evalCNF a F <;> simp

/-- Satisfiability in terms of the readout is the definition of satisfiability, restated. -/
theorem sat_iff_exists_readout (F : CNF) :
    (∃ a : Assignment, evalCNF a F = true) ↔ ∃ a : Assignment, (cnfQ a F).re = 1 := by
  simp only [cnfQ_re_eq_one_iff]

/-- The only idempotents of the quaternions over an ordered field are `0` and `1`. -/
theorem idempotent_eq_zero_or_one {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (q : ℍ[R]) (h : q * q = q) :
    q = 0 ∨ q = 1 := by
  have h0 : q * (q - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.mp h0 with hq | hq
  · exact Or.inl hq
  · exact Or.inr (sub_eq_zero.mp hq)

/-! ## Part II. Cost relocation -/

abbrev Bits := List Bool
abbrev Language := Bits → Prop

/-- An abstract machine interface: programs, and a run map with a step budget. -/
structure Machine where
  Prog : Type
  run : Prog → Bits → ℕ → Option Bool

def PolyBound (t : ℕ → ℕ) : Prop := ∃ c k : ℕ, ∀ n : ℕ, t n ≤ c * (n + 1) ^ k

/-- Membership in the polynomial-time class of the machine interface `C`. -/
def InP (C : Machine) (L : Language) : Prop :=
  ∃ p : C.Prog, ∃ t : ℕ → ℕ, PolyBound t ∧
    ∀ x : Bits, ∃ b : Bool, C.run p x (t x.length) = some b ∧ (b = true ↔ L x)

/-- `D` is an exact decider (an exact extraction procedure) for `L`. -/
def Exact (L : Language) (D : Bits → Bool) : Prop := ∀ x, D x = true ↔ L x

/-- `D` is computed by a polynomially bounded program of `C`. -/
def Realizes (C : Machine) (D : Bits → Bool) : Prop :=
  ∃ p : C.Prog, ∃ t : ℕ → ℕ, PolyBound t ∧ ∀ x : Bits, C.run p x (t x.length) = some (D x)

/-- Exactness alone is free: every language has an exact decider, classically. -/
theorem exact_exists (L : Language) : ∃ D, Exact L D := by
  classical
  exact ⟨fun x => decide (L x), fun x => by simp⟩

/-- Relocation: membership in `InP` is the same as having a polynomially realised exact decider. -/
theorem inP_iff_realized_exact (C : Machine) (L : Language) :
    InP C L ↔ ∃ D, Exact L D ∧ Realizes C D := by
  constructor
  · rintro ⟨p, t, ht, h⟩
    refine ⟨fun x => (C.run p x (t x.length)).getD false, ?_, p, t, ht, ?_⟩
    · intro x
      obtain ⟨b, hb, hL⟩ := h x
      simp only [hb, Option.getD_some]
      exact hL
    · intro x
      obtain ⟨b, hb, -⟩ := h x
      simp only [hb, Option.getD_some]
  · rintro ⟨D, hD, p, t, ht, hr⟩
    exact ⟨p, t, ht, fun x => ⟨D x, hr x, hD x⟩⟩

/-- For an exact decider, polynomial realisation carries the whole content of membership in `InP`. -/
theorem realizes_iff_inP_of_exact (C : Machine) (L : Language) (D : Bits → Bool) (hD : Exact L D)
    (hunique : ∀ D', Exact L D' → D' = D) : Realizes C D ↔ InP C L := by
  rw [inP_iff_realized_exact]
  constructor
  · intro h; exact ⟨D, hD, h⟩
  · rintro ⟨D', hD', h⟩; rw [← hunique D' hD']; exact h


/-! ## Part III. Quaternion-valued models: correctness versus realisation

A *model* assigns a quaternion to every input; its verdict is read from the real coordinate. Correctness of a
model is a semantic property and is always attainable (`correct_model_exists`, a noncomputable truth model).
Polynomial realisation is an operational property of the machine interface. The equivalence below shows that
the two together are exactly membership in `InP`; the forward direction builds the model from the decision
procedure itself. The `Option`-valued run map needs no extra assumption, because membership in `InP` already
guarantees that the program halts with `some b` on every input within the bound. -/

def Model := Bits → ℍ[ℤ]

/-- The verdict of a model: accept when the real coordinate equals 1. -/
def verdict (M : Model) (x : Bits) : Bool := decide ((M x).re = 1)

def Correct (S : Language) (M : Model) : Prop := ∀ x, verdict M x = true ↔ S x

def PolyRealization (C : Machine) (M : Model) : Prop := Realizes C (verdict M)

lemma verdict_toQ (D : Bits → Bool) : verdict (fun x => toQ (D x)) = D := by
  funext x; unfold verdict; cases h : D x <;> simp [h]

/-- A correct model always exists (classically); it need not be computable. -/
theorem correct_model_exists (S : Language) : ∃ M, Correct S M := by
  obtain ⟨D, hD⟩ := exact_exists S
  exact ⟨fun x => toQ (D x), by rw [Correct, verdict_toQ]; exact hD⟩

/-- `S ∈ InP C` iff some correct model has a polynomial realisation. -/
theorem inP_iff_correct_realized_model (C : Machine) (S : Language) :
    InP C S ↔ ∃ M, Correct S M ∧ PolyRealization C M := by
  rw [inP_iff_realized_exact]
  constructor
  · rintro ⟨D, hD, hr⟩
    refine ⟨fun x => toQ (D x), ?_, ?_⟩
    · rw [Correct, verdict_toQ]; exact hD
    · rw [PolyRealization, verdict_toQ]; exact hr
  · rintro ⟨M, hM, hr⟩
    exact ⟨verdict M, hM, hr⟩

/-- The interface itself fixes no operational semantics: with an oracle run map, every language is in `InP`.
Conclusions about `InP C` bear on the usual class P only once `C` is a standard machine model. -/
noncomputable def oracleMachine (S : Language) : Machine := by
  classical
  exact ⟨Unit, fun _ x _ => some (decide (S x))⟩

theorem inP_oracleMachine (S : Language) : InP (oracleMachine S) S := by
  classical
  refine ⟨(), fun _ => 0, ⟨0, 0, fun n => by simp⟩, fun x => ⟨decide (S x), ?_, by simp⟩⟩
  simp [oracleMachine]

#print axioms cnfQ_eq
#print axioms cnfQ_scalar
#print axioms cnfQ_imaginary_zero
#print axioms sat_iff_exists_readout
#print axioms idempotent_eq_zero_or_one
#print axioms exact_exists
#print axioms inP_iff_realized_exact
#print axioms realizes_iff_inP_of_exact
#print axioms correct_model_exists
#print axioms inP_iff_correct_realized_model
#print axioms inP_oracleMachine

end QuaternionEncoding
