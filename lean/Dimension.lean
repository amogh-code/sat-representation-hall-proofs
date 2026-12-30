import Mathlib

/-!
# Dimension lower bound for multiplicative representations of Boolean functions

`BF n` is the type of Boolean functions on `n` variables, `f ⊓ g` is pointwise
conjunction, `atom a` is the indicator of the single assignment `a`.
-/

namespace AlgObstruction

abbrev BF (n : ℕ) := (Fin n → Bool) → Bool

def conj {n : ℕ} (f g : BF n) : BF n := fun x => f x && g x
def bot (n : ℕ) : BF n := fun _ => false
def atom {n : ℕ} (a : Fin n → Bool) : BF n := fun x => decide (x = a)

lemma conj_atom_self {n : ℕ} (a : Fin n → Bool) : conj (atom a) (atom a) = atom a := by
  funext x; simp [conj, atom]

lemma conj_atom_ne {n : ℕ} {a b : Fin n → Bool} (h : a ≠ b) :
    conj (atom a) (atom b) = bot n := by
  funext x; simp only [conj, atom, bot]
  by_cases hx : x = a
  · subst hx; simp [h]
  · simp [hx]

lemma conj_atom_bot {n : ℕ} (a : Fin n → Bool) : conj (atom a) (bot n) = bot n := by
  funext x; simp [conj, bot]

lemma conj_bot_atom {n : ℕ} (a : Fin n → Bool) : conj (bot n) (atom a) = bot n := by
  funext x; simp [conj, bot]

lemma conj_bot_bot (n : ℕ) : conj (bot n) (bot n) = bot n := by
  funext x; simp [conj, bot]

/-- Core lemma: a family of nonzero, pairwise orthogonal idempotents in a
`K`-algebra is linearly independent. Neither associativity, a unit, nor
commutativity is used: only distributivity and `(c • x) * y = c • (x * y)`. -/
theorem orthogonal_idempotents_linearIndependent
    {K A ι : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] (e : ι → A) (hidem : ∀ i, e i * e i = e i)
    (horth : ∀ i j, i ≠ j → e j * e i = 0) (hne : ∀ i, e i ≠ 0) :
    LinearIndependent K e := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have h1 : (∑ j ∈ s, g j • e j) * e i = g i • e i := by
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, hidem]
    · intro j _ hji; rw [smul_mul_assoc, horth i j (Ne.symm hji), smul_zero]
    · intro h; exact absurd hi h
  rw [hsum, zero_mul] at h1
  rcases smul_eq_zero.mp h1.symm with h | h
  · exact h
  · exact absurd h (hne i)

/-- **Theorem (general readout form).** Let `A` be a finite-dimensional
`K`-algebra, not necessarily associative, unital or commutative; `E` need not
be linear. Let `E : BF n → A` be multiplicative on the
conjunctions of atoms and `⊥`, and assume `E (atom a) ≠ E ⊥` for every
assignment `a` (any exact SAT readout from `E` forces this, since `atom a`
is satisfiable and `⊥` is not). Then `2^n ≤ dim_K A`. -/
theorem two_pow_le_finrank
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [FiniteDimensional K A]
    (n : ℕ) (E : BF n → A)
    (hmul : ∀ f g : BF n, E (conj f g) = E f * E g)
    (hsep : ∀ a, E (atom a) ≠ E (bot n)) :
    2 ^ n ≤ Module.finrank K A := by
  classical
  set z := E (bot n)
  let f : (Fin n → Bool) → A := fun a => E (atom a) - z
  have hz : z * z = z := by rw [← hmul, conj_bot_bot]
  have hez : ∀ a, E (atom a) * z = z := fun a => by rw [← hmul, conj_atom_bot]
  have hze : ∀ a, z * E (atom a) = z := fun a => by rw [← hmul, conj_bot_atom]
  have hidem : ∀ a, f a * f a = f a := by
    intro a
    have he : E (atom a) * E (atom a) = E (atom a) := by rw [← hmul, conj_atom_self]
    simp only [f, sub_mul, mul_sub, he, hez, hze, hz]; abel
  have horth : ∀ a b, a ≠ b → f b * f a = 0 := by
    intro a b hab
    have he : E (atom b) * E (atom a) = z := by rw [← hmul, conj_atom_ne (Ne.symm hab)]
    simp only [f, sub_mul, mul_sub, he, hez, hze, hz]; abel
  have hne : ∀ a, f a ≠ 0 := fun a h => hsep a (sub_eq_zero.mp h)
  have hli := orthogonal_idempotents_linearIndependent (K := K) f hidem horth hne
  have := hli.fintype_card_le_finrank
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this

/-- **Corollary (zero-test form, the statement in the paper plan).** If
`E (f ⊓ g) = E f * E g` and `E f = 0 ↔ f = ⊥`, then `2^n ≤ dim_K A`. -/
theorem two_pow_le_finrank_zero_test
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [FiniteDimensional K A]
    (n : ℕ) (E : BF n → A)
    (hmul : ∀ f g : BF n, E (conj f g) = E f * E g)
    (hzero : ∀ f, E f = 0 ↔ f = bot n) :
    2 ^ n ≤ Module.finrank K A := by
  apply two_pow_le_finrank n E hmul
  intro a h
  have hb : E (bot n) = 0 := (hzero _).mpr rfl
  have : atom a = bot n := (hzero _).mp (h.trans hb)
  have := congrFun this a
  simp [atom, bot] at this

/-- **Tightness.** The diagonal algebra `(Fin n → Bool) → K` with
`E f = indicator of f` meets every hypothesis and has dimension exactly `2^n`. -/
def diagE (K : Type*) [Field K] (n : ℕ) : BF n → ((Fin n → Bool) → K) :=
  fun f x => if f x then 1 else 0

theorem diagE_mul (K : Type*) [Field K] (n : ℕ) (f g : BF n) :
    diagE K n (conj f g) = diagE K n f * diagE K n g := by
  funext x
  show (if (f x && g x) = true then (1:K) else 0) =
    (if f x = true then (1:K) else 0) * (if g x = true then (1:K) else 0)
  rcases Bool.eq_false_or_eq_true (f x) with hf | hf <;>
    rcases Bool.eq_false_or_eq_true (g x) with hg | hg <;> simp [hf, hg]

theorem diagE_zero (K : Type*) [Field K] (n : ℕ) (f : BF n) :
    diagE K n f = 0 ↔ f = bot n := by
  constructor
  · intro h; funext x
    have := congrFun h x
    simp only [diagE, Pi.zero_apply] at this
    cases hf : f x <;> simp_all [bot]
  · rintro rfl; funext x; simp [diagE, bot]

theorem diag_finrank (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K ((Fin n → Bool) → K) = 2 ^ n := by
  simp [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_bool]

end AlgObstruction

#print axioms AlgObstruction.two_pow_le_finrank
#print axioms AlgObstruction.two_pow_le_finrank_zero_test
#print axioms AlgObstruction.diag_finrank
