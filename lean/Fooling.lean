import Mathlib

/-!
# Fooling-family bound for multiplicative zero-test representations (paper Theorem 3.3, symmetric form)

`Φ` is any type of formulas with a binary operation `conj` (syntactic conjunction); nothing about it
is assumed. `A` is a `K`-vector space with a bilinear product (`NonUnitalNonAssocRing` + scalar tower):
no associativity, no unit, no commutativity. `E` is an arbitrary map, multiplicative on `conj`.
A fooling family `F : ι → Φ` has `E (conj (F i) (F i)) ≠ 0` and `E (conj (F j) (F i)) = 0` for `i ≠ j`.
Idempotence is NOT assumed (syntactic representations may record multiplicities).
-/

namespace Fooling

theorem linearIndependent_of_fooling
    {K A ι : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] (e : ι → A)
    (hdiag : ∀ i, e i * e i ≠ 0) (hoff : ∀ i j, i ≠ j → e j * e i = 0) :
    LinearIndependent K e := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have h1 : (∑ j ∈ s, g j • e j) * e i = g i • (e i * e i) := by
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · rw [smul_mul_assoc]
    · intro j _ hji; rw [smul_mul_assoc, hoff i j (Ne.symm hji), smul_zero]
    · intro h; exact absurd hi h
  rw [hsum, zero_mul] at h1
  rcases smul_eq_zero.mp h1.symm with h | h
  · exact h
  · exact absurd h (hdiag i)

theorem card_le_finrank_of_fooling
    {K A Φ ι : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [FiniteDimensional K A] [Fintype ι]
    (conj : Φ → Φ → Φ) (E : Φ → A)
    (hmul : ∀ f g : Φ, E (conj f g) = E f * E g)
    (F : ι → Φ)
    (hdiag : ∀ i, E (conj (F i) (F i)) ≠ 0)
    (hoff : ∀ i j, i ≠ j → E (conj (F j) (F i)) = 0) :
    Fintype.card ι ≤ Module.finrank K A := by
  have hli := linearIndependent_of_fooling (K := K) (fun i => E (F i))
    (fun i => by rw [← hmul]; exact hdiag i)
    (fun i j h => by rw [← hmul]; exact hoff i j h)
  exact hli.fintype_card_le_finrank

end Fooling

#print axioms Fooling.linearIndependent_of_fooling
#print axioms Fooling.card_le_finrank_of_fooling
