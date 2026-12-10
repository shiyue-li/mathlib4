/-
Copyright (c) 2026 Shiyue Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiyue Li
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Tract.Basic

/-!
# The tropical idyll

This file constructs the *tropical idyll* `tropicalIdyll` over a linearly ordered abelian group
`G`, the idyll associated to the tropical hyperfield. Taking `G = Multiplicative ℝ` recovers the
usual tropical hyperfield `ℝ ∪ {-∞}`.

Hyperaddition on the tropical hyperfield is `a ⊞ b = {max a b}` when `a ≠ b`, and
`a ⊞ a = {c | c ≤ a}`, which contains `0 = -∞`. So a formal sum in `ℕ[G]` is null exactly when
the largest element of its support is attained at least twice, counting multiplicity. That is the
condition `tropicalNullSet` below: every maximal element of the support has coefficient at least
`2`. The zero of `ℕ[G]` satisfies it vacuously.

Note that `ε = 1` here: the tropical hyperfield satisfies `-1 = 1`, since `a ⊞ a ∋ 0`.

Matroids over the tropical idyll are valuated matroids.

## Main definitions

* `tropicalNullSet`: the null set of the tropical hyperfield inside `ℕ[G]`.
* `tropicalIdyll`: the tropical idyll, as an `Idyll G`.
* `tropicalTract`: the tract underlying `tropicalIdyll`.

## References

* [M. Baker and N. Bowler, *Matroids over partial hyperstructures*][bakerBowler2019]
* [M. Baker and O. Lorscheid, *The moduli space of matroids*][bakerLorscheid2021]

## Tags

tropical hyperfield, tropical idyll, tract, idyll, valuated matroid
-/

@[expose] public section

open MonoidAlgebra

variable (G : Type*) [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]

/-- The null set of the tropical hyperfield: a formal sum in `ℕ[G]` is null exactly when every
maximal element of its support has coefficient at least `2`, i.e. the largest term is attained
at least twice. -/
def tropicalNullSet : Set ℕ[G] :=
  {f | ∀ m, f.coeff m ≠ 0 → (∀ x, f.coeff x ≠ 0 → x ≤ m) → 2 ≤ f.coeff m}

variable {G}

omit [CommGroup G] [IsOrderedMonoid G] in
@[simp]
theorem mem_tropicalNullSet {f : ℕ[G]} :
    f ∈ tropicalNullSet G ↔ ∀ m, f.coeff m ≠ 0 → (∀ x, f.coeff x ≠ 0 → x ≤ m) → 2 ≤ f.coeff m :=
  Iff.rfl

omit [IsOrderedMonoid G] in
/-- The coefficients of `1`. -/
private theorem coeff_one_apply (y : G) :
    (1 : ℕ[G]).coeff y = if (1 : G) = y then 1 else 0 := by
  simp [one_def, Finsupp.single_apply]

omit [IsOrderedMonoid G] in
/-- The coefficients of `1 + single x 1`, used to check the axioms about `ε`. -/
private theorem coeff_one_add_single (x y : G) :
    ((1 : ℕ[G]) + single x 1).coeff y =
      (if (1 : G) = y then 1 else 0) + (if x = y then 1 else 0) := by
  simp [one_def, coeff_add, Finsupp.add_apply, Finsupp.single_apply]

variable (G)

/-- The tropical idyll over a linearly ordered abelian group `G`. -/
def tropicalIdyll : Idyll G where
  nullSet := tropicalNullSet G
  eps := 1
  zero_mem := by intro m hm _; simp at hm
  one_not_mem := by
    intro h
    have h1 : (1 : ℕ[G]).coeff 1 = 1 := coeff_one_one
    have hmax : ∀ x, (1 : ℕ[G]).coeff x ≠ 0 → x ≤ (1 : G) := by
      intro x hx
      rw [coeff_one_apply] at hx
      by_cases hone : (1 : G) = x
      · exact le_of_eq hone.symm
      · simp [hone] at hx
    have h2 := h 1 (by rw [h1]; exact one_ne_zero) hmax
    rw [h1] at h2
    omega
  mul_mem := by
    intro g x hx m hm hmax
    rw [coeff_single_mul_apply, one_mul] at hm ⊢
    refine hx (g⁻¹ * m) hm fun y hy => ?_
    have hgy : g * y ≤ m := by
      refine hmax (g * y) ?_
      rw [coeff_single_mul_apply, one_mul, inv_mul_cancel_left]
      exact hy
    calc y = g⁻¹ * (g * y) := (inv_mul_cancel_left g y).symm
      _ ≤ g⁻¹ * m := (mul_le_mul_iff_left g⁻¹).mpr hgy
  one_add_eps_mem := by
    intro m hm _
    rw [coeff_one_add_single] at hm ⊢
    by_cases h : (1 : G) = m
    · simp [h]
    · simp [h] at hm
  eps_unique := by
    intro x hx h
    -- the support of `1 + single x 1` is `{1, x}`, and both coefficients are `1`
    have hcoeff : ∀ y, ((1 : ℕ[G]) + single x 1).coeff y ≠ 0 → y = 1 ∨ y = x := by
      intro y hy
      rw [coeff_one_add_single] at hy
      by_cases h1 : (1 : G) = y
      · exact Or.inl h1.symm
      · by_cases h2 : x = y
        · exact Or.inr h2.symm
        · simp [h1, h2] at hy
    have hone : ((1 : ℕ[G]) + single x 1).coeff 1 = 1 := by
      rw [coeff_one_add_single]; simp [hx]
    have hx' : ((1 : ℕ[G]) + single x 1).coeff x = 1 := by
      rw [coeff_one_add_single]; simp [Ne.symm hx]
    rcases le_total x (1 : G) with hle | hle
    · have := h 1 (by rw [hone]; exact one_ne_zero)
        (fun y hy => by rcases hcoeff y hy with rfl | rfl; exacts [le_refl _, hle])
      omega
    · have := h x (by rw [hx']; exact one_ne_zero)
        (fun y hy => by rcases hcoeff y hy with rfl | rfl; exacts [hle, le_refl _])
      omega
  add_mem := by
    intro f hf g hg m hm hmax
    rw [coeff_add, Finsupp.add_apply] at hm ⊢
    have hf' : ∀ y, f.coeff y ≠ 0 → y ≤ m := fun y hy =>
      hmax y (by rw [coeff_add, Finsupp.add_apply]; omega)
    have hg' : ∀ y, g.coeff y ≠ 0 → y ≤ m := fun y hy =>
      hmax y (by rw [coeff_add, Finsupp.add_apply]; omega)
    rcases Nat.eq_zero_or_pos (f.coeff m) with h0 | hpos
    · have := hg m (by omega) hg'
      omega
    · have := hf m (by omega) hf'
      omega

/-- The tract underlying the tropical idyll. -/
def tropicalTract : Tract G := (tropicalIdyll G).toTract

@[simp] theorem tropicalIdyll_eps : (tropicalIdyll G).eps = 1 := rfl

@[simp] theorem tropicalIdyll_nullSet : (tropicalIdyll G).nullSet = tropicalNullSet G := rfl
