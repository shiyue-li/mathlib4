/-
Copyright (c) 2026 Shiyue Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiyue Li
-/
module

public import Mathlib.Algebra.Tract.GrassmannPlucker
public import Mathlib.Algebra.Tract.Krasner
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Matroids over the Krasner idyll are matroids

A Grassmann–Plücker function `φ` over the Krasner idyll `𝕂 = {0, 1}` takes values in `{0, 1}`,
and over `𝕂` a formal sum is null exactly when it does not have exactly one nonzero term. So the
Grassmann–Plücker relations say: a sum `∑ₖ φ(x without xₖ) φ(xₖ, y)` never has exactly one
nonzero term. This is the basis exchange axiom, and the sets `range x` with `φ x ≠ 0` are the
bases of a matroid of rank `r`.

## Main definitions

* `Tract.GrassmannPlucker.IsKrasnerBase φ`: the images of the tuples on which `φ` is nonzero.
* `Tract.GrassmannPlucker.toMatroid φ`: the matroid with these bases.

## Main statements

* `sum_ofWithZero_mem_krasnerNullSet_iff`: over `𝕂`, a sum of elements of `{0, 1}` is null if and
  only if the number of nonzero terms is not `1`.
* `Tract.GrassmannPlucker.isKrasnerBase_exchange`: the bases satisfy the exchange axiom.

## References

* [M. Baker and N. Bowler, *Matroids over partial hyperstructures*][bakerBowler2019]
* [M. Baker and O. Lorscheid, *The moduli space of matroids*][bakerLorscheid2021]

## Tags

Krasner hyperfield, matroid, Grassmann–Plücker function, basis exchange
-/

@[expose] public section

open MonoidAlgebra Tract

universe u

/-- The coefficient of an element of `{0, 1} = G ∪ {0}` embedded in `ℕ[PUnit]`. -/
theorem coeff_ofWithZero_one (c : WithZero PUnit.{u + 1}) :
    (ofWithZero c).coeff 1 = if c ≠ 0 then 1 else 0 := by
  induction c using WithZero.recZeroCoe with
  | zero => simp
  | coe g => simp [PUnit.ext g 1]

/-- Over the Krasner idyll, a sum of elements of `{0, 1}` is null if and only if the number of
nonzero terms is not `1`. -/
theorem sum_ofWithZero_mem_krasnerNullSet_iff {ι : Type*} (s : Finset ι)
    (f : ι → WithZero PUnit.{u + 1}) :
    ∑ k ∈ s, ofWithZero (f k) ∈ krasnerNullSet.{u} ↔ (s.filter fun k => f k ≠ 0).card ≠ 1 := by
  rw [mem_krasnerNullSet, coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_ofWithZero_one]
  rw [← Finset.card_filter]

/-- If a null sum over `𝕂` has a nonzero term, it has a second one. -/
theorem exists_ne_of_sum_mem_krasnerNullSet {ι : Type*} {s : Finset ι}
    {f : ι → WithZero PUnit.{u + 1}} (h : ∑ k ∈ s, ofWithZero (f k) ∈ krasnerNullSet.{u})
    {k₀ : ι} (hk₀ : k₀ ∈ s) (hf : f k₀ ≠ 0) : ∃ k ∈ s, k ≠ k₀ ∧ f k ≠ 0 := by
  rw [sum_ofWithZero_mem_krasnerNullSet_iff] at h
  by_contra! hno
  apply h
  rw [Finset.card_eq_one]
  refine ⟨k₀, Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [hk₀, hf], fun k hk => ?_⟩⟩
  rw [Finset.mem_filter] at hk
  by_contra hne
  exact hk.2 (hno k hk.1 hne)

namespace Tract.GrassmannPlucker

variable {E : Type*} {r : ℕ} (φ : krasnerTract.{u}.GrassmannPlucker E r)

/-- Over `𝕂` we have `ε = 1`, so swapping two entries does not change the value. -/
theorem krasner_map_swap (x : Fin r → E) (i j : Fin r) : φ (x ∘ Equiv.swap i j) = φ x := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rw [← toFun_eq_coe, φ.map_swap x hij]
    exact one_mul _

/-- The bases of the matroid of a Grassmann–Plücker function `φ` over `𝕂`: the images of the
tuples on which `φ` is nonzero. -/
def IsKrasnerBase (B : Set E) : Prop := ∃ x : Fin r → E, Set.range x = B ∧ φ x ≠ 0

/-- Any entry of a tuple on which `φ` is nonzero can be moved to the front without changing the
image or the value of `φ`. -/
theorem exists_head_eq {s : ℕ} (φ : krasnerTract.{u}.GrassmannPlucker E (s + 1))
    {x : Fin (s + 1) → E} (hx : φ x ≠ 0) (i : Fin (s + 1)) :
    ∃ y : Fin (s + 1) → E, y 0 = x i ∧ Set.range y = Set.range x ∧ φ y ≠ 0 :=
  ⟨x ∘ Equiv.swap 0 i, by simp, EquivLike.range_comp _ _, by rwa [krasner_map_swap]⟩

/-- The tail of an injective tuple has image the image of the tuple minus its head. -/
theorem range_comp_succ {s : ℕ} {y : Fin (s + 1) → E} (hy : Function.Injective y) :
    Set.range (y ∘ Fin.succ) = Set.range y \ {y 0} := by
  ext z
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨⟨_, rfl⟩, fun h => Fin.succ_ne_zero m (hy h)⟩
  · rintro ⟨⟨m, rfl⟩, hm⟩
    obtain ⟨m', rfl⟩ := Fin.exists_succ_eq.2 (fun h => hm (h ▸ rfl))
    exact ⟨m', rfl⟩

/-- **Basis exchange** for Grassmann–Plücker functions over `𝕂`. Given bases `B₁ ∋ e` and `B₂ ∌ e`,
write `B₁ = {e} ∪ J`. In the Grassmann–Plücker relation for `(e, B₂)` and `J`, the term for `e`
is `φ(B₂) φ(B₁) ≠ 0`. A null sum over `𝕂` cannot have exactly one nonzero term, so some
`f ∈ B₂` also gives a nonzero term, and in particular `{f} ∪ J` is a basis. -/
theorem isKrasnerBase_exchange : Matroid.ExchangeProperty φ.IsKrasnerBase := by
  rintro _ _ ⟨x₁, rfl, h₁⟩ ⟨x₂, rfl, h₂⟩ e ⟨⟨i, rfl⟩, he⟩
  -- the rank is positive, since `x₁` has an entry
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := Nat.exists_eq_add_one_of_ne_zero (Fin.pos i).ne'
  -- move the entry to be exchanged to the front: `x₁ ~ y = (x₁ i, J)`
  obtain ⟨y, hy0, hyr, hy⟩ := exists_head_eq φ h₁ i
  have hyinj := φ.injective_of_ne_zero hy
  have hJ : Set.range (y ∘ Fin.succ) = Set.range x₁ \ {x₁ i} := by
    rw [range_comp_succ hyinj, hyr, hy0]
  have hcons : (Fin.cons (x₁ i) (y ∘ Fin.succ) : Fin (s + 1) → E) = y := by
    rw [← hy0]; exact Fin.cons_self_tail y
  -- the Grassmann–Plücker relation for `(x₁ i, x₂)` and `J`
  have hP := φ.plucker (s := s) rfl (Fin.cons (x₁ i) x₂) (y ∘ Fin.succ)
  obtain ⟨k, -, hk0, hk⟩ := exists_ne_of_sum_mem_krasnerNullSet hP (Finset.mem_univ 0) (by
    simpa [Fin.succAbove_zero, hcons] using mul_ne_zero h₂ hy)
  -- the second nonzero term is indexed by some `f = x₂ j`
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hk0
  have hf : φ (Fin.cons (x₂ j) (y ∘ Fin.succ)) ≠ 0 := by
    simpa using right_ne_zero_of_mul hk
  refine ⟨x₂ j, ⟨⟨j, rfl⟩, ?_⟩, ⟨_, ?_, hf⟩⟩
  · -- `f ∉ B₁`: it is not `x₁ i`, which is not in `B₂`, and not in `J`, by injectivity
    rw [← hyr]
    rintro ⟨m, hm⟩
    induction m using Fin.cases with
    | zero => exact he ⟨j, by rw [← hm, hy0]⟩
    | succ m =>
      have := φ.injective_of_ne_zero hf (a₁ := 0) (a₂ := m.succ) (by simpa using hm.symm)
      exact Fin.succ_ne_zero m this.symm
  · rw [Fin.range_cons, hJ]

/-- The matroid of a Grassmann–Plücker function `φ` over `𝕂`, on the ground set `univ`: its bases
are the images of the tuples on which `φ` is nonzero. -/
def toMatroid : Matroid E :=
  Matroid.ofExistsFiniteIsBase Set.univ φ.IsKrasnerBase
    (by obtain ⟨x, hx⟩ := φ.exists_ne_zero; exact ⟨_, ⟨x, rfl, hx⟩, Set.finite_range x⟩)
    φ.isKrasnerBase_exchange (fun _ _ => Set.subset_univ _)

@[simp] theorem toMatroid_E : φ.toMatroid.E = Set.univ := rfl

@[simp] theorem toMatroid_isBase {B : Set E} : φ.toMatroid.IsBase B ↔ φ.IsKrasnerBase B := by
  simp [toMatroid]

variable {φ} in
/-- Every basis of the matroid of `φ` has `r` elements. -/
theorem IsKrasnerBase.encard {B : Set E} (hB : φ.IsKrasnerBase B) : B.encard = r := by
  obtain ⟨x, rfl, hx⟩ := hB
  rw [← Set.image_univ, (φ.injective_of_ne_zero hx).encard_image]
  simp

/-- The matroid of a Grassmann–Plücker function of rank `r` over `𝕂` has rank `r`. -/
theorem toMatroid_eRank : φ.toMatroid.eRank = r := by
  obtain ⟨x, hx⟩ := φ.exists_ne_zero
  have hB : φ.IsKrasnerBase (Set.range x) := ⟨x, rfl, hx⟩
  rw [← ((toMatroid_isBase φ).2 hB).encard_eq_eRank, hB.encard]

end Tract.GrassmannPlucker

namespace Tract.TractMatroid

variable {E : Type*} {r : ℕ}

/-- The ordinary matroid underlying a matroid over `𝕂`. Rescaling by the trivial group `PUnit`
does nothing, so this is well defined. -/
def toMatroid : krasnerTract.{u}.TractMatroid E r → Matroid E :=
  Quotient.lift GrassmannPlucker.toMatroid (by
    rintro a b ⟨g, rfl⟩
    congr 1
    ext x
    exact one_mul (b x))

end Tract.TractMatroid
