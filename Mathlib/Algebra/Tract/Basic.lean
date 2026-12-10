/-
Copyright (c) 2026 Shiyue Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiyue Li
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Tracts and idylls

This file defines *tracts* and *idylls*, the partial hyperstructures underlying the theory of
matroids over tracts due to Baker and Bowler, and the moduli space of matroids of Baker and
Lorscheid.

## Main definitions

* `Tract G`: a tract structure on an abelian group `G`, given by a *null set* `N ⊆ ℕ[G]`
  subject to the axioms below.
* `Idyll G`: a tract whose null set is moreover closed under addition, i.e. is an ideal
  of the semiring `ℕ[G]`.

## Main statements

* `Tract.inv_eps`: the distinguished element `ε` is its own inverse.
* `Tract.eps_mul_eps`: consequently `ε * ε = 1`.
* `Tract.smul_nullSet`: the null set is *invariant* under multiplication by `G`, not merely
  closed under it. This is the form in which axiom (T2) is usually stated.

## Implementation notes

A tract is a pair `(G, N_G)` where `G` is an abelian group and `N_G` is a subset of the monoid
semiring `ℕ[G]`. Rather than asserting the existence of the distinguished element `ε` with an
`∃!`, we bundle it as a field `eps` together with a uniqueness axiom `eps_unique`. This keeps the
element accessible as data, so that statements about it do not have to go through `Exists.choose`.

Axiom (T2) is stated in the literature as the equality `g • N_G = N_G`. We take the weaker-looking
closure condition `mul_mem` as the field, since that is what one checks in examples, and derive
the equality as `Tract.smul_nullSet`; the two are equivalent because `G` is a group.

Idylls are the central objects of [bakerLorscheid2021]; note that the first version of that paper
called them *pastures*, a name which in later versions denotes a different notion.

## References

* [M. Baker and N. Bowler, *Matroids over partial hyperstructures*][bakerBowler2019]
* [M. Baker and O. Lorscheid, *The moduli space of matroids*][bakerLorscheid2021]

## Tags

tract, idyll, hyperfield, partial hyperstructure, matroid
-/

@[expose] public section

open MonoidAlgebra

variable (G : Type*) [CommGroup G]

/-- A tract structure on an abelian group `G`: a subset `nullSet` of the monoid semiring `ℕ[G]`,
together with a distinguished element `eps`, satisfying the Baker–Bowler axioms. -/
structure Tract where
  /-- The null set, a subset of the semiring `ℕ[G]`. -/
  nullSet : Set ℕ[G]
  /-- The unique element `ε` of `G` such that `1 + ε` is null; it plays the role of `-1`. -/
  eps : G
  /-- The zero of `ℕ[G]` is null. -/
  zero_mem : (0 : ℕ[G]) ∈ nullSet
  /-- The identity of `G` is not null. -/
  one_not_mem : (1 : ℕ[G]) ∉ nullSet
  /-- The null set is closed under multiplication by elements of `G`. -/
  mul_mem : ∀ g : G, ∀ x ∈ nullSet, single g 1 * x ∈ nullSet
  /-- `1 + ε` is null. -/
  one_add_eps_mem : (1 : ℕ[G]) + single eps 1 ∈ nullSet
  /-- `ε` is the only element of `G` with `1 + ε` null. -/
  eps_unique : ∀ x ≠ eps, (1 : ℕ[G]) + single x 1 ∉ nullSet

/-- An idyll is a tract whose null set is an ideal of `ℕ[G]`, i.e. is additionally closed under
addition. These are the central objects of [bakerLorscheid2021]. -/
structure Idyll extends Tract G where
  /-- The null set is closed under addition. -/
  add_mem : ∀ x ∈ toTract.nullSet, ∀ y ∈ toTract.nullSet, x + y ∈ toTract.nullSet

namespace Tract

variable {G} (t : Tract G)

/-- The distinguished element `ε` of a tract is its own inverse. -/
theorem inv_eps : t.eps⁻¹ = t.eps := by
  by_contra h
  refine t.eps_unique _ h ?_
  have key := t.mul_mem t.eps⁻¹ _ t.one_add_eps_mem
  have e : single t.eps⁻¹ 1 * ((1 : ℕ[G]) + single t.eps 1) = 1 + single t.eps⁻¹ 1 := by
    rw [mul_add, mul_one, single_mul_single, inv_mul_cancel, mul_one, ← one_def, add_comm]
  rwa [e] at key

/-- The distinguished element `ε` of a tract squares to `1`. -/
theorem eps_mul_eps : t.eps * t.eps = 1 :=
  calc t.eps * t.eps = t.eps⁻¹ * t.eps := by rw [t.inv_eps]
    _ = 1 := inv_mul_cancel _

/-- Multiplication by `g : G` leaves the null set invariant. This is axiom (T2) in the form
`g • N_G = N_G` in which it is usually stated; the structure field `mul_mem` only asserts the
inclusion `⊆`, which suffices because `G` is a group. -/
theorem smul_nullSet (g : G) : (fun x => single g 1 * x) '' t.nullSet = t.nullSet := by
  apply Set.Subset.antisymm
  · rintro x ⟨y, hy, rfl⟩
    exact t.mul_mem g y hy
  · intro x hx
    refine ⟨single g⁻¹ 1 * x, t.mul_mem g⁻¹ x hx, ?_⟩
    dsimp only
    rw [← mul_assoc, single_mul_single, mul_inv_cancel, mul_one, ← one_def, one_mul]

end Tract
