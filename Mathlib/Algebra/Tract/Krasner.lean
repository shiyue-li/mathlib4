/-
Copyright (c) 2026 Shiyue Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiyue Li
-/
module

public import Mathlib.Algebra.Tract.Basic

/-!
# The Krasner idyll

This file constructs the *Krasner idyll* `krasnerIdyll`, the idyll associated to the Krasner
hyperfield `𝕂 = {0, 1}`. Its group of units is trivial, so we take `G = PUnit`.

Hyperaddition on `𝕂` is `0 ⊞ 0 = {0}`, `0 ⊞ 1 = {1}` and `1 ⊞ 1 = {0, 1}`. A formal sum in
`ℕ[PUnit]` is just a natural number `a`, the number of copies of `1`, and `0` lies in the hypersum
of `a` copies of `1` exactly when `a = 0` or `a ≥ 2`. Equivalently `a ≠ 1`, which is
`krasnerNullSet` below. As a tract this is `({1}, ℕ ∖ {1})`, as in [bakerLorscheid2021].

The Krasner hyperfield is terminal among hyperfields and among tracts, and matroids over the
Krasner idyll are ordinary matroids.

## Main definitions

* `krasnerNullSet`: the null set of the Krasner hyperfield inside `ℕ[PUnit]`.
* `krasnerIdyll`: the Krasner idyll, as an `Idyll PUnit`.
* `krasnerTract`: the tract underlying `krasnerIdyll`.

## References

* [M. Baker and N. Bowler, *Matroids over partial hyperstructures*][bakerBowler2019]
* [M. Baker and O. Lorscheid, *The moduli space of matroids*][bakerLorscheid2021]

## Tags

Krasner hyperfield, Krasner idyll, tract, idyll, matroid
-/

@[expose] public section

open MonoidAlgebra

/-- The null set of the Krasner hyperfield: a formal sum in `ℕ[PUnit]` is null exactly when its
coefficient is not `1`. -/
def krasnerNullSet : Set ℕ[PUnit] := {f | f.coeff 1 ≠ 1}

@[simp]
theorem mem_krasnerNullSet {f : ℕ[PUnit]} : f ∈ krasnerNullSet ↔ f.coeff 1 ≠ 1 := Iff.rfl

/-- The Krasner idyll: the idyll associated to the Krasner hyperfield `𝕂`. -/
def krasnerIdyll : Idyll PUnit where
  nullSet := krasnerNullSet
  eps := 1
  zero_mem := by simp
  one_not_mem := fun h => h coeff_one_one
  mul_mem := by
    intro g x hx
    obtain rfl : g = 1 := PUnit.ext g 1
    rwa [← one_def, one_mul]
  one_add_eps_mem := by simp [one_def, coeff_add, Finsupp.add_apply]
  eps_unique := by
    intro x hx
    exact absurd (PUnit.ext x 1) hx
  add_mem := by
    intro x hx y hy
    simp only [mem_krasnerNullSet, coeff_add, Finsupp.add_apply] at *
    omega

/-- The tract underlying the Krasner idyll. -/
def krasnerTract : Tract PUnit := krasnerIdyll.toTract

@[simp] theorem krasnerIdyll_eps : krasnerIdyll.eps = 1 := rfl

@[simp] theorem krasnerIdyll_nullSet : krasnerIdyll.nullSet = krasnerNullSet := rfl
