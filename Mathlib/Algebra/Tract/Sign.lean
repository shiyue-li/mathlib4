/-
Copyright (c) 2026 Shiyue Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiyue Li
-/
module

public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Algebra.Tract.Basic

/-!
# The sign idyll

This file constructs the *sign idyll* `signIdyll`, the idyll associated to the sign hyperfield
`𝕊 = {0, 1, -1}`, whose group of units is `ℤˣ = {1, -1}`.

A formal sum `a • 1 + b • (-1)` of `ℕ[ℤˣ]` is null exactly when `0` lies in the hypersum of `a`
copies of `1` and `b` copies of `-1`. Since `1 ⊞ 1 = {1}`, `(-1) ⊞ (-1) = {-1}` and
`1 ⊞ (-1) = {0, 1, -1}`, this happens precisely when `a` and `b` vanish simultaneously. That
condition is `signNullSet` below.

Matroids over the sign idyll are oriented matroids.

## Main definitions

* `signNullSet`: the null set of the sign hyperfield inside `ℕ[ℤˣ]`.
* `signIdyll`: the sign idyll, as an `Idyll ℤˣ`.
* `signTract`: the tract underlying `signIdyll`.

## References

* [M. Baker and N. Bowler, *Matroids over partial hyperstructures*][bakerBowler2019]
* [M. Baker and O. Lorscheid, *The moduli space of matroids*][bakerLorscheid2021]

## Tags

sign hyperfield, sign idyll, tract, idyll, oriented matroid
-/

@[expose] public section

open MonoidAlgebra

private theorem units_inv_self (u : ℤˣ) : u⁻¹ = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-- The null set of the sign hyperfield: a formal sum in `ℕ[ℤˣ]` is null exactly when its
coefficients at `1` and at `-1` vanish simultaneously. -/
def signNullSet : Set ℕ[ℤˣ] := {f | f.coeff 1 = 0 ↔ f.coeff (-1) = 0}

@[simp]
theorem mem_signNullSet {f : ℕ[ℤˣ]} : f ∈ signNullSet ↔ (f.coeff 1 = 0 ↔ f.coeff (-1) = 0) :=
  Iff.rfl

/-- The sign idyll: the idyll associated to the sign hyperfield `𝕊`. -/
def signIdyll : Idyll ℤˣ where
  nullSet := signNullSet
  eps := -1
  zero_mem := by simp
  one_not_mem := by simp [one_def]
  mul_mem := by
    intro g x hx
    simp only [mem_signNullSet] at hx ⊢
    rcases Int.units_eq_one_or g with rfl | rfl <;>
      simp only [coeff_single_mul_apply, units_inv_self, one_mul, mul_one, mul_neg,
        neg_neg] <;>
      tauto
  one_add_eps_mem := by simp [one_def, coeff_add, Finsupp.add_apply]
  eps_unique := by
    intro x hx
    rcases Int.units_eq_one_or x with rfl | rfl
    · simp [one_def, coeff_add, Finsupp.add_apply]
    · exact absurd rfl hx
  add_mem := by
    intro x hx y hy
    simp only [mem_signNullSet, coeff_add, Finsupp.add_apply, Nat.add_eq_zero_iff] at *
    tauto

/-- The tract underlying the sign idyll. -/
def signTract : Tract ℤˣ := signIdyll.toTract

@[simp] theorem signIdyll_eps : signIdyll.eps = -1 := rfl

@[simp] theorem signIdyll_nullSet : signIdyll.nullSet = signNullSet := rfl
