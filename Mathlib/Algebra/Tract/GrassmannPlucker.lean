/-
Copyright (c) 2026 Shiyue Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiyue Li
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Tract.Basic

/-!
# Grassmann–Plücker functions and matroids over tracts

This file defines (strong) Grassmann–Plücker functions with coefficients in a tract, and matroids
over a tract as their classes up to rescaling, following [bakerBowler2019].

A tract `t` on `G` behaves like a "field" `G ∪ {0}` in which one can only test whether a formal
sum vanishes, namely by asking whether it lies in the null set. A Grassmann–Plücker function of
rank `r` on `E` is a nonzero alternating function `φ : E^r → G ∪ {0}` satisfying the
Grassmann–Plücker relations
`∑ₖ εᵏ φ(x₀, …, x̂ₖ, …, x_r) φ(xₖ, y₁, …, y_{r-1}) ∈ N`
for all tuples `x` of length `r + 1` and `y` of length `r - 1`.

## Main definitions

* `Tract.ofWithZero`: the embedding `G ∪ {0} → ℕ[G]` used to test formal sums for nullity.
* `Tract.GrassmannPlucker t E r`: Grassmann–Plücker functions of rank `r` on `E` over `t`.
* `Tract.TractMatroid t E r`: matroids of rank `r` on `E` over `t`, i.e. Grassmann–Plücker
  functions up to rescaling by `G`.

## Implementation notes

We follow the tuple-based definition of [bakerBowler2019] rather than the subset-based one of
[bakerLorscheid2021]: functions on ordered tuples carry their signs in the alternating axiom, so no
ordering of `E` is needed.

The relation pairs a tuple of length `r + 1` with one of length `r - 1`. Since `r - 1` is truncated
subtraction, we quantify over `s` with `s + 1 = r` instead; for `r = 0` there is no such `s`,
matching the fact that there are no `(r - 1)`-subsets.

These are the *strong* matroids of [bakerBowler2019], all of whose Grassmann–Plücker relations are
imposed. By [bakerLorscheid2021], over an idyll these are exactly the matroids of that paper.

## References

* [M. Baker and N. Bowler, *Matroids over partial hyperstructures*][bakerBowler2019]
* [M. Baker and O. Lorscheid, *The moduli space of matroids*][bakerLorscheid2021]

## Tags

tract, idyll, matroid, Grassmann–Plücker function
-/

@[expose] public section

open MonoidAlgebra

variable {G : Type*} [CommGroup G]

namespace Tract

/-- The embedding of `G ∪ {0}` into `ℕ[G]`, sending `0` to `0` and `g` to `g`. A formal sum of
elements of `G ∪ {0}` is null when the sum of their images lies in the null set. -/
noncomputable def ofWithZero : WithZero G →*₀ ℕ[G] := WithZero.lift' (MonoidAlgebra.of ℕ G)

@[simp]
theorem ofWithZero_coe (g : G) : ofWithZero (g : WithZero G) = single g 1 := by
  simp [ofWithZero]

variable (t : Tract G) (E : Type*) (r : ℕ)

/-- A (strong) Grassmann–Plücker function of rank `r` on `E` with coefficients in the tract `t`:
a nonzero alternating function `E^r → G ∪ {0}` all of whose Grassmann–Plücker sums are null. -/
structure GrassmannPlucker where
  /-- The underlying function on `r`-tuples. -/
  toFun : (Fin r → E) → WithZero G
  /-- (GP1) The function is not identically zero. -/
  exists_ne_zero : ∃ x, toFun x ≠ 0
  /-- (GP2) Swapping two entries multiplies the value by `ε`. -/
  map_swap : ∀ (x : Fin r → E) {i j : Fin r}, i ≠ j →
    toFun (x ∘ Equiv.swap i j) = t.eps * toFun x
  /-- (GP2) The function vanishes on tuples with a repeated entry. -/
  eq_zero_of_eq : ∀ (x : Fin r → E) {i j : Fin r}, i ≠ j → x i = x j → toFun x = 0
  /-- (GP3) The Grassmann–Plücker relations: for `x` of length `r + 1` and `y` of length
  `r - 1 = s`, the sum `∑ₖ εᵏ φ(x without xₖ) φ(xₖ, y)` is null. -/
  plucker : ∀ {s : ℕ} (hs : s + 1 = r) (x : Fin (r + 1) → E) (y : Fin s → E),
    ∑ k : Fin (r + 1), ofWithZero (((t.eps ^ (k : ℕ) : G) : WithZero G) *
      toFun (x ∘ k.succAbove) * toFun ((Fin.cons (x k) y : Fin (s + 1) → E) ∘ Fin.cast hs.symm))
      ∈ t.nullSet

namespace GrassmannPlucker

variable {t E r}

instance : FunLike (t.GrassmannPlucker E r) (Fin r → E) (WithZero G) where
  coe := toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[ext]
theorem ext {φ ψ : t.GrassmannPlucker E r} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext _ _ h

@[simp] theorem toFun_eq_coe (φ : t.GrassmannPlucker E r) : φ.toFun = ⇑φ := rfl

/-- Rescaling a Grassmann–Plücker function by `g : G` gives another one. Each Grassmann–Plücker
sum is rescaled by `g * g`, so stays null. -/
instance : SMul G (t.GrassmannPlucker E r) where
  smul g φ :=
    { toFun := fun x => (g : WithZero G) * φ x
      exists_ne_zero := by
        obtain ⟨x, hx⟩ := φ.exists_ne_zero
        exact ⟨x, mul_ne_zero WithZero.coe_ne_zero hx⟩
      map_swap := by
        intro x i j hij
        simp only [← toFun_eq_coe, φ.map_swap x hij]
        exact mul_left_comm _ _ _
      eq_zero_of_eq := by
        intro x i j hij hx
        simp [← toFun_eq_coe, φ.eq_zero_of_eq x hij hx]
      plucker := by
        intro s hs x y
        have h := t.mul_mem (g * g) _ (φ.plucker hs x y)
        rw [Finset.mul_sum] at h
        convert h using 2 with k
        rw [← ofWithZero_coe, ← map_mul]
        congr 1
        simp only [← toFun_eq_coe, WithZero.coe_mul]
        ac_rfl }

@[simp]
theorem smul_apply (g : G) (φ : t.GrassmannPlucker E r) (x : Fin r → E) :
    (g • φ) x = g * φ x := rfl

/-- A Grassmann–Plücker function vanishes on non-injective tuples, so it is nonzero only on
injective ones. -/
theorem injective_of_ne_zero (φ : t.GrassmannPlucker E r) {x : Fin r → E} (hx : φ x ≠ 0) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  exact hx (φ.eq_zero_of_eq x hne hij)

instance : MulAction G (t.GrassmannPlucker E r) where
  one_smul φ := by ext; simp
  mul_smul g h φ := by ext; simp [mul_assoc]

section Examples

variable (t E)

/-- The Grassmann–Plücker function of rank `0`, whose class is the unique matroid of rank `0`.
There are no Grassmann–Plücker relations in rank `0`. -/
def rankZero : t.GrassmannPlucker E 0 where
  toFun _ := 1
  exists_ne_zero := ⟨Fin.elim0, one_ne_zero⟩
  map_swap := by intro x i; exact i.elim0
  eq_zero_of_eq := by intro x i; exact i.elim0
  plucker := by intro s hs; omega

/-- `(1 + ε) c` is null for every `c ∈ G ∪ {0}`. This is the Grassmann–Plücker relation in
rank `1`. -/
theorem ofWithZero_add_eps_mul_mem (c : WithZero G) :
    ofWithZero c + ofWithZero ((t.eps : WithZero G) * c) ∈ t.nullSet := by
  induction c using WithZero.recZeroCoe with
  | zero => simpa using t.zero_mem
  | coe g =>
    convert t.mul_mem g _ t.one_add_eps_mem using 1
    rw [← WithZero.coe_mul, ofWithZero_coe, ofWithZero_coe, mul_add, mul_one, single_mul_single,
      mul_one, mul_comm g]

variable {t E}

/-- Every nonzero function `E → G ∪ {0}` is a Grassmann–Plücker function of rank `1`: its
Grassmann–Plücker sums are `(1 + ε) φ(x₀) φ(x₁)`, which are null. -/
def ofRankOne (f : E → WithZero G) (hf : ∃ e, f e ≠ 0) : t.GrassmannPlucker E 1 where
  toFun v := f (v 0)
  exists_ne_zero := by
    obtain ⟨e, he⟩ := hf
    exact ⟨fun _ => e, he⟩
  map_swap := by intro x i j hij; exact absurd (Subsingleton.elim i j) hij
  eq_zero_of_eq := by intro x i j hij; exact absurd (Subsingleton.elim i j) hij
  plucker := by
    intro s hs x y
    obtain rfl : s = 0 := by omega
    rw [Fin.sum_univ_two]
    convert ofWithZero_add_eps_mul_mem t (f (x 0) * f (x 1)) using 2
    · simpa using mul_comm (ofWithZero (f (x 1))) (ofWithZero (f (x 0)))
    · simp [mul_assoc]

end Examples

end GrassmannPlucker

/-- A matroid of rank `r` on `E` over the tract `t`: a Grassmann–Plücker function up to rescaling
by `G`. -/
def TractMatroid : Type _ := MulAction.orbitRel.Quotient G (t.GrassmannPlucker E r)

end Tract
