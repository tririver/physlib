/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.LinearCombination

/-!
# Inverse powers for a first-order equation with a large parameter

## i. Overview

Consider P y′ + (V + n D)y with forcing n A + B₀ + B₁/n + ⋯.
The leading term is A/D. Each subsequent coefficient absorbs the derivative
and the zeroth-order term from its predecessor. This construction divides
only by D, so P can vanish at the initial point.

## ii. Key results

- `coefficients` constructs the successive terms.
- `residual` gives the exact error in the differential equation at every finite order.
- `tendsto_trial` identifies the leading coefficient.

## iii. Table of contents

- A. Recurrence and partial sums
- B. Cancellation in the differential equation

## iv. References

- Mathlib, `HasDerivAt.div_const` and `HasDerivAt.add`.
-/

open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace TransportAsymptotic

/-!
## A. Recurrence and partial sums
-/

/-- Recursively match the coefficients of n, 1, 1/n, … in the equation. -/
def coefficients (P : ℝ → ℝ) (V D A : ℝ → ℂ) (B : ℕ → ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => fun x => A x / D x
  | k+1 => fun x =>
    let u := coefficients P V D A B k
    (B k x - (P x * deriv u x + V x * u x)) / D x

/-- Approximation through order n⁻ᵏ, retaining k + 1 terms. -/
def trial (u : ℕ → ℝ → ℂ) (n : ℝ) : ℕ → ℝ → ℂ
  | 0 => u 0
  | k+1 => fun x => trial u n k x + u (k+1) x / (n : ℂ)^(k+1)

/-- Forcing matched by a trial through order k. -/
def forcing (A : ℝ → ℂ) (B : ℕ → ℝ → ℂ) (n : ℝ) : ℕ → ℝ → ℂ
  | 0 => fun x => n * A x
  | k+1 => fun x => forcing A B n k x + B k x / (n : ℂ)^k

lemma tendsto_trial (u : ℕ → ℝ → ℂ) (k : ℕ) (x : ℝ) :
    Tendsto (fun n => trial u n k x) atTop (𝓝 (u 0 x)) := by
  induction k with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    have h := ih.add (((tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.pow (k+1)).const_mul
      (u (k+1) x))
    simpa only [trial, ofReal_inv, ofReal_zero, inv_pow, zero_pow (Nat.succ_ne_zero k),
      mul_zero, add_zero, div_eq_mul_inv] using h

/-!
## B. Cancellation in the differential equation
-/

variable {P : ℝ → ℝ} {V D A : ℝ → ℂ} {B u : ℕ → ℝ → ℂ} {x n : ℝ} {k : ℕ}

/-- The coefficient equations can also be checked on a supplied list of profiles. -/
structure Matches (P : ℝ → ℝ) (V D A : ℝ → ℂ) (B u : ℕ → ℝ → ℂ) (k : ℕ) (x : ℝ) : Prop where
  first : D x * u 0 x = A x
  step : ∀ j < k, P x * deriv (u j) x + V x * u j x + D x * u (j+1) x = B j x
  smooth : ∀ j ≤ k, DifferentiableAt ℝ (u j) x

lemma matches_coefficients (hD : D x ≠ 0)
    (h : ∀ j ≤ k, DifferentiableAt ℝ (coefficients P V D A B j) x) :
    Matches P V D A B (coefficients P V D A B) k x := by
  refine ⟨by rw [coefficients, mul_div_cancel₀ _ hD], ?_, h⟩
  intro j _
  rw [coefficients, mul_div_cancel₀ _ hD]
  ring

/-- Only the action of the parameter-independent operator on the final term remains. -/
lemma residual (hn : n ≠ 0) (h : Matches P V D A B u k x) :
    DifferentiableAt ℝ (trial u n k) x ∧
    P x * deriv (trial u n k) x + (V x + n * D x) * trial u n k x =
      forcing A B n k x + (P x * deriv (u k) x + V x * u k x) / (n : ℂ)^k := by
  induction k with
  | zero =>
    refine ⟨h.smooth 0 le_rfl, ?_⟩
    simp only [trial, forcing, ← h.first, pow_zero, div_one]
    ring
  | succ k ih =>
    obtain ⟨d, e⟩ := ih ⟨h.first, fun j hj => h.step j (Nat.lt_succ_of_lt hj),
      fun j hj => h.smooth j (Nat.le_succ_of_le hj)⟩
    have t := d.hasDerivAt.add ((h.smooth (k+1) le_rfl).hasDerivAt.div_const ((n : ℂ)^(k+1)))
    rw [trial, forcing]
    refine ⟨t.differentiableAt, ?_⟩
    erw [t.deriv]
    simp only [← h.step k (Nat.lt_succ_self k)]
    have hn' := ofReal_ne_zero.mpr hn
    rw [pow_succ]
    linear_combination (norm := (field_simp; ring1)) e

/-- The derivative of the finite trial also approaches its leading term. -/
lemma tendsto_deriv_trial (h : ∀ j ≤ k, DifferentiableAt ℝ (u j) x) :
    Tendsto (fun n => deriv (trial u n k) x) atTop (𝓝 (deriv (u 0) x)) := by
  have d (n : ℝ) : HasDerivAt (trial u n k) (trial (fun j => deriv (u j)) n k x) x := by
    induction k with
    | zero => exact (h 0 le_rfl).hasDerivAt
    | succ k ih =>
      exact (ih (fun j hj => h j (Nat.le_succ_of_le hj))).add
        ((h (k+1) le_rfl).hasDerivAt.div_const ((n : ℂ)^(k+1)))
  simp_rw [fun n => (d n).deriv]
  exact tendsto_trial _ _ _

end TransportAsymptotic
