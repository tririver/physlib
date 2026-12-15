/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.TransportAsymptoticSeries
public import PhyslibAlpha.Mathematics.Analysis.TransportLimit

/-!
# Error estimates for complex transport at large parameter

## i. Overview

A uniform residual on [r,a] determines the error at a if P(r) = 0,
P ≥ 0 and the real part of the potential is bounded below by c > 0.
At points where P(a) > 0 the equation recovers the derivative error,
at a cost proportional to the size of the potential. The estimates allow
the source and response to arise as limits of differentiable solutions.

## ii. Key results

- `error` and `derivative_error` give explicit bounds for a single trial.
- `tendsto_normalized` permits a parameter-dependent normalization.
- `tendsto_derivative` controls the derivative without differentiating a limit.
- `series_error` applies the estimates to any finite matched expansion.

## iii. Table of contents

- A. Error at the evaluation point
- B. Large-parameter limits
- C. Inverse power expansions

## iv. References

- `TransportLimit.Closure.bound`, comparison for a uniform limit of sources.
-/

open Complex Filter Set TransportLimit
open scoped Topology
@[expose] public noncomputable section
namespace TransportAsymptotic

/-!
## A. Error at the evaluation point
-/

variable {P : ℝ → ℝ} {V F f : ℝ → ℂ} {r a c K : ℝ} {X Y : ℂ}

/-- Uniform residual control, valid also at the degenerate endpoint. -/
lemma error (hr : Regular P V r a c) (h : Closure P V r a F X)
    (df : ∀ x ∈ Icc r a, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ Icc r a, ‖F x - operator P V f x‖ ≤ K) :
    ‖X - f a‖ ≤ K / c :=
  (le_div_iff₀' hr.pos).mpr (h.bound (Closure.exact _ _ df) hr hb)

/-- The extra factor c + ‖V(a)‖ can cost a power of the large parameter. -/
lemma derivative_error (hr : Regular P V r a c) (hp : 0 < P a) (h : Closure P V r a F X)
    (hy : P a * Y + V a * X = F a)
    (df : ∀ x ∈ Icc r a, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ Icc r a, ‖F x - operator P V f x‖ ≤ K) :
    ‖Y - deriv f a‖ ≤ (c + ‖V a‖) * K / (P a * c) := by
  have t : (P a : ℂ) * (Y - deriv f a) =
      F a - operator P V f a - V a * (X - f a) := by
    rw [← hy, operator, TransportEstimate.applyOp]
    ring
  have h₁ := (norm_sub_le (F a - operator P V f a) (V a * (X - f a))).trans
    (add_le_add (hb a (right_mem_Icc.mpr hr.le)) (show ‖V a * (X - f a)‖ ≤ ‖V a‖ * (K / c) by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (error hr h df hb) (norm_nonneg _)))
  rw [← t, norm_mul, norm_real, Real.norm_of_nonneg hp.le] at h₁
  apply (le_div_iff₀' hp).mpr at h₁
  exact h₁.trans_eq (by have hc := hr.pos; field_simp)

/-!
## B. Large-parameter limits
-/

variable {W G g : ℝ → ℝ → ℂ} {U Z b : ℝ → ℂ} {E : ℝ → ℝ} {L : ℂ}

/-- Comparison after division by a possibly small nonzero amplitude b.
The trial needs to approximate the normalized response only at the evaluation point. -/
lemma tendsto_normalized (he : Tendsto E atTop (𝓝 0))
    (ht : Tendsto (fun n => g n a / b n) atTop (𝓝 L))
    (h : ∀ᶠ n in atTop, b n ≠ 0 ∧ Regular P (W n) r a c ∧ Closure P (W n) r a (G n) (U n) ∧
      ∀ x ∈ Icc r a, DifferentiableAt ℝ (g n) x ∧
        ‖G n x - operator P (W n) (g n) x‖ ≤ ‖b n‖ * E n) :
    Tendsto (fun n => U n / b n) atTop (𝓝 L) := by
  have t : Tendsto (fun n => U n / b n - g n a / b n) atTop (𝓝 0) := by
    have e := he.div_const c
    rw [zero_div] at e
    apply squeeze_zero_norm' _ e
    filter_upwards [h] with n hn
    obtain ⟨nb, hr, hu, hg⟩ := hn
    have hb := norm_pos_iff.mpr nb
    rw [← sub_div, norm_div, div_le_iff₀ hb]
    exact (error hr hu (fun x hx => (hg x hx).1) (fun x hx => (hg x hx).2)).trans_eq (by ring)
  simpa only [zero_add, sub_add_cancel] using t.add ht

/-- The derivative converges if the residual times the potential scale vanishes. -/
lemma tendsto_derivative (hp : 0 < P a)
    (he : Tendsto (fun n => (c + ‖W n a‖) * E n) atTop (𝓝 0))
    (ht : Tendsto (fun n => deriv (g n) a) atTop (𝓝 L))
    (h : ∀ᶠ n in atTop, Regular P (W n) r a c ∧ Closure P (W n) r a (G n) (U n) ∧
      P a * Z n + W n a * U n = G n a ∧ ∀ x ∈ Icc r a, DifferentiableAt ℝ (g n) x ∧
        ‖G n x - operator P (W n) (g n) x‖ ≤ E n) :
    Tendsto Z atTop (𝓝 L) := by
  have t : Tendsto (fun n => Z n - deriv (g n) a) atTop (𝓝 0) := by
    have e := he.div_const (P a * c)
    rw [zero_div] at e
    apply squeeze_zero_norm' _ e
    filter_upwards [h] with n hn
    obtain ⟨hr, hu, hz, hg⟩ := hn
    exact derivative_error hr hp hu hz (fun x hx => (hg x hx).1) (fun x hx => (hg x hx).2)
  simpa only [zero_add, sub_add_cancel] using t.add ht

/-!
## C. Inverse power expansions
-/

variable {D A : ℝ → ℂ} {B u : ℕ → ℝ → ℂ} {k : ℕ} {n R : ℝ}

/-- A source remainder R and a last-coefficient bound K give a uniform residual. -/
lemma series_residual (hn : 0 < n) {x : ℝ} (hm : Matches P V D A B u k x)
    (hs : ‖F x - forcing A B n k x‖ ≤ R) (hk : ‖operator P V (u k) x‖ ≤ K) :
    DifferentiableAt ℝ (trial u n k) x ∧
    ‖F x - operator P (fun y => V y + n * D y) (trial u n k) x‖ ≤ R + K / n^k := by
  obtain ⟨d, h⟩ := residual hn.ne' hm
  refine ⟨d, ?_⟩
  simp only [operator, TransportEstimate.applyOp, h, ← sub_sub]
  apply (norm_sub_le _ _).trans (add_le_add hs ?_)
  rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg hn.le]
  exact div_le_div_of_nonneg_right hk (by positivity)

/-- Error through order k, allowing an independently estimated source remainder R. -/
lemma series_error (hn : 0 < n) (hr : Regular P (fun y => V y + n * D y) r a c)
    (h : Closure P (fun y => V y + n * D y) r a F X)
    (hm : ∀ x ∈ Icc r a, Matches P V D A B u k x)
    (hs : ∀ x ∈ Icc r a, ‖F x - forcing A B n k x‖ ≤ R)
    (hk : ∀ x ∈ Icc r a, ‖operator P V (u k) x‖ ≤ K) :
    ‖X - trial u n k a‖ ≤ (R + K / n^k) / c := by
  have t := fun x hx => series_residual hn (hm x hx) (hs x hx) (hk x hx)
  exact error hr h (fun x hx => (t x hx).1) (fun x hx => (t x hx).2)

end TransportAsymptotic
