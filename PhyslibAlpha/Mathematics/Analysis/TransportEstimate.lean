/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.Ring

/-!
# A maximum estimate for complex transport equations

Bound the response to a source along a characteristic with damping.

## i. Overview

For real transport speed P and complex multiplier V with real part bounded
below by c > 0, the source bounds the response up to inflow data. The speed
can change sign. At a zero of P the equation itself controls the value.
The estimate is independent of the imaginary part of V.

## ii. Key results

- `maximum` controls the whole interval with data at inflow endpoints.
- `control` and `initial` treat forward transport with a degenerate or prescribed start.
- `comparison` and `comparison_initial` turn a residual into a solution error.

## iii. Table of contents

- A. Maximum principle
- B. Forward transport and error estimates

## iv. References

- Mathlib, `HasDerivAt.tendsto_slope_zero_left` and `IsCompact.exists_isMaxOn`.
-/

open Complex Filter Set
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace TransportEstimate

/-!
## A. Maximum principle
-/

/-- The first-order transport operator. -/
def applyOp (P : ℝ → ℝ) (V f : ℝ → ℂ) (x : ℝ) := (P x : ℂ) * deriv f x + V x * f x

variable {r a c C x : ℝ} {P : ℝ → ℝ} {V f g : ℝ → ℂ}

private lemma slope {p : ℝ} (hx : x ∈ Icc r a) (hl : 0 < p → r < x)
    (hr : p < 0 → x < a) (hf : DifferentiableAt ℝ f x)
    (hm : IsMaxOn (fun y => ‖f y‖) (Icc r a) x) :
    0 ≤ ((p:ℂ) * deriv f x * conj (f x)).re := by
  have hd : HasDerivAt (fun t => x + t * p) p (0:ℝ) := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const p).const_add x
  have lim : Tendsto (fun t => x + t * p) (𝓝[<] 0) (𝓝 x) := by
    simpa using hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
  have inside : ∀ᶠ t in 𝓝[<] (0:ℝ), x + t * p ∈ Icc r a := by
    rcases lt_trichotomy p 0 with h|h|h
    · filter_upwards [self_mem_nhdsWithin, lim.eventually (gt_mem_nhds (hr h))] with t ht ht'
      exact ⟨hx.1.trans (le_add_of_nonneg_right
        (mul_nonneg_of_nonpos_of_nonpos (mem_Iio.mp ht).le h.le)), ht'.le⟩
    · simp [h, hx]
    · filter_upwards [self_mem_nhdsWithin, lim.eventually (lt_mem_nhds (hl h))] with t ht ht'
      exact ⟨ht'.le, (add_le_of_nonpos_right
        (mul_nonpos_of_nonpos_of_nonneg (mem_Iio.mp ht).le h.le)).trans hx.2⟩
  have d := (hf.hasDerivAt.scomp_of_eq 0 hd (by simp)).mul_const (conj (f x))
  rw [← real_smul]
  apply ge_of_tendsto (continuous_re.continuousAt.tendsto.comp d.tendsto_slope_zero_left)
  filter_upwards [self_mem_nhdsWithin, inside] with t ht hi
  simp only [Function.comp_apply, zero_add, zero_mul, add_zero, real_smul, re_ofReal_mul,
    sub_re, mul_conj, ofReal_re, normSq_eq_norm_sq]
  apply mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (mem_Iio.mp ht).le)
  apply sub_nonpos.mpr
  refine (re_le_norm _).trans ?_
  rw [norm_mul, norm_conj, sq]
  exact mul_le_mul_of_nonneg_right (hm hi) (norm_nonneg _)

/-- A uniform bound on a closed interval. Only endpoints with inward speed
require data. The real speed may change sign or vanish anywhere. -/
lemma maximum (hx : x ∈ Icc r a) (hc : 0 < c)
    (hl : 0 < P r → c * ‖f r‖ ≤ C) (hr : P a < 0 → c * ‖f a‖ ≤ C)
    (hf : ∀ t ∈ Icc r a, DifferentiableAt ℝ f t)
    (hg : ∀ t ∈ Icc r a, c ≤ (V t).re ∧ ‖applyOp P V f t‖ ≤ C) :
    c * ‖f x‖ ≤ C := by
  obtain ⟨y, hy, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩
    (show ContinuousOn (fun t => ‖f t‖) (Icc r a) from
      fun t ht => (hf t ht).continuousAt.norm.continuousWithinAt)
  refine (mul_le_mul_of_nonneg_left (show ‖f x‖ ≤ ‖f y‖ from hm hx) hc.le).trans ?_
  by_contra! h
  have e := slope (p := P y) hy (fun hp => hy.1.lt_of_ne fun he => by
    subst y
    exact h.not_ge (hl hp)) (fun hp => hy.2.lt_of_ne fun he => by
    subst y
    exact h.not_ge (hr hp)) (hf y hy) hm
  obtain ⟨hv, hb⟩ := hg y hy
  have u := re_le_norm (applyOp P V f y * conj (f y))
  rw [norm_mul, norm_conj, applyOp, add_mul, add_re, mul_assoc (V y), mul_conj,
    re_mul_ofReal, normSq_eq_norm_sq] at u
  have hn : 0 < ‖f y‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt (hb.trans_lt h)) hc.le
  apply (mul_lt_mul_of_pos_right h hn).not_ge
  rw [mul_assoc, ← sq]
  exact ((mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans (le_add_of_nonneg_left e)).trans
    (u.trans (mul_le_mul_of_nonneg_right hb hn.le))

/-!
## B. Forward transport and error estimates
-/

/-- Forward propagation with a bound on the initial value. -/
lemma initial (ha : r ≤ a) (hc : 0 < c) (hi : c * ‖f r‖ ≤ C)
    (hf : ∀ x ∈ Icc r a, DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ Icc r a, 0 ≤ P x ∧ c ≤ (V x).re ∧ ‖applyOp P V f x‖ ≤ C) :
    c * ‖f a‖ ≤ C :=
  maximum (right_mem_Icc.mpr ha) hc (fun _ => hi)
    (fun hp => ((hg a (right_mem_Icc.mpr ha)).1.not_gt hp).elim) hf (fun x hx => (hg x hx).2)

/-- Forward propagation from a zero of the transport speed. -/
lemma control (ha : r ≤ a) (hc : 0 < c) (hp : P r = 0)
    (hf : ∀ x ∈ Icc r a, DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ Icc r a, 0 ≤ P x ∧ c ≤ (V x).re ∧ ‖applyOp P V f x‖ ≤ C) :
    c * ‖f a‖ ≤ C :=
  maximum (right_mem_Icc.mpr ha) hc (by simp [hp])
    (fun h => ((hg a (right_mem_Icc.mpr ha)).1.not_gt h).elim) hf (fun x hx => (hg x hx).2)

/-- Backward propagation from a zero of the transport speed. -/
lemma backward (ha : r ≤ a) (hc : 0 < c) (hp : P a = 0)
    (hf : ∀ x ∈ Icc r a, DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ Icc r a, P x ≤ 0 ∧ c ≤ (V x).re ∧ ‖applyOp P V f x‖ ≤ C) :
    c * ‖f r‖ ≤ C :=
  maximum (left_mem_Icc.mpr ha) hc
    (fun h => ((hg r (left_mem_Icc.mpr ha)).1.not_gt h).elim) (by simp [hp]) hf
    (fun x hx => (hg x hx).2)

/-- The residual of the difference is the difference of the sources. -/
lemma applyOp_sub (P : ℝ → ℝ) (V : ℝ → ℂ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    applyOp P V (f - g) x = applyOp P V f x - applyOp P V g x := by
  simp only [applyOp, deriv_sub hf hg, Pi.sub_apply]
  ring

/-- Source error and inflow error control the solution error throughout the interval. -/
lemma comparison_maximum (hx : x ∈ Icc r a) (hc : 0 < c)
    (hl : 0 < P r → c * ‖f r - g r‖ ≤ C) (hr : P a < 0 → c * ‖f a - g a‖ ≤ C)
    (hf : ∀ t ∈ Icc r a, DifferentiableAt ℝ f t) (hg : ∀ t ∈ Icc r a, DifferentiableAt ℝ g t)
    (he : ∀ t ∈ Icc r a, c ≤ (V t).re ∧ ‖applyOp P V f t - applyOp P V g t‖ ≤ C) :
    c * ‖f x - g x‖ ≤ C := by
  apply maximum (P := P) (V := V) (f := f - g) hx hc hl hr
    (fun t ht => (hf t ht).sub (hg t ht))
  intro t ht
  rw [applyOp_sub P V (hf t ht) (hg t ht)]
  exact he t ht

/-- Compare two solutions with controlled error at the initial endpoint. -/
lemma comparison_initial (ha : r ≤ a) (hc : 0 < c) (hi : c * ‖f r - g r‖ ≤ C)
    (hf : ∀ x ∈ Icc r a, DifferentiableAt ℝ f x) (hg : ∀ x ∈ Icc r a, DifferentiableAt ℝ g x)
    (he : ∀ x ∈ Icc r a, 0 ≤ P x ∧ c ≤ (V x).re ∧ ‖applyOp P V f x - applyOp P V g x‖ ≤ C) :
    c * ‖f a - g a‖ ≤ C :=
  comparison_maximum (right_mem_Icc.mpr ha) hc (fun _ => hi)
    (fun h => ((he a (right_mem_Icc.mpr ha)).1.not_gt h).elim) hf hg (fun x hx => (he x hx).2)

/-- Compare two solutions starting at a degenerate endpoint. -/
lemma comparison (ha : r ≤ a) (hc : 0 < c) (hp : P r = 0)
    (hf : ∀ x ∈ Icc r a, DifferentiableAt ℝ f x) (hg : ∀ x ∈ Icc r a, DifferentiableAt ℝ g x)
    (he : ∀ x ∈ Icc r a, 0 ≤ P x ∧ c ≤ (V x).re ∧ ‖applyOp P V f x - applyOp P V g x‖ ≤ C) :
    c * ‖f a - g a‖ ≤ C :=
  comparison_maximum (right_mem_Icc.mpr ha) hc (by simp [hp])
    (fun h => ((he a (right_mem_Icc.mpr ha)).1.not_gt h).elim) hf hg (fun x hx => (he x hx).2)

end TransportEstimate
