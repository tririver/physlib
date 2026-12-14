/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Removable quotients in a real parameter

Extend complex quotients across a common zero of numerator and denominator.

## i. Overview

For complex amplitudes, divide two difference quotients at a common zero.
The denominator needs a nonzero derivative only at the point in question.

## ii. Key results

- `continuousAt_extend` fills a simple zero with the derivative ratio.
- `reflection_limit` evaluates a reflected numerator at zero.
- `half_limit` cancels two poles with matching residues at one half.

## iii. Table of contents

- A. A simple zero
- B. Reflection about zero
- C. Cancellation at one half

## iv. References

- Mathlib, `HasDerivAt.tendsto_slope`, `Real.cos_le_sinc`.
-/

open Filter Real
open scoped Topology
@[expose] public noncomputable section
namespace RemovableQuotient

/-!
## A. A simple zero
-/

variable {f g : ℝ → ℂ} {a : ℝ} {u v : ℂ}

/-- The derivative ratio fills the missing value and leaves the quotient
unchanged at every other point. -/
def extend (f g : ℝ → ℂ) (a : ℝ) : ℝ → ℂ :=
  Function.update (fun x => f x / g x) a (deriv f a / deriv g a)

lemma extend_eq (hf : HasDerivAt f u a) (hg : HasDerivAt g v a) :
    extend f g a a = u / v := by
  simp [extend, hf.deriv, hg.deriv]

lemma extend_of_ne {x : ℝ} (h : x ≠ a) : extend f g a x = f x / g x := by
  simp [extend, h]

lemma limit (hf : HasDerivAt f u a) (hg : HasDerivAt g v a)
    (hf₀ : f a = 0) (hg₀ : g a = 0) (hv : v ≠ 0) :
    Tendsto (fun x => f x / g x) (𝓝[≠] a) (𝓝 (u / v)) := by
  refine (hf.tendsto_slope.div hg.tendsto_slope hv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxa : x ≠ a := hx
  change slope f a x / slope g a x = _
  simp only [slope_def_module, Complex.real_smul, hf₀, hg₀, sub_zero]
  exact mul_div_mul_left _ _
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hxa)))

lemma continuousAt_extend (hf : HasDerivAt f u a) (hg : HasDerivAt g v a)
    (hf₀ : f a = 0) (hg₀ : g a = 0) (hv : v ≠ 0) :
    ContinuousAt (extend f g a) a := by
  unfold extend
  rw [continuousAt_update_same, hf.deriv, hg.deriv]
  exact limit hf hg hf₀ hg₀ hv

/-!
## B. Reflection about zero
-/

/-- The reflected term doubles the derivative of the amplitude. -/
lemma reflection_limit (hf : HasDerivAt f u 0) :
    Tendsto (fun x => ((cos (π * x) : ℂ) * f x - f (-x)) / sin (π * x))
      (𝓝[≠] 0) (𝓝 (2 * u / π)) := by
  have hp := (hasDerivAt_id' (0 : ℝ)).const_mul π
  have hr : HasDerivAt (fun x => f (-x)) (-u) 0 := by
    simpa using HasDerivAt.comp_const_sub 0 0 (f := f) (f' := u) (by simpa using hf)
  have hn : HasDerivAt (fun x => (cos (π * x) : ℂ) * f x - f (-x)) (2 * u) 0 := by
    simpa [two_mul] using! (hp.cos.ofReal_comp.mul hf).sub hr
  have hd : HasDerivAt (fun x => (sin (π * x) : ℂ)) (π : ℂ) 0 := by
    simpa using hp.sin.ofReal_comp
  exact limit hn hd (by simp) (by simp) (by simp [pi_ne_zero])

/-!
## C. Cancellation at one half
-/

/-- The bound cos x ≤ sinc x ≤ 1 squeezes the absolute slope at zero. -/
lemma sinc_derivative : HasDerivAt sinc 0 0 := by
  have hc : HasDerivAt cos 0 0 := by simpa using hasDerivAt_cos 0
  rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    ?_ ((tendsto_zero_iff_abs_tendsto_zero _).mp hc.tendsto_slope)
  have h : ∀ᶠ x in 𝓝 (0 : ℝ), |x| < π / 2 :=
    (continuous_abs.tendsto 0).eventually (gt_mem_nhds (by simpa using half_pos pi_pos))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with x hx
  simp only [Function.comp_apply, slope_def_field, sinc_zero, cos_zero, abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  rw [abs_of_nonpos (sub_nonpos.mpr (sinc_le_one _)),
    abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
  exact neg_le_neg (sub_le_sub (cos_le_sinc hx) le_rfl)

/-- Matching residues cancel the common pole. The regular factor
π sinc(π(1/2 − x)) has zero derivative at one half. -/
lemma half_limit {A B : ℝ → ℂ} (hA : HasDerivAt A u (1 / 2))
    (hB : HasDerivAt B v (1 / 2)) (hmatch : B (1 / 2) = π * A (1 / 2)) :
    Tendsto (fun x => B x / cos (π * x) - A x / ((1 / 2 : ℝ) - x))
      (𝓝[≠] (1 / 2)) (𝓝 (u - v / π)) := by
  let q : ℝ → ℝ := fun x => π * sinc (π * (1 / 2 - x))
  have hq : HasDerivAt q 0 (1 / 2) := by
    have hs : HasDerivAt sinc 0 (π * (1 / 2 - 1 / 2)) := by simpa using sinc_derivative
    have ht := ((hasDerivAt_id' (1 / 2 : ℝ)).const_sub (1 / 2)).const_mul π
    simpa [q, Function.comp_def] using (hs.comp (1 / 2) ht).const_mul π
  have hn : HasDerivAt (fun x => B x - (q x : ℂ) * A x) (v - π * u) (1 / 2) := by
    simpa [q] using! hB.sub (hq.ofReal_comp.mul hA)
  have hd : HasDerivAt (fun x => (cos (π * x) : ℂ)) (-π : ℂ) (1 / 2) := by
    simpa only [mul_one_div, sin_pi_div_two, mul_one, neg_mul, one_mul, Complex.ofReal_neg] using
      ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul π).cos.ofReal_comp
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hz : (cos (π * (1 / 2)) : ℂ) = 0 := by rw [mul_one_div, cos_pi_div_two]; simp
  have hlim := limit hn hd (by rw [hmatch]; simp [q]) hz (neg_ne_zero.mpr hπ)
  rw [show (v - π * u) / (-π : ℂ) = u - v / π by field_simp; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hd.eventually_ne (c := 0) (neg_ne_zero.mpr hπ)]
    with x hx hcos
  have hdx : (1 / 2 : ℝ) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (show x ≠ 1 / 2 from hx))
  have heq : q x = cos (π * x) / (1 / 2 - x) := by
    rw [← sin_pi_div_two_sub, ← mul_one_div π 2, ← mul_sub]
    unfold q
    rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero hdx), ← mul_div_assoc,
      mul_div_mul_left _ _ pi_ne_zero]
  rw [sub_div, heq, Complex.ofReal_div, Complex.ofReal_sub]
  congr 1
  field_simp

end RemovableQuotient
