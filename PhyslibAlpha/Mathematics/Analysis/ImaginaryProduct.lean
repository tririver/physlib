/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Imaginary part of a product near zero

Propagate extra decay in the imaginary parts of complex factors.

## i. Overview

For n factors of size x^α with imaginary parts of size x^(α+δ), the imaginary
part of the product has size x^(nα+δ). The improved exponent controls the
convergence of an integral with a power weight.

## ii. Key results

- `product_bound` keeps the number of terms and the scale explicit.
- `integrable` gives a sufficient exponent condition on the unit interval.

## iii. Table of contents

- A. Product bound
- B. Convergence of the weighted imaginary part

## iv. References

- Mathlib, `intervalIntegral.integrableOn_Ioo_rpow_iff`.
-/

open MeasureTheory Set Complex
@[expose] public noncomputable section
namespace ImaginaryProduct

/-!
## A. Product bound
-/

lemma product_bound {ι : Type*} (s : Finset ι) (z : ι → ℂ) {M R : ℝ}
    (hm : 0 ≤ M) (hr : 0 ≤ R) (hz : ∀ i, ‖z i‖ ≤ M)
    (hi : ∀ i, |(z i).im| ≤ M * R) :
    ‖∏ i ∈ s, z i‖ ≤ M^s.card ∧ |(∏ i ∈ s, z i).im| ≤ s.card * M^s.card * R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    constructor
    · rw [norm_mul, mul_comm]
      exact mul_le_mul ih.1 (hz a) (norm_nonneg _) (by positivity)
    · rw [mul_im]
      calc
        _ ≤ |(z a).re * (∏ i ∈ s, z i).im| + |(z a).im * (∏ i ∈ s, z i).re| :=
          abs_add_le _ _
        _ ≤ M * (s.card * M^s.card * R) + (M * R) * M^s.card := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul ((abs_re_le_norm _).trans (hz a)) ih.2
            (abs_nonneg _) hm) (mul_le_mul (hi a) ((abs_re_le_norm _).trans ih.1)
              (abs_nonneg _) (by positivity))
        _ = _ := by push_cast; ring

/-!
## B. Convergence of the weighted imaginary part
-/

lemma integrable {ι : Type*} [Fintype ι] {f : ι → ℝ → ℂ} {M α δ γ : ℝ}
    (hm : 0 ≤ M) (hf : ∀ i, ContinuousOn (f i) (Ioo 0 1))
    (hz : ∀ i x, x ∈ Ioo (0:ℝ) 1 → ‖f i x‖ ≤ M * x^α)
    (hi : ∀ i x, x ∈ Ioo (0:ℝ) 1 → |(f i x).im| ≤ M * x^(α + δ))
    (h : -1 < α * Fintype.card ι + δ + γ) :
    IntegrableOn (fun x : ℝ => (∏ i, f i x).im * x^γ) (Ioo 0 1) := by
  let n := Fintype.card ι
  have hp : IntegrableOn (fun x : ℝ => x^(α * n + δ + γ)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr h
  have hc : ContinuousOn (fun x => ∏ i, f i x) (Ioo (0:ℝ) 1) :=
    continuousOn_finsetProd _ fun i _ => hf i
  have he : ContinuousOn (fun x : ℝ => (∏ i, f i x).im * x^γ) (Ioo 0 1) :=
    (continuous_im.comp_continuousOn hc).mul
      (continuousOn_id.rpow_const (fun x hx => Or.inl (mem_Ioo.mp hx).1.ne'))
  apply Integrable.mono' (hp.const_mul ((n:ℝ)*M^n)) (he.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx' := (mem_Ioo.mp hx).1
  have hb := (product_bound Finset.univ (fun i => f i x) (by positivity : 0 ≤ M * x^α)
    (by positivity : 0 ≤ x^δ) (fun i => hz i x hx)
    (fun i => by rw [mul_assoc, ← Real.rpow_add hx']; exact hi i x hx)).2
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx' γ)]
  apply (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hx'.le γ)).trans_eq
  rw [Real.rpow_add hx', Real.rpow_add hx', Real.rpow_mul_natCast hx'.le, mul_pow]
  simp only [Finset.card_univ, n]
  ring

end ImaginaryProduct
