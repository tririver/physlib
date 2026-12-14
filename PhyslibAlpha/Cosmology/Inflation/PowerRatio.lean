/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Complex.RealDeriv
public import PhyslibAlpha.Mathematics.SpecialFunctions.Trigamma

/-!
# Power spectrum at constant turn

Study the exact curvature power ratio as a function of the turn rate.

## i. Overview

The input is the closed Gamma expression for two canonical fields at equal unit
sound speed. For the principal series, ν = iρ, pair the two signs of the turn
before differentiating. This gives a holomorphic function near the real axis.

## ii. Key results

- `PowerRatio.powerRatio_neg` gives the symmetry under reversal of the turn.
- `PowerRatio.derivatives_zero` computes the exact curvature of the power at zero turn.

## iii. Table of contents

- A. Dimensionless power
- B. Paired Gamma factors
- C. Principal series

## iv. References

- Huenupi et al., [Pushing the Primordial Frontier: Exact Linear Solutions in Multifield
  Inflation](https://arxiv.org/pdf/2606.18248v3#page=4), Eq. (34). [ref: huenupi2026]
- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong Mixing](https://arxiv.org/html/2607.14891v2#S2.SS4),
  Eq. (28). [ref: wang2026]
-/

open Complex
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation

/-!
## A. Dimensionless power
-/

/-- The imaginary index associated with a real oscillation frequency. -/
def imaginary (x : ℝ) : ℂ := x * I

/-- Amplitude ratio between the unmixed and shifted Gamma products. -/
def quotient (p r a : ℂ) : ℂ := Gamma p * Gamma r / (Gamma (p + a) * Gamma (r + a))

/-- Dimensionless curvature power divided by the unmixed power. The entropy mass
index ν is held fixed as the dimensionless turn parameter ℓ varies. -/
def powerRatio (ν : ℂ) (ℓ : ℝ) : ℝ :=
  normSq (quotient (3/4 - ν/2) (3/4 + ν/2) (imaginary (ℓ/2)))

namespace PowerRatio

/-!
## B. Paired Gamma factors
-/

/-- Displace a Gamma argument by half the mixing along the imaginary axis. -/
def shiftArgument (z x : ℂ) := z + x * (I / 2)
/-- Pair the two opposite shifts of one Gamma factor. -/
def pair (z x : ℂ) := Gamma z ^ 2 / (Gamma (shiftArgument z x) * Gamma (shiftArgument z (-x)))
/-- Logarithmic derivative of the paired factor with respect to the mixing. -/
def logSlope (z x : ℂ) := (digamma (shiftArgument z (-x)) - digamma (shiftArgument z x)) * (I / 2)

lemma hasDerivAt_Gamma_comp_shiftArgument {z : ℂ} (h : 0 < z.re) (x : ℝ) :
    HasDerivAt (fun u => Gamma (shiftArgument z u))
      (Gamma (shiftArgument z x) * digamma (shiftArgument z x) * (I / 2)) (x : ℂ) := by
  have a : 0 < (shiftArgument z x).re := by simpa [shiftArgument]
  have d : HasDerivAt (shiftArgument z) (I / 2) (x : ℂ) := by
    simpa only [one_mul] using! (((hasDerivAt_id' (x : ℂ)).mul_const (I / 2)).const_add z)
  rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Gamma_ne_zero_of_re_pos a)]
  exact (hasDerivAt_Gamma_of_re_pos a).differentiableAt.hasDerivAt.comp _ d

lemma hasDerivAt_pair {z : ℂ} (h : 0 < z.re) (x : ℝ) :
    HasDerivAt (pair z) (pair z x * logSlope z x) (x : ℂ) := by
  have u := hasDerivAt_Gamma_comp_shiftArgument h (-x)
  rw [ofReal_neg] at u
  have v := u.comp (x : ℂ) (hasDerivAt_id' (x : ℂ)).neg
  have hp := Gamma_ne_zero_of_re_pos (by simpa [shiftArgument] using h : 0 < (shiftArgument z x).re)
  have hn := Gamma_ne_zero_of_re_pos
    (by simpa [shiftArgument] using h : 0 < (shiftArgument z (-↑x)).re)
  apply ((hasDerivAt_const (x : ℂ) (Gamma z^2)).div
    ((hasDerivAt_Gamma_comp_shiftArgument h x).mul v)
    (mul_ne_zero hp hn)).congr_deriv
  simp only [pair, logSlope, Function.comp_apply, Pi.mul_apply]
  field_simp
  ring

lemma pair_zero {z : ℂ} (h : 0 < z.re) :
    pair z 0 = 1 ∧ logSlope z 0 = 0 ∧ HasDerivAt (logSlope z) (trigamma z / 2) 0 := by
  refine ⟨by simp [pair, shiftArgument, sq, Gamma_ne_zero_of_re_pos h], by simp [logSlope], ?_⟩
  have u : HasDerivAt (shiftArgument z) (I / 2) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0 : ℂ)).mul_const (I / 2)).const_add z)
  have e := hasDerivAt_digamma_of_re_pos h
  have b : HasDerivAt (fun x => digamma (shiftArgument z x)) (trigamma z * (I / 2)) 0 := by
    have hd : HasDerivAt digamma (trigamma z) (shiftArgument z 0) := by
      simpa [shiftArgument] using e
    exact hd.comp 0 u
  have d := b
  rw [← neg_zero] at d
  apply (((d.comp 0 (hasDerivAt_id' (0 : ℂ)).neg).sub b).mul_const (I / 2)).congr_deriv
  ring_nf
  rw [I_sq]
  ring

/-- Analytic extension of the power ratio for conjugate mass parameters. -/
def product (z x : ℂ) := pair z x * pair (conj z) x
/-- Derivative of the paired product with respect to the mixing. -/
def changeRate (z x : ℂ) := product z x * (logSlope z x + logSlope (conj z) x)

lemma hasDerivAt_product {z : ℂ} (h : 0 < z.re) (x : ℝ) :
    HasDerivAt (product z) (changeRate z x) (x : ℂ) := by
  apply ((hasDerivAt_pair h x).mul (hasDerivAt_pair (z := conj z) h x)).congr_deriv
  unfold changeRate product
  ring

lemma product_derivatives_zero {z : ℂ} (h : 0 < z.re) :
    let R := fun l : ℝ => (product z l).re
    R 0 = 1 ∧ HasDerivAt R 0 0 ∧ HasDerivAt (deriv R) (trigamma z).re 0 := by
  intro R
  have a (x : ℝ) : HasDerivAt R (changeRate z x).re x := (hasDerivAt_product h x).real_of_complex
  obtain ⟨u, v, e⟩ := pair_zero h
  obtain ⟨w, r, f⟩ := pair_zero (z := conj z) h
  have b := hasDerivAt_product h 0
  rw [ofReal_zero] at b
  have g := b.mul (e.add f)
  have k : HasDerivAt (changeRate z) (↑(trigamma z).re : ℂ) (↑(0 : ℝ)) := by
    rw [ofReal_zero]
    apply g.congr_deriv
    simp [product, changeRate, u, v, w, r, trigamma_conj]
    apply Complex.ext <;> simp; ring
  have he : deriv R = fun x : ℝ => (changeRate z x).re := funext fun x => (a x).deriv
  rw [he]
  refine ⟨by simp [R, product, u, w], (a 0).congr_deriv ?_, k.real_of_complex⟩
  simp [changeRate, v, r]

lemma normSq_quotient (z : ℂ) (x : ℝ) :
    (↑(normSq (quotient (conj z) z (x * (I / 2)))) : ℂ) = product z x := by
  rw [← mul_conj]
  simp only [quotient, map_div₀, map_mul, map_add, ← Gamma_conj, starRingEnd_self_apply, conj_I,
    conj_ofReal, map_ofNat, product, pair, shiftArgument, neg_div, mul_neg, neg_mul]
  simp only [div_eq_mul_inv, mul_inv, sq]
  ring

lemma contDiffAt_pair {z : ℂ} (h : 0 < z.re) (x : ℝ) :
    ContDiffAt ℂ 2 (pair z) (↑x) := by
  have u {w : ℂ} (hw : 0 < w.re) : ContDiffAt ℂ 2 Gamma w := by
    have ho : IsOpen {v : ℂ | 0 < v.re} := isOpen_lt continuous_const continuous_re
    have hg : DifferentiableOn ℂ Gamma {v : ℂ | 0 < v.re} :=
      fun _ hv => (hasDerivAt_Gamma_of_re_pos hv).differentiableAt.differentiableWithinAt
    exact (hg.analyticAt (ho.mem_nhds hw)).contDiffAt
  have hp : 0 < (shiftArgument z x).re := by simpa [shiftArgument] using h
  have hn : 0 < (shiftArgument z (-↑x)).re := by simpa [shiftArgument] using h
  have hm : ContDiff ℂ 2 (shiftArgument z) := contDiff_const.add (contDiff_id.mul contDiff_const)
  exact contDiffAt_const.div (((u hp).comp _ hm.contDiffAt).mul
    (((u hn).comp _ hm.contDiffAt).comp (x : ℂ) contDiffAt_id.neg))
    (mul_ne_zero (Gamma_ne_zero_of_re_pos hp) (Gamma_ne_zero_of_re_pos hn))

/-!
## C. Principal series
-/

/-- Gamma argument with positive imaginary part when ρ is positive. -/
def upperArgument (ρ : ℝ) := (3 / 4 : ℂ) + imaginary ρ / 2

lemma powerRatio_eq (ρ : ℝ) :
    powerRatio (imaginary ρ) = fun x : ℝ => (product (upperArgument ρ) x).re := by
  funext x
  have u := normSq_quotient (upperArgument ρ) x
  rw [show conj (upperArgument ρ) = 3 / 4 - imaginary ρ / 2 by
        simp [upperArgument, imaginary, map_ofNat]; ring,
    show (x : ℂ) * (I / 2) = imaginary (x / 2) by simp [imaginary]; ring] at u
  exact (congrArg re u)

/-- The principal-series power is even at arbitrary turn rate. -/
lemma powerRatio_neg (ρ x : ℝ) : powerRatio (imaginary ρ) (-x) = powerRatio (imaginary ρ) x := by
  simp only [powerRatio_eq, ofReal_neg, product, pair, neg_neg, mul_comm]

/-- Response at zero turn, including the normalization of the power and its first derivative. -/
lemma derivatives_zero (ρ : ℝ) :
    let R := powerRatio (imaginary ρ)
    R 0 = 1 ∧ HasDerivAt R 0 0 ∧
      HasDerivAt (deriv R) (trigamma (upperArgument ρ)).re 0 := by
  rw [powerRatio_eq]
  exact product_derivatives_zero (by norm_num [upperArgument, imaginary])

/-- At fixed principal-series frequency there are no poles along the real mixing axis. -/
lemma contDiff (ρ : ℝ) : ContDiff ℝ 2 (powerRatio (imaginary ρ)) := by
  rw [powerRatio_eq, contDiff_iff_contDiffAt]
  intro x
  have hp : 0 < (upperArgument ρ).re := by norm_num [upperArgument, imaginary]
  exact ((contDiffAt_pair hp x).mul
    (contDiffAt_pair (z := conj (upperArgument ρ)) hp x)).real_of_complex

end PowerRatio
end Cosmology.Inflation
