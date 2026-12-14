/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm

/-!
# Wightman functions of scalar modes

Contract two mode rows at arbitrary times in a finite vacuum basis.

## i. Overview

Take as input the field amplitudes in a common orthonormal positive-frequency
basis. An index labels a vacuum oscillator, not a field. A change of basis acts
on both rows at once. Each row can carry different field and time labels.

## ii. Key results

- `modeSum_rotate` proves independence of the vacuum basis.
- `modeSum_tendsto` takes a late-time limit in either or both slots.
- `modeSum_self` gives the power as a sum of nonnegative terms.

## iii. Table of contents

- A. Contractions and limits
- B. Change of oscillator basis

## iv. References

- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong Mixing](https://arxiv.org/html/2607.14891v2#S2.SS3),
  Eqs. (21)–(25). [ref: wang2026]
-/

open Complex Filter
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace QFT.Wightman

/-!
## A. Contractions and limits
-/

variable {ι : Type*} [Fintype ι]

/-- Greater two-point function with the momentum delta function stripped off. -/
def modeSum (u v : ι → ℂ) : ℂ := ∑ b, u b * conj (v b)

/-- Reversing the operator ordering conjugates the contraction. -/
lemma modeSum_swap (u v : ι → ℂ) : modeSum v u = conj (modeSum u v) := by
  simp [modeSum, mul_comm]

/-- Coincident rows give the power in the chosen field. -/
lemma modeSum_self (u : ι → ℂ) : modeSum u u = ↑(∑ b, normSq (u b)) := by
  simp only [modeSum, mul_conj, ofReal_sum]

/-- Taking the external time to the boundary commutes with a finite mode sum. -/
lemma modeSum_tendsto {α : Type*} {l : Filter α} {u v : α → ι → ℂ} {U V : ι → ℂ}
    (hu : ∀ b, Tendsto (fun t => u t b) l (𝓝 (U b)))
    (hv : ∀ b, Tendsto (fun t => v t b) l (𝓝 (V b))) :
    Tendsto (fun t => modeSum (u t) (v t)) l (𝓝 (modeSum U V)) := by
  exact tendsto_finsetSum _ fun b _ => (hu b).mul ((continuous_star.tendsto _).comp (hv b))

/-!
## B. Change of oscillator basis
-/

/-- Express a field in a rotated positive-frequency basis. -/
def rotate (M : ι → ι → ℂ) (u : ι → ℂ) (j : ι) := ∑ i, u i * M i j

/-- Orthonormal rows suffice for the two-point function to be basis independent. -/
lemma modeSum_rotate [DecidableEq ι] (M : ι → ι → ℂ)
    (h : ∀ i k, ∑ j, M i j * conj (M k j) = if i = k then 1 else 0)
    (u v : ι → ℂ) : modeSum (rotate M u) (rotate M v) = modeSum u v := by
  simp only [modeSum, rotate, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [show ∀ j k, u k * M k j * (conj (v i) * conj (M i j)) =
      u k * conj (v i) * (M k j * conj (M i j)) from fun j k => by ring,
    ← Finset.mul_sum, h]
  simp

end QFT.Wightman
