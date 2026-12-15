/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.TransportLimit

/-!
# Iterated limits of transport equations

Uniform source convergence is needed at each stage. The inner limits can
depend on the outer parameter without any common rate of convergence.
-/

open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace TransportLimit

variable {ι κ : Type*}

/-- First take the inner limit at each parameter in `D`, then the outer limit. -/
def Iterated (l : Filter ι) (k : Filter κ) (D : Set ι) (f : ι → κ → ℂ) (X : ℂ) : Prop :=
  ∃ J : ι → ℂ, (∀ e ∈ D, Tendsto (f e) k (𝓝 (J e))) ∧ Tendsto J l (𝓝 X)

/-- Successive uniform convergence of sources on a fixed interval. -/
def Stable (l : Filter ι) (k : Filter κ) (D : Set ι) (r a : ℝ)
    (F : ι → κ → ℝ → ℂ) (G : ℝ → ℂ) : Prop :=
  ∃ J : ι → ℝ → ℂ, (∀ e ∈ D, TendstoUniformlyOn (F e) (J e) k (Icc r a)) ∧
    TendstoUniformlyOn J G l (Icc r a)

variable {P : ℝ → ℝ} {V : ℝ → ℂ} {r a c : ℝ}
  {l : Filter ι} {k : Filter κ} [l.NeBot] [k.NeBot] {D : Set ι}

/-- The iterated limits of both the value and its derivative exist at a regular point.
The closed source relation and the pointwise equation survive the two limits. -/
lemma stable_iterated {M : ι → κ → ℝ → ℂ} {F : ℝ → ℂ}
    (hreg : Regular P V r a c) (hp : P a ≠ 0) (hD : D ∈ l)
    (h : Stable l k D r a (fun e t => operator P V (M e t)) F)
    (d : ∀ e ∈ D, ∀ᶠ t in k, ∀ x ∈ Icc r a, DifferentiableAt ℝ (M e t) x) :
    ∃ X W : ℂ, Iterated l k D (fun e t => M e t a) X ∧
      Iterated l k D (fun e t => deriv (M e t) a) W ∧
      Closure P V r a F X ∧ (P a : ℂ) * W + V a * X = F a := by
  obtain ⟨J,hj,gj⟩ := h
  have first := fun e he => stable hreg hp (M := M e) (hj e he) (d e he)
  choose! X W hX hW kX kW using first
  obtain ⟨Y,hy,ky⟩ := Closure.limit (X := X) hreg
    (by filter_upwards [hD] with e he using kX e he) gj
  have hn := ofReal_ne_zero.mpr hp
  refine ⟨Y, (F a - V a * Y) / P a, ⟨X,hX,hy⟩, ⟨W,hW,?_⟩, ky, ?_⟩
  · apply (((gj.tendsto_at (right_mem_Icc.mpr hreg.le)).sub
      (hy.const_mul (V a))).div_const (P a : ℂ)).congr'
    filter_upwards [hD] with e he
    rw [← kW e he, add_sub_cancel_right]
    field_simp
  · field_simp
    ring

end TransportLimit
