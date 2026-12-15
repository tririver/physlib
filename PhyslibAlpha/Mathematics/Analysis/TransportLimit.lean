/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.TransportEstimate

/-!
# Stability at a degenerate end of a transport equation

For `P f' + V f = F` the zero of `P` at the left endpoint replaces boundary
data. A positive lower bound on the real part of `V` controls the response
to changes in `F` all the way to that endpoint.

* `Closure.bound` extends the comparison estimate to uniform approximations.
* `Closure.limit` constructs a limiting value from convergence of the sources.
* `stable` also recovers the derivative wherever `P` is nonzero.
-/

open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace TransportLimit

/-- The action of the first-order transport operator. -/
abbrev operator := TransportEstimate.applyOp

/-- Coefficient hypotheses on the interval ending at the evaluation point. -/
structure Regular (P : ℝ → ℝ) (V : ℝ → ℂ) (r a c : ℝ) : Prop where
  le : r ≤ a
  pos : 0 < c
  zero : P r = 0
  bounds : ∀ x ∈ Icc r a, 0 ≤ P x ∧ c ≤ (V x).re

/-- Closure of the source and endpoint value of differentiable test functions
in the uniform norm on the source and the ordinary norm at the endpoint. -/
def Closure (P : ℝ → ℝ) (V : ℝ → ℂ) (r a : ℝ) (F : ℝ → ℂ) (X : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℂ, ‖f a - X‖ ≤ ε ∧
    ∀ x ∈ Icc r a, DifferentiableAt ℝ f x ∧ ‖operator P V f x - F x‖ ≤ ε

variable {P : ℝ → ℝ} {V : ℝ → ℂ} {r a c : ℝ}

lemma Closure.exact (P : ℝ → ℝ) (V : ℝ → ℂ) {f : ℝ → ℂ}
    (hf : ∀ x ∈ Icc r a, DifferentiableAt ℝ f x) :
    Closure P V r a (operator P V f) (f a) := by
  intro ε h
  exact ⟨f, by simpa using h.le, fun x hx => ⟨hf x hx, by simpa using h.le⟩⟩

/-- Lipschitz comparison of two responses, with sharp constant `1/c`. -/
lemma Closure.bound {F G : ℝ → ℂ} {X Y : ℂ} {K : ℝ}
    (u : Closure P V r a F X) (v : Closure P V r a G Y) (hreg : Regular P V r a c)
    (h : ∀ x ∈ Icc r a, ‖F x - G x‖ ≤ K) :
    c * ‖X - Y‖ ≤ K := by
  have hc := hreg.pos
  apply le_of_forall_pos_le_add
  intro δ hd
  let ε := δ/(2+2*c)
  have e : 0 < ε := by unfold ε; positivity
  obtain ⟨f,hf,df⟩ := u ε e
  obtain ⟨g,hg,dg⟩ := v ε e
  have k : c * ‖f a - g a‖ ≤ ε+K+ε := by
    refine TransportEstimate.comparison (V := V) hreg.le hc hreg.zero
      (fun x hx => (df x hx).1) (fun x hx => (dg x hx).1) ?_
    intro x hx
    refine ⟨(hreg.bounds x hx).1, (hreg.bounds x hx).2, ?_⟩
    have t := dist_triangle4 (operator P V f x) (F x) (G x) (operator P V g x)
    rw [dist_comm (G x)] at t
    simp only [dist_eq_norm] at t
    exact t.trans (add_le_add (add_le_add (df x hx).2 (h x hx)) (dg x hx).2)
  have t := dist_triangle4 X (f a) (g a) Y
  rw [dist_comm X (f a)] at t
  simp only [dist_eq_norm] at t
  have j := mul_le_mul_of_nonneg_left (t.trans (add_le_add (add_le_add hf le_rfl) hg)) hc.le
  have q : ε*(2+2*c)=δ := by unfold ε;field_simp
  linarith


/-- Uniqueness holds even for data obtained only as uniform limits. -/
lemma Closure.unique {F : ℝ → ℂ} {X Y : ℂ}
    (u : Closure P V r a F X) (v : Closure P V r a F Y) (hreg : Regular P V r a c) :
    X = Y := by
  have h := u.bound v hreg (K := 0) (by simp)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hreg.pos))

variable {ι : Type*} {l : Filter ι} [l.NeBot]

/-- Uniform convergence of the sources implies convergence of the response.
The limit remains in the closure, so the result may be applied repeatedly. -/
lemma Closure.limit (hreg : Regular P V r a c)
    {F : ι → ℝ → ℂ} {G : ℝ → ℂ} {X : ι → ℂ}
    (h : ∀ᶠ t in l, Closure P V r a (F t) (X t))
    (k : TendstoUniformlyOn F G l (Icc r a)) :
    ∃ Y, Tendsto X l (𝓝 Y) ∧ Closure P V r a G Y := by
  have hc := hreg.pos
  have cauchy : Cauchy (map X l) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε he
    let δ := c*ε/3
    have j := h.and ((Metric.tendstoUniformlyOn_iff.mp k) δ (by unfold δ; positivity))
    refine ⟨X '' {t | Closure P V r a (F t) (X t) ∧
      ∀ x ∈ Icc r a, dist (G x) (F t x) < δ},?_,?_⟩
    · exact mem_map.mpr (j.mono (fun t ht => ⟨t,ht,rfl⟩))
    rintro _ ⟨t,⟨ht,gt⟩,rfl⟩ _ ⟨u,⟨hu,gu⟩,rfl⟩
    have v : c*‖X t-X u‖ ≤ δ+δ := by
      apply Closure.bound ht hu hreg
      intro x hx
      rw [← dist_eq_norm]
      exact (dist_triangle_left _ _ _).trans (add_le_add (gt x hx).le (gu x hx).le)
    rw [dist_eq_norm]
    apply lt_of_mul_lt_mul_left _ hc.le
    unfold δ at v
    linarith [show 0 < c*ε by positivity]
  obtain ⟨Y,hy⟩ := CompleteSpace.complete cauchy
  refine ⟨Y,hy,?_⟩
  intro ε he
  have p := half_pos he
  obtain ⟨t,⟨ht,gt⟩,zt⟩ := ((h.and (Metric.tendstoUniformlyOn_iff.mp k (ε/2) p)).and
    (Metric.tendsto_nhds.mp (show Tendsto X _ (𝓝 Y) from hy) _ p)).exists
  obtain ⟨f,hf,df⟩ := ht _ p
  refine ⟨f,?_,fun x hx => ⟨(df x hx).1,?_⟩⟩
  · rw [dist_eq_norm] at zt
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a) (X t) Y]
  · have u := gt x hx
    rw [dist_comm,dist_eq_norm] at u
    linarith [(df x hx).2,norm_sub_le_norm_sub_add_norm_sub (operator P V f x) (F t x) (G x)]


/-- Recover the derivative from the limiting source and value at a regular point. -/
lemma stable {M : ι → ℝ → ℂ} {F : ℝ → ℂ} (hreg : Regular P V r a c) (hp : P a ≠ 0)
    (h : TendstoUniformlyOn (fun i => operator P V (M i)) F l (Icc r a))
    (d : ∀ᶠ i in l, ∀ x ∈ Icc r a, DifferentiableAt ℝ (M i) x) :
    ∃ X W : ℂ, Tendsto (fun i => M i a) l (𝓝 X) ∧
      Tendsto (fun i => deriv (M i) a) l (𝓝 W) ∧
      Closure P V r a F X ∧ (P a : ℂ) * W + V a * X = F a := by
  obtain ⟨X,hX,kX⟩ := Closure.limit hreg (X := fun i => M i a)
    (d.mono fun _ hd => Closure.exact P V hd) h
  have hn := ofReal_ne_zero.mpr hp
  refine ⟨X, (F a - V a * X) / P a, hX, ?_, kX, ?_⟩
  · apply (((h.tendsto_at (right_mem_Icc.mpr hreg.le)).sub
      (hX.const_mul (V a))).div_const (P a : ℂ)).congr'
    filter_upwards with i
    simp [operator, TransportEstimate.applyOp, hn]
  · field_simp
    ring

/-- Restriction to the part of the interval ending at any observation point. -/
lemma Regular.restrict (hreg : Regular P V r a c) {x : ℝ} (hx : x ∈ Icc r a) :
    Regular P V r x c :=
  ⟨hx.1, hreg.pos, hreg.zero, fun _ hy => hreg.bounds _ (Icc_subset_Icc le_rfl hx.2 hy)⟩

/-- Uniform convergence of the full response, with pointwise derivative limits
at every nondegenerate point. At a zero of the speed the source fixes the value directly. -/
lemma stable_on {M : ι → ℝ → ℂ} {F : ℝ → ℂ} (hreg : Regular P V r a c)
    (h : TendstoUniformlyOn (fun i => operator P V (M i)) F l (Icc r a))
    (d : ∀ᶠ i in l, ∀ x ∈ Icc r a, DifferentiableAt ℝ (M i) x) :
    ∃ U : ℝ → ℂ, TendstoUniformlyOn M U l (Icc r a) ∧
      ∀ x ∈ Icc r a, Closure P V r x F (U x) ∧
        (P x = 0 → V x * U x = F x) ∧
        (P x ≠ 0 → Tendsto (fun i => deriv (M i) x) l (𝓝 ((F x - V x * U x) / P x))) := by
  have hx (x : ℝ) (hxa : x ∈ Icc r a) :=
    Closure.limit (hreg.restrict hxa) (X := fun i => M i x)
      (d.mono fun _ hd => Closure.exact P V (fun _ hy => hd _ (Icc_subset_Icc le_rfl hxa.2 hy)))
      (h.mono (Icc_subset_Icc le_rfl hxa.2))
  choose! U hU kU using hx
  refine ⟨U, Metric.tendstoUniformlyOn_iff.mpr ?_, ?_⟩
  · intro ε he
    have hp := mul_pos hreg.pos he
    filter_upwards [d, Metric.tendstoUniformlyOn_iff.mp h _ (half_pos hp)] with i di hi
    intro x hxa
    have u := Closure.exact (r := r) (a := x) P V
      (fun _ hy => di _ (Icc_subset_Icc le_rfl hxa.2 hy))
    rw [dist_eq_norm]
    apply lt_of_mul_lt_mul_left _ hreg.pos.le
    refine ((kU x hxa).bound u (hreg.restrict hxa) ?_).trans_lt (half_lt_self hp)
    intro y hy
    rw [← dist_eq_norm]
    exact (hi y (Icc_subset_Icc le_rfl hxa.2 hy)).le
  · intro x hxa
    refine ⟨kU x hxa, ?_, ?_⟩
    · intro hp
      apply tendsto_nhds_unique ((hU x hxa).const_mul (V x))
      simpa [operator, TransportEstimate.applyOp, hp] using h.tendsto_at hxa
    · intro hp
      apply (((h.tendsto_at hxa).sub ((hU x hxa).const_mul (V x))).div_const
        (P x : ℂ)).congr'
      filter_upwards with i
      simp [operator, TransportEstimate.applyOp, hp]

end TransportLimit
