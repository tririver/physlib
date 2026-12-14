/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Physlib.QFT.PerturbationTheory.WickContraction.Sign.Basic
public import PhyslibAlpha.QFT.InIn.Graded
public import PhyslibAlpha.QFT.Wick.Graph
public import PhyslibAlpha.QFT.Wick.WickEquiv

/-!
# Statistics of contour contractions

## i. Overview

The contour orders the two operators on a line. The Wick sign separately
accounts for bringing the paired operators together in the original word.

## ii. Key results

- `gradedPropagator_eq_propagator_exchangeSign` reads the exchange sign from Physlib.
- `signedGraphs` labels each connected contraction with its native Wick sign.

## iii. Table of contents

- A. Exchange within a line
- B. Signs of partner maps

## iv. References

- Physlib, `FieldStatistic.exchangeSign` and `WickContraction.sign`.
-/

@[expose] public noncomputable section
namespace QFT.Wick

/-!
## A. Exchange within a line
-/

lemma gradedPropagator_eq_propagator_exchangeSign (a b : FieldStatistic) (later l r : Bool)
    (P : InIn.Pair) :
    InIn.gradedPropagator (decide (a = .fermionic ∧ b = .fermionic)) later l r P =
      InIn.propagator later l r P.greater (FieldStatistic.exchangeSign a b * P.lesser) := by
  cases a <;> cases b <;> simp [InIn.gradedPropagator, FieldStatistic.exchangeSign]

/-!
## B. Signs of partner maps
-/

variable {𝓕 : FieldSpecification} {n : ℕ}

/-- The Wick permutation sign in the original slot order, before drawing the graph. -/
def pairingSign (w : Word 𝓕.FieldOp n) {ok : Fin w.length → Fin w.length → Bool}
    {p : Partners w} (hp : p ∈ pairings ok) : ℂ :=
  WickContraction.sign (w.map Slot.field) (by rw [List.length_map]; exact toFullContraction hp)

/-- Forget connectivity and loop order while retaining the field and site restrictions. -/
lemma mem_pairings_of_mem_contractions {α : Type} {ok : α → α → Bool} {ℓ : ℕ}
    {w : Word α n} {p : Partners w} (hp : p ∈ contractions ok ℓ w) :
    p ∈ pairings (compatible ok w) :=
  mem_pairings.mpr (mem_contractions.mp hp).1

/-- Keep the operator order used to construct a labelled graph. -/
def signedGraphs (ok : 𝓕.FieldOp → 𝓕.FieldOp → Bool) (ℓ : ℕ) (w : Word 𝓕.FieldOp n) :=
  (contractions ok ℓ w).attach.map fun p =>
    (pairingSign w (mem_pairings_of_mem_contractions p.property), graph w p.val)

lemma signedGraphs_graphs (ok : 𝓕.FieldOp → 𝓕.FieldOp → Bool) (ℓ : ℕ) (w : Word 𝓕.FieldOp n) :
    (signedGraphs ok ℓ w).map Prod.snd = loopGraphs ok ℓ w := by
  simp [signedGraphs, loopGraphs, Function.comp_def]

end QFT.Wick
