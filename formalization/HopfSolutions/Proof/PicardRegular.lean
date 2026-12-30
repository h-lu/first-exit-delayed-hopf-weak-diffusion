module

public import HopfSolutions.Proof.PicardAlgebra

/-! Separate analyticity in displacement and continuity in physical time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Picard

open Metric Persist
variable {a : Data} {η χ s t r R x y v δ A B C D H K M P : ℝ}
variable {X : Space} {f g : ℂ → ℂ} {u : Trajectory} {z w : ℂ} {n m : ℕ}

variable {d : Frame} {l : Filter Frame} {F G U W V : Family}

structure RegularAt (d : Frame) (r : ℝ) (F : ℝ → ℂ → ℂ) : Prop where
  space : ∀ t ∈ (life d.η), ∀ z ∈ patch d r, AnalyticAt ℂ (F t) z
  time : ∀ z ∈ patch d r, ContinuousOn (fun t => F t z) (life d.η)

def Regular (l : Filter Frame) (r : ℝ) (F : Family) :=
  ∀ᶠ d in l, RegularAt d r (F d)

namespace Regular

lemma fixed (l r c) : Regular l r (Picard.fixed c) :=
  Eventually.of_forall fun _ => ⟨fun _ _ _ _ => analyticAt_const, fun _ _ => continuousOn_const⟩

lemma zero (l r) : Regular l r 0 := fixed l r 0
lemma one (l r) : Regular l r 1 := fixed l r 1

variable (h : Regular l r F)
include h

lemma narrow (hr : R ≤ r) : Regular l R F :=
  h.mono fun _ hf => ⟨fun _ ht _ hz => hf.space _ ht _ (patch_mono hr hz),
    fun _ hz => hf.time _ (patch_mono hr hz)⟩

lemma add (hg : Regular l r G) : Regular l r (F+G) :=
  (h.and hg).mono fun _ ⟨hf,hg⟩ => ⟨fun _ ht _ hz =>
    (hf.space _ ht _ hz).add (hg.space _ ht _ hz),
    fun _ hz => (hf.time _ hz).add (hg.time _ hz)⟩

lemma neg : Regular l r (-F) :=
  h.mono fun _ hf => ⟨fun _ ht _ hz => (hf.space _ ht _ hz).neg,fun _ hz => (hf.time _ hz).neg⟩

lemma sub (hg : Regular l r G) : Regular l r (F-G) := by
  rw [sub_eq_add_neg]
  exact h.add hg.neg

lemma mul (hg : Regular l r G) : Regular l r (F*G) :=
  (h.and hg).mono fun _ ⟨hf,hg⟩ => ⟨fun _ ht _ hz =>
    (hf.space _ ht _ hz).mul (hg.space _ ht _ hz),
    fun _ hz => (hf.time _ hz).mul (hg.time _ hz)⟩

lemma reflected : Regular l r (rev F) :=
  h.mono fun _ hf => ⟨fun _ ht _ hz => Modulated.reflected_an (hf.space _ ht _ (patch_conj hz)),
    fun _ hz => (hf.time _ (patch_conj hz)).star⟩

lemma paired : Regular l r (pair F) := h.add h.reflected

end Regular

end Picard
end DelayedHopf
