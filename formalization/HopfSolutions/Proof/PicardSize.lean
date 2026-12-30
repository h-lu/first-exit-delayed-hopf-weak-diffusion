module

public import HopfSolutions.Proof.PicardFrame

/-! Uniform orders in eighth powers of the small parameter, on open complex patches. -/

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

def Controlled (d : Frame) (r B : ℝ) (F : ℝ → ℂ → ℂ) : Prop :=
  ∀ t ∈ (life d.η), ∀ z ∈ patch d r, ‖F t z‖ ≤ B

def Size (l : Filter Frame) (r : ℝ) (n : ℕ) (F : Family) : Prop :=
  ∃ B > (0:ℝ), ∀ᶠ d in l, Controlled d r (B*scale d n) (F d)

def Vanishes (l : Filter Frame) := Tendsto Frame.η l (𝓝[>] (0:ℝ))

lemma Vanishes.small (hl : Vanishes l) (hn : 0 < n) (B : ℝ) (hv : 0 < v) :
    ∀ᶠ d in l, B*scale d n ≤ v := by
  have h : (0:ℝ) < (n:ℝ)/8 := by positivity
  filter_upwards [hl.eventually ((Logistic.scale_mul h B).eventually_le_const hv)] with d hd
  rwa [scale_eq]

namespace Size

lemma zero (l r n) : Size l r n 0 := by
  refine ⟨1,one_pos,Eventually.of_forall (fun d _ _ _ _ => ?_)⟩
  simpa only [Pi.zero_apply,norm_zero,one_mul] using (scale_pos d n).le

variable (h : Size l r n F)
include h

lemma narrow (hr : R ≤ r) : Size l R n F := by
  obtain ⟨B,hB,hf⟩ := h
  exact ⟨B,hB,hf.mono fun _ hd t ht z hz => hd t ht z (patch_mono hr hz)⟩

lemma weaken (hn : m ≤ n) : Size l r m F := by
  obtain ⟨B,hB,hf⟩ := h
  exact ⟨B,hB,hf.mono fun d hd t ht z hz => (hd t ht z hz).trans
    (mul_le_mul_of_nonneg_left (scale_mono d hn) hB.le)⟩

lemma bounded : Size l r 0 F := h.weaken (Nat.zero_le _)

lemma small (hl : Vanishes l) (hn : 0 < n) (hv : 0 < v) :
    ∀ᶠ d in l, Controlled d r v (F d) := by
  obtain ⟨B,_,hf⟩ := h
  filter_upwards [hf,hl.small hn B hv] with d hd ht t ht' z hz
  exact (hd _ ht' _ hz).trans ht

lemma congr (he : ∀ᶠ d in l, ∀ t ∈ (life d.η), ∀ z ∈ patch d r, F d t z = G d t z) :
    Size l r n G := by
  obtain ⟨B,hB,hf⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [hf,he] with d hd ht t ht' z hz
  exact (congrArg norm (ht _ ht' _ hz)).symm.le.trans (hd _ ht' _ hz)

end Size

end Picard
end DelayedHopf
