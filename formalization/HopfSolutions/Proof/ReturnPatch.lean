module

public import HopfSolutions.Proof.ReturnLink

/-! Restoring the algebraic correction at both ends of the upper patch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ReturnMap

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part
open ZeroMode ZeroMode.Estimates ZeroMode.Scalar

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}

def raw0 (h : Scene a b η χ χ₀ ρ κ C K L H F) (t : ℂ) := ‖Estimates.gap h .direct t 0‖
def moment0 (h : Scene a b η χ χ₀ ρ κ C K L H F) (t : ℂ) :=
  raw0 h t * power (F.dist a t)

lemma patch_change (q : ZeroMode.Prepared h) (ht : t ∈ h.region) (hp : Atlas.Region a F ρ t p)
    (hδ : 0 < δ) (hd : δ ≤ F.dist a t) :
    Link (correctionCost a L+1) (η*scale3 δ) (‖Z h p .direct t 0‖*power (F.dist a t))
      (moment0 h t) := by
  have hr := (h.range ht.1).rp
  have hw := power_pos hr
  have hD := scale_pos hδ
  have he := h.ep
  have hc := correction_nn a L
  unfold moment0 raw0
  apply related (by positivity) (by positivity) (by positivity) hc
  rw [← sub_mul,abs_mul,abs_of_pos hw]
  calc
    _ ≤ (correctionCost a L*η/F.dist a t)*power (F.dist a t) :=
      mul_le_mul_of_nonneg_right (value_change q ht hp _) hw.le
    _ = correctionCost a L*(η*scale3 (F.dist a t)) := by unfold scale3; ring
    _ ≤ _ := by have := scale_anti hδ hd; gcongr

def patchCost (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  chain (chain (correctionCost a L+1)
    ((16*innerCost a b χ₀ ρ C K L H+1)*expand χ₀ (tipRate a b H))) (correctionCost a L+1)

lemma patch_link (q : ZeroMode.Prepared h) (ft : Flight h x z)
    (hy : x-ρ ≤ y) (hz : y ≤ z.re) (hδ : 0 < δ)
    (hd : ∀ s ∈ Icc y z.re, δ ≤ F.dist a (along z (ray a) s)) :
    Link (patchCost a b χ₀ ρ C K L H) (η*scale3 δ)
      (moment0 h (along z (ray a) y)) (moment0 h z) := by
  have hi : Icc y z.re ⊆ Icc (x-ρ) z.re := Icc_subset_Icc_left hy
  have hx := left_mem_Icc.mpr hz
  have hu := right_mem_Icc.mpr hz
  have ht := (flight_flow q ft hi).two hz hδ (fun s hs => by
    rw [trackGap,ft.equal (hi hs)]; exact hd s hs)
  simp only [trackZ,trackGap,ft.equal (hi hx),ft.equal (hi hu)] at ht
  have ha := patch_change q (ft.route.stays (hi hx)) (ft.chart (hi hx)) hδ (hd y hx)
  have hb := patch_change q (ft.route.stays (hi hu)) (ft.chart (hi hu)) hδ (hd _ hu)
  have hc := inner_pos h
  have hl := scaled_link ha.left hb.left ha.cost
    (show 0 ≤ 16*innerCost a b χ₀ ρ C K L H by positivity)
    (show 0 ≤ expand χ₀ (tipRate a b H) from (Real.exp_pos _).le)
    (by convert ht.1 using 1; ring) (by convert ht.2 using 1; ring)
  have hf := (ha.symm.join hl).join hb
  rw [along_top] at hf
  exact hf

end ReturnMap
end DelayedHopf
