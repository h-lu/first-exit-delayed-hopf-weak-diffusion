module

public import HopfSolutions.Proof.ReturnOuter

/-! The small signed energy offsets the entire coupling on the regular part. -/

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

lemma regular_edge (q : ZeroMode.Prepared h) (g : Estimates.Path h .direct z I)
    (hr : ∀ s ∈ I, ρ ≤ F.dist a (along z (ray a) s)) :
    Regular η (slopeK ρ L) (withPenalty a b χ₀ ρ C K L H)
      (energyK a b χ₀ ρ C K L H) (trackZ h .outer z) (fun s => ‖trackR h z s‖^2) I := by
  have hl := h.level.Lpos
  have hp := h.level.pos
  have ha := h.valid.p_pos
  have hk := spatialK_pos h
  refine ⟨h.ep,by unfold slopeK diagonalCost; positivity,
    by unfold withPenalty outerCost penalty; positivity,
    by unfold energyK; positivity,?_,?_⟩
  · intro s hs
    rw [abs_of_nonneg (sq_nonneg _)]
    exact energy_size q (g.stays hs) (hr s hs)
  intro s hs
  have hu : Atlas.Region a F ρ (along z (ray a) s) .outer := hr s hs
  obtain ⟨v,hd,hv⟩ := trackR_D q g hs (hr s hs)
  refine ⟨_,_,_,track_D g hs hu 0,hd.norm_sq,?_,?_⟩
  · rw [mul_zero,add_zero,ray,fast_re]
  apply (outer_load q (g.stays hs) (hr s hs)).trans
  have he := reflected_energy (z := trackR h z s) h.valid h.ep (ray_real a η) hv (crossK ρ L)
  unfold withPenalty
  simp only [trackZ,trackR] at he ⊢
  linarith only [he]

lemma exterior_change (q : ZeroMode.Prepared h) (ht : t ∈ h.region) (hr : ρ ≤ F.dist a t) :
    Link (changeCost a ρ L+1) η (‖Z h .outer .direct t 0‖) (raw0 h t) := by
  refine related (norm_nonneg _) (norm_nonneg _) h.ep.le (change_nn ..)
    ((value_change q ht (show Atlas.Region a F ρ t .outer from hr) .direct).trans ?_)
  rw [div_eq_mul_inv,← amp_sq (h.range ht.1).rp]
  exact change_le a L h.level.pos hr h.ep le_rfl

def exteriorK (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  chain (chain (changeCost a ρ L+1)
    (regularFactor (slopeK ρ L) (withPenalty a b χ₀ ρ C K L H)
      (energyK a b χ₀ ρ C K L H) (Passage.span a))) (changeCost a ρ L+1)

lemma exterior_link (q : ZeroMode.Prepared h) (g : Estimates.Path h .direct z (Icc x y))
    (hx : x ≤ y) (hw : y-x ≤ Passage.span a)
    (hr : ∀ s ∈ Icc x y, ρ ≤ F.dist a (along z (ray a) s)) :
    Link (exteriorK a b χ₀ ρ C K L H) η
      (raw0 h (along z (ray a) x)) (raw0 h (along z (ray a) y)) := by
  have ht := (regular_edge q g hr).link hx hw
  have hv (s) (hs : s ∈ Icc x y) := exterior_change q (g.stays hs) (hr s hs)
  exact ((hv x (left_mem_Icc.mpr hx)).symm.join ht).join (hv y (right_mem_Icc.mpr hx))

end ReturnMap
end DelayedHopf
