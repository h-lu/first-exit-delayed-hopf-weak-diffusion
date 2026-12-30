module

public import HopfSolutions.Proof.CentralBand

/-! Monotonicity of the frozen strip controls and the four simultaneous estimates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


variable {a : Data} {η r r' B B' K K' : ℝ} {z : ℂ} {F : Trace}

lemma StripBound.mono {f : ℤ → ℂ} (h : StripBound r B f)
    (hr : r' ≤ r) (hb : B ≤ B') : StripBound r' B' f := by
  have hp (m : ℤ) : Real.exp (r'*|(m:ℝ)|)*‖f m‖ ≤ Real.exp (r*|(m:ℝ)|)*‖f m‖ := by
    gcongr
  have hs := h.1.of_nonneg_of_le (fun j => by positivity) hp
  exact ⟨hs,(hs.tsum_le_tsum hp h.1).trans (h.2.trans hb)⟩

lemma TailBound.mono {S : Set ℤ} (h : TailBound a η F z r B S)
    (hr : r' ≤ r) (hb : B ≤ B') : TailBound a η F z r' B' S := by
  let w (s : ℝ) (n : ℤ) := if n ∈ S then
      (1+|(n:ℝ)|) * ∑ m ∈ offsets a η, Real.exp (s*|(m:ℝ)|) * ‖band a η F z n m‖
    else 0
  have hp (n : ℤ) : w r' n ≤ w r n := by
    unfold w
    split
    · gcongr
    · exact le_rfl
  have hs := h.1.of_nonneg_of_le (fun j => by unfold w; split <;> positivity) hp
  exact ⟨hs,(hs.tsum_le_tsum hp h.1).trans (h.2.trans hb)⟩

namespace Initial

abbrev Profiles := Side → ℂ → C(Space,ℂ)

def SectionNorm (a : Data) (η : ℝ) (F : Trace) (W : Profiles) (z : ℂ) (r K : ℝ) : Prop :=
  (∀ i : Side, StripBound r (K*η) fun m =>
    band a η F z i.sign m / (Real.sqrt η:ℂ) - fourierCoeff (W i z) m) ∧
  TailBound a η F z r (K*η*Real.sqrt η) {n | Odd n ∧ |n| ≠ 1} ∧
  (StripBound r (K*η) fun m => band a η F z 0 m / (η:ℂ)^2 + low a m) ∧
  TailBound a η F z r (K*η^3) {n | Even n ∧ n ≠ 0}

lemma SectionNorm.mono {W : Profiles} (h : SectionNorm a η F W z r K)
    (he : 0 < η) (hr : r' ≤ r) (hk : K ≤ K') : SectionNorm a η F W z r' K' :=
  ⟨fun i => (h.1 i).mono hr (by gcongr),h.2.1.mono hr (by gcongr),
    h.2.2.1.mono hr (by gcongr),h.2.2.2.mono hr (by gcongr)⟩

lemma Packets.section_norm (h : Packets a η r K z) (hr : 0 < r) (hK : 0 < K)
    (he : η ∈ Ioc 0 1) (hd : Real.exp (-r * (N a η:ℝ)) ≤ η^3) :
    SectionNorm a η (linearTrace a η) (free a η) z (r/2)
      (3*K*mass r*(1 + firstMass r)) := by
  have hη := he.1
  have hm := mass_pos hr
  have hf := first_pos hr
  have hp : 0 ≤ 3*K*η^3 := by positivity
  have hk : 3*K*mass r ≤ 3*K*mass r*(1+firstMass r) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have hk' : 3*K*mass r*firstMass r ≤ 3*K*mass r*(1+firstMass r) := by gcongr; linarith
  refine ⟨fun i => ?_,?_,?_,?_⟩
  · exact (strip_of hr (h.incident hr hK he i)).mono le_rfl (by
      rw [mul_right_comm (3*K)]
      exact mul_le_mul_of_nonneg_right hk hη.le)
  · apply (tail_of (a := a) (η := η) (z := z) (F := linearTrace a η)
      (S := {n | Odd n ∧ |n| ≠ 1}) hr hp (fun _ hn _ hh =>
        h.far hr hK he hd (by obtain ⟨k,hk⟩ := hn.1; omega) hn.2 hh)).mono le_rfl
    have hs : η^3 ≤ η*Real.sqrt η := calc
      _ ≤ η^2 := pow_le_pow_of_le_one hη.le he.2 (by decide)
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_left (eta_sqrt he) hη.le
    rw [mul_right_comm (3*K),mul_right_comm (3*K*mass r),mul_assoc _ η]
    exact mul_le_mul hk' hs (by positivity) (by positivity)
  · apply (strip_of hr (h.middle hr hK he hd)).mono le_rfl
    rw [mul_right_comm (2*K)]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hk) hη.le
    gcongr
    norm_num
  · apply (tail_of (a := a) (η := η) (z := z) (F := linearTrace a η)
      (S := {n | Even n ∧ n ≠ 0}) hr hp (fun n hn _ hh => h.far hr hK he hd hn.2
        (by
          intro h1
          obtain ⟨k,hk⟩ := hn.1
          rcases le_total 0 n with hu | hu
          · rw [abs_of_nonneg hu] at h1; omega
          · rw [abs_of_nonpos hu] at h1; omega) hh)).mono le_rfl
    rw [mul_right_comm (3*K),mul_right_comm (3*K*mass r)]
    exact mul_le_mul_of_nonneg_right hk' (by positivity)

end Initial
end DelayedHopf
