module

public import HopfSolutions.Proof.FinishSmall

/-! Improvement of the two scaled norms using the model and the forced coefficient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Completion

open Passage Tracks Spectral Carrier Scaled Modal Segment ZeroMode
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}
variable {D Y w₀ R₀ M₀ : ℝ} {n : ℤ} {q : Bool} {u₀ : Trajectory} {J₀ : DiskFlow.Pair}

structure Reserve (a : Data) (C K : ℝ) : Prop where
  field : 1 ≤ K
  carrier : 64*C ≤ K
  forcing : 8*sourceSize a ≤ K

lemma Reserve.source (h : Reserve a C K) : sourceSize a ≤ K := by
  linarith [h.field,h.forcing]

lemma odd_small (hr : Range η r) (hw : 0 ≤ w) (hk : 1 ≤ K) (hc : 64*C ≤ K)
    (hp : Each m w P (2*C*amp r))
    (hd : Mass m w (part true η J-duo 1 P) (1/8*amp r)) :
    Mass m w (part true η J) (K/4*amp r) := by
  have ht := hd.add (hp.one hw) hw
  rw [sub_add_cancel] at ht
  apply ht.mono
  linarith only [mul_le_mul_of_nonneg_right hk hr.ap.le,mul_le_mul_of_nonneg_right hc hr.ap.le]

lemma even_small (ha : a.Valid) (hk : Reserve a C K) (hw : w ∈ Icc 0 (a.σ/4))
    (hh : ∀ i, pnorm m w (bottom η J i-forced a X i) ≤ 1/64)
    (ht : Mass m w (Scaled.tail false η J) (1/64)) :
    Mass m w (part false η J) (K/4) := by
  have hg (i) : pnorm m w (bottom η J i) ≤ 1/64+sourceSize a := by
    have hv := (pnorm_add hw.1 ..).trans (add_le_add (hh i) (forced_size ha hw X i m))
    rwa [sub_add_cancel] at hv
  rw [part_false]
  exact ((spike_mass hw.1 hg).add ht hw.1).mono (by linarith only [hk.field,hk.forcing])

lemma spare (ha : a.Valid) (hr : Range η r) (hw : 0 ≤ w) (hg : 8*w ≤ κ*r)
    (hk : κ ≤ a.σ/2) : w ∈ Icc 0 (a.σ/4) := by
  have hv := (mul_le_mul_of_nonneg_right hk hr.rp.le).trans
    (mul_le_of_le_one_right (half_pos ha.σ_pos).le hr.cap)
  exact ⟨hw,by linarith only [hg,hv,hw]⟩

lemma start_odd (hs : Edge.Start a η χ W v X m t w K J)
    (hl : Lines J) (hw : 0 ≤ w) (hr : Range η r) (ht : tiny η r K) (hk : 1 ≤ K)
    (hv : 64*C ≤ K) (hp : Each m w (Field.coefficients a η χ W v X .outer t) (2*C*amp r)) :
    Mass m w (part true η J) (K/4*amp r) := by
  have hh : Each m w (carriers η J - Field.coefficients a η χ W v X .outer t) (K*η) := hs.central
  have he : Mass m w (Scaled.tail true η J) (K*η) := ⟨tail_lines hl _ _,hs.high _⟩
  have hd := (hh.one hw).add he hw
  rw [duo_sub,sub_add_eq_add_sub,← part_true] at hd
  exact odd_small hr hw hk hv hp (hd.mono
    (by linarith only [ht.plain hr (zero_le_one.trans hk),hr.a1]))

lemma start_even (ha : a.Valid) (hs : Edge.Start a η χ W v X m t w K J)
    (hl : Lines J) (hw : w ∈ Icc 0 (a.σ/4)) (hr : Range η r)
    (ht : tiny η r K) (hk : Reserve a C K) :
    Mass m w (part false η J) (K/4) := by
  have he := ht.plain hr (zero_le_one.trans hk.field)
  have hh : Mass m w (Scaled.tail false η J) (K*η) := ⟨tail_lines hl _ _,hs.high _⟩
  exact even_small ha hk hw (fun i => (hs.zero i).trans he) (hh.mono he)

end Completion
end DelayedHopf
