module

public import HopfSolutions.Proof.SegmentRegions

/-! Changing the comparison on a closed overlap and reaching the transition from the entrance. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Segment

open Passage Tracks Spectral Carrier Scaled Modal
open DelayedHopf.Growth hiding amp

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}

variable {q : Patch}

def restart (a : Data) (b : Setup) (ρ C K H : ℝ) :=
  cost a b H K * amp ρ^3 + 2*C

def oddRoom (a : Data) (b : Setup) (ρ C K H : ℝ) :=
  max (requirement a b H K) (requirement a b H (restart a b ρ C K H))

def oddCost (a : Data) (b : Setup) (ρ C K H : ℝ) :=
  cost a b H K + cost a b H (restart a b ρ C K H) + 4*C

namespace Scene
variable (h : Scene a b η χ χ₀ ρ κ C K L H F)
include h

lemma pair_change (ht : t ∈ triangle a F.left F.right) (hr : ρ ≤ F.dist a t)
    (hp : Atlas.Region a F ρ t p) :
    Each (bigDegree b η) (F.rad b η t.re) (h.P p t-h.P .outer t) (2*C*η) := by
  have he := h.ep
  have hc := h.level.coeff
  by_cases hi : p = .outer
  · rw [hi,sub_self]
    intro i j
    simp only [Pi.zero_apply,pnorm_zero]
    positivity
  have hh := h.cover.transition t ht hr p hi hp
  have hx := h.rpos ht
  have hu := h.packet ht hp
  have hv := h.packet (p := .outer) ht hr
  intro i j
  have hd := (hh i j).poly hx (Ioc_subset_Icc_self (h.wmem ht)) (bigDegree b η)
  rw [Taylor.coef_sub ((hu.size i j).an hx) ((hv.size i j).an hx),← mul_assoc] at hd
  exact hd

lemma join (ht : t ∈ triangle a F.left F.right) (hp : Atlas.Region a F ρ t p)
    (hq : Atlas.Region a F ρ t q) :
    Each (bigDegree b η) (F.rad b η t.re) (h.P q t - h.P p t) (4*C*η) := by
  by_cases he : p = q
  · rw [he,sub_self]
    intro i j
    simp only [Pi.zero_apply,pnorm_zero]
    have := h.ep; have := h.level.coeff; positivity
  have hr := overlap h.valid h.size hp hq he
  have hh := (h.pair_change ht hr hq).sub (h.pair_change ht hr hp) (h.wpos ht).le
  rw [sub_sub_sub_cancel_right] at hh
  exact hh.mono (le_of_eq (by ring))

lemma first_piece (hz : z ∈ h.region) (hm : middle a F ρ z) :
    Piece h z .outer F.left z.re := by
  have hx := foot (one_slope h.valid) hz.1
  exact ⟨hz,le_rfl,le_rfl,far h.size (Or.inl (start_left h.shape h.size hx.2)),
    fun _ hs => far h.size (middle_back hm hs.2)⟩

lemma first (hk : oddRoom a b ρ C K H ≤ b.Kstar) (hz : z ∈ h.region) (hm : middle a F ρ z) :
    Each (bigDegree b η) (F.rad b η z.re) (error η (h.P .outer z) (h.U z))
      (cost a b H K*improved η (F.dist a z)) := by
  have he := (h.start _ (foot (one_slope h.valid) hz.1)).central
  rw [(one_slope h.valid).re] at he
  have hh := (h.first_piece hz hm).close hz.1.1 h.level.Kpos.le
    (max_le_iff.mp hk).1 he
  simpa only [Y,passageError,along_top] using hh

lemma restart_pos : 0 < restart a b ρ C K H :=
  add_pos (mul_pos (cost_pos a b H h.level.Kpos.le) (pow_pos (amp_pos h.level.pos) _))
    (mul_pos zero_lt_two h.level.coeff)

lemma odd_pos : 0 < oddCost a b ρ C K H :=
  add_pos (add_pos (cost_pos a b H h.level.Kpos.le) (cost_pos a b H h.restart_pos.le))
    (mul_pos (by norm_num) h.level.coeff)
end Scene


namespace Scene
variable (h : Scene a b η χ χ₀ ρ κ C K L H F)
include h

lemma restart_bound (hk : oddRoom a b ρ C K H ≤ b.Kstar) (hz : z ∈ h.region)
    (hm : middle a F ρ z) (hp : Atlas.Region a F ρ z p) :
    Each (bigDegree b η) (F.rad b η z.re) (error η (h.P p z) (h.U z))
      (restart a b ρ C K H * η) := by
  have ht := h.first hk hz hm
  have hr := far h.size hm
  have hg := ht.sub (h.pair_change hz.1 hr hp) (h.wpos hz.1).le
  rw [error,sub_sub_sub_cancel_right] at hg
  apply hg.mono
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (h.range hz.1).ap.le (amp_anti h.level.pos hr) 3)
    (mul_pos (cost_pos a b H h.level.Kpos.le) h.ep).le
  unfold restart improved
  linarith only [hh]

lemma fixed_choice (hk : oddRoom a b ρ C K H ≤ b.Kstar) (hz : z ∈ h.region) :
    ∃ q, Atlas.Region a F ρ z q ∧
      Each (bigDegree b η) (F.rad b η z.re) (error η (h.P q z) (h.U z))
        ((cost a b H K+cost a b H (restart a b ρ C K H))*improved η (F.dist a z)) := by
  have hr := h.range hz.1
  have ht := hr.ep.le.trans hr.lower
  by_cases hm : middle a F ρ z
  · exact ⟨.outer,far h.size hm,(h.first hk hz hm).mono (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (cost_pos a b H h.restart_pos.le).le) ht)⟩
  obtain ⟨x,p,hx,hw,hp⟩ := partition h.shape h.size hz.1 hm
  have hg : Piece h z p x z.re := ⟨hz,hx.1,le_rfl,far h.size hw,hp⟩
  have hv := left_mem_Icc.mpr hx.2
  have hf := h.restart_bound hk (hg.route.stays hv) hw (hp x hv)
  rw [(one_slope h.valid).re] at hf
  have hh := hg.close hx.2 h.restart_pos.le (max_le_iff.mp hk).2 hf
  unfold Y passageError at hh
  rw [along_top] at hh
  exact ⟨p,by simpa using hp z.re (right_mem_Icc.mpr hx.2),
    hh.mono (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (cost_pos a b H h.level.Kpos.le).le) ht)⟩

theorem carriers (hk : oddRoom a b ρ C K H ≤ b.Kstar) (hz : z ∈ h.region)
    (hp : Atlas.Region a F ρ z p) :
    Each (bigDegree b η) (F.rad b η z.re) (error η (h.P p z) (h.U z))
      (oddCost a b ρ C K H * improved η (F.dist a z)) := by
  obtain ⟨q,hq,he⟩ := h.fixed_choice hk hz
  have hh := he.sub (h.join hz.1 hq hp) (h.wpos hz.1).le
  rw [error,sub_sub_sub_cancel_right] at hh
  apply hh.mono
  rw [oddCost,add_mul _ (4*C)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.range hz.1).lower
    (mul_pos (by norm_num : (0:ℝ)<4) h.level.coeff).le)

theorem odd (hk : oddRoom a b ρ C K H ≤ b.Kstar) (hz : z ∈ h.region)
    (hp : Atlas.Region a F ρ z p) :
    Mass (bigDegree b η) (F.rad b η z.re) (part true η (h.U z)-duo 1 (h.P p z))
      ((4*oddCost a b ρ C K H+L) * improved η (F.dist a z)) := by
  have hw := (h.wpos hz.1).le
  have hh := (h.carriers hk hz hp).one hw
  rw [error,duo_sub] at hh
  rw [part_true,add_sub_right_comm]
  exact (hh.add (h.tail hz true) hw).mono (le_of_eq
    (by unfold improved; rw [show order true = 3 by rfl]; ring))
end Scene
end Segment
end DelayedHopf
