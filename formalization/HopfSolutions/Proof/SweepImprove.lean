module

public import HopfSolutions.Proof.SweepGauge

/-! Strict improvement of the two budgets by the coupled conjugate comparison. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Passage Tracks Carrier Scaled Modal
open DelayedHopf.Growth hiding amp part
open Segment
open Spectral hiding second

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c ξ : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}

variable {n : ℤ}

open ZeroMode
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

open Completion
variable {D Y w₀ R₀ M₀ : ℝ} {q : Bool} {u₀ : Trajectory} {J₀ : DiskFlow.Pair}

lemma even_small (ha : a.Valid) (hξ : ‖ξ‖ ≤ a.σ/4) (hk : Reserve a C K) (hw : w ∈ Icc 0 (a.σ/8))
    (hh : ∀ i, pnorm m w (bottom η J i-Modulated.forced a X ξ i) ≤ 1/64)
    (ht : Mass m w (Scaled.tail false η J) (1/64)) :
    Mass m w (part false η J) (K/4) := by
  have hg (i) : pnorm m w (bottom η J i) ≤ 1/64+sourceSize a := by
    have hv := (pnorm_add hw.1 ..).trans (add_le_add (hh i) (Modulated.forced_size ha hξ hw X i m))
    rwa [sub_add_cancel] at hv
  rw [part_false]
  exact ((spike_mass hw.1 hg).add ht hw.1).mono (by linarith only [hk.field,hk.forcing])

lemma spare (ha : a.Valid) (hr : Range η r) (hw : 0 ≤ w) (hg : 8*w ≤ κ*r)
    (hk : κ ≤ a.σ/4) : w ∈ Icc 0 (a.σ/8) := by
  have hv := (mul_le_mul_of_nonneg_right hk hr.rp.le).trans
    (mul_le_of_le_one_right (show 0 ≤ a.σ/4 by have := ha.σ_pos; positivity) hr.cap)
  exact ⟨hw,by linarith only [hg,hv,hw]⟩

lemma start_odd (hs : Start a η χ W v X ξ m t w K J)
    (hl : Lines J) (hw : 0 ≤ w) (hr : Range η r) (ht : tiny η r K) (hk : 1 ≤ K)
    (hv : 64*C ≤ K) (hp : Each m w (Moving.field a η χ W v X ξ .outer t) (2*C*amp r)) :
    Mass m w (part true η J) (K/4*amp r) := by
  have hh : Each m w (carriers η J - Moving.field a η χ W v X ξ .outer t) (K*η) := hs.central
  have he : Mass m w (Scaled.tail true η J) (K*η) := ⟨tail_lines hl _ _,hs.high _⟩
  have hd := (hh.one hw).add he hw
  rw [duo_sub,sub_add_eq_add_sub,← part_true] at hd
  exact odd_small hr hw hk hv hp (hd.mono
    (by linarith only [ht.plain hr (zero_le_one.trans hk),hr.a1]))

lemma start_even (ha : a.Valid) (hξ : ‖ξ‖ ≤ a.σ/4) (hs : Start a η χ W v X ξ m t w K J)
    (hl : Lines J) (hw : w ∈ Icc 0 (a.σ/8)) (hr : Range η r)
    (ht : tiny η r K) (hk : Reserve a C K) :
    Mass m w (part false η J) (K/4) := by
  have he := ht.plain hr (zero_le_one.trans hk.field)
  have hh : Mass m w (Scaled.tail false η J) (K*η) := ⟨tail_lines hl _ _,hs.high _⟩
  exact even_small ha hξ hk hw (fun i => (hs.zero i).trans he) (hh.mono he)

namespace Slab
variable {h : Scene a b η χ χ₀ ρ κ C K L H F} (good : Sweep.Prepared h)
include good

lemma odd (hr : Reserve a C K) (ht : t ∈ h.region)
    (hs : tiny η (F.dist a t) (expense a b χ₀ ρ C K L H)) :
    Mass (bigDegree b η) (F.rad b η t.re) (part true η (h.U t)) (K/4*amp (F.dist a t)) := by
  have hp := Atlas.choose h.valid h.size F t
  have hh := h.odd good.odd ht hp
  have hx := h.range ht.1
  have hv := h.level.Lpos
  have hn : 0 ≤ oddFee a b ρ C K L H := by
    have := h.odd_pos; unfold oddFee; positivity
  have hy := (hs.mono (le_max_of_le_right (le_max_left ..))).ratio hx hn
  apply odd_small hx (h.wpos ht.1).le hr.field hr.carrier (h.model ht.1 hp)
  apply hh.mono
  rw [improved,show η*amp (F.dist a t)^3 = η*amp (F.dist a t)^2*amp (F.dist a t) by ring,
    amp_sq hx.rp,← div_eq_mul_inv,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hy.trans (by norm_num)) hx.ap.le

lemma even (hp : Paired h) (hr : Reserve a C K) (ht : t ∈ h.region)
    (hs : tiny η (F.dist a t) (expense a b χ₀ ρ C K L H)) :
    Mass (bigDegree b η) (F.rad b η t.re) (part false η (h.U t)) (K/4) := by
  have hx := h.range ht.1
  have hw := Sweep.spare h.valid hx (h.wpos ht.1).le (h.spare _ ht.1) good.spare
  have hz := (hs.mono (le_max_of_le_right (le_max_right ..))).power hx (Sweep.Prepared.zero_pos h).le
  have he := h.tail ht false
  rw [show order false = 2 by rfl,amp_sq hx.rp,mul_assoc,← div_eq_mul_inv] at he
  exact even_small h.valid h.center hr hw (fun i => (good.global hp ht i).trans hz)
    (he.mono ((hs.mono (le_max_left ..)).ratio hx h.level.Lpos.le))

theorem improve (hp : Paired h) (hr : Reserve a C K) (hg : required a b χ₀ ρ C K L H ≤ b.Kstar)
    (ht : t ∈ h.region) : gauge a b η K F h.U t < 0 := by
  have hs := tiny_here h.shape h.level hg ht.1
  exact strict (h.wpos ht.1) (h.range ht.1) (h.slice.sol.solution.short _ ht.1) h.level.Kpos
    (odd good hr ht hs) (even good hp hr ht hs)
end Slab

end Sweep
end DelayedHopf
