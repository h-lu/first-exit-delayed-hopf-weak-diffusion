module

public import HopfSolutions.Proof.FinishParity

/-! Closing both budgets from the local estimates on any initial slab. -/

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

def expense (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  max L (max (oddFee a b ρ C K L H) (zeroCost a b χ₀ ρ C K L H))

def required (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  max 2 (max (oddRoom a b ρ C K H) (threshold (expense a b χ₀ ρ C K L H)))

lemma tiny_here (hs : Shape a b η B F) (hl : Levels a χ₀ ρ κ C K L H)
    (hg : required a b χ₀ ρ C K L H ≤ b.Kstar) (ht : t ∈ triangle a F.left F.right) :
    tiny η (F.dist a t) (expense a b χ₀ ρ C K L H) :=
  tiny_of hs ht (hl.Lpos.trans_le (le_max_left ..)) (max_le_iff.mp (max_le_iff.mp hg).2).2

lemma tiny_base (hs : Shape a b η B F) (hl : Levels a χ₀ ρ κ C K L H)
    (hg : required a b χ₀ ρ C K L H ≤ b.Kstar) (ht : t ∈ triangle a F.left F.right) :
    tiny η (F.dist a t) K :=
  (tiny_here hs hl hg ht).mono (hl.base.trans (le_max_left ..))

namespace Slab
variable {h : Scene a b η χ χ₀ ρ κ C K L H F} (good : ZeroMode.Prepared h)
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

lemma even (hr : Reserve a C K) (ht : t ∈ h.region)
    (hs : tiny η (F.dist a t) (expense a b χ₀ ρ C K L H)) :
    Mass (bigDegree b η) (F.rad b η t.re) (part false η (h.U t)) (K/4) := by
  have hx := h.range ht.1
  have hw := spare h.valid hx (h.wpos ht.1).le (h.spare _ ht.1) good.spare
  have hz := (hs.mono (le_max_of_le_right (le_max_right ..))).power hx (ZeroMode.Prepared.zero_pos h).le
  have he := h.tail ht false
  rw [show order false = 2 by rfl,amp_sq hx.rp,mul_assoc,← div_eq_mul_inv] at he
  exact even_small h.valid hr hw (fun i => (good.global ht i).trans hz)
    (he.mono ((hs.mono (le_max_left ..)).ratio hx h.level.Lpos.le))

theorem improve (hr : Reserve a C K) (hg : required a b χ₀ ρ C K L H ≤ b.Kstar)
    (ht : t ∈ h.region) : gauge a b η K F h.U t < 0 := by
  have hs := tiny_here h.shape h.level hg ht.1
  exact strict (h.wpos ht.1) (h.range ht.1) (h.slice.sol.solution.short _ ht.1) h.level.Kpos
    (odd good hr ht hs) (even good hr ht hs)
end Slab

end Completion
end DelayedHopf
