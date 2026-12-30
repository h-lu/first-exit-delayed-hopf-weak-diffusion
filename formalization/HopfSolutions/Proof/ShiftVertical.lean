module

public import HopfSolutions.Proof.ShiftLoss

/-! Conversion of the Cauchy–Riemann defect to the horizontal fast vector field. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Shift

open Tracks Spectral Passage Growth Dependence Recenter
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

variable {Y Z : ℝ → Jet} {T : ℝ} {π₀ : Channel → ℤ → ℂ}

open Sweep

def corrector (a : Data) (c : ℂ) (J : Jet) : Jet :=
  fun i n => (-Complex.I*c/velocity a i n) • J i n

lemma speed_lower (ha : a.Valid) (i n) : 1 ≤ ‖velocity a i n‖ := by
  rw [← (velocity_slope ha i n).1]
  exact Complex.re_le_norm _

lemma corrector_budget (ha : a.Valid) (hr : 0 ≤ r) (hc : ‖c‖ ≤ K)
    (hp : Fast.Budget m r A J) :
    Fast.Budget m r (K*A) (corrector a c J) := by
  apply multiply hr hp ((norm_nonneg _).trans hc)
  intro i n
  rw [norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul]
  exact (div_le_self (norm_nonneg _) (speed_lower ha i n)).trans hc

lemma corrector_eq (ha : a.Valid) (he : 0 < η) (hd : d ≤ m)
    (χ : ℝ) (X : Space) (ξ c z : ℂ) (U V : ℂ → Jet) (i n) :
    -Complex.I*c*V z i n d - c/η *
      Modulated.rhs a η χ X ξ (Initial.sectionTime a η (z+delta a η X ξ)) (U z) i n d -
      corrector a c (defect a (param a η χ X ξ m) U V z) i n d = 0 := by
  have hh : drift (param a η χ X ξ m) z (U z) i n d = _ :=
    Sweep.plain_exact he hd χ X ξ U z (U z) i n
  change _ - (-Complex.I*c/velocity a i n) * defect a _ U V z i n d = 0
  rw [defect_entry,hh]
  have hv : velocity a i n ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (speed_lower ha i n))
  have hη := Complex.ofReal_ne_zero.mpr he.ne'
  field_simp
  ring_nf
  simp [Complex.I_sq]

lemma translate (ha : a.Valid) (he : 0 < η) (hj : j ≤ m)
    (χ : ℝ) (X : Space) (ξ c z : ℂ) (U : ℂ → ℂ → Jet) (V : ℂ → Jet) :
    truncate j (diff a η χ X ξ c (Initial.sectionTime a η (z+delta a η X ξ)) j (fun w => U w z)) =
      truncate j (remainder c (fun w => U w z) ξ (V z) +
        corrector a c (defect a (param a η χ X ξ m) (U ξ) V z)) := by
  funext i n d
  by_cases hd : d ≤ j
  · simp only [truncate,ite_eq_left hd,diff,remainder,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    linear_combination corrector_eq ha he (hd.trans hj) χ X ξ c z (U ξ) V i n
  simp [truncate,hd]

open Sweep Metric
variable {A₀ : Waves} {W₀ : Space → Factors} {v : Quad} {u₀ : Trajectory}
variable {h₀ g₀ : ℝ} {d₀ : Settings a χ₀ h₀ g₀}
variable (e : Family d₀ b η χ B X u₀ A₀ W₀ v)
local notation "F₀" => (frame a b η χ X)
local notation "T₀" => (triangle a (Frame.left F₀) (Frame.right F₀))
local notation "S₀" => (ball (0:ℂ) d₀.s)
local notation "m₀" => (bigDegree b η)
local notation "r₀" => (b.Rstar*η)
include e

local notation "D₀" => (smallDegree η)
local notation "z₀" => ((Fast.tip a b η χ X:ℝ):ℂ)
local notation "U₀" => (fun w => e.U w z₀)
local notation "P₀" => (fun w => Fast.projection a b η χ X (e.U w))
local notation "c₀" => (deriv (delta a η X) ξ)
local notation "s₀" => (Initial.sectionTime a η (z₀+delta a η X ξ))

lemma horizontal (q : Recenter.Ready d₀ b η B) (hw : ξ ∈ S₀)
    (hj : D₀ ≤ m₀) (hc : ‖c₀‖ ≤ K) :
    Fast.Budget D₀ (η/2) (Real.exp (-B/η)+K*Real.exp (-B/η))
      (truncate D₀ (diff a η χ X ξ c₀ s₀ D₀ U₀)) := by
  have hs := e.slice (mem_ball_zero_iff.mp hw)
  have h := hs.room
  have hz := axis h.valid e.contains
  have hr := rad_lower F₀ h.Rpos h.ep h.spare hz.2.1
  have hl := (half_pos h.ep).le
  have h₁ := basic e q hw hz
  have h₂ := Fast.budget_of (h.lower hr).le (hs.defect_bound ⟨hz,hz.2.1⟩)
  have hη := le_mul_of_one_le_left h.ep.le h.Rgt.le
  have h₃ : Fast.Budget m₀ (η/2) (Real.exp (-B/η)) (field e ξ z₀) :=
    ⟨h₁.cut,Fast.narrow_control le_rfl ⟨hl,by gcongr⟩ h₁.bound⟩
  have h₄ := h₃.add hl (corrector_budget h.valid hl hc
    ⟨h₂.cut,Fast.narrow_control le_rfl ⟨hl,(half_le_self h.ep.le).trans (hη.trans hr)⟩ h₂.bound⟩)
  rw [translate h.valid h.ep hj χ X ξ c₀ z₀ e.U (e.V ξ)]
  exact Fast.cut_control hl (Fast.narrow_control hj ⟨hl,le_rfl⟩ h₄.bound)

def error (a : Data) (b : Setup) (η B K : ℝ) :=
  Real.exp (-B/η)+K*Real.exp (-B/η) + tail a b η K

theorem translated (q : Recenter.Ready d₀ b η B) (hw : ξ ∈ S₀)
    (hj : D₀ ≤ m₀) (hc : ‖c₀‖ ≤ K) :
    Mass D₀ (η/2) (error a b η B K) (diff a η χ X ξ c₀ s₀ D₀ P₀) := by
  have h := (e.slice (mem_ball_zero_iff.mp hw)).room
  have hp := jet e (axis h.valid e.contains) hw
  have hη := le_mul_of_one_le_left h.ep.le h.Rgt.le
  have ht := projection_error h hj
    ⟨hp.cut,Fast.narrow_control le_rfl ⟨h.ep.le,hη⟩ hp.bound⟩ hc
  have hr := (half_pos h.ep).le
  unfold Fast.projection
  rw [diff_cut h.ep,add_assoc]
  exact (mass hr (horizontal e q hw hj hc)).add hr ht

end Shift
end DelayedHopf
