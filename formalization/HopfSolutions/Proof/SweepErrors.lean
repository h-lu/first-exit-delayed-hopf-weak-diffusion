module

public import HopfSolutions.Proof.SweepProject

/-! Residual scales for a complex source after truncation and mixed evolution. -/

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

variable {h₀ g₀ : ℝ}

open Fast

lemma partial_error (he : 0 < η) (hm : d ≤ m) (hr : r ∈ Icc 0 R)
    (a X ξ J i) :
    pnorm d r (residual a η (Modulated.supply a X ξ) (truncate d J) i) ≤
      η^2 * pnorm m R (bottom η J i - Modulated.forced a X ξ i) := by
  let v := bottom η J i - Modulated.forced a X ξ i
  have hu : pnorm m R ((η:ℂ)^2 • v) = η^2 * pnorm m R v := by
    rw [pnorm_scale,norm_pow,Complex.norm_real,Real.norm_of_nonneg he.le]
  refine le_trans (pnorm_narrow hm hr ?_) hu.le
  intro k hk
  simp only [Fast.residual,Fast.equilibrium,Modulated.forced,Pi.sub_apply,truncate,ite_eq_left hk,Pi.smul_apply,
    smul_eq_mul,v,Scaled.bottom,mul_sub]
  rw [mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr he.ne'))]
  ring

def wallCost (d₀ : Settings a χ₀ h₀ g₀) (b : Setup) :=
  |zeroCost a b χ₀ d₀.ρ d₀.C d₀.K d₀.L d₀.H|+1

def projectCost (d₀ : Settings a χ₀ h₀ g₀) (b : Setup) :=
  wallCost d₀ b / d₀.ρ^(2/3:ℝ)

lemma project_pos (d₀ : Settings a χ₀ h₀ g₀) (b : Setup) : 0 < projectCost d₀ b :=
  div_pos (by unfold wallCost; positivity) (Real.rpow_pos_of_pos d₀.cutoff.pos _)

def mixCost (d₀ : Settings a χ₀ h₀ g₀) (b : Setup) (D : ℝ) :=
  residualCost a χ₀ D (b.ball/2) (evenCost a d₀.K (forcingCost a)) (forcingCost a)

lemma total_pos (d₀ : Settings a χ₀ h₀ g₀) (hc : 0 < χ₀) (hd : 0 < D) (b) :
    0 < mixCost d₀ b D := by
  have ha := d₀.margins.valid
  have hp := ha.p_pos
  have hk := d₀.levels.Kpos
  have hf := forcing_pos ha
  have hu := norm_pos_iff.mpr (Data.Valid.Λ_ne (a := a))
  have he : 0 ≤ evenCost a d₀.K (forcingCost a) := by unfold evenCost; positivity
  exact add_pos_of_pos_of_nonneg (div_pos hf hu)
    (div_nonneg (extra_nonneg ha hc.le hd.le he _) hp.le)

variable {d₀ : Settings a χ₀ h₀ g₀}
namespace Family
variable (f₀ : Family d₀ b η χ B X u₀ A W v)
local notation "F₀" => (frame a b η χ X)
include f₀

lemma project_error (hz : ‖ξ‖ < d₀.s)
    (hm : smallDegree η ≤ bigDegree b η) (hr : r ∈ Icc 0 η) (i : Channel) :
    pnorm (smallDegree η) r (Fast.residual a η (Modulated.supply a X ξ)
      (Fast.projection a b η χ X (f₀.U ξ)) i) ≤ Sweep.projectCost d₀ b * η^(8/3:ℝ) := by
  let y := tip a b η χ X
  have ht := f₀.contains
  have hd := (f₀.slice hz).room
  have hw := hr.2.trans ((le_mul_of_one_le_left hd.ep.le hd.Rgt.le).trans
    (rad_lower _ hd.Rpos hd.ep hd.spare ht.2))
  have hi := axis f₀.board.shape.valid ht
  have hh := f₀.zero hz hi i
  have hv := d₀.cutoff.pos
  have h₀ : d₀.ρ ≤ (F₀).dist a (y:ℂ) := by
    apply Segment.far f₀.fit.size
    right
    rw [Complex.ofReal_im,abs_zero]
    linarith [hv,(lt_min_iff.mp (lt_min_iff.mp d₀.cutoff.small).2).2]
  apply (Sweep.partial_error hd.ep hm ⟨hr.1,hw⟩ a X ξ _ i).trans
  apply (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
  have hk : 0 < wallCost d₀ b := by unfold wallCost; positivity
  have hc : zeroCost a b χ₀ d₀.ρ d₀.C d₀.K d₀.L d₀.H ≤ wallCost d₀ b :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  rw [Sweep.projectCost,Fast.power_split hd.ep,Scalar.power,Real.div_rpow hd.ep.le (hv.le.trans h₀)]
  apply le_trans (b := η^2*(wallCost d₀ b * (η^(2/3:ℝ)/d₀.ρ^(2/3:ℝ))))
  · have := hd.ep
    have hy := hv.trans_le h₀
    gcongr
  exact le_of_eq (by ring)
end Family
end Sweep
end DelayedHopf
