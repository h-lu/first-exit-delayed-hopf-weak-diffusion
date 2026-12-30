module

public import HopfSolutions.Proof.SendUnwind

/-! The outgoing coefficient on the closed half-plane, with the prescribed error. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

lemma gauge_small (x : ℝ) (c : ℂ) :
    Tendsto (fun y => gauge (vertical x y)*(c/vertical x y)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (tendsto_const_nhds (x := Real.exp x*‖c‖) |>.div_atTop
    (tendsto_rpow_atTop (show (0:ℝ)<1/3 by norm_num)))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  have he := vert_ge x y
  have hu := hy.trans_le he
  rw [norm_mul,gauge_norm,vert_re,norm_div]
  have hw : ‖vertical x y‖^(2/3:ℝ)*‖vertical x y‖^(1/3:ℝ) = ‖vertical x y‖ := by
    rw [← Real.rpow_add hu]
    norm_num
  calc
    _ = Real.exp x*‖c‖ / ‖vertical x y‖^(1/3:ℝ) := by
      field_simp
      rw [mul_right_comm,hw,mul_comm]
    _ ≤ _ := by gcongr

theorem Settles.outgoing [l.NeBot] (h : Settles a b ω l Y) (cfg : Configuration d₀ b B) :
    ∃ c : ℂ, Outgoing a b Y c := by
  obtain ⟨D,hD⟩ := h.control cfg
  obtain ⟨c,hc⟩ := hD.all_lines
  have hp := hD.pos
  refine ⟨c,?_⟩
  intro x hx
  obtain ⟨hd,ht⟩ := hc x hx
  refine ⟨?_,12*D+‖bias a Y‖,by positivity,?_⟩
  · have hl := hd.sub (gauge_small x (bias a Y))
    rw [sub_zero] at hl
    exact hl.congr' (Eventually.of_forall fun y => by
      simp only [Function.comp_apply,corrected,mul_add,add_sub_cancel_right,gauge,slowMode])
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    exact split_gauge hy hp (ht y hy)

end Emission
end DelayedHopf
