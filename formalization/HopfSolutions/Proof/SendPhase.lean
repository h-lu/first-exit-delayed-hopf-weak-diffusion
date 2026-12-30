module

public import HopfSolutions.Proof.SendRun

/-! Simultaneous matching on both signed fundamental frequencies, and existence on the whole sublevel. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}

lemma half_sq (z : ℂ) : (z^(1/2:ℂ))^2 = z := by
  rw [← Complex.cpow_mul_nat]
  norm_num

lemma phase_pair (P : Side → ℂ) (h : ∀ j, ‖P j‖ = 1) :
    ∃ r t : ℂ, ‖r‖ = 1 ∧ ‖t‖ = 1 ∧ ∀ j : Side, r*t^j.sign = P j := by
  let t := (P .plus / P .minus)^(1/2:ℂ)
  have ht : t^2 = P .plus/P .minus := half_sq ..
  have hn : ‖t‖ = 1 := by
    have hh := congrArg norm ht
    rw [norm_pow,norm_div,h,h,div_one] at hh
    nlinarith [norm_nonneg t]
  have hp : P .minus ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)
  have hn' : t ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  refine ⟨P .minus * t,t,by rw [norm_mul,h,hn,mul_one],hn,fun j => ?_⟩
  cases j with
  | plus =>
    rw [Side.sign,zpow_one,mul_assoc,← sq,ht,mul_div_cancel₀ _ hp]
  | minus =>
    rw [Side.sign,zpow_neg_one,mul_inv_cancel_right₀ hn']

lemma matching (h : Lattice a b.g₀) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, ∀ X ∈ sublevel a η b.g₀,
      ∃ r t, MatchPhase a η χ X r t := by
  obtain ⟨hg,_,_,_,_,_,_,hc,_,_,hf⟩ := h
  filter_upwards [hf] with η hh χ X hx
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective X
  refine phase_pair (fun i => polar a η χ x i *
    Complex.exp (-Complex.I * χ * Real.log η / 2)) ?_
  intro j
  have hv := (hh.1 x (Clock.sublevel_mono a η (by linarith : b.g₀ ≤ 3*b.g₀) hx)).1 j
  rw [norm_mul,Branch.polar_norm a η χ x j (norm_pos_iff.mp (hc.trans_le hv)),one_mul,
    show -Complex.I * (χ:ℂ) * Real.log η / 2 =
      ((-(χ * Real.log η / 2) : ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma Analysis.transport (e : Analysis d₀ b B η χ X u₀)
    (hx : X ∈ sublevel a η b.g₀) : Transport a b η χ X u₀ e.G e.U :=
  near_transport ((e.run.slice e.run.extended).finish rfl e.run.shape.ordered
    (restricted_section e.record e.run.shape.height.le)).1 hx

lemma Analysis.agrees (e : Analysis d₀ b B η χ X u₀)
    (hx : X ∈ sublevel a η b.g₀) (hu : Transport a b η χ X u₀ G U) :
    EqOn U e.U (triangle a (frame a b η χ X).left (frame a b η χ X).right) := by
  apply transport_unique (e.run.slice e.run.extended)
    (restricted_section e.record e.run.shape.height.le) (G' := G)
  rw [frame,ite_eq_left hx]
  exact hu

theorem exist_sample (fit : d₀.Fits B b) (hb : 0 < B) :
    Uniform a χ₀ fun η χ u => ∀ X ∈ sublevel a η b.g₀,
      ∃ G U r t, Transport a b η χ X u G U ∧ MatchPhase a η χ X r t := by
  have hl : Lattice a b.g₀ := fit.g.symm ▸ d₀.margins.lattice
  filter_upwards [uniform_analysis fit hb,matching hl] with η h h₁ χ hχ u hu X hx
  obtain ⟨e⟩ := h χ hχ u hu X
  obtain ⟨r,t,ht⟩ := h₁ χ X hx
  exact ⟨e.G,e.U,r,t,e.transport hx,ht⟩

end Emission
end DelayedHopf
