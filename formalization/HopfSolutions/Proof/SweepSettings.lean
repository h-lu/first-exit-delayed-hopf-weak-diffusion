module

public import HopfSolutions.Proof.SweepTrial
public import HopfSolutions.Proof.FinishSetup
public import HopfSolutions.Proof.MobileUniform
public import HopfSolutions.Proof.SweepConstruct

/-! Common displacement radius, entrance margin and gauge constants for the moving triangles. -/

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

structure Settings (a : Data) (χ₀ h₀ g₀ : ℝ) where
  D : ℝ
  w : ℝ
  R : ℝ
  M : ℝ
  ρ : ℝ
  κ : ℝ
  C : ℝ
  K : ℝ
  L : ℝ
  H : ℝ
  minimum : ℝ
  r : ℝ
  s : ℝ
  reach : ℝ
  σ : ℝ
  rate : ℝ
  margins : Margins a h₀ g₀
  height : 0 < D
  frames : FrameBounds a h₀ g₀ χ₀ D
  radius : 0 < R
  price : 0 < M
  cutoff : Atlas.Size a h₀ ρ
  levels : Levels a χ₀ ρ κ C K L H
  reserve : Reserve a C K
  large : 2*M ≤ K
  disk : κ ≤ a.σ/4
  open_space : κ ≤ reach/4
  open_time : rate*κ < σ
  base : r ∈ Ioc 0 a.σ
  half : 2*r ≤ R
  positive : 0 < s
  width : s ≤ r/8
  lift : s ≤ reach/2
  move : rate*s ≤ min (w/2) (min 1 (g₀/2))
  cover : Mobile.Available a h₀ g₀ χ₀ D ρ reach σ rate C minimum
  tune : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ z : ℂ, ‖z‖ ≤ D+(2+a.Y/a.p)+3*a.Y/2+1 → Detuning a η L z
  records : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ →
    ∀ u, Mild a η (-beta χ) u → ∀ A, CarrierPair a η χ A →
      ∀ x : ℝ, |x| ≤ D → x ≤ tStar a η-h₀ →
        ∃ G J₀, Section.Record a η χ x (3*a.Y/2) w R M u A G J₀

theorem settings (hm : Margins a h₀ g₀) (hc : 0 < χ₀) :
    Nonempty (Settings a χ₀ h₀ g₀) := by
  have ha := hm.valid
  have hy := ha.Y_pos
  obtain ⟨D,hD,hd⟩ := frame_bounds hm χ₀
  obtain ⟨w,R,M,hw,hR,hM,h₁⟩ := Section.exists_record hc ha hD (by positivity : 0 ≤ 3*a.Y/2) hm.left
  obtain ⟨ρ,R₀,σ,J,C,N,hr,h₀',hs,hJ,hC,_,ht⟩ := Mobile.uniform_sheets hm hc D
  obtain ⟨d,_,hg⟩ := detuning ha (D+(2+a.Y/a.p)+3*a.Y/2+1)
  let κ := min (a.σ/4) (min (R₀/4) (σ/2/J))
  let r := min (R/2) a.σ
  let s := min (r/8) (min (R₀/2) (min (w/2) (min 1 (g₀/2))/J))
  have hσ := ha.σ_pos
  have hp := hm.pos
  have h₁' : 0 < r := by unfold r; positivity
  have h₂ : 0 < s := by unfold s; positivity
  have h₃ : J*κ < σ := by
    rw [mul_comm]
    exact lt_of_le_of_lt ((le_div_iff₀ hJ).mp
      ((min_le_right ..).trans (min_le_right ..) : κ ≤ σ/2/J)) (half_lt_self hs)
  have h₄ : J*s ≤ min (w/2) (min 1 (g₀/2)) := by
    rw [mul_comm]
    exact (le_div_iff₀ hJ).mp ((min_le_right ..).trans (min_le_right ..))
  let K := max 1 (max (2*M) (max (64*C) (8*sourceSize a)))
  have hk : 0 < κ := by unfold κ; positivity
  have hv : Reserve a C K :=
    ⟨le_max_left ..,le_max_of_le_right (le_max_of_le_right (le_max_left ..)),
      le_max_of_le_right (le_max_of_le_right (le_max_right ..))⟩
  obtain ⟨L,H,hL,hh⟩ := levels a hc hr.pos hk hC hv.field d
  refine ⟨⟨D,w,R,M,ρ,κ,C,K,L,H,N,r,s,R₀,σ,J,hm,hD,hd,hR,hM,hr,hh,hv,le_max_of_le_right (le_max_left ..),
    min_le_left ..,(min_le_right ..).trans (min_le_left ..),h₃,⟨h₁',min_le_right ..⟩,
    by unfold r; linarith [min_le_left (R/2) a.σ],h₂,min_le_left ..,
    (min_le_right ..).trans (min_le_left ..),h₄,ht,?_,h₁⟩⟩
  filter_upwards [hg,eta_small] with η hh' he t h
  exact (hh' t h).up he.1.le hL

end Sweep
end DelayedHopf
