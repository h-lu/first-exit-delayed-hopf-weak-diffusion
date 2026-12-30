module

public import HopfSolutions.Proof.FinishRadii

/-! Uniform entrance and comparison data chosen independently of the setup constants. -/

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

variable {h₀ g₀ : ℝ}


def FrameBounds (a : Data) (h₀ g₀ χ₀ D : ℝ) :=
  ∀ b : Setup, b.h₀ = h₀ → b.g₀ = g₀ → 1 < b.Kstar →
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ → ∀ X, Shape a b η D (frame a b η χ X)

lemma frame_bounds (hm : Margins a h₀ g₀) (χ₀ : ℝ) :
    ∃ D > (0:ℝ), FrameBounds a h₀ g₀ χ₀ D := by
  obtain ⟨B,hB,h⟩ := hm.lattice.2.1
  refine ⟨B+1,by positivity,?_⟩
  intro b hh hg hk
  subst h₀ g₀
  have ht : Tendsto (fun η : ℝ => b.Kstar * η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using eta_tendsto.const_mul b.Kstar
  filter_upwards [h,eta_small,shift_small a χ₀ hm.pos,ht.eventually
    (gt_mem_nhds (lt_min zero_lt_one (by have := hm.valid.Y_pos; positivity : 0 < a.Y/4)))]
    with η hs he hd hu χ hχ
  exact shape hm hk he.1 hu hs.2.1 hs.2.2.1 (hd χ hχ)

structure UniformData (a : Data) (χ₀ h₀ g₀ : ℝ) where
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
  margins : Margins a h₀ g₀
  height : 0 < D
  frames : FrameBounds a h₀ g₀ χ₀ D
  radius : 0 < R
  price : 0 < M
  cutoff : Atlas.Size a h₀ ρ
  levels : Levels a χ₀ ρ κ C K L H
  reserve : Reserve a C K
  large : 2*M ≤ K
  disk : κ ≤ a.σ/2
  cover : Atlas.Applies a h₀ g₀ χ₀ D ρ κ C minimum
  tune : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ z : ℂ, ‖z‖ ≤ D+(2+a.Y/a.p)+3*a.Y/2 → Detuning a η L z
  records : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ →
    ∀ u, Mild a η (-beta χ) u → ∀ A, CarrierPair a η χ A →
      ∀ x : ℝ, |x| ≤ D → x ≤ tStar a η-h₀ →
        ∃ G J₀, Section.Record a η χ x (3*a.Y/2) w R M u A G J₀

theorem uniform_data (hm : Margins a h₀ g₀) (hc : 0 < χ₀) :
    Nonempty (UniformData a χ₀ h₀ g₀) := by
  have ha := hm.valid
  have hy := ha.Y_pos
  obtain ⟨D,hD,hd⟩ := frame_bounds hm χ₀
  obtain ⟨w,R,M,_,hR,hM,h₁⟩ := Section.exists_record hc ha hD (by positivity : 0 ≤ 3*a.Y/2) hm.left
  obtain ⟨ρ,R₀,C,N,hr,h₀',hC,_,ht⟩ := Atlas.uniform_cover hm hc D
  obtain ⟨d,_,hg⟩ := detuning ha (D+(2+a.Y/a.p)+3*a.Y/2)
  let κ := min R₀ (a.σ/2)
  let K := max 1 (max (2*M) (max (64*C) (8*sourceSize a)))
  have hk : 0 < κ := lt_min h₀' (half_pos ha.σ_pos)
  have hv : Reserve a C K :=
    ⟨le_max_left ..,le_max_of_le_right (le_max_of_le_right (le_max_left ..)),
      le_max_of_le_right (le_max_of_le_right (le_max_right ..))⟩
  obtain ⟨L,H,hL,hh⟩ := levels a hc hr.pos hk hC hv.field d
  refine ⟨⟨D,w,R,M,ρ,κ,C,K,L,H,N,hm,hD,hd,hR,hM,hr,hh,hv,le_max_of_le_right (le_max_left ..),
    min_le_right ..,?_,?_,h₁⟩⟩
  · intro b hb hg hn
    filter_upwards [ht b hb hg hn] with η he χ hχ A hA W hW X hs
    exact smaller hs (he χ hχ A hA W hW X hs) (min_le_left ..)
  filter_upwards [hg,eta_small] with η hh' he t h
  exact (hh' t h).up he.1.le hL

end Completion
end DelayedHopf
