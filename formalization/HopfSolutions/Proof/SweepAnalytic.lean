module

public import HopfSolutions.Proof.SweepDomain
public import HopfSolutions.Proof.SweepTransport

/-! Holomorphic dependence of every coefficient on the displacement, up to the moving vertex. -/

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

variable {d₀ : Settings a χ₀ h₀ g₀}
namespace Family
variable (f₀ : Family d₀ b η χ B X u₀ A W v)
local notation "F₀" => (frame a b η χ X)
include f₀

open Metric Dependence

lemma domain : ∃ c K, DataOn a (F₀).left (F₀).right c K (bigDegree b η) (ball 0 d₀.s)
    (fun z => param a η χ X z (bigDegree b η)) (fun z => start a η X z (bigDegree b η) f₀.G) := by
  have hr := (f₀.slice (show ‖(0:ℂ)‖ < d₀.s by simpa using d₀.positive)).room
  obtain ⟨c,K,hk⟩ := uniform_size hr.valid hr.ep hr.pos χ X (bigDegree b η) (F₀).left (F₀).right
  have hn (z : ℂ) (hz : z ∈ ball (0:ℂ) d₀.s) := mem_ball_zero_iff.mp hz
  refine ⟨c,K,isOpen_ball,fun z hz => hk z ((hn z hz).le.trans d₀.small)
    (le_min_iff.mp (d₀.displaced f₀.board (hn z hz))).1,fun _ => rfl,
    fun _ => Eq.refl (params a η χ X (bigDegree b η)).heat,?_,?_,?_⟩
  · intro z hz i n d t ht
    exact (start_an f₀.board.sectionData (f₀.board.small (hn z hz)) (bigDegree b η) i n d t
      (Section.wall_strip (half_pos f₀.board.sectionData.extension.1)
        f₀.board.shape.height.le ht)).continuousAt.continuousWithinAt
  · intro t ht i n d z hz
    exact (start_center f₀.board.sectionData (f₀.board.side ht (hn z hz))
      (f₀.board.analytic (hn z hz)) (bigDegree b η) i n d).differentiableAt.differentiableWithinAt
  intro T hs ho M U hu hb t _
  exact hol_load hr.valid ho M (fun z hz => (hn z (hs hz)).trans_le d₀.small)
    (fun z hz => (f₀.board.analytic (hn z (hs hz))).differentiableAt.differentiableWithinAt)
    hu hb _ χ t

theorem holomorphic (ht : t ∈ triangle a (F₀).left (F₀).right) :
    Hol (ball 0 d₀.s) (fun z => f₀.U z t) := by
  obtain ⟨c,K,hk⟩ := f₀.domain
  have hp : (0:ℂ) ∈ ball 0 d₀.s := mem_ball_self d₀.positive
  have hr := (f₀.slice (mem_ball_zero_iff.mp hp)).room
  have hw := mul_pos hr.Rpos hr.ep
  let m := bigDegree b η
  have hd := (one_div_pos.mpr (floor_pos hw m)).le
  have ha := (div_pos (Section.mass_pos hr.ep d₀.base.1 d₀.price)
    (floor_pos (half_pos d₀.base.1) m)).le
  refine hk.solution (W := f₀.U) hp hd ha ?_ ?_ (fun _ hz =>
      (f₀.slice (mem_ball_zero_iff.mp hz)).solved.1) ?_ ht
  · intro z hz w h
    have h₀ := mem_ball_zero_iff.mp hz
    have h₁ : ‖z‖ ≤ d₀.r := by linarith only [h₀,d₀.width,d₀.base.1]
    exact (seed_gain f₀.board.sectionData d₀.base.1 d₀.half d₀.price hr.ep X h₁ m
      (f₀.board.side h h₀)).bound
  · intro z hz
    have hh := (f₀.slice (mem_ball_zero_iff.mp hz)).solved.2.good
    rwa [slab_full] at hh
  intro z hz w h
  exact weak_jet ((f₀.slice (mem_ball_zero_iff.mp hz)).small w ⟨h,h.2.1⟩) hw
    (rad_lower _ hr.Rpos hr.ep hr.spare h.2.1)

end Family

end Sweep
end DelayedHopf
