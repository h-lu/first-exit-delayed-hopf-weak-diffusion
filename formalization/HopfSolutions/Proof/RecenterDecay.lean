module

public import HopfSolutions.Proof.RecenterDirection

/-! Uniform angular decay at fixed scale for the differentiated jets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Recenter

open Tracks Spectral Passage Growth Dependence
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

lemma dy_bound (hp : Bound P K) (hs : Short m P) :
    Bound (dy P) (((m:ℝ)+1)*K) := by
  intro i n d
  have hK := hp.nn
  have hn := Cells.sqTail_pos n
  by_cases hd : d ≤ m
  · rw [dy,gradient,norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
      Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_assoc]
    exact mul_le_mul (by gcongr) (hp i n (d+1)) (norm_nonneg _) (by positivity)
  rw [dy_short hs i n d (by omega),norm_zero]
  positivity

lemma dz_decay (hu : Hol S U) (ho : IsOpen S) (hr : 0 < r)
    (hc : Metric.closedBall ξ r ⊆ S) (hb : ∀ w ∈ S, Bound (U w) K) :
    Bound (dz U ξ) (K/r) := by
  intro i n d
  have h : Factor.Bound (fun w => U w i n d) ξ r (K*Cells.sqTail n) :=
    ⟨fun _ hw => (hu i n d).analyticOnNhd ho _ (hc hw),fun _ hw => hb _ (hc hw) i n d⟩
  exact (h.deriv (z := ξ) hr (by simp)).trans_eq (by ring)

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


lemma decay : ∃ M ≥ (0:ℝ), ∀ ξ ∈ S₀, ∀ z ∈ T₀, Bound (e.U ξ z) M := by
  obtain ⟨k,K,hk⟩ := e.domain
  have hp : (0:ℂ) ∈ S₀ := mem_ball_self d₀.positive
  have hr := (e.slice (mem_ball_zero_iff.mp hp)).room
  have hw := mul_pos hr.Rpos hr.ep
  have hd := (one_div_pos.mpr (floor_pos hw m₀)).le
  let A := Section.mass η d₀.r d₀.M / floorWeight (d₀.r/2) m₀
  have ha : 0 ≤ A := (div_pos (Section.mass_pos hr.ep d₀.base.1 d₀.price)
    (floor_pos (half_pos d₀.base.1) m₀)).le
  have hh := hk.size 0 hp
  refine ⟨A + amount K (1/floorWeight r₀ m₀) m₀ / k,
    add_nonneg ha (div_pos (amount_pos hh.pos hd _) hh.damp).le,?_⟩
  intro ξ hw₀ z hz
  have hξ := mem_ball_zero_iff.mp hw₀
  have h₁ : ‖ξ‖ ≤ d₀.r := by linarith only [hξ,d₀.width,d₀.base.1]
  have h := e.slice hξ
  have hj := h.solved.1
  rw [Exact,slab_full] at hj
  rw [hj hz]
  apply step_decay (hk.size ξ hw₀) hd _ _ hz
  · exact fun _ ht => (seed_gain e.board.sectionData d₀.base.1 d₀.half d₀.price hr.ep X h₁ m₀
      (e.board.side ht hξ)).bound
  exact fun _ ht => weak_jet (h.small _ ⟨ht,ht.2.1⟩) hw (rad_lower _ hr.Rpos hr.ep hr.spare ht.2.1)

end Recenter
end DelayedHopf
