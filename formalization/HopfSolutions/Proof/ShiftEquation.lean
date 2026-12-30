module

public import HopfSolutions.Proof.ShiftOrbit

/-! The mixed commutator equation with forcing supported at the last Taylor coefficient. -/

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

open Fast
variable {G₁ : Fast.System} {k₁ : ℕ}
variable {Φ : ℂ → ℝ → Jet}

def residual (a : Data) (η χ : ℝ) (X : Space) (z : ℂ) (m : ℕ) (Φ : ℂ → ℝ → Jet)
    (ξ : ℂ) (t : ℝ) : Jet :=
  dz (fun w => Φ w t) ξ - dy (Φ ξ t) -
    (deriv (Sweep.delta a η X) ξ / η) • speed (model a η χ X z ξ) m (Φ ξ) t

lemma cancel (he : 0 < η) (hp : Lines P) (hq : Lines Q) (hj : Lines J)
    (G₁ : Fast.System) (c : ℂ) (t i n d) (V : Jet) :
    variation G₁ t P Q i n d + (η:ℂ)^3*c*P i n d + dy G₁.feed i n d -
      (variation G₁ t P (dy P) i n d + dy G₁.feed i n d - V i n d) -
      c/η*(variation G₁ t P J i n d + (η:ℂ)^3*η*P i n d) =
    variation G₁ t P (Q-dy P-(c/η) • J) i n d + V i n d := by
  rw [variation_sub hp (hq.sub (dy_lines hp)) (hj.smul _),
    variation_sub hp hq (dy_lines hp), variation_mul hp hj]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have hη := Complex.ofReal_ne_zero.mpr he.ne'
  field_simp
  ring


namespace Orbit
variable (o : Orbit a η χ X z S m r T K C M H A U Φ)
local notation "G₀" => (model a η χ X z ξ)
local notation "Y₀" => (Φ ξ)
local notation "V₀" => (speed G₀ m Y₀)
local notation "D₀" => (fun s => dz (fun w => Φ w s) ξ)
local notation "c₀" => (deriv (Sweep.delta a η X) ξ)
local notation "I₀" => (Icc 0 T)
local notation "R₀" => (residual a η χ X z m Φ ξ)
include o

lemma spatial_d (hw : ξ ∈ S) (ht : t ∈ I₀) (i n) (hd : d ≤ m) :
    HasDerivWithinAt (fun s => dy (Y₀ s) i n d)
      (variation G₀ t (Y₀ t) (dy (Y₀ t)) i n d + dy (G₀).feed i n d -
        edge m (extraLoad G₀ (Y₀ t)) i n d) I₀ t := by
  have h := o.sol _ hw
  have hp := h.path.budget _ ht
  rw [← dy_speed (hp.lines h.radius) hp.cut hd G₀ i n]
  exact (h.derivative ht i n (d+1)).const_mul ((d:ℂ)+1)

lemma time_d (hw : ξ ∈ S) (ht : t ∈ I₀) (i n) (hd : d ≤ m) :
    HasDerivWithinAt (fun s => V₀ s i n d)
      (variation G₀ t (Y₀ t) (V₀ t) i n d + (η:ℂ)^3*η*Y₀ t i n d) I₀ t := by
  simp only [speed,truncate,ite_eq_left hd]
  exact rhs_t ht (o.rows hw) a η χ X z ξ i n d

theorem equation (hw : ξ ∈ S) (ht : t ∈ I₀) (i n) (hd : d ≤ m) :
    HasDerivWithinAt (fun s => R₀ s i n d)
      (variation G₀ t (Y₀ t) (R₀ t) i n d + edge m (extraLoad G₀ (Y₀ t)) i n d) I₀ t := by
  have h := o.sol _ hw
  have hp := h.path.budget _ ht
  have hq := (o.hol _ ht).dz_lines o.region hw h.radius
    (fun w h' => (o.sol _ h').path.budget _ ht)
  obtain ⟨L,_,hl⟩ := o.smooth hw
  have hj := (hl _ ht).2.lines
  unfold residual
  rw [← cancel o.pos (hp.lines h.radius) hq hj]
  exact ((o.center_d hw ht i n hd).sub (o.spatial_d hw ht i n hd)).sub
    ((o.time_d hw ht i n hd).const_mul _)

lemma dz_budget (hw : ξ ∈ S) (hR : 0 < R) (hs : Metric.closedBall ξ R ⊆ S)
    (ht : t ∈ I₀) : Fast.Budget m r (A/R) (D₀ t) :=
  (o.hol _ ht).dz_bound o.region hR hs (o.sol _ hw).radius.le
    (fun w h => (o.sol _ (hs h)).path.budget _ ht)

lemma short (hw : ξ ∈ S) (ht : t ∈ I₀) : Short m (R₀ t) := by
  obtain ⟨R,hR,h⟩ := Metric.isOpen_iff.mp o.region ξ hw
  have hs := (o.dz_budget hw (half_pos hR) ((Metric.closedBall_subset_ball (half_lt_self hR)).trans h) ht).cut
  have hs' := dy_short ((o.sol _ hw).path.budget _ ht).cut
  intro i n d hd
  simp [residual,hs i n d hd,hs' i n d hd,speed,truncate,not_le.mpr hd]

lemma cont (hw : ξ ∈ S) (i n d) : ContinuousOn (fun t => R₀ t i n d) I₀ := by
  by_cases hd : d ≤ m
  · exact fun _ ht => (o.equation hw ht i n hd).continuousWithinAt
  exact continuousOn_const.congr (fun _ ht => o.short hw ht i n d (not_le.mp hd))

end Orbit

end Shift
end DelayedHopf
