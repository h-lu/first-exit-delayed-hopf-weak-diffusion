module

public import HopfSolutions.Proof.RecenterFlow

/-! Differentiating the transport equation in the analytic centre. -/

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


def field (ξ z : ℂ) : Jet :=
  remainder (deriv (delta a η X) ξ) (fun w => e.U w z) ξ (e.V ξ z)

omit e in
lemma stays (ha : a.Valid) (hz : z ∈ T₀) (ht : t ∈ Icc (F₀).left z.re) (i n) :
    along z (velocity a i n) t ∈ T₀ :=
  ((slab_back a (F₀).left (F₀).right (F₀).right).stays
    ⟨hz,hz.2.1⟩ (velocity_slope ha i n) ht).1

lemma along_dz (hz : z ∈ T₀) (hw : ξ ∈ S₀) (ht : t ∈ Icc (F₀).left z.re)
    (i n) (hd : d ≤ m₀) :
    let l := along z (velocity a i n)
    let q := Sweep.coeff a b η χ X ξ
    let D := fun s => dz (fun w => e.U w (l s)) ξ
    HasDerivWithinAt (fun s => D s i n d)
      (linear q (l t) (e.U ξ (l t)) (D t) i n d +
        deriv (delta a η X) ξ * q.timePart (e.U ξ (l t)) i n d + supplyD a η X ξ i n d)
      (Icc (F₀).left z.re) t := by
  obtain ⟨k,K,hk⟩ := e.domain
  have hξ := mem_ball_zero_iff.mp hw
  have h := (e.slice hξ).room
  have hr := mul_pos h.Rpos h.ep
  let l := along z (velocity a i n)
  have hs (s) (hs : s ∈ Icc (F₀).left z.re) := stays h.valid hz hs i n
  have hD := Dependence.exchange (F := fun w s => e.U w (l s) i n d)
    (G := fun w s => drift (Sweep.coeff a b η χ X w) (l s) (e.U w (l s)) i n d)
    isOpen_ball hw (convex_Icc _ _) ht (fun s h₁ => e.holomorphic (hs s h₁) i n d)
    (fun w h₁ _ h₂ => flow e hz h₁ h₂ i n d) (K := driftCost K r₀ n d)
    (fun w h₁ s h₂ => drift_le (hk.size w h₁) (hs s h₂) hr (jet e (hs s h₂) h₁) hd i n)
  have h₁ := drift_d h.valid (hξ.trans_le d₀.small) hw isOpen_ball
    (e.board.analytic hξ).differentiableAt.hasDerivAt (e.holomorphic (hs t ht)) hr
    (fun w h₂ => jet e (hs t ht) h₂) hd χ (l t) i n
  dsimp only
  erw [← h₁.deriv]
  exact hD


lemma equation (hz : z ∈ T₀) (hw : ξ ∈ S₀) (ht : t ∈ Icc (F₀).left z.re)
    (i n) (hd : d ≤ m₀) :
    let l := along z (velocity a i n)
    let q := Sweep.coeff a b η χ X ξ
    HasDerivWithinAt (fun s => field e ξ (l s) i n d)
      (linear q (l t) (e.U ξ (l t)) (field e ξ (l t)) i n d +
        top a η χ X ξ m₀ (e.U ξ (l t)) i n d) (Icc (F₀).left z.re) t := by
  have hb := e.slice (mem_ball_zero_iff.mp hw)
  have h := hb.room
  have hr := mul_pos h.Rpos h.ep
  have hs := stays h.valid hz ht i n
  have hp := jet e hs hw
  have he := identity (U := fun w => e.U w (along z (velocity a i n) t)) (ξ := ξ) (hp.lines hr)
    ((e.holomorphic hs).dz_lines isOpen_ball hw hr fun _ hw' => jet e hs hw')
    (hb.solved.2.var.lines ⟨hs,hs.2.1⟩) hd hp.cut a η χ X
    (deriv (delta a η X) ξ) (along z (velocity a i n) t) i n
  have hh := ((along_dz e hz hw ht i n hd).sub
    ((flow e hz hw ht i n (d+1)).const_mul ((d:ℂ)+1))).sub
      ((vertical e hz hw ht i n d).const_mul (-Complex.I*deriv (delta a η X) ξ))
  dsimp only [field,Sweep.coeff] at ⊢
  dsimp only [Sweep.coeff] at hh he
  rw [← he]
  exact hh

lemma short (hz : z ∈ T₀) (hw : ξ ∈ S₀) : Short m₀ (field e ξ z) := by
  have hb := e.slice (mem_ball_zero_iff.mp hw)
  exact remainder_short ((isOpen_ball.eventually_mem hw).mono fun _ h => (jet e hz h).cut)
    (varied_short hb.room.valid hb.sol.varied (fun z _ => show Short m₀
      (speed a η χ X ξ m₀ e.G z) by
        intro i n d hd; simp [speed,start,Modulated.seed,truncate,not_le.mpr hd]) hz) _

end Recenter
end DelayedHopf
