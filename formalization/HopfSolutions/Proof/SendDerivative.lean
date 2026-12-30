module

public import HopfSolutions.Proof.SendLimit

/-! Limit of the two real derivatives as one complex derivative, also one-sided on the boundary. -/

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

lemma near_cap (hz : z ∈ half b) :
    cap b (‖z‖+1) ∈ 𝓝[half b] z :=
  inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds_of_mem (show z ∈ Metric.ball (0:ℂ) (‖z‖+1) by simp)))

lemma deriv_limit [l.NeBot] {f g : ℂ → ℂ} {F G : ι → ℂ → ℂ} {d : ι → ℝ}
    (hz : z ∈ half b) (hf : ∀ t ∈ half b, Tendsto (fun j => F j t) l (𝓝 (f t)))
    (hg : Tendsto (fun p : ι × ℂ => G p.1 p.2) (l ×ˢ 𝓝[half b] z) (𝓝 (g z)))
    (hd : Tendsto d l (𝓝 0))
    (hc : ∀ᶠ j in l, ∀ t ∈ cap b (‖z‖+1),
      Close (F j) (cap b (‖z‖+1)) t (G j t) (d j)) :
    HasDerivWithinAt f (g z) (half b) z := by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  have ht : Tendsto (fun p : ι × ℂ => ‖G p.1 p.2-g z‖ + d p.1)
      (l ×ˢ 𝓝[half b] z) (𝓝 0) := by
    simpa using (hg.sub_const (g z)).norm.add (hd.comp tendsto_fst)
  obtain ⟨p,hp,q,hq,hh⟩ := eventually_prod_iff.mp (ht.eventually (ge_mem_nhds he))
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hq (near_cap hz))
  let S := cap b (‖z‖+1) ∩ Metric.ball z r
  have hz' : z ∈ S := ⟨mem_cap.mpr ⟨hz,by linarith⟩,Metric.mem_ball_self hr⟩
  filter_upwards [near_cap hz,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr)] with t ht₁ ht₂
  change ‖f t - f z - mult (g z) (t-z)‖ ≤ ε*‖t-z‖
  refine le_of_tendsto ((((hf _ ht₁.1).sub (hf _ hz)).sub_const (mult (g z) (t-z))).norm) ?_
  filter_upwards [hc,hp] with j hj hj'
  have hs (y) (hy : y ∈ S) :=
    (hj y hy.1).weaken (t := g z) (ε := ε) (hh hj' (hR ⟨hy.2,hy.1.1⟩).1)
  unfold Close at hs
  choose! D hD hE using hs
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (fun y hy =>
    (hD y hy).mono (show S ⊆ cap b (‖z‖+1) from inter_subset_left)) hE
    ((cap_convex ..).inter (convex_ball ..)) hz' ⟨ht₁,ht₂⟩

theorem Settles.derivative [l.NeBot] (h : Settles a b ω l Y) (fit : d₀.Fits B b) (hb : 0 < B)
    (hz : z ∈ half b) (i n) :
    HasDerivWithinAt (fun t => actual Y a t (kind n) i n) (target a Y i n z) (half b) z := by
  have := nhdsWithin_neBot_of_mem hz
  refine deriv_limit (F := fun j => wave a (ω j) i n) (G := fun j => leading a (ω j) i n)
    (d := fun j => tolerance a (ω j).η d₀.L d₀.K n) hz
    (fun _ ht => h.at_phys ht (kind n) i n) ?_
    ((tol_limit d₀.margins.valid _ _ n).comp h.eta) ?_
  · exact (h.comp tendsto_fst).leading_limit fit hb hz tendsto_snd i n
  filter_upwards [h.toFamily.point fit hb (‖z‖+1)] with j hj t ht
  exact (hj t ht).close (fun _ hw => (hj _ hw).inside) ht i n

end Emission
end DelayedHopf
