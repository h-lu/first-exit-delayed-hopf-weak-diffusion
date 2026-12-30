module

public import HopfSolutions.Proof.SweepGain

/-! Cauchy estimates for the translated section and its vertical derivative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Tracks Cells Passage Spectral Modulated
variable {a : Data} {b : Setup} {η r s c A B C D R L χ χ₀ K κ ρ Y w x y M : ℝ}
variable {X : Space} {i : Channel} {j : Side} {n : ℤ} {m k d : ℕ} {z t e ξ : ℂ}
variable {U V G H : ℂ → Jet} {F : Trace} {F₀ : Frame} {J : Jet} {S : Set ℂ}
variable {P : DiskFlow.Pair} {u : Trajectory} {A₀ : Waves} {W : Space → Factors} {v : Quad}
open Section

theorem data (q : Section.Record a η χ x Y w R K u A₀ F P)
    (he : 0 < η) (hr : 0 < r) (hR : 2*r ≤ R) (hk : 0 < K) (hy : a.p*(y-x) ≤ Y)
    (hξ : ‖ξ‖ ≤ r) (hδ : ‖delta a η X ξ‖ ≤ w/2) (m : ℕ) :
    DataAt a x y (start a η X ξ m F) (Sweep.speed a η χ X ξ m F) := by
  let G := start a η X ξ m F
  let g (i n d) (z : ℂ) := G z i n d
  let H := Sweep.speed a η χ X ξ m F
  let S := wall a x y
  let C := Section.mass η r K/floorWeight (r/2) m
  let D := C/((w/2)/2)
  let P := D/((w/2)/2/2)
  have hw := half_pos q.extension.1
  have hc : 0 < C := div_pos (Section.mass_pos he hr hk) (floor_pos (half_pos hr) m)
  have hd : 0 < D := div_pos hc (half_pos hw)
  have hp : 0 < P := div_pos hd (half_pos (half_pos hw))
  have hs : S ⊆ strip x Y (w/2) := wall_strip hw hy
  have hG (i n d) : AnalyticOnNhd ℂ (g i n d) (strip x Y (w/2)) := start_an q hδ m i n d
  have hb (z) (hz : z ∈ strip x Y (w/2)) : Gain 2 (G z) C := seed_gain q hr hR hk he X hξ m (strip_add q.extension.1 hz hδ)
  have hi (i n d) (z) (hz : z ∈ strip x Y ((w/2)/2)) :
      ‖deriv (g i n d) z‖ ≤ D*sqTail n :=
    (cauchy (hG i n d) (fun u hu => (hb u hu).bound i n d) hw hz).trans_eq (by unfold D; ring)
  have hm : strip x Y ((w/2)/2) ⊆ strip x Y (w/2) := fun _ hz =>
    ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hh (i n d) (z) (hz : z ∈ S) :
      ‖deriv (deriv (g i n d)) z‖ ≤ P*sqTail n :=
    (cauchy ((hG i n d).deriv.mono hm) (hi i n d) (half_pos hw)
      (wall_strip (half_pos (half_pos hw)) hy hz)).trans_eq (by unfold P; ring)
  have hE (z) (hz : z ∈ S) (i n d) :
      H z i n d = Complex.I*deriv (g i n d) z :=
    congrArg (Complex.I * ·) (start_D q hδ (hs hz) m i n d).deriv.symm
  have hD (i n d) (z) (hz : z ∈ S) : ‖deriv (g i n d) z‖ ≤ D*sqTail n :=
    hi i n d z (wall_strip (half_pos hw) hy hz)
  refine ⟨⟨fun i n d => (hG i n d).differentiableOn.continuousOn.mono hs,
    C,hc.le,fun z hz => (hb z (hs hz)).bound⟩,⟨C,hc.le,fun z hz => hb z (hs hz)⟩,
    ⟨fun i n d => (speed_an q hδ m i n d).differentiableOn.continuousOn.mono hs,
      D,hd.le,?_⟩,max D P,le_max_of_le_left hd.le,?_,?_⟩
  · intro z hz i n d
    change ‖H z i n d‖ ≤ _
    rw [hE z hz,norm_mul,Complex.norm_I,one_mul]; exact hD i n d z hz
  · intro δ z hz i n d
    have ht := difference_bound (wall_convex a x y) ((hG i n d).mono hs) (hD i n d)
      hz.1 (show Tracks.up δ z ∈ S from hz.2)
    rw [norm_up,mul_right_comm] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)) (sqTail_pos _).le)
  intro δ z hz i n d
  have ht := diff2_bound (wall_convex a x y) ((hG i n d).mono hs)
    (mul_pos hp (sqTail_pos n)).le (hh i n d) hz.1 (show Tracks.up δ z ∈ S from hz.2)
  rw [norm_up,sq_abs,mul_right_comm] at ht
  change ‖g i n d (Tracks.up δ z)-g i n d z-(δ:ℂ)*H z i n d‖ ≤ _
  rw [hE z hz.1,show (δ:ℂ)*(Complex.I*deriv (g i n d) z) =
    (Tracks.up δ z-z)*deriv (g i n d) z by unfold Tracks.up; ring]
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)) (sqTail_pos _).le)

end Sweep
end DelayedHopf
