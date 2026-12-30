module

public import HopfSolutions.Proof.SweepLanes

/-! The low band at the moving entrance is the continued forced equilibrium up to order η. -/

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
namespace Board
open Metric Mobile Taylor
variable {D H σ L₀ : ℝ}
variable (h : Board a b η χ X F₀ A₀ W v F P u D ρ L₀ A σ κ H w R K s)
include h

open Scaled

lemma low_error (ht : t ∈ wall a F₀.left F₀.right) (hz : ‖z‖ < s) (hs : s ≤ a.σ/4)
    (hd : d ≤ m) :
    ‖bottom η (start a η X z m F t) .direct d -
      Modulated.forced a X z .direct d‖*(R/2)^d ≤ K*η := by
  let w₀ := t+delta a η X z
  have hh := (h.sectionData.norm _ (h.side ht hz)).2.2.1
  let g (l : ℤ) := band a η F w₀ 0 l / (η:ℂ)^2 + Initial.low a l
  have hp := sample_bound hh (hz.le.trans (by linarith [h.width,h.rp] : s ≤ R/2)) h.rp X d
  have hx : ‖z‖ ≤ a.σ/2/2 := by linarith
  have hc := (summed (source_strip h.shape.valid) hx (half_pos h.shape.valid.σ_pos) X d).hasSum
  have hu := (finite_sample a η F w₀ 0 ((η:ℂ)^2) z X d).add (hc.div_const a.Λ)
  have he : sample g X z d = Spectral.lift a η X (twist a η z (F w₀)) d 0/(η:ℂ)^2 +
      sample (src a) X z d / a.Λ :=
    (hu.congr_fun (g := fun l => g l * Modulated.phase z l * charTaylor X l d)
      (fun l => by simp only [g,Initial.low,src]; ring)).tsum_eq
  change ‖sample g X z d‖*(R/2)^d ≤ _ at hp
  rw [he] at hp
  simpa only [bottom,start,seed,truncate,ite_eq_left hd,raw,Modulated.forced,supply,
    Channel.coeff,id_eq,sub_neg_eq_add] using hp

lemma zero (ht : t ∈ wall a F₀.left F₀.right) (hz : ‖z‖ < s) (hs : s ≤ a.σ/4)
    (hr : r ∈ Icc 0 (R/2/2)) (m : ℕ) (i : Channel) :
    Growth.pnorm m r (bottom η (start a η X z m F t) i -
      Modulated.forced a X z i) ≤ 2*(K*η) := by
  apply Edge.pbound (half_pos h.rp) hr.1 hr.2
  intro d hd
  cases i
  · exact h.low_error ht hz hs hd
  have hh := h.low_error (mirror_wall ht) (z := conj z) (by simpa) hs hd
  rw [← Complex.norm_conj] at hh
  rw [Pi.sub_apply,start_conj]
  simpa only [bottom,rev,Channel.other,neg_zero,map_sub,map_div₀,map_pow,
    Complex.conj_ofReal,Modulated.forced,supply,Channel.coeff,id_eq,map_neg] using hh

end Board

end Sweep
end DelayedHopf
