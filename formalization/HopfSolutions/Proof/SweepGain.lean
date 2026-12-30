module

public import HopfSolutions.Proof.SweepBoundary

/-! A fourth angular moment uniformly controls the tilted entrance data on the smaller strip. -/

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
lemma record_env (q : Section.Record a η χ x Y w R K u A₀ F P) (hk : 0 < K)
    (hR : 2*r ≤ R) (hz : z ∈ strip x Y w) :
    Envelope a η (2*r) (Real.sqrt η*K) (F z) :=
  ⟨by positivity,fun j => (q.size z hz j).trans
    (mul_le_mul_of_nonneg_left (E_mono hR ..) (by positivity))⟩

lemma seed_gain (q : Section.Record a η χ x Y w R K u A₀ F P) (hr : 0 < r)
    (hR : 2*r ≤ R) (hk : 0 < K) (he : 0 < η) (X : Space) (hξ : ‖ξ‖ ≤ r)
    (m : ℕ) (hz : z ∈ strip x Y w) :
    Gain 2 (seed a η X ξ m F z) (Section.mass η r K/floorWeight (r/2) m) := by
  have hm := Section.mass_pos he hr hk
  have hp := floor_pos (half_pos hr) m
  intro i n d
  have ht := sqTail_pos n
  by_cases hd : d ≤ m
  · have hv : freq n^4 * ‖seed a η X ξ m F z i n d‖ * (r/2)^d ≤ Section.mass η r K := by
      cases i with
      | direct =>
        simpa only [seed,truncate,ite_eq_left hd,raw,Section.mass] using
          (envelope_end (twist_env (record_env q hk hR hz) hξ) hr X) n d
      | reflected =>
        simpa [seed,truncate,hd,raw,Section.mass,Tracks.freq] using
          (envelope_end (twist_env (record_env q hk hR (Section.strip_conj hz))
            (z := conj ξ) (by simpa)) hr X) (-n) d
    have hq := (mul_le_mul_of_nonneg_left (Section.floor_le (half_pos hr) hd)
      (show 0 ≤ freq n^4 * ‖seed a η X ξ m F z i n d‖ by positivity)).trans hv
    change _ ≤ _ * (1/freq n ^ 2)
    rw [mul_one_div,le_div_iff₀ (sq_pos_of_pos (freq_pos n)),le_div_iff₀ hp]
    exact le_trans (le_of_eq (by ring)) hq
  rw [seed,truncate,ite_eq_right hd,norm_zero,mul_zero]
  positivity

lemma speed_an (q : Section.Record a η χ x Y w R K u A₀ F P)
    (he : ‖delta a η X ξ‖ ≤ w/2) (m : ℕ) (i n d) :
    AnalyticOnNhd ℂ (fun t => speed a η χ X ξ m F t i n d) (strip x Y (w/2)) := by
  intro z hz
  have hd := (start_an q he m i n d).deriv z hz
  apply (analyticAt_const.mul hd).congr
  filter_upwards [(Late.strip_open x Y (w/2)).eventually_mem hz] with t ht
  exact congrArg (Complex.I * ·) (start_D q he ht m i n d).deriv

end Sweep
end DelayedHopf
