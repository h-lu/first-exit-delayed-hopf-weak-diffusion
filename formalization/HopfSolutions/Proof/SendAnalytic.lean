module

public import HopfSolutions.Proof.SendRight

/-! Holomorphy in ℓ¹ by uniform finite-band approximation using the first moment. -/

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

def inside (b : Setup) := {z : ℂ | b.Kstar < z.re}
lemma inside_open (b : Setup) : IsOpen (inside b) := isOpen_lt continuous_const Complex.continuous_re
lemma inside_sub (b : Setup) : inside b ⊆ half b := fun z h => (show b.Kstar < z.re from h).le
lemma half_mem (hz : z ∈ inside b) : half b ∈ 𝓝 z :=
  mem_of_superset ((inside_open b).mem_nhds hz) (inside_sub b)

def restrictModes (k : ℕ) (P : Modes) := ∑ n ∈ band k, P n • Arc.atom n

lemma restrict_eq (k : ℕ) (P : Modes) (n : ℤ) :
    restrictModes k P n = if n ∈ band k then P n else 0 := by
  change Arc.atMode n _ = _
  rw [restrictModes,map_sum]
  simp [Arc.atom_apply]

lemma restrict_cost (h : Estimate 1 ⇑P K) (k : ℕ) :
    ‖P - restrictModes k P‖ ≤ K/(1+k) := by
  have hf : Estimate 1 ⇑(P - restrictModes k P) K := by
    apply h.mono
    intro n
    rw [Arc.sub_apply,restrict_eq]
    split <;> simp
  have hz : (∑ n ∈ band k, ‖(P-restrictModes k P) n‖) = 0 :=
    Finset.sum_eq_zero fun n hn => by simp [restrict_eq,hn]
  rw [Arc.norm_eq]
  simpa only [hz,zero_add] using tail_bound hf k

lemma analytic_moment {f : ℂ → Modes} (hs : IsOpen S)
    (h : ∀ z ∈ S, Estimate 1 ⇑(f z) K)
    (hd : ∀ n, DifferentiableOn ℂ (fun z => f z n) S) :
    AnalyticOnNhd ℂ f S := by
  have hu : TendstoUniformlyOn (fun k z => restrictModes k (f z)) f atTop S := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    obtain ⟨j,hj⟩ := exists_nat_gt (K/ε)
    filter_upwards [eventually_ge_atTop j] with k hk z hz
    rw [dist_eq_norm]
    apply (restrict_cost (h z hz) k).trans_lt
    rw [div_lt_iff₀ (by positivity),mul_comm,← div_lt_iff₀ he]
    exact hj.trans_le (by linarith [show (j:ℝ) ≤ k by exact_mod_cast hk])
  apply DifferentiableOn.analyticOnNhd _ hs
  apply hu.tendstoLocallyUniformlyOn.differentiableOn _ hs
  refine Eventually.of_forall fun k => ?_
  convert DifferentiableOn.sum (A := fun (n : ℤ) z => f z n • Arc.atom n)
      (u := band k) (fun n _ => (hd n).smul_const _) using 1
  funext z; rw [Finset.sum_apply]; rfl

lemma Settles.moment [l.NeBot] (h : Settles a b ω l Y) (fit : d₀.Fits B b) (hb : 0 < B)
    (hz : z ∈ half b) (q i) : Estimate 1 ⇑(field Y q i z) (d₀.K / unit a q i) :=
  estimate_limit (h.at_z z hz q i) tendsto_const_nhds
    ((h.toFamily.point fit hb ‖z‖).mono fun _ hj => (hj z (mem_cap.mpr ⟨hz,le_rfl⟩)).modes q i)

lemma Settles.analytic [l.NeBot] (h : Settles a b ω l Y) (fit : d₀.Fits B b) (hb : 0 < B)
    (q i) : ContinuousOn (field Y q i) (half b) ∧ AnalyticOnNhd ℂ (field Y q i) (inside b) := by
  refine ⟨(h.uniform fit hb q i).1,analytic_moment (inside_open b)
    (fun _ hz => h.moment fit hb (inside_sub b hz) q i) ?_⟩
  intro n z hz
  exact ((h.mode_D fit hb (inside_sub b hz) q i n).hasDerivAt
    (half_mem hz)).differentiableAt.differentiableWithinAt

end Emission
end DelayedHopf
