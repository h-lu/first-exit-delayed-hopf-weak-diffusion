module

public import HopfSolutions.Proof.SendEven

/-! Lower semicontinuity for the two limiting fields and both zero modes. -/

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

lemma oddPrice_limit (h : Family a b ω l) (K C u : ℝ) :
    Tendsto (fun j => oddPrice K C (ω j).η u) l (𝓝 (oddPrice K C 0 u)) := by
  have hc : Continuous (fun x => Hyperbolic.cube (x*u)) := by
    change Continuous (fun x : ℝ => (x*u)^(1/3:ℝ))
    fun_prop (disch := norm_num)
  have ht : Continuous (fun x => oddPrice K C x u) := by unfold oddPrice; fun_prop
  exact ht.continuousAt.tendsto.comp h.limit

def Traces (Y : Inner) (a : Data) (z : ℂ) (K C : ℝ) :=
  (∀ i, Estimate 1 (fun n => field Y true i z n - firstOdd z n)
    (oddPrice K C 0 (depth a z) / unit a true i)) ∧
  (∀ i, Estimate 1 (fun n => if n = 0 then 0 else field Y false i z n)
    (K/depth a z/unit a false i)) ∧
  ‖Y.H z 0 - Y.input a .direct‖ ≤ K/(depth a z)^(2/3:ℝ)/unit a false .direct ∧
  ‖Y.K z 0 - Y.input a .reflected‖ ≤ K/depth a z/unit a false .reflected ∧
  (z.im ≤ 0 → ‖Y.H z 0 - Y.input a .direct‖ ≤
    K*(1+Real.log (depth a z))/depth a z/unit a false .direct)

lemma Settles.input [l.NeBot] (h : Settles a b ω l Y) (ha : a.Valid) (i : Channel) :
    Tendsto (fun j => witness a (ω j).X (ω j).r i) l (𝓝 (Y.input a i)) := by
  have hc : Tendsto (fun j => normalizer a (ω j).r i) l (𝓝 (normalizer a Y.r i)) := by
    cases i
    · exact h.r.const_mul _
    · exact tendsto_const_nhds.div h.r (unit_ne h.units.1)
  exact ((forcing_cont ha).continuousAt.tendsto.comp h.X).neg.div (hc.const_mul _)
    (mul_ne_zero (coeff_ne i a) (normal_ne (unit_ne h.units.1) a i))

lemma Settles.traces [l.NeBot] (h : Settles a b ω l Y) (ha : a.Valid)
    (hz : z ∈ half b) (hp : 0 < z.re) (hv : ∀ᶠ j in l, Reading a b (ω j) z K C) :
    Traces Y a z K C := by
  have ht (i) := ((h.at_z z hz false i 0).sub (h.input ha i)).norm
  refine ⟨fun i => estimate_limit (fun n => (h.at_z z hz true i n).sub
      (h.toFamily.nominal_limit ha hp i n)) ((oddPrice_limit h.toFamily K C _).div_const _)
      (hv.mono (fun _ hj => hj.odd_est hp i)),
    fun i => estimate_limit ?_ tendsto_const_nhds (hv.mono fun _ hj => hj.even_est i),
    le_of_tendsto (ht .direct) (hv.mono fun _ hj => hj.zeros.1),
    le_of_tendsto (ht .reflected) (hv.mono fun _ hj => hj.zeros.2.1),
    fun hi => le_of_tendsto (ht .direct) (hv.mono fun _ hj => hj.zeros.2.2 hi)⟩
  intro n
  by_cases hn : n = 0
  · simp [hn]
  simpa only [ite_eq_right hn] using h.at_z z hz false i n

lemma Traces.reflected (h : Traces Y a z K C) :
    Estimate 1 (fun n => Y.K z n - if n = 0 then Y.input a .reflected else 0)
      (2*(K/depth a z/unit a false .reflected)) := by
  have he := spike_est 0 (Y.K z 0-Y.input a .reflected) zero_le_one
  simp only [show freq 0 = 1 by simp [freq],one_mul,mul_one] at he
  rw [two_mul]
  apply ((h.2.1 .reflected).add (he.le h.2.2.2.1) zero_le_one).mono
  intro n
  by_cases hn : n = 0 <;> simp [hn,spike_at,field]

end Emission
end DelayedHopf
