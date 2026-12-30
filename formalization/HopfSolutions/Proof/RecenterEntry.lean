module

public import HopfSolutions.Proof.RecenterSeed
public import HopfSolutions.Proof.SweepAnalytic

/-! On the initial side the recentered derivative consists only of the last Taylor row. -/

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

open Sweep Modulated

def remainder (c : ℂ) (U : ℂ → Jet) (ξ : ℂ) (V : Jet) : Jet :=
  dz U ξ - dy (U ξ) - ((-Complex.I)*c) • V

variable {Y w₀ : ℝ} {A₀ : Waves} {u₀ : Trajectory} {P₀ : DiskFlow.Pair}

lemma entry (q : Section.Record a η χ x Y w₀ R K u₀ A₀ G P₀)
    (hz : z+delta a η X ξ ∈ strip x Y w₀) (hd : HasDerivAt (delta a η X) c ξ)
    (hu : U =ᶠ[𝓝 ξ] fun v => start a η X v m G z)
    (hv : V = speed a η χ X ξ m G z) :
    remainder c U ξ V = edge m (raw a η X ξ G (z+delta a η X ξ)) := by
  let P := raw a η X ξ G (z+delta a η X ξ)
  let H := start a η X ξ m (Section.flow a η χ G) z
  have he : dz U ξ = truncate m (dy P) + c • H := by
    funext i n d
    have hm : (fun v => U v i n d) =ᶠ[𝓝 ξ] fun v => start a η X v m G z i n d :=
      hu.mono fun _ h => congrFun (congrFun (congrFun h i) n) d
    rw [dz,hm.deriv_eq]
    by_cases hj : d ≤ m
    · simp only [start,seed,truncate,ite_eq_left hj,Pi.add_apply,Pi.smul_apply,smul_eq_mul,H]
      exact (raw_d q hz hd i n d).deriv
    simp [start,seed,truncate,hj,H]
  have hh : ((-Complex.I)*c) • V = c • H := by
    rw [hv,speed,smul_smul,show -Complex.I*c*Complex.I=c by
      linear_combination -c*Complex.I_sq]
  have hj : U ξ = truncate m P := hu.eq_of_nhds
  rw [remainder,he,hj,hh,← truncate_dy]
  abel

lemma remainder_short (hu : ∀ᶠ w in 𝓝 ξ, Short m (U w)) (hv : Short m V) (c : ℂ) :
    Short m (remainder c U ξ V) := by
  intro i n d hd
  have he : (fun w => U w i n d) =ᶠ[𝓝 ξ] (fun _ => (0:ℂ)) :=
    hu.mono fun _ h => h i n d hd
  simp only [remainder,Pi.sub_apply,Pi.smul_apply,dz,he.deriv_eq,deriv_const',
    dy_short hu.self_of_nhds i n d hd,hv i n d hd,smul_zero,sub_zero]

end Recenter
end DelayedHopf
