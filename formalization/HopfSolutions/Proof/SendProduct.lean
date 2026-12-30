module

public import HopfSolutions.Proof.SendConvergence

/-! Limit of the unmodulated cubic and its even variation at a moving point. -/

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

abbrev Streams := Bool → Channel → ℤ → ℂ

def interaction (f : Streams) (q : Bool) (i : Channel) (n : ℤ) :=
  if q then tri (f true i) (f true i) (f true i.other) n
  else 2*tri (f true i) (f false i) (f true i.other) n +
    tri (f true i) (f true i) (f false i.other) n

def reverse (f : Streams) : Streams := fun q => f (!q)

lemma interaction_eq (a : Data) (o : Sample) (z : ℂ) (q : Bool) (i n) :
    nonlinear o.η q (o.U (o.time a z)) i n 0 =
    interaction (physical a o z) q i n + (o.η:ℂ)^4 *
      interaction (reverse (physical a o z)) (!q) i n := by
  cases q <;> simp only [nonlinear,interaction,reverse,Bool.false_eq_true,ite_false,ite_true,
    Bool.not_false,Bool.not_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul,tangent_const,
    Tracks.cubic_eq,triple_const] <;> rfl

def comb (U : Bool → Channel → Modes) (p q s : Bool) (i : Channel) (n : ℤ) :=
  Arc.atMode n (Arc.mul (Arc.mul (U p i) (U q i)) (U s i.other))

lemma comb_cont (p q s : Bool) (i : Channel) (n : ℤ) :
    Continuous (fun U => comb U p q s i n) := by
  unfold comb
  apply (Arc.atMode n).continuous.comp
  exact (Arc.mul.continuous.comp ((Arc.mul.continuous.comp
    (show Continuous (fun U : Bool → Channel → Modes => U p i) by fun_prop)).clm_apply
    (by fun_prop))).clm_apply (by fun_prop)

def packed (f : Streams) := fun p i => vector (f p i)
def summed (f : Streams) := ∀ p i, Summable (f p i)

lemma comb_eq {f : Streams} (hf : summed f) (p q s i n) : comb (packed f) p q s i n =
    tri (f p i) (f q i) (f s i.other) n := by
  change tri ⇑(vector (f p i)) ⇑(vector (f q i)) ⇑(vector (f s i.other)) n = _
  rw [vector_eq (hf ..),vector_eq (hf ..),vector_eq (hf ..)]

lemma interaction_limit {F : ι → Streams} {f : Streams}
    (h : Tendsto (fun j => packed (F j)) l (𝓝 (packed f)))
    (hf : summed f) (hv : ∀ᶠ j in l, summed (F j)) (q i n) :
    Tendsto (fun j => interaction (F j) q i n) l (𝓝 (interaction f q i n)) := by
  have ht (p q s) : Tendsto (fun j => tri (F j p i) (F j q i) (F j s i.other) n) l
      (𝓝 (tri (f p i) (f q i) (f s i.other) n)) := by
    rw [← comb_eq hf]
    exact ((comb_cont p q s i n).continuousAt.tendsto.comp h).congr'
      (hv.mono fun _ hj => comb_eq hj p q s i n)
  cases q
  · exact ((ht true false true).const_mul 2).add (ht true true false)
  exact ht true true true

end Emission
end DelayedHopf
