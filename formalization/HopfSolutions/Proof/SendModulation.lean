module

public import HopfSolutions.Proof.SendDerivative

/-! Angular modulation commutes with convolution and produces the exact signed cubic factors. -/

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

open Wiener

def modulate (t c : ℂ) (f : ℤ → ℂ) := fun n => f n * (c*t^n)

lemma conv_mod (ht : t ≠ 0) (c d : ℂ) (f g : ℤ → ℂ) :
    conv (modulate t c f) (modulate t d g) = modulate t (c*d) (conv f g) := by
  funext n
  change _ = conv f g n * (c*d*t^n)
  rw [conv_fiber,conv_fiber,← tsum_mul_right]
  apply tsum_congr
  intro u
  rw [show t^n = t^u.val.1 * t^u.val.2 by rw [← zpow_add₀ ht,fiber_sum]]
  simp only [modulate]
  ring

lemma tri_mod (ht : t ≠ 0) (c d e : ℂ) (f g h : ℤ → ℂ) (n : ℤ) :
    tri (modulate t c f) (modulate t d g) (modulate t e h) n =
      tri f g h n * (c*d*e*t^n) := by
  rw [tri,conv_mod ht,conv_mod ht]
  rfl

def stream (Y : Inner) (z : ℂ) : Streams := fun q i => field Y q i z

lemma actual_eq (Y : Inner) (a : Data) (z : ℂ) (q : Bool) (i : Channel) :
    actual Y a z q i = modulate Y.t (factor a Y.r q i) (stream Y z q i) := rfl

lemma signed (hr : Y.r ≠ 0) (a : Data) (q : Bool) (i : Channel) :
    factor a Y.r true i * factor a Y.r q i * factor a Y.r true i.other =
      -a.Λ*factor a Y.r q i ∧
    factor a Y.r true i * factor a Y.r true i * factor a Y.r q i.other =
      -a.Λ*factor a Y.r q i := by
  have he := normal_mul hr a i
  have ht : normalizer a Y.r i*normalizer a Y.r i.other * root a^2 = -a.Λ := by
    rw [he,root_sq,neg_one_mul]
  simp only [factor,ite_true]
  rw [← ht]
  constructor <;> ring

lemma signed_interaction (hr : Y.r ≠ 0) (ht : Y.t ≠ 0) (a : Data) (z : ℂ) (q : Bool) (i n) :
    interaction (actual Y a z) q i n =
      interaction (stream Y z) q i n * (-a.Λ*rotate a Y.r Y.t q i n) := by
  cases q <;> simp only [interaction,Bool.false_eq_true,ite_false,ite_true,actual_eq,tri_mod ht,
    (signed hr a true i).1,(signed hr a false i).1,(signed hr a false i).2,rotate] <;> ring

end Emission
end DelayedHopf
