module

public import HopfSolutions.Proof.FastProduces

/-! An auxiliary larger sublevel with exactly the same incoming section, projection and amplitudes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Transfer

open Emission Completion

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s u L₀ M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample}

def enlarge (b : Setup) : Setup :=
  {b with h₀ := b.h₀-b.g₀, g₀ := 3*b.g₀/2}

lemma xi_enlarge (b : Setup) (x : ℝ) : xi (enlarge b) x = xi b x := by
  simp only [xi,enlarge]
  ring

lemma transport_enlarge :
    Transport a (enlarge b) η χ X u₀ G U ↔ Transport a b η χ X u₀ G U := by
  unfold Transport
  dsimp only
  rw [xi_enlarge]
  rfl

lemma produces_enlarge {out : ℂ × ℂ} :
    Produces a (enlarge b) η χ u₀ X B out ↔ Produces a b η χ u₀ X B out := by
  simp only [Produces,transport_enlarge]
  rfl

lemma signal_enlarge (a b η χ u X) :
    signal a (enlarge b) η χ u X = signal a b η χ u X := by
  have he : Produces a (enlarge b) η χ u X (enlarge b).ball = Produces a b η χ u X b.ball :=
    funext fun _ => propext produces_enlarge
  rw [signal,signal,he]

lemma specified_enlarge :
    Fast.Specified a (enlarge b) η χ u₀ X B ↔ Fast.Specified a b η χ u₀ X B := by
  simp only [Fast.Specified,signal_enlarge,produces_enlarge]
  rfl

theorem prepared (fit : d₀.Fits B (enlarge b)) (hb : 0 < B) (hc : 0 < χ₀)
    (hp : 0 < b.ball) (hm : 8*physicalCost d₀.ρ d₀.K ≤ b.ball) :
    Prepared a b χ₀ := by
  refine ⟨fun X d => (Fast.source_series d₀.margins.valid X d).1,fun M hM => ?_⟩
  filter_upwards [Fast.uniform_specified fit hb hc hp hm hM] with η h χ hχ u hu
  obtain ⟨hd,ha,hx⟩ := h χ hχ u hu
  exact ⟨hd,ha,fun X hX => specified_enlarge.mp (hx X hX)⟩

end Transfer
end DelayedHopf
