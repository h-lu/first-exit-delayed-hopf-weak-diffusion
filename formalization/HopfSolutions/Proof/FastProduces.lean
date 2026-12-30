module

public import HopfSolutions.Proof.FastVertex

/-! The graph of the selected amplitudes is single valued for any larger fixed bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}
variable {F : System}

open Completion Emission
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀} {u₀ : Trajectory}

def pair (a : Data) (η : ℝ) (X : Space) (P : Jet) (U : ℝ → Jet) : ℂ × ℂ :=
  ((P .direct 0 0 - U 0 .direct 0 0) / (Real.rpow η (8/3) : ℂ),
   (P .direct 0 0 / (η:ℂ)^2 + sourceTaylor a X 0 / a.Λ) / (Real.rpow η (2/3) : ℂ))

lemma produces_iff {out : ℂ × ℂ} :
    Produces a b η χ u₀ X B out ↔ ∃ G Φ, Transport a b η χ X u₀ G Φ ∧
      ∃ U, Mixed a b η χ X (projection a b η χ X Φ) B U ∧
        out = pair a η X (projection a b η χ X Φ) U := by
  simp only [Produces,projection,tip,pair,Prod.ext_iff]

def Specified (a : Data) (b : Setup) (η χ : ℝ) (u₀ : Trajectory) (X : Space) (M : ℝ) :=
  let out := signal a b η χ u₀ X
  Produces a b η χ u₀ X b.ball out ∧
    ∀ other, Produces a b η χ u₀ X M other → other = out

lemma mixed_le (hu : Mixed a b η χ X P B U) (hb : B ≤ M) : Mixed a b η χ X P M U := by
  obtain ⟨hh,he⟩ := mixed_iff.mp hu
  exact mixed_iff.mpr ⟨fun t ht => jet_le (hh t ht)
    (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)),he⟩

lemma produces_le {out : ℂ × ℂ} (hu : Produces a b η χ u₀ X B out) (hb : B ≤ M) :
    Produces a b η χ u₀ X M out := by
  obtain ⟨G,Φ,hg,U,hh,he⟩ := produces_iff.mp hu
  exact produces_iff.mpr ⟨G,Φ,hg,U,mixed_le hh hb,he⟩

lemma unique_output (e : Analysis d₀ b B η χ X u₀) (hx : X ∈ sublevel a η b.g₀)
    (hv : Validated a b η χ X (projection a b η χ X e.U) M) {out : ℂ × ℂ}
    (ho : Produces a b η χ u₀ X M out) :
    out = pair a η X (projection a b η χ X e.U)
      (stable a b η χ X (projection a b η χ X e.U)) := by
  obtain ⟨G,Φ,hg,U,hh,he⟩ := produces_iff.mp ho
  rw [projection_eq e hx hg] at hh he
  rw [he,pair,pair,hv.2 U hh (left_mem_Icc.mpr (terminal_nn _))]

lemma specified (e : Analysis d₀ b B η χ X u₀) (hx : X ∈ sublevel a η b.g₀)
    (hv : Validated a b η χ X (projection a b η χ X e.U) M) (hb : b.ball ≤ M) :
    Specified a b η χ u₀ X M := by
  have hu : ∃ out, Produces a b η χ u₀ X b.ball out :=
    ⟨_,produces_iff.mpr ⟨e.G,e.U,e.transport hx,_,hv.1,rfl⟩⟩
  have hs := Classical.epsilon_spec hu
  exact ⟨hs,fun _ ho => (unique_output e hx hv ho).trans
    (unique_output e hx hv (produces_le hs hb)).symm⟩


theorem uniform_specified (fit : d₀.Fits B b) (hb : 0 < B) (hc : 0 < χ₀)
    (hp : 0 < b.ball) (hm : 8*physicalCost d₀.ρ d₀.K ≤ b.ball) (hM : b.ball ≤ M) :
    Uniform a χ₀ fun η χ u => smallDegree η ≤ bigDegree b η ∧ BoundedPair a η χ ∧
      ∀ X ∈ sublevel a η b.g₀, Specified a b η χ u X M := by
  have ha := d₀.margins.valid
  have h₁ := d₀.frames b fit.h fit.g fit.room
  have h₂ := degree_eventually ((degree_gt ..).le.trans fit.degree)
  have h₃ := validated ha hc.le hp hM hm (d₀.D+(2+a.Y/a.p))
  filter_upwards [uniform_analysis fit hb,h₁,h₂,h₃,eta_small]
    with η h hf hd hv he χ hχ u hu
  refine ⟨hd,Carrier.boundedPair ha η χ,fun X hx => ?_⟩
  obtain ⟨e⟩ := h χ hχ u hu X
  have ht := (hf χ hχ X).real_bound (contains e hx)
  exact specified e hx (hv χ hχ X ht _ (projected e hx hd
    ⟨(width_pos he.1).le,width_eta ⟨he.1,he.2.1⟩⟩).bound) hM

end Fast
end DelayedHopf
