module

public import HopfSolutions.Proof.SendRadiation

/-! Positive ranges and simultaneous choices of the passage and radiation constants. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

open Initial (NonlinearFlow)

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

def GoodPhase (a : Data) (χ₀ : ℝ) :=
  ∀ χ : ℝ, |χ| ≤ χ₀ → 0 < a.p - |χ| ∧ a.p^2+2*a.p*χ < 1

theorem phases (ha : a.Valid) : ∃ χ₀ > (0:ℝ), GoodPhase a χ₀ := by
  have hp := ha.p_pos
  have hc := ha.c_pos
  refine ⟨min (a.p/2) (a.c/(4*a.p)),by positivity,fun χ hχ => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hχ
  have ht := (le_div_iff₀ (by positivity : 0 < 4*a.p)).mp ((le_abs_self χ).trans h₂)
  unfold Data.c at hc ht
  constructor <;> linarith

theorem ranges (ha : a.Valid) (hc : 0 < χ₀) (hv : GoodPhase a χ₀) (hg : 0 < g₀) :
    Ranges a χ₀ (g₀/8) (Real.sqrt a.p/2) := by
  have hp := Real.sqrt_pos.mpr ha.p_pos
  exact ⟨hc,by positivity,half_pos hp,half_lt_self hp,hv⟩

lemma configuration_valid (cfg : Configuration d₀ b B) (hb : 0 < b.ball) :
    b.Valid a (g₀/8) ∧ Lattice a b.g₀ := by
  have hm := d₀.margins
  have hg := hm.pos
  refine ⟨⟨?_,?_,?_,?_,(degree_gt ..).trans_le cfg.fit.degree,
    (radius_gt ..).trans_le cfg.fit.radius,cfg.fit.slope.1,cfg.fit.room,hb⟩,?_⟩
  · rw [cfg.fit.h]; exact hm.left
  · rw [cfg.fit.g]; exact hg
  · rw [cfg.fit.g]; linarith
  · rw [cfg.fit.h,cfg.fit.g]; exact hm.width
  rw [cfg.fit.g]
  exact hm.lattice

theorem configure (d₀ : UniformData a χ₀ h₀ g₀) (hc : 0 < χ₀) (hb : 0 < B) :
    ∃ b : Setup, Configuration d₀ b B ∧ 0 < b.ball := by
  obtain ⟨M,hM⟩ := Emission.available d₀.margins.valid d₀.margins.lattice hc
  let c := Completion.degree a χ₀ B
  let r := Completion.radius a c d₀.H
  let k := Completion.slope a d₀.R d₀.κ
  let b : Setup := ⟨h₀,g₀,c,r,k,max (d₀.clearance c r k) M,1⟩
  have hk : 0 < k := Completion.slope_pos d₀.margins.valid d₀.radius d₀.levels.disk
  have fit : d₀.Fits B b := ⟨rfl,rfl,le_rfl,le_rfl,⟨hk,le_rfl⟩,le_max_left ..⟩
  exact ⟨b,⟨fit,hb,hM _ rfl (le_max_right ..)⟩,one_pos⟩

theorem realization (ha : a.Valid) (law : ArcLaw) :
    ∃ (b : Setup) (χ₀ h₁ ρ₀ : ℝ), Ranges a χ₀ h₁ ρ₀ ∧ b.Valid a h₁ ∧ Lattice a b.g₀ ∧
      NonlinearFlow a χ₀ ∧ RadiationLaw a b χ₀ := by
  obtain ⟨χ₀,hc,hv⟩ := phases ha
  obtain ⟨h₀,g₀,hm⟩ := Passage.margins ha
  obtain ⟨d₀⟩ := uniform_data hm hc
  obtain ⟨b,cfg,hb⟩ := configure d₀ hc zero_lt_one
  obtain ⟨h₁,h₂⟩ := configuration_valid cfg hb
  exact ⟨b,χ₀,_,_,ranges ha hc hv hm.pos,h₁,h₂,DampingEnergy.nonlinearFlow ha χ₀,
    radiation cfg law⟩

end Emission
end DelayedHopf
