module

public import HopfSolutions.Proof.SendCubic

/-! Linear symbol in the enlarged coordinate and the cost of both Taylor derivatives. -/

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

def drift₀ (a : Data) (η : ℝ) (z : ℂ) (i : Channel) (n : ℤ) :=
  Initial.sectionTime a η z - i.coeff Complex.I -
    i.coeff (a.D * a.Λ) * eps η * ((n:ℂ) * N a η)^2

lemma drift₀_eq (a : Data) (he : 0 < η) (z : ℂ) (i : Channel) (n : ℤ) :
    drift₀ a η z i n - i.coeff a.Λ * symbol n =
    (η:ℂ)*Scaled.shift a η z + i.coeff a.Λ * omega a η (N a η) * (n:ℂ)^2 := by
  rw [drift₀,Scaled.shift,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr he.ne')]
  cases i <;> simp [omega,Channel.coeff,Data.Λ,symbol] <;> ring

def diffCost (a : Data) (η : ℝ) (n : ℤ) :=
  ‖(a.D:ℂ)*a.Λ‖*(2*|(n:ℝ)| *(η^2*|((N a η):ℝ)|)*η + 2*η^2)

def spatial₀ (a : Data) (η : ℝ) (J : Jet) (q : Bool) (i : Channel) (n : ℤ) :=
  i.coeff (a.D*a.Λ)*eps η *
    (2*Complex.I*((n:ℂ)*N a η)*raw η q J i n 1 + 2*raw η q J i n 2)

lemma spatial_est (he : 0 < η) (h : ∀ d, ‖raw η q J i n d‖*η^d ≤ K) (a : Data) :
    ‖spatial₀ a η J q i n‖ ≤ diffCost a η n * K := by
  rw [spatial₀,norm_mul,norm_mul,coeff_abs,Complex.norm_real,eps,
    Real.norm_of_nonneg (pow_pos he _).le]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity))
  simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast,
    show ‖(2:ℂ)‖ = 2 by norm_num]
  unfold diffCost
  rw [← norm_mul (a.D:ℂ) a.Λ,mul_assoc,mul_assoc (‖(a.D:ℂ)*a.Λ‖)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left (h 1)
    (show 0 ≤ 2*|(n:ℝ)| *(η^2*|((N a η):ℝ)|)*η by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (h 2) (show 0 ≤ 2*η^2 by positivity)
  linarith only [h₁,h₂]

lemma diffCost_zero (ha : a.Valid) (n : ℤ) :
    Tendsto (fun η => diffCost a η n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hn := (Packet.scale_N ha).abs
  simp only [abs_mul,abs_sq] at hn
  simpa [diffCost] using (((hn.const_mul (2*|(n:ℝ)|)).mul eta_tendsto).add
    ((eta_tendsto.pow 2).const_mul 2)).const_mul ‖(a.D:ℂ)*a.Λ‖

end Emission
end DelayedHopf
