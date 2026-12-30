module

public import HopfSolutions.Proof.SendGradient

/-! A fixed Lipschitz constant for each angular coordinate, independent of the cap. -/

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

def leading (a : Data) (o : Sample) (i : Channel) (n : ℤ) (z : ℂ) :=
  -(main a o z i n)/a.Λ

def tolerance (a : Data) (η L K : ℝ) (n : ℤ) :=
  loss₀ a η L K n / ‖a.Λ‖ + 2*η^2/‖a.Λ‖

lemma tol_limit (ha : a.Valid) (L K : ℝ) (n : ℤ) :
    Tendsto (fun η => tolerance a η L K n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [tolerance,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,add_zero] using
    ((loss_zero ha L K n).div_const ‖a.Λ‖).add
      (((eta_tendsto.pow 2).const_mul 2).div_const ‖a.Λ‖)

lemma Point.close (h : Point d₀ b B o z) (hs : ∀ x ∈ S, contains a b o x)
    (hz : z ∈ S) (i n) :
    Close (wave a o i n) S z (leading a o i n z) (tolerance a o.η d₀.L d₀.K n) := by
  apply (h.derivative hs hz i n).weaken
  rw [leading,← sub_div,neg_sub_neg,norm_div,norm_sub_rev]
  exact add_le_add (div_le_div_of_nonneg_right (h.drive_error i n) (norm_nonneg _)) le_rfl

def lip (a : Data) (χ₀ K : ℝ) (n : ℤ) :=
  (‖a.Λ‖*‖symbol n‖*K + (1+χ₀)*(4*K^3) + ‖a.Λ‖*K) / ‖a.Λ‖ + 1

lemma force_le (d₀ : UniformData a χ₀ h₀ g₀) (X : Space) :
    ‖forcing a X‖ ≤ ‖a.Λ‖*d₀.K := by
  have ha := d₀.margins.valid
  have hh := ZeroMode.forced_size ha
    ⟨le_rfl,by have := ha.σ_pos; positivity⟩ X .direct 0
  have hv := (const_le (le_refl (0:ℝ)) 0).trans (hh.trans d₀.reserve.source)
  rw [forced,source_zero,norm_neg,coeff_abs,norm_div,div_le_iff₀
    (norm_pos_iff.mpr Data.Valid.Λ_ne),mul_comm] at hv
  exact hv

lemma Point.size (h : Point d₀ b B o z) (i n) : ‖wave a o i n z‖ ≤ d₀.K := by
  simpa [wave,physical] using h.bound (kind n) i n 0

lemma Point.leading_le (h : Point d₀ b B o z) (i n) :
    ‖leading a o i n z‖ + 1 ≤ lip a χ₀ d₀.K n := by
  obtain ⟨e⟩ := h.run
  rw [leading,norm_div,norm_neg,lip]
  apply add_le_add _ le_rfl
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  rw [main]
  apply (norm_add_le ..).trans
  apply add_le_add
  · apply (norm_sub_le ..).trans
    rw [norm_mul,norm_mul,coeff_abs,norm_mul,coeff_abs]
    apply add_le_add (mul_le_mul_of_nonneg_left (h.size i n) (by positivity))
    have hm := nonlinear_mass h.budget (kind n)
    exact mul_le_mul (Field.beta_cap e.run.data.phase)
      ((const_le h.budget.radius.le _).trans (hm.single h.budget.radius.le i n))
      (norm_nonneg _) (by have := d₀.levels.phase; positivity)
  split
  · exact force_le d₀ _
  · rw [norm_zero]; have := d₀.levels.Kpos; positivity

lemma Family.lipschitz (h : Family a b ω l) (fit : d₀.Fits B b) (hb : 0 < B)
    (R : ℝ) (i : Channel) (n : ℤ) :
    ∀ᶠ j in l, ∀ z ∈ cap b R, ∀ t ∈ cap b R,
      ‖wave a (ω j) i n z - wave a (ω j) i n t‖ ≤ lip a χ₀ d₀.K n * ‖z-t‖ := by
  filter_upwards [h.point fit hb R, h.eta.eventually ((tol_limit d₀.margins.valid d₀.L d₀.K n).eventually
    (ge_mem_nhds zero_lt_one))] with j hj hh
  have hd (z) (hz : z ∈ cap b R) := ((hj z hz).close (fun _ hx => (hj _ hx).inside) hz i n).bound
    ((add_le_add le_rfl hh).trans ((hj z hz).leading_le i n))
  choose! D hD hE using hd
  exact fun _ hz _ ht => Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hD hE
    (cap_convex ..) ht hz

end Emission
end DelayedHopf
