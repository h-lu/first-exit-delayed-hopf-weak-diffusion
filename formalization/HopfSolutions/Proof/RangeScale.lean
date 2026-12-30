module

public import HopfSolutions.Proof.NonlinearEntrance
public import HopfSolutions.Proof.Rescale

/-! Homogeneity removes the auxiliary size cut on the cubic coefficient in the Picard limit. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Iteration

open Contour

def stretch (r : ℝ) (u : Trace) : Trace := fun z j => r*u z j

lemma J_mul (a : Data) (η : ℝ) (j : ℤ) (z c : ℂ) (f g : ℂ → ℂ)
    (h : ∀ t, f t = c*g t) : J a η j f z = c*J a η j g z := by
  rw [J,J,mul_left_comm c]
  congr 1
  unfold Contour.primitive piece
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Contour.tiltIn,h]
  ring

lemma response_mul (a : Data) (η : ℝ) (z β γ c : ℂ) (u : Trace) (j : ℤ)
    (he : β = c*γ) :
    response a η β u z j = c*response a η γ u z j := by
  rw [response,response,← mul_div_assoc]
  exact congrArg (fun b => b/(eps η:ℂ)) (J_mul a η j z c _ _
    (fun t => show β*Cells.react u t j = _ from by rw [he,mul_assoc]; rfl))

lemma conv_scale (a b : ℂ) (f g : ℤ → ℂ) (n : ℤ) :
    conv (fun k => a*f k) (fun k => b*g k) n = (a*b)*conv f g n := by
  rw [Wiener.conv_fiber,Wiener.conv_fiber,← tsum_mul_left]
  exact tsum_congr (fun p => by ring)

lemma picard_stretch (a : Data) (η r : ℝ) (β γ : ℂ) (u : Trace) (he : γ*(r:ℂ)^2 = β) :
    picard (a.scale r) η γ (stretch r u) = stretch r (picard a η β u) := by
  funext z j
  rw [stretch,picard,picard,mul_add]
  congr 1
  · rw [Initial.exactMode,Initial.exactMode,Units.fhat_scale,Complex.ofReal_mul,mul_assoc]; rfl
  change J a η j (Cells.forcing γ (stretch r u) j) z / (eps η:ℂ) =
    r*(J a η j (Cells.forcing β u j) z / (eps η:ℂ))
  rw [← mul_div_assoc]
  congr 1
  apply J_mul
  intro t
  simp only [Cells.forcing,Cells.react,stretch,map_mul,Complex.conj_ofReal]
  have hv : stretch r u t = fun n => r*u t n := rfl
  rw [hv,funext (conv_scale (r:ℂ) r (u t) (fun j => conj (u (conj t) (-j)))),conv_scale,← he]
  ring

lemma approx_stretch (a : Data) (η r : ℝ) (β γ : ℂ) (u : Trace) (he : γ*(r:ℂ)^2 = β) (n : ℕ) :
    approx (a.scale r) η γ (stretch r u) n = stretch r (approx a η β u n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ,succ,ih,picard_stretch a η r β γ _ he]

lemma unstretch {r : ℝ} (hr : 0 < r) (v : Trace) :
    stretch r⁻¹ (stretch r v) = v := by
  funext z j
  simp [stretch,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr.ne')]

lemma reg_stretch {S : Set ℂ} {u : Trace} (h : Regular S u) (r : ℝ) (hc : IsCompact S) :
    Regular S (stretch r u) := fun j => (Approximable.const (r:ℂ)).mul (h j) hc

lemma bound_stretch {S : Set ℂ} {u : Trace} {r M : ℝ} {w : ℤ → ℝ} (hr : 0 < r)
    (h : Bound S w M u) : Bound S w (r*M) (stretch r u) := by
  intro z hz j
  rw [stretch,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _ hz j) hr.le


lemma unrestricted_limit {a : Data} {η b e K M : ℝ} {β : ℂ} {w : ℤ → ℝ} {u : Trace}
    (ha : a.Valid) (h : Domain a η b e 0 w K M)
    (hf : ∀ n, Controlled (wedge a b e) w M (approx a η β u n)) :
    ∃ v, Controlled (wedge a b e) w M v ∧ Fixed (wedge a b e) a η β v ∧
      ∀ z ∈ wedge a b e, ∀ j, Tendsto (fun n => approx a η β u n z j) atTop (𝓝 (v z j)) := by
  let r := 1+‖β‖
  let γ := β/(r:ℂ)^2
  have hr : 0 < r := by unfold r; positivity
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  have hγ : γ*(r:ℂ)^2 = β := div_mul_cancel₀ _ (pow_ne_zero _ hn)
  have hs : ‖γ‖ ≤ 2 := by
    rw [show γ = β/(r:ℂ)^2 from rfl,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le,
      div_le_iff₀ (by positivity)]
    unfold r
    nlinarith [norm_nonneg β]
  have H : Domain (a.scale r) η b e γ w K (r*M) :=
    ⟨h.eta,⟨h.apex.pos,h.apex.gap,h.apex.slope,h.apex.start⟩,h.start,hs,h.weight,
      h.positive,mul_nonneg hr.le h.bound⟩
  have hc := compact ha h.apex e
  have hu (n) : Controlled (wedge (a.scale r) b e) w (r*M)
      (approx (a.scale r) η γ (stretch r u) n) := by
    rw [approx_stretch a η r β γ u hγ]
    exact ⟨reg_stretch (hf n).1 r hc,bound_stretch hr (hf n).2⟩
  obtain ⟨v,hv,he,ht⟩ := bounded_limit (Units.valid ha hr) H hu
  have hb : Bound (wedge a b e) w M (stretch r⁻¹ v) := by
    have hh := bound_stretch (inv_pos.mpr hr) hv.2
    rw [inv_mul_cancel_left₀ hr.ne'] at hh
    exact hh
  refine ⟨stretch r⁻¹ v,⟨reg_stretch hv.1 _ hc,hb⟩,?_,?_⟩
  · intro z hz
    have hh := he (x := z) hz
    have hr' : stretch r (stretch r⁻¹ v) = v := by
      simpa using unstretch (inv_pos.mpr hr) v
    have he' := picard_stretch a η r β γ (stretch r⁻¹ v) hγ
    rw [hr'] at he'
    rw [he'] at hh
    ext1 j
    have h₁ := congrArg (fun f => (r:ℂ)⁻¹*f j) hh
    simpa only [stretch,inv_mul_cancel_left₀ hn,Complex.ofReal_inv] using h₁
  intro z hz j
  have hh := (ht z hz j).const_mul (r:ℂ)⁻¹
  simp only [approx_stretch a η r β γ u hγ,stretch,inv_mul_cancel_left₀ hn] at hh
  simpa only [stretch,Complex.ofReal_inv] using hh

end Iteration
end DelayedHopf
