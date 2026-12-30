module

public import HopfSolutions.Proof.TiltCost

/-! Endpoint control of the common exponent by two half-interval secants. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {α γ β ω l : ℝ} {z w : ℂ}

lemma secant (ha : a.Valid) (h : Tilt a α γ) (hb : β ∈ Icc (-α) α)
    {s t u : ℝ} (hl : 0 ≤ l) (ht : t-s=(1-a.p*β)*l)
    (hs : (1-a.p*α)*u-a.p*γ ≤ s) (he : (1-a.p*α)*(u+l)-a.p*γ ≤ t) :
    cost a/4*((a.p-β)*l)^2 ≤
      (max t 0 ^ 2 - max s 0 ^ 2)/2 - a.c * (rate α γ (u+l/2)*l) := by
  have hm : (1-a.p*α)*(u+l/2)-a.p*γ ≤ (s+t)/2 := by linarith
  have h₁ := segment_mid ha h hb (show 0 ≤ l/2 by positivity) (by linarith : (s+t)/2-s = _) hs hm
  have h₂ := segment_mid ha h hb (show 0 ≤ l/2 by positivity) (by linarith : t-(s+t)/2 = _)
    hm (by linarith : (1-a.p*α)*(u+l/2+l/2)-a.p*γ ≤ t)
  have hv : l/2 ≤ |u+l/2/2|+|u+l/2+l/2/2| := by
    linarith [neg_le_abs (u+l/2/2),le_abs_self (u+l/2+l/2/2)]
  have H := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ cost a * (a.p-β)^2 * (l/2) by have := cost_pos ha; positivity)
  unfold rate at *
  linarith only [h₁,h₂,H]

def r (a : Data) (z : ℂ) := z.re-a.p+a.p*|z.im|

/-- This is the numerator cν of the paper's moving detuning. -/
def nu (a : Data) (z : ℂ) := a.p*(z.re-a.p)+|z.im|
def φ (a : Data) (z : ℂ) := max (r a z) 0 ^ 2 / (2*a.c)

def U (a : Data) (ω : ℝ) (z : ℂ) := z.re-a.p+a.p*ω
def V (ω : ℝ) (z : ℂ) := ω-z.im
def G (a : Data) (ω : ℝ) (z : ℂ) := (U a ω z ^ 2 - V ω z ^ 2)/2

def along (α : ℝ) : ℂ := 1 - Complex.I*α

def back (z : ℂ) (α l : ℝ) := z - (l:ℂ)*along α

@[simp] lemma back_re (z : ℂ) (α l : ℝ) : (back z α l).re = z.re-l := by
  simp [back,along]

@[simp] lemma back_im (z : ℂ) (α l : ℝ) : (back z α l).im = z.im+l*α := by
  simp [back,along]

lemma Ut (a : Data) (ω : ℝ) (z : ℂ) (α l : ℝ) :
    U a ω (back z α l) = U a ω z-l := by simp [U]; ring

lemma Vt (ω : ℝ) (z : ℂ) (α l : ℝ) :
    V ω (back z α l) = V ω z-α*l := by simp [V]; ring

lemma residual (hv : V ω z = α*U a ω z + γ) (l : ℝ) :
    V ω (back z α l) = α*U a ω (back z α l)+γ := by
  rw [Vt,Ut,hv]
  ring

lemma r_lead (ha : a.Valid) (hv : V ω z = α*U a ω z + γ) :
    (1-a.p*α)*U a ω z-a.p*γ ≤ r a z := by
  rw [show (1-a.p*α)*U a ω z-a.p*γ = U a ω z-a.p*V ω z by rw [hv]; ring]
  unfold U V r
  linarith [mul_le_mul_of_nonneg_left (le_abs_self z.im) ha.p_pos.le]

lemma gain (hv : V ω z = α*U a ω z + γ) (l : ℝ) :
    G a ω z - G a ω (back z α l) = rate α γ (U a ω z-l/2)*l := by
  rw [G,G,Ut,Vt,hv,rate]
  ring

lemma secant_slope (hα : 0 ≤ α) (hl : 0 < l) (z : ℂ) :
    ∃ β ∈ Icc (-α) α, |(back z α l).im|-|z.im| = β*l := by
  rw [back_im]
  have ht := abs_abs_sub_abs_le_abs_sub (z.im+l*α) z.im
  rw [add_sub_cancel_left,abs_of_nonneg (mul_nonneg hl.le hα)] at ht
  exact ⟨_,⟨(le_div_iff₀ hl).mpr (by linarith [(abs_le.mp ht).1]),
    (div_le_iff₀ hl).mpr (by linarith [(abs_le.mp ht).2])⟩, (div_mul_cancel₀ _ hl.ne').symm⟩


lemma drop (ha : a.Valid) (h : Tilt a α γ) (hv : V ω z = α*U a ω z + γ)
    (hl : 0 ≤ l) :
    cost a/(4*a.c)*(nu a z-nu a (back z α l))^2 ≤
      φ a z - φ a (back z α l) - (G a ω z - G a ω (back z α l)) := by
  rcases hl.eq_or_lt with he|hl
  · subst l; simp [back]
  obtain ⟨β,hb,hy⟩ := secant_slope h.lo hl z
  have hu : U a ω z = U a ω (back z α l)+l := (by rw [Ut]; ring)
  have hr : r a z-r a (back z α l) = (1-a.p*β)*l := by
    unfold r
    rw [back_re]
    linear_combination -a.p*hy
  have hn : nu a z - nu a (back z α l) = (a.p-β)*l := by
    unfold nu
    rw [back_re]
    linarith
  have hs := secant ha h hb hl.le hr (r_lead ha (residual hv l))
    (show (1-a.p*α)*(U a ω (back z α l)+l)-a.p*γ ≤ r a z by rw [← hu]; exact r_lead ha hv)
  rw [hn,gain hv l,φ,φ]
  rw [Ut,show U a ω z-l+l/2 = U a ω z-l/2 by ring] at hs
  have := ha.c_pos
  unfold rate at hs ⊢
  field_simp
  linarith only [hs]

end Contour
end DelayedHopf
