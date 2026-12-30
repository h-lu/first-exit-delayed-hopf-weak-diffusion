module

public import HopfSolutions.Proof.ScaledWeights

/-! Damped high harmonics under uniform scaled bounds on odd and even fields. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Scaled

open Passage Tracks Growth Spectral Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}


def betaLoad (χ : ℝ) (J : Jet) : Jet := fun i n => (-i.coeff (beta χ)) • J i n

lemma Mass.feed (h : Mass m r J B) (hχ : |χ| ≤ χ₀) :
    Mass m r (betaLoad χ J) ((1+χ₀)*B) := by
  have hp (i) : ‖-(Channel.coeff i (beta χ))‖ ≤ 1+χ₀ := by
    rw [norm_neg,coeff_abs]
    exact Field.beta_cap hχ
  exact ⟨fun i d => (h.smul _).lines i d,fun i => ((h.smul _).bound i).le
    (mul_le_mul_of_nonneg_right (hp i) h.nn)⟩

def order (q : Bool) : ℕ := if q then 3 else 2

structure Budget (η r : ℝ) (m : ℕ) (w K : ℝ) (J : Jet) : Prop where
  range : Range η r
  radius : 0 < w
  bound : 1 ≤ K
  odd : Mass m w (part true η J) (K*amp r)
  even : Mass m w (part false η J) K

namespace Budget
variable (h : Budget η r m w K J)
include h
lemma Kpos : 0 < K := zero_lt_one.trans_le h.bound
lemma lines : Lines (part true η J) := h.odd.lines
lemma reaction_odd :
    Mass m w (reaction η true J) (4*K^3 * amp r^3) := by
  have hh := h.odd.cubic h.radius
  have hv := (h.even.tangent h.odd h.radius).smul ((η:ℂ)^3)
  apply (hh.add hv h.radius.le).mono
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg h.range.ep.le]
  have hp := h.Kpos
  have ha := h.range.ap
  have he := pow_le_one₀ h.range.ep.le h.range.eta (n := 3)
  have hx : amp r ≤ amp r^3 := by simpa using h.range.a_pow (show 1 ≤ 3 by decide)
  linarith only [mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left ha.le he).trans hx) (show 0 ≤ K^3 by positivity)]

lemma reaction_even :
    Mass m w (reaction η false J) (4*K^3 * amp r^2) := by
  have hh := h.odd.tangent h.even h.radius
  have hv := (h.even.cubic h.radius).smul ((η:ℂ)^3)
  apply (hh.add hv h.radius.le).mono
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg h.range.ep.le]
  have hp := h.Kpos
  have he := pow_le_one₀ h.range.ep.le h.range.eta (n := 3)
  linarith only [mul_le_mul_of_nonneg_left (he.trans (one_le_pow₀ h.range.a1 (n := 2)))
    (show 0 ≤ K^3 by positivity)]

lemma loads (hc : |χ| ≤ χ₀) (q : Bool) :
    Mass m w (loadPart η χ q J) ((1+χ₀)*(4*K^3*amp r^(order q))) := by
  cases q
  · exact h.reaction_even.feed hc
  exact h.reaction_odd.feed hc
end Budget


def highCost (a : Data) (χ₀ K : ℝ) := K + (1+χ₀)*(4*K^3*ratioBound a ^ 3)/a.p

lemma high_ge (ha : a.Valid) (hc : 0 ≤ χ₀) (hk : 0 ≤ K) : K ≤ highCost a χ₀ K := by
  have := ha.p_pos
  have := ratio_one ha
  exact le_add_of_nonneg_right (by positivity)

variable {U₀ V₀ : ℂ → Jet} {F : Frame} {G : Trace} {I : Set ℝ} {s u : ℝ} {c : ℂ}

def OnRoute (a : Data) (b : Setup) (η : ℝ) (F : Frame) (U₀ : ℂ → Jet)
    (z c : ℂ) (I : Set ℝ) (K : ℝ) : Prop :=
  ∀ s ∈ I, Budget η (F.dist a (along z c s)) (bigDegree b η)
    (F.rad b η s) K (U₀ (along z c s))

lemma amplify {L t : ℝ} (he : 0 < η) (hk : 0 ≤ K) (hp : 0 < t)  
    (r : ℝ) (hr : 0 ≤ r) : L*r ≤ t/η*((K+L/t)*η*r) := by
  rw [← mul_assoc,← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ he.ne',
    mul_add,mul_div_cancel₀ _ hp.ne']
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hp.le hk)) hr

set_option maxHeartbeats 440000 in
theorem Route.high_bound (h : Route a b η χ χ₀ B X F G U₀ V₀ u z 1 (Icc x y))
    (hh : Shape a b η H F) (hk : 2 ≤ b.Kstar) (hxy : x ≤ y)
    (hb : OnRoute a b η F U₀ z 1 (Icc x y) K)
    (hx : Control (bigDegree b η) (F.rad b η x) freq (tail q η (U₀ (along z 1 x))) (K*η)) :
    Mass (bigDegree b η) (F.rad b η y) (tail q η (U₀ (along z 1 y)))
      (highCost a χ₀ K * η * amp (F.dist a (along z 1 y))^(order q)) := by
  have hy : y ∈ Icc x y := ⟨hxy,le_rfl⟩
  have hg := hb y hy
  let A := amp (F.dist a (along z 1 y))
  have hA : 1 ≤ A := hg.range.a1
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have hp := hh.valid.p_pos
  have he := hh.pos
  have hc := (abs_nonneg χ).trans h.slice.phase
  have hK := hg.Kpos
  have hQ := ratio_one hh.valid
  let L := (1+χ₀)*(4*K^3*ratioBound a ^ 3)
  refine ⟨tail_lines (h.lines hy) _ _,h.damp (T := fun s => tail q η (U₀ (along z 1 s))) (D := fun s => loadPart η χ q (U₀ (along z 1 s))) (q := q) (K := K*η) (H := highCost a χ₀ K * η * A^(order q)) hxy (h.tails q) hx (M := L*A^(order q)) ?_ ?_ ?_⟩
  · intro s hs i
    have ht := (h.earlier hh hk hs hy hs.2).height
    apply (((hb s hs).loads h.slice.phase q).bound i).le
    have hp₀ := (hb s hs).range.ap
    change (1+χ₀)*(4*K^3*amp (F.dist a (along z 1 s))^order q) ≤ L*A^order q
    calc
      _ ≤ (1+χ₀)*(4*K^3*(ratioBound a*A)^order q) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hp₀.le ht _) (by positivity)) (by positivity)
      _ = (1+χ₀)*(4*K^3*ratioBound a ^ order q)*A^order q := by rw [mul_pow]; ring
      _ ≤ _ := by
        dsimp only [L]
        have ho : order q ≤ 3 := by cases q <;> decide
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ ho) (by positivity))
          (by positivity)) (by positivity)
  · apply (mul_le_mul_of_nonneg_right (high_ge hh.valid hc hK.le) he.le).trans
    exact le_mul_of_one_le_right (mul_nonneg (hK.le.trans (high_ge hh.valid hc hK.le)) he.le)
      (one_le_pow₀ hA)
  change L*A^order q ≤ a.p/η*((K+L/a.p)*η*A^order q)
  exact amplify he hK.le hp _ (pow_nonneg hA'.le _)
end Scaled
end DelayedHopf
