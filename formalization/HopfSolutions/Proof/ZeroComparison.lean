module

public import HopfSolutions.Proof.ZeroCost

/-! A two-component maximum principle with distinct backward characteristics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ZeroMode

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

variable {f₀ : Channel → ℂ → ℝ}

lemma maximum (hs : IsCompact S) (hne : S.Nonempty) (hf : ∀ i, ContinuousOn (f₀ i) S) :
    ∃ z ∈ S, ∃ i, ∀ t ∈ S, ∀ j, f₀ j t ≤ f₀ i z := by
  obtain ⟨u,hu,hU⟩ := hs.exists_isMaxOn hne (hf .direct)
  obtain ⟨v,hv,hV⟩ := hs.exists_isMaxOn hne (hf .reflected)
  rcases le_total (f₀ .direct u) (f₀ .reflected v) with h|h
  · refine ⟨v,hv,.reflected,fun z hz i => ?_⟩
    cases i
    · exact (hU hz).trans h
    exact hV hz
  refine ⟨u,hu,.direct,fun z hz i => ?_⟩
  cases i
  · exact hU hz
  exact (hV hz).trans h

lemma impossible (ha : a.Valid) (hx : x < t.re)
    (hs : ∀ s ∈ Icc x t.re, along t (velocity a i 0) s ∈ S)
    (hp : 0 < f₀ i t)
    (hm : ∀ z ∈ S, f₀ i z*Real.exp (-(M+1)*z.re) ≤ f₀ i t*Real.exp (-(M+1)*t.re))
    (hd : Support (fun s => f₀ i (along t (velocity a i 0) s)) (Icc x t.re) t.re
      (M*f₀ i t)) : False := by
  have he := (((hasDerivAt_id' t.re).const_mul (-(M+1))).exp).hasDerivWithinAt
    (s := Icc x t.re)
  have hu := hd.mul he (fun _ _ => (Real.exp_pos _).le) (right_mem_Icc.mpr hx.le)
  have hv := hu.max_nonneg ⟨hx,le_rfl⟩ (by
    intro s h
    simpa only [mem_ofPred_eq,along_top,(velocity_slope ha i 0).re] using hm _ (hs s h))
  simp only [along_top] at hv
  linarith only [hv,mul_pos hp (Real.exp_pos (-(M+1)*t.re))]

theorem coupled (ha : a.Valid) (hs : IsCompact S) (hf : ∀ i, ContinuousOn (f₀ i) S)
    (ht : ∀ z ∈ S, z.re ∈ Icc x y) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (hd : ∀ t ∈ S, ∀ i, B < f₀ i t → f₀ i.other t ≤ f₀ i t →
      ∃ u < t.re, (∀ s ∈ Icc u t.re, along t (velocity a i 0) s ∈ S) ∧
        Support (fun s => f₀ i (along t (velocity a i 0) s)) (Icc u t.re) t.re
          (M*f₀ i t))
    (hz : z ∈ S) (i : Channel) :
    f₀ i z ≤ B*Real.exp ((M+1)*(y-x)) := by
  obtain ⟨t,h',j,hj⟩ := maximum (f₀ := fun k w => f₀ k w*Real.exp (-(M+1)*w.re))
    hs ⟨z,hz⟩ (fun k => (hf k).mul (by fun_prop))
  have hv := hj t h' j.other
  have hh : f₀ j t ≤ B := by
    by_contra! hp
    obtain ⟨u,hu,h₁,h₂⟩ := hd t h' j hp (le_of_mul_le_mul_right hv (Real.exp_pos _))
    exact impossible ha hu h₁ (hb.trans_lt hp) (fun _ h => hj _ h j) h₂
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (-(M+1)*z.re))).mp
  apply (hj _ hz i).trans
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul hh (Real.exp_le_exp.mpr _) (Real.exp_pos _).le hb
  linarith only [mul_le_mul_of_nonneg_left (sub_le_sub (ht z hz).2 (ht t h').1)
    (by positivity : 0 ≤ M+1)]

end ZeroMode
end DelayedHopf
