module

public import HopfSolutions.Proof.MixedProduct

/-! Global continuation for every nonzero input, including equal and vanishing components. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Slit

open Carrier

open Hyperbolic

def Regular {u : State} {T : ℝ} (p : LogPair u T) : Prop :=
  ∀ c B : ℝ, 0 < c → 0 < B → (∀ i, c ≤ ‖u i‖^2 ∧ ‖u i‖^2 ≤ B) →
    ∀ i, p.weight i = 1 ∧ (p.ell i = ell 6 T ∨
      ∃ b : ℝ, c^2 / B^3 ≤ b ∧ ∃ j, p.ell i = logarithm b T j)

lemma ordered {P Q T : ℝ} {u : State} (hp : ‖u .plus‖ ^ 2 = P) (hm : ‖u .minus‖ ^ 2 = Q)
    (hs : 0 < P + Q) (ht : T = blowup P Q) (ho : Q ≤ P) :
    ∃ p : LogPair u T, Regular p := by
  have hP : 0 < P := by linarith
  have hQ : 0 ≤ Q := hm ▸ sq_nonneg _
  rcases hQ.eq_or_lt with hq|hq
  · subst hq
    refine ⟨singlePair hP hp hm ht,?_⟩
    intro c B hc _ hu
    linarith [(hu .minus).1]
  rcases ho.eq_or_lt with h|h
  · subst h
    have he : ∀ i, ‖u i‖ ^ 2 = Q := by rintro (_|_); exact hp; exact hm
    exact ⟨equalPair hP he ht, fun _ _ _ _ _ _ => ⟨rfl,Or.inl rfl⟩⟩
  refine ⟨mixedPair hq h hp hm ht,?_⟩
  intro c B hc hB hu i
  refine ⟨rfl,Or.inr ⟨scale P Q,?_,i,rfl⟩⟩
  rw [scale,J_sq hq h,sq c]
  have h1 := hu .plus
  have h2 := hu .minus
  rw [hp] at h1
  rw [hm] at h2
  apply (div_le_div_of_nonneg_right (mul_le_mul h1.1 h2.1 hc.le hP.le) (pow_pos hB 3).le).trans
  exact div_le_div_of_nonneg_left (mul_pos hP hq).le (pow_pos (sub_pos.mpr h) _)
    (pow_le_pow_left₀ (sub_nonneg.mpr ho) (by linarith) _)

lemma constructed {u : State} {T : ℝ} (hs : 0 < ‖u .plus‖^2 + ‖u .minus‖^2)
    (ht : T = blowup (‖u .plus‖^2) (‖u .minus‖^2)) :
    ∃ p : LogPair u T, Regular p := by
  rcases le_total (‖u .minus‖^2) (‖u .plus‖^2) with h|h
  · exact ordered rfl rfl hs ht h
  obtain ⟨p,hp⟩ := ordered (u := fun i => u i.other) rfl rfl
    (by change 0 < ‖u .minus‖^2 + ‖u .plus‖^2; rwa [add_comm]) (ht.trans (blowup_comm _ _)) h
  exact ⟨p.swap,fun c B hc hB hu i => hp c B hc hB (fun j => hu j.other) i.other⟩

lemma tx_def {a : Data} {η : ℝ} {X : Space}
    (h : ‖Cwave a η .plus X‖^2 + ‖Cwave a η .minus X‖^2 ≠ 0) :
    tx a η X = inv a (blowup (‖Cwave a η .plus X‖^2) (‖Cwave a η .minus X‖^2)) := by
  simp [tx,arrival,h,inv]

theorem singularityLaw {a : Data} (ha : a.Valid) (η χ : ℝ) : SingularityLaw a η χ := by
  refine ⟨boundedPair ha η χ,?_⟩
  intro A h X
  dsimp only
  split
  · rename_i hx
    exact ⟨by simp [arrival,hx],vanishes ha h hx⟩
  rename_i hx
  have hs := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hx)
  obtain ⟨p,_⟩ := constructed (u := initial a η X) hs rfl
  exact ⟨p.pos,by simp [arrival,hx],⟨p.wave χ,p.continued χ ha h⟩,cut_times ha p.pos (tx_def hx)⟩

end Slit
end DelayedHopf
