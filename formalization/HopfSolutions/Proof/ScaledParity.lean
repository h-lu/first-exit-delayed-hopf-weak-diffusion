module

public import HopfSolutions.Proof.ScaledDerivative

/-! Parity decomposition of the true nonlinear convolution, without a cutoff in the angular variable. -/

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

open Wiener

def Pure (q : Bool) (J : Jet) :=
  ∀ i n d, ¬ accepts q n → J i n d = 0

lemma pure (η : ℝ) (q : Bool) (J : Jet) : Pure q (part q η J) :=
  fun _ _ _ h => by simp [part,h]

lemma pure_zero {p q s : Bool} (h : Pure p J) (g : Pure q U) (u : Pure s V)
    (hn : ¬ ∃ x y z : ℤ, x+y+z = n ∧ accepts p x ∧ accepts q y ∧ accepts s z)
    (i : Channel) (d : ℕ) : Tracks.triple J U V i n d = 0 := by
  unfold Tracks.triple
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  rw [conv_fiber]
  apply (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
  intro e
  by_cases hz : accepts s e.val.2
  · apply mul_eq_zero_of_left
    rw [conv_fiber]
    apply (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
    intro w
    by_cases hx : accepts p w.val.1
    · have hy : ¬accepts q w.val.2 :=
        fun hy => hn ⟨_,_,_,by rw [fiber_sum,fiber_sum],hx,hy,hz⟩
      exact mul_eq_zero_of_right _ (g _ _ _ hy)
    exact mul_eq_zero_of_left (h _ _ _ hx) _
  exact mul_eq_zero_of_right _ (u _ _ _ hz)

lemma mismatch (p q s a : Bool)
    (h : ((p ^^ q) ^^ s) ≠ a) (hn : accepts a n) :
    ¬ ∃ x y z : ℤ, x+y+z = n ∧ accepts p x ∧ accepts q y ∧ accepts s z := by
  rintro ⟨x,y,z,hx,h₁,h₂,h₃⟩
  cases p <;> cases q <;> cases s <;> cases a <;>
    simp [accepts,Int.even_iff,Int.odd_iff] at h hn h₁ h₂ h₃ <;> omega

lemma no_cubic (h : Pure (!q) J) (hn : accepts q n) (i : Channel) (d : ℕ) :
    cubic J i n d = 0 :=
  pure_zero h h h (mismatch _ _ _ _ (by cases q <;> decide) hn) i d

lemma no_tangent (h : Pure q J) (g : Pure (!q) U) (hn : accepts q n)
    (i : Channel) (d : ℕ) : tangent J U i n d = 0 := by
  simp only [tangent,Pi.add_apply,
    pure_zero g h h (mismatch _ _ _ _ (by cases q <;> decide) hn),
    pure_zero h g h (mismatch _ _ _ _ (by cases q <;> decide) hn),
    pure_zero h h g (mismatch _ _ _ _ (by cases q <;> decide) hn),add_zero]

lemma recompose (he : 0 < η) (J : Jet) :
    J = (Real.sqrt η:ℂ) • part true η J + (η:ℂ)^2 • part false η J := by
  have ha : (Real.sqrt η:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr he).ne'
  have hb : (η:ℂ)^2 ≠ 0 := by exact_mod_cast (sq_pos_of_pos he).ne'
  funext i n d
  rcases Int.even_or_odd n with h|h
  · simp [part,scale,accepts,h,Int.not_odd_iff_even.mpr h,mul_div_cancel₀ _ hb]
  simp [part,scale,accepts,h,Int.not_even_iff_odd.mpr h,mul_div_cancel₀ _ ha]

def reaction (η : ℝ) (q : Bool) (J : Jet) : Jet :=
  let o := part true η J
  let e := part false η J
  if q then cubic o + (η:ℂ)^3 • tangent e o
  else tangent o e + (η:ℂ)^3 • cubic e

lemma scaled_cubic (he : 0 < η) (h : Lines J) (hn : accepts q n) (i : Channel) (d : ℕ) :
    cubic J i n d = η * scale η q * reaction η q J i n d := by
  have ho := part_lines h η true
  have hv := part_lines h η false
  have hh : (Real.sqrt η:ℂ)^2 = η := by exact_mod_cast Real.sq_sqrt he.le
  conv_lhs => rw [recompose he J]
  rw [cubic_sum (ho.smul _) (hv.smul _),cubic_smul ho,cubic_smul hv,
    tangent_smul ho hv,tangent_smul hv ho]
  cases q
  · have h₁ := no_cubic (q := false) (pure η true J) hn i d
    have h₂ := no_tangent (q := false) (pure η false J) (pure η true J) hn i d
    simp only [reaction,scale,Bool.false_eq_true,ite_false,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,h₁,h₂,hh]
    ring
  have h₁ := no_cubic (q := true) (pure η false J) hn i d
  have h₂ := no_tangent (q := true) (pure η true J) (pure η false J) hn i d
  simp only [reaction,scale,ite_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    h₁,h₂,pow_succ (Real.sqrt η:ℂ) 2,hh]
  ring

end Scaled
end DelayedHopf
