module

public import HopfSolutions.Proof.SendModulation

/-! The four right hand sides after phase removal, including absence of forcing on odd modes. -/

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

def forcing₀ (Y : Inner) (a : Data) (q : Bool) (i : Channel) (n : ℤ) :=
  if q then (0:ℂ) else Y.input a i * if n = 0 then 1 else 0

def rhs (a : Data) (Y : Inner) (z : ℂ) (q : Bool) (i : Channel) (n : ℤ) :=
  -(i.coeff a.Λ/a.Λ * (symbol n * field Y q i z n - forcing₀ Y a q i n) +
    interaction (stream Y z) q i n)

lemma coeff_ne (i : Channel) (a : Data) : i.coeff a.Λ ≠ 0 :=
  norm_pos_iff.mp (by rw [coeff_abs]; exact norm_pos_iff.mpr Data.Valid.Λ_ne)

lemma source_rotate (hr : Y.r ≠ 0) (a : Data) (i n) :
    (if n = 0 then forcing a Y.X else 0) =
      -(i.coeff a.Λ * forcing₀ Y a (kind n) i n) * rotate a Y.r Y.t (kind n) i n := by
  split
  · subst n
    have hn := normal_ne hr a i
    have hc := coeff_ne i a
    simp only [show kind 0 = false by decide,forcing₀,Bool.false_eq_true,ite_false,
      ite_true,Inner.input,rotate,factor,mul_one,zpow_zero]
    field_simp
  rename_i hn
  simp [forcing₀,hn]

lemma target_eq (hr : Y.r ≠ 0) (ht : Y.t ≠ 0) (a : Data) (z : ℂ) (i n) :
    target a Y i n z = rhs a Y z (kind n) i n * rotate a Y.r Y.t (kind n) i n := by
  rw [target,signed_interaction hr ht,source_rotate hr a i,actual,rhs]
  have ha : a.Λ ≠ 0 := Data.Valid.Λ_ne
  field_simp
  ring

lemma empty_tri {p q s : Bool} {f g h : ℤ → ℂ}
    (hf : ∀ j, ¬accepts p j → f j = 0)
    (hg : ∀ j, ¬accepts q j → g j = 0)
    (hh : ∀ j, ¬accepts s j → h j = 0)
    (hn : ¬accepts ((p ^^ q) ^^ s) n) : tri f g h n = 0 := by
  have hx : ((p ^^ q) ^^ s) ≠ kind n := fun h' => hn (h'.symm ▸ accepts_kind n)
  have he := pure_zero (J := fun _ j _ => f j) (U := fun _ j _ => g j)
    (V := fun _ j _ => h j) (p := p) (q := q) (s := s)
    (fun _ j _ => hf j) (fun _ j _ => hg j) (fun _ j _ => hh j)
    (mismatch _ _ _ _ hx (accepts_kind n)) .direct 0
  rw [triple_const] at he
  exact he

lemma Settles.rhs_zero [l.NeBot] (h : Settles a b ω l Y) (hz : z ∈ half b)
    (hn : ¬accepts q n) (i : Channel) : rhs a Y z q i n = 0 := by
  have hs (p i) : ∀ j, ¬ accepts p j → stream Y z p i j = 0 :=
    fun _ hj => h.none hz hj i
  have hf : forcing₀ Y a q i n = 0 := by
    cases q
    · have : n ≠ 0 := fun e => hn (e.symm ▸ (show accepts false 0 by simp [accepts]))
      simp [forcing₀,this]
    rfl
  rw [rhs,hf,h.none hz hn i]
  cases q
  · simp only [interaction,Bool.false_eq_true,ite_false,
      empty_tri (hs true i) (hs false i) (hs true i.other) hn,
      empty_tri (hs true i) (hs true i) (hs false i.other) hn]
    ring
  simp only [interaction,ite_true,empty_tri (hs true i) (hs true i) (hs true i.other) hn]
  ring


lemma Settles.mode_D [l.NeBot] (h : Settles a b ω l Y) (fit : d₀.Fits B b) (hb : 0 < B)
    (hz : z ∈ half b) (q i n) :
    HasDerivWithinAt (fun z => field Y q i z n) (rhs a Y z q i n) (half b) z := by
  by_cases hn : accepts q n
  · rw [← kind_eq hn]
    have hr := unit_ne h.units.1
    have ht := unit_ne h.units.2
    have hv := h.derivative fit hb hz i n
    rw [target_eq hr ht] at hv
    have hne := rotate_ne hr ht a (kind n) i n
    simpa only [actual,mul_div_cancel_right₀ _ hne] using
      hv.div_const (rotate a Y.r Y.t (kind n) i n)
  rw [h.rhs_zero hz hn i]
  exact (hasDerivWithinAt_const _ _ (0:ℂ)).congr (fun _ hu => h.none hu hn i) (h.none hz hn i)

end Emission
end DelayedHopf
