module

public import HopfSolutions.Proof.FieldAnnulus

/-! Overlapping comparison regions on a closed triangle. The final choice on the circles is the one in Frame.patch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Atlas

open Passage Branch DelayedHopf.Field Taylor

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y : ℝ}
variable {t z w : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}

def reach (a : Data) (ρ : ℝ) := 3*ρ/a.p

structure Size (a : Data) (h ρ : ℝ) : Prop where
  pos : 0 < ρ
  small : ρ < min (h/4) (min 1 (a.Y/2))
  width : reach a ρ < min 1 (a.Y/2)

lemma Size.le {h : ℝ} (hs : Size a h ρ) (ha : a.Valid) : ρ ≤ reach a ρ := by
  rw [reach,le_div_iff₀ ha.p_pos]
  have hp := hs.pos
  nlinarith [ha.p_lt_one]

def Region (a : Data) (F : Frame) (ρ : ℝ) (t : ℂ) : Patch → Prop
  | .outer => ρ ≤ F.dist a t
  | .upper => ∃ x, F.center = some x ∧ ‖gapUp a x t‖ ≤ reach a ρ
  | .lower => ∃ x, F.center = some x ∧ ‖gapUp a x (conj t)‖ ≤ reach a ρ

lemma choose {h : ℝ} (ha : a.Valid) (hs : Size a h ρ) (F : Frame) (t : ℂ) :
    Region a F ρ t (F.patch a ρ t) := by
  have hr := (lt_min_iff.mp (lt_min_iff.mp hs.small).2).1
  unfold Frame.patch
  cases hc : F.center with
  | none =>
    simp [Region,Frame.dist,hc,hr.le]
  | some x =>
    dsimp only
    rw [lower_eq,Complex.norm_conj]
    split
    case isTrue hx => exact ⟨x,hc,hx.trans (hs.le ha)⟩
    case isFalse hx =>
      split
      case isTrue hy => exact ⟨x,hc,hy.trans (hs.le ha)⟩
      case isFalse hy =>
        simp only [Region,Frame.dist,hc,lower_eq,Complex.norm_conj]
        exact le_min hr.le (le_min (le_of_not_ge hx) (le_of_not_ge hy))

lemma dist_form (hF : F₀.center = some x) (a : Data) (t : ℂ) :
    F₀.dist a t = min 1 (min ‖gapUp a x t‖ ‖gapUp a x (conj t)‖) := by
  simp only [Frame.dist,hF,lower_eq,Complex.norm_conj]; rfl

lemma tip_im {h : ℝ} (hs : Size a h ρ) (ht : ‖gapUp a x t‖ ≤ reach a ρ) :
    a.Y/2 < t.im := by
  have hh := Complex.im_le_norm (gapUp a x t)
  rw [upper_im] at hh
  linarith [(lt_min_iff.mp hs.width).2]

lemma far_tip (hx : 0 ≤ t.im) :
    a.Y ≤ ‖gapUp a x (conj t)‖ := by
  have he := Complex.im_le_norm (gapUp a x (conj t))
  rw [upper_im,Complex.conj_im] at he
  linarith

lemma upper_dist {h : ℝ} (ha : a.Valid) (hs : Size a h ρ)
    (hF : F₀.center = some x) (ht : ‖gapUp a x t‖ ≤ reach a ρ) :
    F₀.dist a t = ‖gapUp a x t‖ := by
  have hy := ha.Y_pos
  have hh := lt_min_iff.mp hs.width
  have hp := tip_im hs ht
  have hf := far_tip (a := a) (x := x) (t := t) (by linarith)
  rw [dist_form hF,min_eq_left (show ‖gapUp a x t‖ ≤ ‖gapUp a x (conj t)‖ by linarith),
    min_eq_right (ht.trans hh.1.le)]

lemma center_iff :
    (frame a b η χ X).center = some x ↔ X ∈ sublevel a η b.g₀ ∧ x = shifted a η χ (tx a η X) := by
  unfold frame
  split <;> simp_all [eq_comm]

lemma cone (hs : Shape a b η B (frame a b η χ X)) (hρ : Size a b.h₀ ρ)
    (ht : t ∈ triangle a (frame a b η χ X).left (frame a b η χ X).right)
    (hu : Region a (frame a b η χ X) ρ t .upper) :
    X ∈ sublevel a η b.g₀ ∧ (frame a b η χ X).dist a t ≤ reach a ρ ∧
      Cone a ((frame a b η χ X).dist a t) (shiftedGap a η χ X t) := by
  obtain ⟨x,hx,hr⟩ := hu
  obtain ⟨hh,rfl⟩ := center_iff.mp hx
  have hd := upper_dist hs.valid hρ hx hr
  refine ⟨hh,hd.trans_le hr,hs.valid,hs.dist_pos ht,hd.symm,?_⟩
  have hp := hs.clearance ht
  rw [← hs.center _ hx] at hp
  exact hs.budget.1.le.trans hp

end Atlas
end DelayedHopf
