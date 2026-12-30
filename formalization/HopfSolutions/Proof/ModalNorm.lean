module

public import HopfSolutions.Proof.ModalBasis

/-! Controlling the polynomial norm and its first moment in the eigenbasis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Modal

open Passage Tracks Growth Spectral Carrier Scaled
open scoped DelayedHopf.Field

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}

variable {s u M L : ℝ} {c : ℂ} {I : Set ℝ} {Y₀ : ℝ → Field.Packet}
variable {E D : Field.Packet} {F : Frame} {H₀ : ℝ → Quad}

variable {T : Table} {Z : Field.Series → ℝ} {l₀ : Channel} {k : Side}

def combine (v : Quad) (P : Field.Packet) : Field.Series :=
  v .direct .plus • P .direct .plus + v .direct .minus • P .direct .minus +
    v .reflected .plus • P .reflected .plus + v .reflected .minus • P .reflected .minus

def mix (T : Table) (P : Field.Packet) : Field.Packet := fun i j => combine (T i j) P

lemma mix_entry (T : Table) (P : Field.Packet) (d : ℕ) :
    value (mix T P) d = act T (value P d) := rfl

lemma unmix (χ : ℝ) (P : Field.Packet) : mix (back χ) (mix (basis χ) P) = P := by
  funext i j d
  exact congrFun (congrFun (inverse χ (value P d)) i) j

def total (Z : Field.Series → ℝ) (P : Field.Packet) := ∑ i, ∑ j, Z (P i j)

structure Gauge (Z : Field.Series → ℝ) : Prop where
  nn : ∀ f, 0 ≤ Z f
  add : ∀ f g, Z (f+g) ≤ Z f + Z g
  scale : ∀ z : ℂ, ∀ f, Z (z • f) = ‖z‖ * Z f

lemma poly (hr : 0 ≤ r) (m : ℕ) : Gauge (pnorm m r) :=
  ⟨pnorm_nn hr _,pnorm_add hr _,fun _ _ => pnorm_scale ..⟩

lemma first (hr : 0 ≤ r) (m : ℕ) : Gauge (moment m r) := by
  refine ⟨moment_nn hr _,fun f g => ?_,fun z f => ?_⟩
  · unfold moment
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [← add_mul,← mul_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (norm_add_le ..) (Nat.cast_nonneg _)) (pow_nonneg hr d)
  unfold moment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Pi.smul_apply,smul_eq_mul,norm_mul]
  ring

lemma double_const (x : ℝ) : ∑ _i : Channel, ∑ _j : Side, x = 4*x := by
  have hc : Fintype.card Channel = 2 := by
    change ({Channel.direct,Channel.reflected} : Finset _).card = 2
    simp
  have hs : Fintype.card Side = 2 := by
    change ({Side.plus,Side.minus} : Finset _).card = 2
    simp
  simp [hc,hs]; ring

lemma total_bound (h : ∀ i j, Z (P i j) ≤ B) : total Z P ≤ 4*B :=
  (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h i j))).trans_eq
    (double_const _)

namespace Gauge
variable (h : Gauge Z)
include h
lemma sum_nn (P : Field.Packet) : 0 ≤ total Z P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h.nn _

lemma entry (P : Field.Packet) (i : Channel) (j : Side) :
    Z (P i j) ≤ total Z P := by
  exact (Finset.single_le_sum (f := fun k => Z (P i k))
    (fun k _ => h.nn _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun l => ∑ k, Z (P l k))
      (fun l _ => Finset.sum_nonneg fun _ _ => h.nn _) (Finset.mem_univ i))

lemma mixed (hl : Limited T K) (hp : ∀ i j, Z (P i j) ≤ B) (i j) :
    Z (mix T P i j) ≤ 4*K*B := by
  have ht (l k) : Z (T i j l k • P l k) ≤ K*B := by
    rw [h.scale]
    exact mul_le_mul (hl i j l k) (hp l k) (h.nn _) ((norm_nonneg _).trans (hl i j l k))
  apply (h.add ..).trans
  apply (add_le_add (h.add ..) (ht _ _)).trans
  apply (add_le_add (add_le_add (h.add ..) (ht _ _)) le_rfl).trans
  exact (add_le_add (add_le_add (add_le_add (ht _ _) (ht _ _)) le_rfl) le_rfl).trans_eq
    (by ring)

lemma recover (hK : 1 ≤ K) (hc : ‖beta χ‖ ≤ K) (P : Field.Packet) (i j) :
    Z (P i j) ≤ 4*K*total Z (mix (basis χ) P) := by
  simpa only [unmix] using h.mixed (back_le hK hc) (h.entry (mix (basis χ) P)) i j
end Gauge

end Modal
end DelayedHopf
