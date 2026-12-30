module

public import HopfSolutions.Proof.DriftUniqueness

/-! The common shift for the actual two odd fields, on every allowed inversion line. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Bromwich

open Emission

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup G] [NormedSpace ℂ G]
variable [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {a : Data} {b : Setup} {Y : Inner} {k x y t r s u v α γ δ ε B C K D M L : ℝ}
variable {z w c : ℂ} {n : ℤ} {F : ℂ → E} {f : ℝ → E} {A : ℂ → Modes} {P Q : Spectrum}

structure Model (a : Data) (b : Setup) (Y : Inner) (B : ℝ) : Prop where
  valid : a.Valid
  room : 1 < b.Kstar
  pos : 0 < B
  shape : ∀ z ∈ half b, Shape a Y B z
  system : InnerSystem a b Y
  parity : ∀ z : ℂ, b.Kstar ≤ z.re → ∀ n : ℤ,
    (Even n → Y.A z n = 0 ∧ Y.C z n = 0) ∧ (Odd n → Y.H z n = 0 ∧ Y.K z n = 0)

lemma model {seq : ℕ → Sample} (ha : a.Valid) (hu : 1 < b.Kstar) (hc : Converges a b seq Y)
    (hs : InnerSystem a b Y) (hd : InnerBounds a b Y) : ∃ B, Model a b Y B := by
  obtain ⟨B,hB,h⟩ := shapes hu hd
  exact ⟨B,ha,hu,hB,h,hs,hc.2.2.2.1⟩

def Shifted (a : Data) (b : Setup) (Y : Inner) (c : ℂ) :=
  EqOn (oddField b.Kstar Y.A) (Drift.tilt c (Arc.odd (arc a.p) .plus)) (Icc 0 1) ∧
  EqOn (oddField b.Kstar Y.C) (Drift.tilt c (Arc.odd (arc a.p) .minus)) (Icc 0 1)

lemma Admissible.unnormalized (h : Admissible k B (missing A)) (hg : k < γ)
    (he : EqOn (oddField k A) (Drift.tilt c P) (Icc 0 1)) : Unnormalized A P γ c := by
  intro n x hx
  obtain ⟨hi,hh⟩ := h.formula hg n x
  rw [he (Ioc_subset_Icc_self hx),Drift.tilt,Arc.smul_apply] at hh
  exact ⟨hi,hh⟩

namespace Model
variable (h : Model a b Y B)
include h

lemma p : |a.p| ≤ 1 := by rw [abs_of_pos h.valid.p_pos]; exact h.valid.p_mem.2.le

lemma analytic (hA : A ∈ ({Y.A,Y.C,Y.H,Y.K} : Set (ℂ → Modes)))
    (hz : b.Kstar < z.re) : DifferentiableAt ℂ A z :=
  ((h.system.1 A hA).2 z hz).differentiableAt

lemma admA : Admissible b.Kstar (9*B) (missing Y.A) :=
  admissible_odd h.room h.pos (fun _ hz => h.analytic (by simp) hz)
    (fun z hz => (h.shape z hz.le).oddA)

lemma admC : Admissible b.Kstar (9*B) (missing Y.C) :=
  admissible_odd h.room h.pos (fun _ hz => h.analytic (by simp) hz)
    (fun z hz => (h.shape z hz.le).oddC)

lemma shift : ∃ c, Shifted a b Y c := by
  apply Drift.translate (w := arc a.p) _ _ (Arc.arc_odd h.p)
  · refine admissible_weak h.admA h.admC norm_one
      (fun z hz n hn => ((h.parity z hz.le n).1 hn).1) ?_
    intro z hz n
    rw [neg_mul,one_mul,one_mul]
    exact (h.system.2 z hz n).1
  exact admissible_weak h.admC h.admA (Arc.arc_norm _)
    (fun z hz n hn => ((h.parity z hz.le n).1 hn).2)
    (fun z hz n => (h.system.2 z hz n).2.1)

lemma translation (hc : Shifted a b Y c) : Translation a b Y c :=
  ⟨_,_,Arc.arc_odd h.p,fun _ hg =>
    ⟨h.admA.unnormalized hg hc.1,h.admC.unnormalized hg hc.2⟩⟩

end Model

end Bromwich
end DelayedHopf
