module

public import HopfSolutions.Proof.BandHeat

/-! A closed differential inequality for all nonzero modes through the growth stage. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast
variable {T₁ : ℝ}
local notation "F₀" => (actual a b η χ X)
namespace Run
variable (g₀ : Run a b η χ X S m P T U)
include g₀

lemma high_driven (ht : t ∈ Icc 0 T) :
    Driven F₀ (S.erase 0) m (Icc 0 T) t U ((F₀).react (cubic (U t))) := by
  intro i n hn d hd
  obtain ⟨hne,hn'⟩ := Finset.mem_erase.mp hn
  have hs : (F₀).feed i n d = 0 := by simp [actual,coefficients,hne]
  simpa only [Fast.System.load,Pi.add_apply,hs,add_zero] using g₀.fast ht i hn' hd

lemma high_support (ht : t ∈ Icc 0 T) (h : Conditions F₀ m r T₁ K c M D)
    (hk : K*c ≤ 1) (hT : T ≤ T₁) (hu : Budget m r A (U t)) :
    Support (fun s => high S m r (U s)) (Icc 0 T) t
      ((2*c+6*M*A^2)*high S m r (U t)) := by
  have h₁ := driven h ht ⟨ht.1,ht.2.trans hT⟩ (g₀.high_driven ht) hu.cut
    (fun i n hn => absorb_heat h.heat h.drift hk i (Finset.mem_erase.mp hn).1)
  have h₂ := (react h (cubic (U t)) (S.erase 0)).trans
    (mul_le_mul_of_nonneg_left (cubic_off h.radius (g₀.kept _) hu) h.cubic)
  apply h₁.le
  apply (add_le_add le_rfl h₂).trans
  unfold high
  exact le_of_eq (by ring)

lemma init_total (r) : total S m r (U 0) = total S m r P :=
  total_congr g₀.init _

lemma high_cont (r) : ContinuousOn (fun s => high S m r (U s)) (Icc 0 T) :=
  total_cont g₀.cont (S.erase 0) m r

end Run

end Band
end DelayedHopf
