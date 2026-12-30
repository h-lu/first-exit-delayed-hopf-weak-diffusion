module

public import HopfSolutions.Proof.ModError

/-! The moving time coordinate and its conjugation law on the full complex disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Tracks Cells Passage Spectral Modulated
variable {a : Data} {b : Setup} {η r s c A B C D R L χ χ₀ K κ ρ Y w x y M : ℝ}
variable {X : Space} {i : Channel} {j : Side} {n : ℤ} {m k d : ℕ} {z t e ξ : ℂ}
variable {U V G H : ℂ → Jet} {F : Trace} {F₀ : Frame} {J : Jet} {S : Set ℂ}
variable {P : DiskFlow.Pair} {u : Trajectory} {A₀ : Waves} {W : Space → Factors} {v : Quad}
def delta (a : Data) (η : ℝ) (X : Space) (ξ : ℂ) := Mobile.ext (Mobile.clock a η X) ξ

lemma delta_flip (a : Data) (η : ℝ) (X : Space) (ξ : ℂ) :
    delta a η X (conj ξ) = conj (delta a η X ξ) := by
  have hh (n) : conj (Taylor.coef (Mobile.clock a η X) n) = Taylor.coef (Mobile.clock a η X) n := by
    rw [← Edge.mirror]
    simp only [Mobile.clock_conj]
  simp only [delta,Mobile.ext,Complex.conj_tsum,map_mul,map_pow,hh]

lemma delta_zero (a : Data) (η : ℝ) (X : Space) : delta a η X 0 = 0 := by
  simp [delta,Mobile.ext,Mobile.clock,zero_pow_eq]

lemma delta_bound (h : Mobile.Shift (Mobile.clock a η X) R A) (hz : ‖ξ‖ ≤ R) :
    ‖delta a η X ξ‖ ≤ A*‖ξ‖ := by
  have ht := h.lip ξ 0 hz (by simpa using h.pos.le)
  change ‖delta a η X ξ - delta a η X 0‖ ≤ _ at ht
  simpa only [delta_zero,sub_zero] using ht

lemma delta_real (h : Mobile.Shift (Mobile.clock a η X) R A) (hx : |x| < R) :
    delta a η X x = Mobile.clock a η X x := Mobile.ext_real h.disk hx

def start (a : Data) (η : ℝ) (X : Space) (ξ : ℂ) (m : ℕ) (F : Trace) (t : ℂ) :=
  seed a η X ξ m F (t+delta a η X ξ)

def speed (a : Data) (η χ : ℝ) (X : Space) (ξ : ℂ) (m : ℕ) (F : Trace) (t : ℂ) :=
  Complex.I • start a η X ξ m (Section.flow a η χ F) t

lemma start_conj (a : Data) (η : ℝ) (X : Space) (ξ : ℂ) (m : ℕ) (F : Trace) (t : ℂ) :
    start a η X ξ m F t = rev (start a η X (conj ξ) m F (conj t)) := by
  rw [start,seed_sym,map_add,start,delta_flip]

def param (a : Data) (η χ : ℝ) (X : Space) (ξ : ℂ) (m : ℕ) : Coeff :=
  { params a η χ X m with
    value := fun i n => (params a η χ X m).value i n +
      (params a η χ X m).time i n * delta a η X ξ
    feed := fun i d => velocity a i 0 * η * supply a X ξ i d }

lemma diag_eq (a : Data) (η χ : ℝ) (X : Space) (ξ : ℂ) (m : ℕ) (t : ℂ) (i n) :
    (param a η χ X ξ m).diag t i n = (params a η χ X m).diag (t+delta a η X ξ) i n := by
  simp only [Coeff.diag,param]
  ring

end Sweep
end DelayedHopf
