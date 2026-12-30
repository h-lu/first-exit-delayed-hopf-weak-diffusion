module

public import HopfSolutions.Proof.ModSource

/-! Both sections at a complex displacement, with reversal interchanging conjugate centers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Modulated

open Tracks Cells Wiener Spectral
variable {a : Data} {η r s b A B C D R L χ χ₀ K : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j l n : ℤ} {m k d : ℕ} {w z t e : ℂ} {F : Trace}
variable {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}
def raw (a : Data) (η : ℝ) (X : Space) (z : ℂ) (F : Trace) (t : ℂ) : Jet
  | .direct,n,d => lift a η X (twist a η z (F t)) d n
  | .reflected,n,d => conj (lift a η X (twist a η (conj z) (F (conj t))) d (-n))

def seed (a : Data) (η : ℝ) (X : Space) (z : ℂ) (m : ℕ) (F : Trace) (t : ℂ) :=
  truncate m (raw a η X z F t)

lemma seed_sym (a : Data) (η : ℝ) (X : Space) (z : ℂ) (m : ℕ) (F : Trace) (t : ℂ) :
    seed a η X z m F t = rev (seed a η X (conj z) m F (conj t)) := by
  funext i n d
  cases i <;> by_cases hd : d ≤ m <;>
    simp [rev,seed,truncate,raw,Channel.other,hd]

lemma lift_real (a : Data) (η : ℝ) (X : Space) (x : ℝ) (f : ℤ → ℂ) (d : ℕ) :
    lift a η X (twist a η x f) d = lift a η (X+(x:Space)) f d := by
  funext n
  unfold lift
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [twist,off_at hj,phase_real,charTaylor,charTaylor,Band.wave_add]
  ring

lemma seed_real (a : Data) (η : ℝ) (X : Space) (x : ℝ) (m : ℕ) (F : Trace) (t : ℂ) :
    seed a η X x m F t = entry a η (X+(x:Space)) m F t := by
  unfold seed entry
  congr 1
  funext i n d
  cases i <;> simp only [raw,initialJet,Complex.conj_ofReal,lift_real] <;> rfl

lemma seed_direct (hd : d ≤ m) :
    line (seed a η X z m F t) .direct d = lift a η X (twist a η z (F t)) d := by
  funext n
  rw [line,seed,truncate,ite_eq_left hd]
  rfl

lemma seed_other (hn : 0 < N a η) (hd : d ≤ m) :
    line (seed a η X z m F t) .reflected d = lift a η X (twist a η z (mirror (F (conj t)))) d := by
  rw [← mirror_twist hn,mirror_lift]
  funext n
  rw [line,seed,truncate,ite_eq_left hd]
  rfl

lemma seed_cube (hn : 0 < N a η) (hd : d ≤ m) :
    line (cubic (seed a η X z m F t)) .direct d =
      Spectral.triple (lift a η X (twist a η z (F t))) (lift a η X (twist a η z (F t))) (lift a η X (twist a η z (mirror (F (conj t))))) d := by
  funext n
  simp only [line,cubic,Spectral.triple,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hj hk
  rw [← seed_direct (a := a) (η := η) (X := X) (F := F) (z := z) (t := t) (show j ≤ m by omega),
    ← seed_direct (F := F) (z := z) (t := t) (show k ≤ m by omega),
    ← seed_other (F := F) (z := z) (t := t) hn (show d-j-k ≤ m by omega)]
  rfl

end Modulated
end DelayedHopf
