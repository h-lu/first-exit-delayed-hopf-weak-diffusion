module

public import HopfSolutions.Proof.SendView

/-! A common angular moment bound after applying the two physical scalings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

def kind (n : ℤ) : Bool := decide (Odd n)
lemma kind_iff : kind n = true ↔ Odd n := by simp [kind]

lemma accepts_kind (n : ℤ) : accepts (kind n) n := by
  simp only [accepts,kind_iff]
  split
  · assumption
  · exact Int.not_odd_iff_even.mp (by assumption)

lemma kind_eq (hn : accepts q n) : kind n = q := by
  cases q
  · have : Even n := hn
    simp [kind,Int.not_odd_iff_even.mpr this]
  exact kind_iff.mpr hn

def weight (η : ℝ) (q : Bool) : ℂ := if q then 1 else (η:ℂ)^2

def raw (η : ℝ) (q : Bool) (J : Jet) : Jet := fun i n d =>
  if accepts q n then J i n d / weight η q else 0

lemma weight_ne (he : 0 < η) (q : Bool) : weight η q ≠ 0 := by
  cases q <;> simp [weight,he.ne']

lemma raw_at (η : ℝ) (J : Jet) (i : Channel) (n : ℤ) (d : ℕ) :
    raw η (kind n) J i n d = J i n d / weight η (kind n) := ite_eq_left (accepts_kind n)

lemma raw_true (he : 0 < η) (J : Jet) :
    raw η true J = (Real.sqrt η:ℂ) • part true η J := by
  have hs := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr he).ne'
  funext i n d
  simp only [raw,weight,ite_true,div_one,Pi.smul_apply,smul_eq_mul,part,scale]
  split
  · exact (mul_div_cancel₀ _ hs).symm
  · exact (mul_zero _).symm

lemma raw_false (η : ℝ) (J : Jet) : raw η false J = part false η J := rfl

lemma raw_mass (h : Budget η r m w K J) (q : Bool) : Mass m w (raw η q J) K := by
  cases q
  · exact h.even
  rw [raw_true h.range.ep]
  apply (h.odd.smul _).mono
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_left_comm,amp,
    ← div_eq_mul_inv]
  exact mul_le_of_le_one_right h.Kpos.le
    ((div_le_one (Real.sqrt_pos.mpr h.range.rp)).mpr (Real.sqrt_le_sqrt h.range.small))

lemma const_le {P : ℕ → ℂ} (hr : 0 ≤ r) (m : ℕ) : ‖P 0‖ ≤ pnorm m r P := by
  simpa using pnorm_point hr (Nat.zero_le m) P

lemma moment_mass (h : Mass m w J K) (hw : 0 ≤ w) (i : Channel) :
    Estimate 1 (fun n => J i n 0) K := by
  intro T
  apply le_trans _ (h.bound i T)
  apply Finset.sum_le_sum
  intro n _
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left (const_le hw _) (freq_pos n).le

lemma raw_small (h : Budget η r m w K J) (hs : Short m J) (hw : η ≤ w)
    (q : Bool) (i n d) : ‖raw η q J i n d‖ * η^d ≤ K := by
  by_cases hd : d ≤ m
  · exact (pnorm_point h.range.ep.le hd _).trans
      ((pnorm_mono _ _ h.range.ep.le hw).trans ((raw_mass h q).single h.radius.le i n))
  simp [raw,hs i n d (lt_of_not_ge hd),h.Kpos.le]

end Emission
end DelayedHopf
