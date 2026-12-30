module

public import HopfSolutions.Proof.SendAnalytic

/-! The normalized limiting equations (5.5) for every convergent family. -/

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

lemma arc_eq (a : Data) : arc a.p = a.Λ / Channel.reflected.coeff a.Λ := by
  simp [arc,Channel.coeff,Data.Λ]

lemma tri_eq (P Q R : Modes) (n : ℤ) : tri ⇑P ⇑Q ⇑R n = tripleMode P R Q n := by
  change Arc.mul (Arc.mul P Q) R n = Arc.mul (Arc.mul P R) Q n
  rw [Arc.mul_assoc',Arc.mul_comm' Q R,Arc.mul_assoc']

lemma tri_flip (P Q R : Modes) (n : ℤ) : tri ⇑P ⇑Q ⇑R n = tripleMode R P Q n := by
  change Arc.mul (Arc.mul P Q) R n = Arc.mul (Arc.mul R P) Q n
  rw [Arc.mul_comm' _ R,Arc.mul_assoc']

lemma rhs_direct (a : Data) (Y : Inner) (z : ℂ) (n : ℤ) :
    -rhs a Y z true .direct n = symbol n * Y.A z n + tripleMode (Y.A z) (Y.A z) (Y.C z) n ∧
    -rhs a Y z false .direct n = symbol n * Y.H z n +
      2*tripleMode (Y.A z) (Y.C z) (Y.H z) n + tripleMode (Y.A z) (Y.A z) (Y.K z) n -
      Y.input a .direct * (if n = 0 then 1 else 0) := by
  simp only [rhs,show Channel.direct.coeff a.Λ = a.Λ from rfl,div_self Data.Valid.Λ_ne,
    one_mul,neg_neg,field,forcing₀,interaction,stream,Channel.other,ite_true,
    Bool.false_eq_true,ite_false,sub_zero,tri_eq (Y.A z) (Y.H z) (Y.C z)]
  constructor
  · rfl
  · unfold tri tripleMode; ring

lemma rhs_reflected (a : Data) (Y : Inner) (z : ℂ) (n : ℤ) :
    -arc a.p * rhs a Y z true .reflected n =
      symbol n * Y.C z n + arc a.p * tripleMode (Y.C z) (Y.C z) (Y.A z) n ∧
    -arc a.p * rhs a Y z false .reflected n = symbol n * Y.K z n +
      arc a.p * (2*tripleMode (Y.A z) (Y.C z) (Y.K z) n + tripleMode (Y.C z) (Y.C z) (Y.H z) n) -
      Y.input a .reflected * (if n = 0 then 1 else 0) := by
  have ha : a.Λ ≠ 0 := Data.Valid.Λ_ne
  have hc := coeff_ne .reflected a
  simp only [rhs,field,forcing₀,interaction,stream,Channel.other,ite_true,Bool.false_eq_true,
    ite_false,sub_zero,tri_flip (Y.C z) (Y.K z) (Y.A z),arc_eq]
  constructor <;> unfold tripleMode tri <;> field_simp
  ring

theorem Settles.system [l.NeBot] (h : Settles a b ω l Y) (fit : d₀.Fits B b) (hb : 0 < B) :
    InnerSystem a b Y := by
  constructor
  · intro U hu
    simp only [mem_insert_iff,mem_singleton_iff] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact h.analytic fit hb true .direct
    · exact h.analytic fit hb true .reflected
    · exact h.analytic fit hb false .direct
    · exact h.analytic fit hb false .reflected
  intro z hz n
  have hv (q i) := ((h.mode_D fit hb (z := z) (show z ∈ half b from hz.le) q i n).hasDerivAt
    (half_mem (b := b) hz)).deriv
  have hA := hv true .direct
  have hC := hv true .reflected
  have hH := hv false .direct
  have hK := hv false .reflected
  simp only [field] at hA hC hH hK
  simp only [hA,hC,hH,hK]
  exact ⟨(rhs_direct ..).1,(rhs_reflected ..).1,(rhs_direct ..).2,(rhs_reflected ..).2⟩

end Emission
end DelayedHopf
