module

public import HopfSolutions.Proof.ThetaLaw

/-! Simultaneous returns of three real phases, by differences of a convergent subsequence. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Theta

def Returns (N : ℕ → ℤ) (x : ℝ) : Prop :=
  ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ k, ∃ m : ℤ, (N k : ℝ) * x = m + r k

lemma returns_of_subseq {x a : ℝ} {φ : ℕ → ℕ}
    (ht : Tendsto (fun k => Int.fract ((φ k:ℝ)*x)) atTop (𝓝 a)) :
    Returns (fun k => (φ (k+k):ℤ) - (φ k:ℤ)) x := by
  refine ⟨fun k => Int.fract ((φ (k+k):ℝ)*x) - Int.fract ((φ k:ℝ)*x),?_,?_⟩
  · have hi : Tendsto (fun k : ℕ => k+k) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id
    simpa [Function.comp_def] using (ht.comp hi).sub ht
  intro k
  refine ⟨⌊(φ (k+k):ℝ)*x⌋ - ⌊(φ k:ℝ)*x⌋,?_⟩
  push_cast
  unfold Int.fract
  ring

theorem simultaneous (x y z : ℝ) :
    ∃ N : ℕ → ℤ, Tendsto (fun k => (N k : ℝ)) atTop atTop ∧
      Returns N x ∧ Returns N y ∧ Returns N z := by
  let p (k : ℕ) : ℝ × ℝ × ℝ :=
    (Int.fract ((k:ℝ)*x),Int.fract ((k:ℝ)*y),Int.fract ((k:ℝ)*z))
  have hc := isCompact_Icc (a := (0:ℝ)) (b := 1)
  have h (a : ℝ) : Int.fract a ∈ Icc 0 1 := ⟨Int.fract_nonneg a,(Int.fract_lt_one a).le⟩
  obtain ⟨a,_,φ,hm,ht⟩ := (hc.prod (hc.prod hc)).tendsto_subseq
    (x := p) (fun _ => ⟨h _,h _,h _⟩)
  refine ⟨fun k => (φ (k+k):ℤ) - (φ k:ℤ),?_,returns_of_subseq (a := a.1) (φ := φ) ht.fst_nhds,
    returns_of_subseq (a := a.2.1) (φ := φ) ht.snd_nhds.fst_nhds,
    returns_of_subseq (a := a.2.2) (φ := φ) ht.snd_nhds.snd_nhds⟩
  refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
  intro k
  push_cast
  exact le_sub_iff_add_le.mpr (by exact_mod_cast hm.add_le_nat k k)

open Complex (I)

lemma phase_limit {x : ℝ} {N : ℕ → ℤ} (h : Returns N x) :
    Tendsto (fun k => Complex.exp (-2 * π * I * (N k) * x)) atTop (𝓝 1) := by
  obtain ⟨r,ht,hr⟩ := h
  have ha : Tendsto (fun k => Complex.exp (-2 * π * I * (r k:ℂ))) atTop (𝓝 1) := by
    simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht).const_mul
      (-2 * π * I)).cexp
  apply ha.congr
  intro k
  obtain ⟨m,hm⟩ := hr k
  have he : (N k:ℂ) * x = m + (r k:ℂ) := by exact_mod_cast hm
  have h1 : Complex.exp (-2 * π * I * (m:ℂ)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨-m,by push_cast; ring⟩
  rw [mul_assoc (-2 * π * I),he,mul_add,Complex.exp_add,h1,one_mul]

end Theta
end DelayedHopf
