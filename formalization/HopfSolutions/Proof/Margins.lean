module

public import HopfSolutions.Proof.Lattice
public import HopfSolutions.Proof.PolarLaw
public import HopfSolutions.Proof.PDEBarrier
public import HopfSolutions.Proof.Corrector
public import HopfSolutions.Proof.RangeEntrance

/-! Uniform margins and entrance data for the two transport domains in Section 4. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

open Initial (NonlinearFlow EntranceLaw)

namespace Passage


open Clock
variable {a : Data} {g h k χ₀ : ℝ}

lemma shrink_lattice (hg : Lattice a g) (hk : 0 < k) (hkg : k ≤ g) : Lattice a k := by
  obtain ⟨_,he,d,c,r,K,hd,hc,hr,hK,H⟩ := hg
  refine ⟨hk,he,d,c,r,K,hd,hc,hr,hK,?_⟩
  filter_upwards [H] with η hx
  exact ⟨fun x hm => hx.1 x (sublevel_mono a η (by linarith : 3*k ≤ 3*g) hm),
    fun x h₁ v h₂ => hx.2 x ⟨h₁.1,h₁.2.trans (by linarith)⟩ v ⟨h₂.1,h₂.2.trans hkg⟩⟩

structure Margins (a : Data) (h g : ℝ) : Prop where
  valid : a.Valid
  left : 0 < h
  lattice : Lattice a g
  narrow : h + 2*g < min 1 (a.Y/16)

lemma Margins.pos (hm : Margins a h g) : 0 < g := hm.lattice.1

lemma Margins.width (hm : Margins a h g) : a.p * (h + 2*g) < a.Y/2 := by
  have := hm.left
  have := hm.pos
  exact (mul_lt_of_lt_one_left (by positivity) hm.valid.p_lt_one).trans
    (by linarith [(lt_min_iff.mp hm.narrow).2,hm.valid.Y_pos])

theorem margins (ha : a.Valid) : ∃ h g, Margins a h g := by
  obtain ⟨u,hu⟩ := Geometry.lattice ha
  let h := min 1 (a.Y/16) / 4
  have hh : 0 < h := div_pos (lt_min zero_lt_one (by have := ha.Y_pos; positivity)) (by norm_num)
  refine ⟨h,min u h,ha,hh,shrink_lattice hu (lt_min hu.1 hh) (min_le_left ..),?_⟩
  linarith [min_le_right u h,show 4*h = min 1 (a.Y/16) by unfold h; ring]

lemma shift_bound (a : Data) (χ₀ : ℝ) : ∃ C > (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ → |gammaShift a χ| ≤ C := by
  have hc : Continuous (fun χ : ℝ => |gammaShift a χ|) := by
    unfold gammaShift
    fun_prop (disch := positivity)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (-χ₀) χ₀) hc.continuousOn
  exact ⟨max 1 C,lt_max_of_lt_left zero_lt_one,
    fun χ hχ => le_trans (hC ⟨χ,abs_le.mp hχ,rfl⟩) (le_max_right ..)⟩

lemma shift_small (a : Data) (χ₀ : ℝ) (hk : 0 < k) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ → |η * gammaShift a χ * L η| < k := by
  obtain ⟨C,hC,h⟩ := shift_bound a χ₀
  have ht : Tendsto (fun η : ℝ => |η * L η| * C) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using tendsto_eta_L.abs.mul_const C
  filter_upwards [ht.eventually (gt_mem_nhds hk)] with η hη χ hχ
  rw [mul_right_comm,abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h χ hχ) (abs_nonneg _)) hη

theorem preliminary (ha : a.Valid) (hp : 0 < χ₀) :
    ∃ h g, Margins a h g ∧ NonlinearFlow a χ₀ ∧ PolarLaw a χ₀ g ∧ EntranceLaw a χ₀ := by
  obtain ⟨h,g,hm⟩ := margins ha
  exact ⟨h,g,hm,DampingEnergy.nonlinearFlow ha χ₀,Sector.polarLaw ha hm.lattice hp,
    Late.Wide.entranceLaw ha hp⟩

end Passage
end DelayedHopf
