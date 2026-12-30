module

public import HopfSolutions.Proof.LateLinear

/-! The incident trace with only the nonlinear part of each carrier projected onto its own cell. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open DiskFlow Cells
variable {a : Data} {η χ h r C b p B e : ℝ} {U : Pair} {t : ℂ}
  {i : Side} {j : ℤ} {u : Trace}

def patch (a : Data) (η : ℝ) (U : Pair) (t : ℂ) (j : ℤ) :=
  if index a η j = 1 then DiskFlow.correction a η U .plus (off a η j) t
  else if index a η j = -1 then DiskFlow.correction a η U .minus (off a η j) t
  else 0

def seed (a : Data) (η : ℝ) (U : Pair) : Trace := fun z j =>
  Initial.exactMode a η z j + (Real.sqrt η:ℂ) * patch a η U (time a η z) j

def scaled (a : Data) (η : ℝ) (u : Trace) : Trace := fun t j =>
  u (Initial.sectionTime a η t) j / (Real.sqrt η:ℂ)

def difference (a : Data) (η : ℝ) (U : Pair) (u : Trace) : Trace :=
  fun t j => scaled a η u t j - scaled a η (seed a η U) t j

lemma scaled_mul (he : 0 < η) (a : Data) (u : Trace) (t : ℂ) (j : ℤ) :
    (Real.sqrt η:ℂ) * scaled a η u t j = u (Initial.sectionTime a η t) j :=
  mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr he).ne')

lemma patch_main (hi : index a η j = i.sign) (U : Pair) (t : ℂ) :
    patch a η U t j = DiskFlow.correction a η U i (off a η j) t := by
  cases i <;> simp [patch,hi,Side.sign]

lemma patch_rest (hi : |index a η j| ≠ 1) (U : Pair) (t : ℂ) :
    patch a η U t j = 0 := by
  have h₁ : index a η j ≠ 1 := by intro h; simp [h] at hi
  have h₂ : index a η j ≠ -1 := by intro h; simp [h] at hi
  simp [patch,h₁,h₂]

lemma patch_add (he : 0 < η) (a : Data) (U : Pair) (t : ℂ) (j : ℤ) :
    scaled a η (seed a η U) t j = scaled a η (Initial.exactMode a η) t j + patch a η U t j := by
  rw [scaled,seed,time_section _ he,add_div,mul_div_cancel_left₀ _
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr he).ne')]
  rfl

lemma patch_leftover (hn : 0 < N a η) (hi : index a η j = i.sign)
    (U : Pair) (t : ℂ) :
    patch a η U t j - pure a η U t j =
      -Initial.carrierMode a η t j - mode U i.other t (j-shift a η i.other) := by
  have hh := Initial.free_coeff a η i t (off a η j)
  have hh' := decomp hn j
  rw [hi] at hh'
  rw [ite_eq_left (mem hn _),hh'] at hh
  rw [patch_main hi,correction_eq,hh,pure_eq _ _ _ i,side_shift hn hi]
  ring

lemma seed_regular (ha : a.Valid) (hb : Contour.Apex a (slow a η B))
    (hc : CarrierData a η χ h r C U) (hx : e ≤ tStar a η-h) :
    Iteration.Regular (slab a η B e) (seed a η U) := by
  have hs : IsCompact (slab a η B e) := Contour.compact ha hb _
  have h₀ : Approximable (slab a η B e) (time a η) :=
    Approximable.of_entire (by unfold time; fun_prop)
  have hh := hc.approx hs h₀ (fun _ hz => (time_le hc.small.1 hz).trans hx)
  intro j
  apply (Approximable.of_entire (Initial.entire a η j)).add
  apply Approximable.mul (Approximable.const _) _ hs
  unfold patch
  split_ifs
  · exact hh .plus _
  · exact hh .minus _
  exact Approximable.const _

end Late
end DelayedHopf
