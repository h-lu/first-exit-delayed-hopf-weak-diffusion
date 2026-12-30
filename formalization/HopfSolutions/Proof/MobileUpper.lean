module

public import HopfSolutions.Proof.MobileBend

/-! The upper expansion on a moving center disk. Translation leaves the polar distance unchanged. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Mobile

open Branch Taylor Carrier DelayedHopf.Field
variable {a : Data} {η χ χ₀ r R K B C H θ δ ε R₀ : ℝ} {t z w e : ℂ}
variable {i : Channel} {j : Side} {Y X : Space} {A : Waves} {W : Space → Factors}
variable {u v h b D : Quad} {y : ℝ} {f g : ℝ → ℂ} {n m : ℕ}
variable {L N : ℝ} {U : ℝ → Quad}

def clock (a : Data) (η : ℝ) (X : Space) (x : ℝ) : ℂ :=
  (tx a η (X+(x:Space)) : ℂ) - tx a η X

def offset (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) (y : ℝ) :=
  shiftedGap a η χ (X+(y:Space)) (t + clock a η X y)

def diag (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) (j : Channel) (i : Side) (y : ℝ) :=
  diagonal a η χ (X+(y:Space)) (offset a η χ X t y) j i

def base (a : Data) (η χ : ℝ) (W : Space → Factors) (X : Space) (t : ℂ)
    (j : Channel) (i : Side) (y : ℝ) :=
  extended a W (X+(y:Space)) (shiftedArg a η χ (X+(y:Space)) (t + clock a η X y)) j i

def advance (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) (j : Channel) (i : Side) (y : ℝ) :=
  let d := offset a η χ X t y
  (-j.coeff (beta χ)/2)*logShift a η χ d +
    excess a η χ (X+(y:Space)) (shiftedD a η χ d) j i


lemma offset_eq (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) (x : ℝ) :
    offset a η χ X t x = shiftedGap a η χ X t := by
  simp only [offset,clock,shiftedGap,shifted,Complex.ofReal_sub]
  ring

structure Upper (a : Data) (η χ χ₀ K R B C H δ θ r : ℝ) (A : Waves)
    (W : Space → Factors) (X : Space) (z t : ℂ) : Prop extends
    Tip a η χ χ₀ K R B C H δ θ r 0 A W X z t where
  fit_axis : ‖shiftedGap a η χ X t-z‖ ≤ a.p/16*r

namespace Upper
variable (q : Upper a η χ χ₀ K R B C H δ θ r A W X z t)
include q

lemma aligned : Disk R (a.p/16*r) (fun x => offset a η χ X t x-z) := by
  simp only [offset_eq]
  exact (disk_const R _).mono le_rfl q.fit_axis

lemma fit' : Disk R (a.p/8*r) (fun x => offset a η χ X t x-z) :=
  q.aligned.mono le_rfl (by linarith [mul_pos q.sector.valid.p_pos q.sector.pos])

lemma leads : Disk R (a.p/8*r)
    (fun x => shiftedD a η χ (offset a η χ X t x)-z) := by
  have hm := disk_shift q.sector q.ep q.er q.gamma q.fit'
  apply (hm.add q.aligned).congr (g := fun x => shiftedD a η χ (offset a η χ X t x)-z)
    (fun _ _ => by ring) |>.mono le_rfl
  linarith [mul_le_mul_of_nonneg_right q.margin q.sector.pos.le]

lemma in_domain (hy : |y| ≤ R) : modelDomain a η χ (X+(y:Space)) (t + clock a η X y) .upper := by
  have hs := (q.sector.safe (q.fit'.real_le hy)).1
  refine ⟨q.inputs.finite hy,hs,?_⟩
  rw [shift_eq _ _ _ _ _ hs]
  exact (q.small.polar q.inputs q.wave q.continued le_rfl q.sector q.leads hy).1

lemma advanced (j : Channel) (i : Side) :
    Disk R (expense a χ₀ K B C H η r) (advance a η χ X t j i) := by
  have hm := move_log q.sector q.ep q.er q.gamma q.margin q.aligned
  have he := q.small.excess_disk q.inputs q.phase le_rfl q.sector q.leads j i
  apply ((hm.scale (-j.coeff (beta χ)/2)).add he).mono le_rfl
  apply add_le_add _ le_rfl
  have hn := (abs_nonneg _).trans q.gamma
  rw [beta_signed,neg_div,norm_neg]
  exact mul_le_mul_of_nonneg_right (Sector.norm_beta q.phase j)
    (by have := q.ep; have := q.sector.pos; positivity)

lemma base_eq (hy : |y| ≤ R) (j : Channel) (i : Side) :
    base a η χ W X t j i y = diag a η χ X t j i y *
      Complex.exp (advance a η χ X t j i y) := by
  have hs := (q.sector.safe (q.fit'.real_le hy)).1
  have hh := (q.small.polar q.inputs q.wave q.continued le_rfl q.sector q.leads hy).2 j i
  rw [base,shift_eq _ _ _ _ _ hs]
  apply hh.trans
  rw [power_shift q.sector q.ep q.er q.gamma q.margin (q.aligned.real_le hy),mul_assoc,
    ← Complex.exp_add]
  rfl

lemma leading (j : Channel) (i : Side) :
    Disk R (diagBound a χ₀ K/Real.sqrt r) (diag a η χ X t j i) :=
  q.inputs.diag_disk q.phase le_rfl q.sector q.fit' j i

lemma error (j : Channel) (i : Side) :
    Disk R (diagBound a χ₀ K/Real.sqrt r*(2*expense a χ₀ K B C H η r))
      (fun x => base a η χ W X t j i x - diag a η χ X t j i x) := by
  apply ((q.leading j i).mul (exp_error (q.advanced j i) q.budget)).congr
  intro x hx
  rw [q.base_eq hx]
  ring

end Upper


lemma upper_near (q : Tip a η χ χ₀ K R B C H δ θ r R₀ A W X (shiftedGap a η χ X t) t)
    (hw : ‖w-t‖ ≤ a.p/16*r) :
    Upper a η χ χ₀ K R B C H δ θ r A W X (shiftedGap a η χ X t) w := by
  have hf : ‖shiftedGap a η χ X w - shiftedGap a η χ X t‖ ≤ a.p/16*r := by
    rw [shiftedGap,shiftedGap,sub_sub_sub_cancel_left,norm_sub_rev]
    exact hw
  refine ⟨⟨q.inputs,q.small,q.sector,q.ep,q.er,q.phase,q.gamma,q.margin,
    q.inputs.pos.le,q.wave,q.continued,?_,q.budget⟩,hf⟩
  refine ((disk_const 0 (shiftedGap a η χ X w-shiftedGap a η χ X t)).mono le_rfl hf).congr ?_
  intro x hx
  simp [abs_nonpos_iff.mp hx,gapShift]

end Mobile
end DelayedHopf
