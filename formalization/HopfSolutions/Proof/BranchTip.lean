module

public import HopfSolutions.Proof.BranchChange

/-! Upper comparison on the full spatial disk. Only the evaluation of the logarithmic correction moves the argument. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Branch

open Hyperbolic Slit Carrier

variable {a : Data} {η χ χ₀ c B T b x P Q : ℝ} {z w v : ℂ} {i : Side} {u : State}

variable {X : Space} {A : Waves} {W : Space → Factors} {F G : Factors} {δ : ℝ}

open DiskFlow Taylor
variable {k K r R H s l : ℝ} {p : ℂ} {α β' : ℂ → ℂ} {j : Channel}

open Passage
variable {R₀ θ A₀ D ε : ℝ} {f g : ℝ → ℂ} {t d : ℂ}

variable {C : ℝ} {y : ℝ} {V : Quad}

def gapShift (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) (y : ℝ) :=
  shiftedGap a η χ (X+(y:Space)) t

def diag (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) (j : Channel) (i : Side) (y : ℝ) :=
  diagonal a η χ (X+(y:Space)) (gapShift a η χ X t y) j i

def base (a : Data) (η χ : ℝ) (W : Space → Factors) (X : Space) (t : ℂ)
    (j : Channel) (i : Side) (y : ℝ) :=
  extended a W (X+(y:Space)) (shiftedArg a η χ (X+(y:Space)) t) j i

def advance (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) (j : Channel) (i : Side) (y : ℝ) :=
  let d := gapShift a η χ X t y
  (-j.coeff (beta χ)/2)*logShift a η χ d +
    excess a η χ (X+(y:Space)) (shiftedD a η χ d) j i

def expense (a : Data) (χ₀ K B C H η r : ℝ) :=
  (1+χ₀)*(16*H*Real.sqrt (η/r)) + fee a χ₀ K B C*cube r

structure Tip (a : Data) (η χ χ₀ K R₀ B C H δ θ r R : ℝ) (A : Waves) (W : Space → Factors)
    (X : Space) (z t : ℂ) : Prop where
  inputs : Inputs a η X R₀ K
  small : Small a χ₀ K B C δ θ r
  sector : Cone a r z
  ep : 0 < η
  er : η ≤ r
  phase : |χ| ≤ χ₀
  gamma : |gammaShift a χ| ≤ H
  margin : 8*H*Real.sqrt (η/r) ≤ a.p/16
  span : R ≤ R₀
  wave : CarrierPair a η χ A
  continued : ContinuedFamily a η χ A W
  fit : Disk R (a.p/16*r) (fun x => gapShift a η χ X t x-z)
  budget : expense a χ₀ K B C H η r ≤ 1

namespace Tip
variable (q : Tip a η χ χ₀ K R₀ B C H δ θ r R A W X z t)
include q


lemma fit' : Disk R (a.p/8*r) (fun x => gapShift a η χ X t x-z) :=
  q.fit.mono le_rfl (by linarith [mul_pos q.sector.valid.p_pos q.sector.pos])

lemma leads : Disk R (a.p/8*r)
    (fun x => shiftedD a η χ (gapShift a η χ X t x)-z) := by
  have hm := disk_shift q.sector q.ep q.er q.gamma q.fit'
  apply (hm.add q.fit).congr (g := fun x => shiftedD a η χ (gapShift a η χ X t x)-z)
    (fun _ _ => by ring) |>.mono le_rfl
  linarith [mul_le_mul_of_nonneg_right q.margin q.sector.pos.le]

lemma in_domain (hy : |y| ≤ R) : modelDomain a η χ (X+(y:Space)) t .upper := by
  have hs := (q.sector.safe (q.fit'.real_le hy)).1
  refine ⟨q.inputs.finite (hy.trans q.span),hs,?_⟩
  rw [shift_eq _ _ _ _ _ hs]
  exact (q.small.polar q.inputs q.wave q.continued q.span q.sector q.leads hy).1

lemma advanced (j : Channel) (i : Side) :
    Disk R (expense a χ₀ K B C H η r) (advance a η χ X t j i) := by
  have hm := move_log q.sector q.ep q.er q.gamma q.margin q.fit
  have he := q.small.excess_disk q.inputs q.phase q.span q.sector q.leads j i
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
  have hh := (q.small.polar q.inputs q.wave q.continued q.span q.sector q.leads hy).2 j i
  rw [base,shift_eq _ _ _ _ _ hs]
  apply hh.trans
  rw [power_shift q.sector q.ep q.er q.gamma q.margin (q.fit.real_le hy),mul_assoc,
    ← Complex.exp_add]
  rfl

lemma leading (j : Channel) (i : Side) :
    Disk R (diagBound a χ₀ K/Real.sqrt r) (diag a η χ X t j i) :=
  q.inputs.diag_disk q.phase q.span q.sector q.fit' j i

lemma error (j : Channel) (i : Side) :
    Disk R (diagBound a χ₀ K/Real.sqrt r*(2*expense a χ₀ K B C H η r))
      (fun x => base a η χ W X t j i x - diag a η χ X t j i x) := by
  apply ((q.leading j i).mul (exp_error (q.advanced j i) q.budget)).congr
  intro x hx
  rw [q.base_eq hx]
  ring
end Tip

end Branch
end DelayedHopf
