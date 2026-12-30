module

public import HopfSolutions.Proof.ExactCell

/-! Composable batches. Adjacent batches share the exact knot and time index. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure.Cert

open EvenFlow


inductive Batch where
  | one (d : Stage)
  | more (d : Stage) (m : Knot) (next : Batch)

noncomputable def checkBatch (p : Box) (j : ℕ) (n : Knot) (i : ℕ) (k : Knot) (t : Batch) : Bool :=
  Batch.rec (motive := fun _ => ℕ → Knot → Bool)
    (fun d r b => decide (r = j+1) && verify p j b d n)
    (fun d m _ ih r b => Nat.casesOn r false
      (fun u => verify p u b d m && ih u m)) t i k

def Segment (p : Box) (i : ℕ) (k : Knot) (j : ℕ) (n : Knot) :=
  Pass p.read (lin (tick i)) k.read (lin (tick j)) n.read

variable {p : Box} {i j r : ℕ} {k m n : Knot}

lemma Segment.join (a : Segment p i k r m) (b : Segment p r m j n) : Segment p i k j n := by
  intro w f s hp hk
  exact b s hp (a s hp hk)

lemma batch_ok (t : Batch) (h : checkBatch p j n i k t = true) :
    Segment p i k j n := by
  induction t generalizing i k with
  | one d =>
    simp only [checkBatch,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨rfl,he⟩ := h
    intro w f s hp hk
    exact verify_ok he s hp hk
  | more d m rest ih =>
    cases i with
    | zero => simp [checkBatch] at h
    | succ r =>
      simp only [checkBatch,Bool.and_eq_true_iff] at h
      intro w f s hp hk
      exact ih h.2 s hp (verify_ok h.1 s hp hk)

lemma close (t : Segment p 64 initialK 0 n) (h : finishCheck n = true) : Stops p.read := by
  unfold Segment at t
  rw [start_tick,end_tick,initial_eq] at t
  exact finish t (final_lt h)

lemma param {l h : ℝ} (p : Box)
    (hl : 0 ≤ l) (hh : l ≤ h) (hn : 0 ≤ lin p.r-(h-l)/(1+l^2))
    (hs : Complex.normSq ((arc ((l+h)/2))⁻¹-p.c.val) ≤ (lin p.r-(h-l)/(1+l^2))^2)
    (t : Stops p.read) : Holds l h := by
  rw [Complex.normSq_eq_norm_sq] at hs
  have he := le_of_sq_le_sq hs hn
  apply covers_param hl hh _ t
  change (h-l)/(1+l^2)+‖(arc ((l+h)/2))⁻¹-p.c.val‖ ≤ lin p.r
  linarith only [he]

end Enclosure.Cert
end DelayedHopf
