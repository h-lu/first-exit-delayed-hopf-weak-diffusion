module

public import HopfSolutions.Proof.ZeroBounds

/-! Continuous measurements of the full projected angular sums for the two parities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Completion

open Passage Tracks Spectral Carrier Scaled Modal Segment ZeroMode
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}
variable {D Y w₀ R₀ M₀ : ℝ} {n : ℤ} {q : Bool} {u₀ : Trajectory} {J₀ : DiskFlow.Pair}

def sumPart (b : Setup) (η : ℝ) (F : Frame) (U : ℂ → Jet) (q : Bool) (z : ℂ) :=
  totalJet b η F (fun t => part q η (U t)) z

def gauge (a : Data) (b : Setup) (η K : ℝ) (F : Frame) (U : ℂ → Jet) (z : ℂ) :=
  max (sumPart b η F U true z - K*amp (F.dist a z))
    (sumPart b η F U false z - K)

lemma part_short (h : Short m J) (η : ℝ) (q : Bool) : Short m (part q η J) := by
  intro i n d hd
  simp [part,h i n d hd]

def multiplier (η : ℝ) (q : Bool) (n : ℤ) :=
  if accepts q n then ‖(scale η q)⁻¹‖ else 0

lemma mass_identity (m : ℕ) (w η : ℝ) (J : Jet) (q : Bool) (n : ℤ) :
    jetMass m w (part q η J) n = multiplier η q n * jetMass m w J n := by
  by_cases hn : accepts q n
  · rw [jet_eq,jet_eq,part_formula hn,part_formula hn,pnorm_scale,pnorm_scale,multiplier,ite_eq_left hn]
    ring
  simp [part,hn,multiplier,jetMass]

lemma mass_major {l : ℤ → ℝ} (hh : ‖jetMass m w J n‖ ≤ l n) (η : ℝ) (q : Bool) :
    ‖jetMass m w (part q η J) n‖ ≤ ‖(scale η q)⁻¹‖ * l n := by
  rw [mass_identity,norm_mul]
  apply mul_le_mul _ hh (norm_nonneg _) (norm_nonneg _)
  unfold multiplier
  split
  · exact Real.norm_of_nonneg (norm_nonneg _) |>.le
  rw [norm_zero]; exact norm_nonneg _


namespace Measurements
variable (h : Construction a b η χ χ₀ B X F G U V)
include h

lemma continuous (q : Bool) :
    ContinuousOn (sumPart b η F U q) (triangle a F.left F.right) := by
  obtain ⟨l,hl,hm⟩ := h.major
  apply real_series (f := fun z => jetMass (bigDegree b η) (F.rad b η z.re) (part q η (U z))) _
    (hl.mul_left ‖(scale η q)⁻¹‖) (fun n z hz => mass_major (hm n z hz) _ _)
  intro n
  simp only [mass_identity]
  exact continuousOn_const.mul (h.coordinate n)

lemma cont (hs : Shape a b η D F) (K : ℝ) :
    ContinuousOn (gauge a b η K F U) (triangle a F.left F.right) := by
  have hh := ((dist_cont a F).continuousOn.sqrt).inv₀
    (fun z hz => (Real.sqrt_pos.mpr (hs.dist_pos hz)).ne')
  exact ((continuous h true).sub (continuousOn_const.mul hh)).sup
    ((continuous h false).sub continuousOn_const)

lemma recover (hz : z ∈ triangle a F.left F.right) (q : Bool)
    (ht : sumPart b η F U q z ≤ M) :
    Mass (bigDegree b η) (F.rad b η z.re) (part q η (U z)) M := by
  obtain ⟨l,hl,hm⟩ := h.major
  have hp := (h.room.radius_pos F hz.2.1).le
  exact ⟨part_lines (h.sol.solution.good.lines hz) η q,
    control hp ⟨short_iff.mp (part_short (h.sol.solution.short z hz) η q),
      (hl.mul_left ‖(scale η q)⁻¹‖).of_norm_bounded (fun n => mass_major (hm n z hz) _ _),ht⟩⟩

lemma budget (hz : z ∈ triangle a F.left F.right) (hr : Range η (F.dist a z))
    (hk : 1 ≤ K) (hg : gauge a b η K F U z ≤ 0) :
    Budget η (F.dist a z) (bigDegree b η) (F.rad b η z.re) K (U z) :=
  ⟨hr,h.room.radius_pos _ hz.2.1,hk,
    recover h hz true (sub_nonpos.mp (max_le_iff.mp hg).1),
    recover h hz false (sub_nonpos.mp (max_le_iff.mp hg).2)⟩
end Measurements

lemma strict (hw : 0 < F.rad b η z.re) (hr : Range η (F.dist a z))
    (hs : Short (bigDegree b η) (U z)) (hk : 0 < K)
    (ho : Mass (bigDegree b η) (F.rad b η z.re) (part true η (U z))
      (K/4*amp (F.dist a z)))
    (he : Mass (bigDegree b η) (F.rad b η z.re) (part false η (U z)) (K/4)) :
    gauge a b η K F U z < 0 := by
  have h₁ := (ho.frozen hw.le (part_short hs _ _)).2.2
  have h₂ := (he.frozen hw.le (part_short hs _ _)).2.2
  exact max_lt (sub_neg.mpr (h₁.trans_lt (by linarith only [mul_pos hk hr.ap])))
    (sub_neg.mpr (h₂.trans_lt (by linarith only [hk])))
end Completion
end DelayedHopf
