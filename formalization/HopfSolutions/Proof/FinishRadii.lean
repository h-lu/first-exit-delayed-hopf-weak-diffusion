module

public import HopfSolutions.Proof.FinishConclusion

/-! Independent choices of the model radius, the transport radius and the pole clearance. -/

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

lemma smaller (hs : Shape a b η D F) (hh : Atlas.Cover a η χ W v X F ρ R C) (hk : κ ≤ R) :
    Atlas.Cover a η χ W v X F ρ κ C := by
  have hl (t) (ht : t ∈ triangle a F.left F.right) :
      κ*F.dist a t ≤ R*F.dist a t := mul_le_mul_of_nonneg_right hk (hs.dist_pos ht).le
  exact ⟨fun t ht hr => (hh.outer t ht hr).mono fun _ hz =>
    hz.mono hs.pos (hs.dist_pos ht) (hl t ht) le_rfl,
    fun t ht p hp hv => (hh.inner t ht p hp hv).mono hs.pos (hs.dist_pos ht) (hl t ht) le_rfl,
    fun t ht hr p hp hv i j => (hh.transition t ht hr p hp hv i j).mono (hl t ht) le_rfl⟩

def degree (a : Data) (χ₀ B : ℝ) := max (degreeFloor (Growth.reserve a χ₀ B)) (degreeFloor B)
def radius (a : Data) (c H : ℝ) := max (radiusFloor a c) (spatialFloor a c H)
def slope (a : Data) (R κ : ℝ) := min (spatialRoom a R) (κ/16/(2:ℝ)^(5/4:ℝ))
def room (a : Data) (r κ : ℝ) := 32*r*Passage.span a/κ

lemma degree_gt (a : Data) (χ₀ B : ℝ) : 1 < degree a χ₀ B := lt_max_of_lt_right (degreeFloor_gt _)
lemma radius_gt (a : Data) (c H : ℝ) : 1 < radius a c H := lt_max_of_lt_left (radiusFloor_gt ..)
lemma slope_pos (ha : a.Valid) (hr : 0 < R) (hk : 0 < κ) : 0 < slope a R κ :=
  lt_min (spatialRoom_pos ha hr) (by positivity)

lemma available (hs : Shape a b η D F) (hr : 0 < b.Rstar) (hk : 0 < κ)
    (hs' : b.κ ∈ Ioc 0 (slope a R κ)) (hg : room a b.Rstar κ ≤ b.Kstar)
    (ht : t ∈ triangle a F.left F.right) :
    8*F.rad b η t.re ≤ κ*F.dist a t := by
  have hh := hs.radius_room hr hs'.1.le ht
  have hk' := zero_lt_one.trans hs.scale
  have h₁ := (le_div_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^(5/4:ℝ))).mp (le_min_iff.mp hs'.2).2
  have h₂ : 2*b.Rstar*Passage.span a/b.Kstar ≤ κ/16 := by
    rw [div_le_iff₀ hk']
    linarith only [(div_le_iff₀ hk).mp hg]
  apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 8)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [h₁,h₂]) (hs.dist_pos ht).le

lemma start_mono (hh : Edge.Start a η χ W v X m t w M J) (he : 0 < η) (hk : M ≤ K) :
    Edge.Start a η χ W v X m t w K J :=
  ⟨fun i j => (hh.central i j).trans (mul_le_mul_of_nonneg_right hk he.le),
    fun i => (hh.zero i).trans (mul_le_mul_of_nonneg_right hk he.le),
    fun q i => (hh.high q i).le (mul_le_mul_of_nonneg_right hk he.le)⟩

end Completion
end DelayedHopf
