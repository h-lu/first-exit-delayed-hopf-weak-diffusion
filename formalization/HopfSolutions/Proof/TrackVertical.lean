module

public import HopfSolutions.Proof.TrackExpansion

/-! Differentiating the fixed point in the imaginary direction by comparison on overlapping domains. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {a : Data} {x y s r k c L M C D : ℝ} {v q z : ℂ} {f g : ℂ → ℂ}
variable {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}
variable {P : Problem}
variable {η χ A E : ℝ} {X : Space} {F : Trace}
variable {b : Coeff} {K : ℝ}
variable {G H : ℂ → Jet} {t : ℝ}
variable {R W R' : ℂ → Jet} {δ J : ℝ}

def difference (U : ℂ → Jet) (δ : ℝ) := (U ∘ up δ) - U
def rem (U V : ℂ → Jet) (δ : ℝ) := difference U δ - (δ:ℂ) • V

structure Vertical (S : Set ℂ) (G H : ℂ → Jet) (A : ℝ) : Prop where
  pos : 0 ≤ A
  diff : ∀ δ z, z ∈ overlap S δ → Bound (difference G δ z) (A*|δ|)
  quad : ∀ δ z, z ∈ overlap S δ → Bound (rem G H δ z) (A*δ^2)

lemma overlap_wall (hs : Back a x y S) (hz : z ∈ overlap S δ) (he : z.re = x) :
    z ∈ overlap (wall a x y) δ :=
  ⟨⟨hs.sub hz.1,he⟩,⟨hs.sub hz.2,by rwa [up_re]⟩⟩

lemma difference_good (hu : Good S U) (δ : ℝ) : Good (overlap S δ) (difference U δ) := by
  obtain ⟨A,hA,ha⟩ := hu.bounded
  have ht : Good (overlap S δ) (U ∘ up δ) :=
    ⟨fun i n d => (hu.cont i n d).comp
      (show ContinuousOn (up δ) _ by unfold up; fun_prop) (fun _ hz => hz.2),
      A,hA,fun _ hz => ha _ hz.2⟩
  exact ht.sub (hu.mono inter_subset_left)

lemma Good.smul (hu : Good S U) (t : ℂ) : Good S (t • U) := by
  obtain ⟨A,hA,ha⟩ := hu.bounded
  exact ⟨fun i n d => continuousOn_const.mul (hu.cont i n d),‖t‖*A,by positivity,
    fun z hz => (ha z hz).smul t⟩

lemma Law.difference (ha : a.Valid) (hs : Back a x y S) (h : Law a x b S U G R) (δ : ℝ) :
    Law a x b (overlap S δ) (difference U δ) (difference G δ) (difference R δ) :=
  (h.up δ).sub ha (hs.overlap δ) (h.mono inter_subset_left)

lemma Law.rem (ha : a.Valid) (hs : Back a x y S) (h : Law a x b S U G R)
    (hh : Law a x b S V H R') (δ : ℝ) :
    Law a x b (overlap S δ) (rem U V δ) (rem G H δ) (rem R R' δ) :=
  (h.difference ha hs δ).sub ha (hs.overlap δ) ((hh.mono inter_subset_left).smul δ)

def variations (b : Coeff) (U V : ℂ → Jet) :=
  fun z => b.variation z (U z) (V z) + Complex.I • b.timePart (U z)
def forcing (b : Coeff) (U : ℂ → Jet) := fun z => b.load z (U z)

theorem vertical (hs : Back a x y S) (h : Size a x y b c K) (hg : Vertical (wall a x y) G H A)
    (hc : Good S U) (hc' : Good S V) (hu : Law a x b S U G (forcing b U))
    (hv : Law a x b S V H (variations b U V)) :
    ∃ D, Vertical S U V D := by
  obtain ⟨B,hB,hb⟩ := hc.bounded
  let L := factor K B b.m
  let P := pace x (rate c (L+1)) y
  have hp : 0 < P := pace_pos ..
  have hK := h.pos
  have hA := hg.pos
  have hL : 0 < L := factor_pos h.pos ..
  let D := (2*A+K*B)*P
  have hd : 0 ≤ D := by unfold D; positivity
  have h₁ (δ : ℝ) (z) (hz : z ∈ overlap S δ) : Bound (difference U δ z) (D*|δ|) := by
    have hr : Growth (overlap S δ) (difference U δ) (difference (forcing b U) δ) L (K*B*|δ|) :=
      ⟨hL.le,by positivity,fun _ ht _ he => h.increment (hs.sub ht.1) (hb _ ht.2) (hb _ ht.1) he δ⟩
    have ht := stability (hs.overlap δ) h (hu.difference h.valid hs δ)
      (fun u he hr => hg.diff δ u (overlap_wall hs he hr)) hr
      (by positivity) (difference_good hc δ).bounded z hz
    exact ht.mono (by unfold D P; exact le_of_eq (by ring))
  let E := Size.secondFee K B D b.m
  have hE : 0 ≤ E := Size.secondFee_nn hK hB hd _
  refine ⟨max D ((2*A+E)*P),le_max_of_le_left hd,fun δ z hz =>
    (h₁ δ z hz).mono (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg δ)),?_⟩
  intro δ z hz
  have hr : Growth (overlap S δ) (rem U V δ) (rem (forcing b U) (variations b U V) δ)
      L (E*δ^2) :=
    ⟨hL.le,by positivity,fun r ht _ he => h.remainder (hs.sub ht.1) (hb _ ht.2)
      (hb _ ht.1) (hc'.lines ht.1) (h₁ δ r ht) hd he⟩
  have hh := (difference_good hc δ).sub ((hc'.mono inter_subset_left).smul (δ:ℂ))
  have ht := stability (hs.overlap δ) h (hu.rem h.valid hs hv δ)
    (fun u he hr => hg.quad δ u (overlap_wall hs he hr)) hr (by positivity) hh.bounded z hz
  apply ht.mono
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg δ))
  unfold P
  exact le_of_eq (by ring)

end Tracks
end DelayedHopf
