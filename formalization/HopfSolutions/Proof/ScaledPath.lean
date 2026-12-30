module

public import HopfSolutions.Proof.ScaledSpatial
public import HopfSolutions.Proof.RebuildDirection

/-! Characteristic derivatives of the scaled harmonics, on arbitrary closed subsegments. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Scaled

open Passage Tracks Growth Spectral Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}


variable {U₀ V₀ : ℂ → Jet} {F : Frame} {G : Trace} {I : Set ℝ} {s u : ℝ} {c : ℂ}

structure Route (a : Data) (b : Setup) (η χ χ₀ B : ℝ) (X : Space) (F : Frame)
    (G : Trace) (U₀ V₀ : ℂ → Jet) (u : ℝ) (z c : ℂ) (I : Set ℝ) : Prop where
  slice : Slice a b η χ χ₀ B X F G U₀ V₀ u
  re : c.re = 1
  stays : MapsTo (along z c) I (slab a F.left F.right u)

lemma scale_ne (he : 0 < η) (q : Bool) : scale η q ≠ 0 := by
  have h₁ : (Real.sqrt η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr he).ne'
  have h₂ := Complex.ofReal_ne_zero.mpr he.ne'
  cases q <;> simp [scale,h₁,h₂]

def spaceTerm (a : Data) (η : ℝ) (i : Channel) (n : ℤ) :=
  spatial (Growth.dx a η i n) (dxx a η i n)

lemma part_formula (hn : accepts q n) (η : ℝ) (J : Jet) (i : Channel) :
    part q η J i n = (scale η q)⁻¹ • J i n := by
  funext d
  simp [part,hn,div_eq_mul_inv,mul_comm]

lemma drift_nonzero (he : 0 < η) (hJ : Lines J) (hn : accepts q n) (hn' : n ≠ 0)
    (hd : d ≤ m) (a : Data) (χ : ℝ) (X : Space) (z : ℂ) (i : Channel) :
    drift (params a η χ X m) z J i n d / scale η q =
      Growth.principal a η χ X m z i n * part q η J i n d +
        (spaceTerm a η i n (part q η J i n) d +
          (-i.coeff (beta χ)) * reaction η q J i n d) := by
  have hv := Complex.ofReal_ne_zero.mpr he.ne'
  have hs := scale_ne he q
  rw [drift_split hd,ite_eq_right hn',scaled_cubic he hJ hn,part_formula hn,
    spaceTerm,spatial_mul]
  simp only [Pi.smul_apply,smul_eq_mul,params,velocity,ite_eq_right hn']
  field_simp
  ring

namespace Route
variable (h : Route a b η χ χ₀ B X F G U₀ V₀ u z c I)
include h

lemma triangle_at (hs : s ∈ I) : along z c s ∈ triangle a F.left F.right :=
  (h.stays hs).1

lemma right (hs : s ∈ I) : s ≤ F.right := by
  have ht := (h.triangle_at hs).2.1
  simpa [along,h.re] using ht

lemma Rpos (hs : s ∈ I) : 0 < F.rad b η s := h.slice.room.radius_pos _ (h.right hs)

lemma lines (hs : s ∈ I) : Lines (U₀ (along z c s)) :=
  h.slice.solved.2.1.good.lines (h.stays hs)

lemma short (hs : s ∈ I) : Short (bigDegree b η) (U₀ (along z c s)) :=
  short_iff.mpr (h.slice.small _ (h.stays hs)).1

lemma deriv (hs : s ∈ I) (i : Channel) (n : ℤ) (d : ℕ) :
    HasDerivWithinAt (fun y => U₀ (along z c y) i n d)
      (Tracks.grad a (Growth.coeff a b η χ X) U₀ V₀ (along z c s) i n d c) I s :=
  (h.slice.solved.2.1.deriv _ (h.stays hs) i n d).comp_hasDerivWithinAt _
    (along_deriv z c s).hasDerivWithinAt h.stays

lemma restrict {D : Set ℝ} (hd : D ⊆ I) :
    Route a b η χ χ₀ B X F G U₀ V₀ u z c D :=
  ⟨h.slice,h.re,h.stays.mono_left hd⟩

end Route


def loadPart (η χ : ℝ) (q : Bool) (J : Jet) : Jet := fun i n =>
  (-i.coeff (beta χ)) • reaction η q J i n

lemma high_ne (hn : high q n) : n ≠ 0 := by
  rintro rfl
  exact (by decide : ¬2 ≤ |(0:ℤ)|) hn.2

lemma tail_at (hn : high q n) (η : ℝ) (J : Jet) (i : Channel) :
    tail q η J i n = part q η J i n := by
  funext d
  simp [tail,part,hn,hn.1]

lemma carriers_at (η : ℝ) (J : Jet) (i : Channel) (j : Side) :
    carriers η J i j = part true η J i (lane i j) := by
  funext d
  simp [carriers,part,accepts,lane_odd,scale]

namespace Route
variable (h : Route a b η χ χ₀ B X F G U₀ V₀ u z 1 I)
include h

lemma nonzero_D (hs : s ∈ I) (hn : accepts q n) (hn' : n ≠ 0)
    (hd : d ≤ bigDegree b η) (i : Channel) :
    let t := along z 1 s
    let f := fun y => part q η (U₀ (along z 1 y)) i n
    HasDerivWithinAt (fun y => f y d)
      (Growth.principal a η χ X (bigDegree b η) t i n * f s d +
        (spaceTerm a η i n (f s) d + loadPart η χ q (U₀ t) i n d)) I s := by
  have hv := velocity_slope h.slice.room.valid i n
  have hh := h.deriv hs i n d
  rw [Tracks.grad,show (1:ℂ) = velocity a i n by simp [velocity,hn'] ,
    differential_ray hv] at hh
  rw [show velocity a i n = 1 by simp [velocity,hn']] at hh
  have ht := hh.div_const (scale η q)
  rw [Growth.coeff,drift_nonzero h.slice.room.ep (h.lines hs) hn hn' hd] at ht
  simpa only [part,ite_eq_left hn,loadPart,Pi.smul_apply,smul_eq_mul] using ht

lemma tail_D (hs : s ∈ I) (hn : high q n) (hd : d ≤ bigDegree b η) (i : Channel) :
    let t := along z 1 s
    let f := fun y => tail q η (U₀ (along z 1 y)) i n
    HasDerivWithinAt (fun y => f y d)
      (Growth.principal a η χ X (bigDegree b η) t i n * f s d +
        (spaceTerm a η i n (f s) d + loadPart η χ q (U₀ t) i n d)) I s := by
  simp only [tail_at hn]
  exact h.nonzero_D hs hn.1 (high_ne hn) hd i

lemma carrier_D (hs : s ∈ I) (hd : d ≤ bigDegree b η) (i : Channel) (j : Side) :
    let t := along z 1 s
    let f := fun y => carriers η (U₀ (along z 1 y)) i j
    HasDerivWithinAt (fun y => f y d)
      (Growth.principal a η χ X (bigDegree b η) t i (lane i j) * f s d +
        (spaceTerm a η i (lane i j) (f s) d + loadPart η χ true (U₀ t) i (lane i j) d)) I s := by
  simp only [carriers_at]
  exact h.nonzero_D (q := true) (n := lane i j) hs (lane_odd i j)
    (by intro h₀; have := lane_abs i j; rw [h₀] at this; norm_num at this) hd i

end Route
end Scaled
end DelayedHopf
