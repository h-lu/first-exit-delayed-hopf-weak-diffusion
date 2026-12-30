module

public import HopfSolutions.Proof.TrackSymmetry
public import HopfSolutions.Proof.TrackDefect

/-! The frozen characteristic integral and the real-axis reflection in the definitions of Proposition 4.1. -/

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

variable {p : Setup} {u₀ : Trajectory} {Y r₀ B : ℝ} {T : Frame}

theorem recovers (hr : 0 < r) {R : ℝ → ℝ}
    (hu : Built a x y (D/floorWeight r b.m) b G U)
    (hs : ∀ z ∈ slab a x y t, r ≤ R z.re)
    (hw : ∀ z ∈ slab a x y t, JetBound b.m (R z.re) D (U z)) :
    Exact a x y t b G U := hu.exactOn t fun z hz => weak_jet (hw z hz) hr (hs z hz)

lemma transport (ha : a.Valid) (he : 0 < η) (ho : x < y)
    (hf : SectionOf a η u₀ x (a.p*(y-x)) F)
    (hc : Good (triangle a x y) U) {R : ℝ → ℝ}
    (hb : ∃ B > (0:ℝ), ∀ z ∈ triangle a x y, JetBound (bigDegree p η) (R z.re) B (U z))
    (hu : Exact a x y y (params a η χ X (bigDegree p η)) (entry a η X (bigDegree p η) F) U) :
    TransportOn a p η χ X u₀ x y R F U := by
  let m := bigDegree p η
  let b := params a η χ X m
  let G := entry a η X m F
  have hv : (b.plain G).Solves a x y U :=
    ⟨hc,by simpa [Exact,slab_full] using hu⟩
  refine ⟨ho,hf,hb,fun i n d hd => ⟨hc.cont i n d,fun z hz => ?_⟩⟩
  let v := velocity a i n
  let w := along z v
  let f := fun r => v / (η:ℂ) * fastRhs a η χ X
    (s₀ a η+(η:ℂ)^3*w r) (U (w r)) i n d
  have hs : Slope a v := velocity_slope ha i n
  have hw : MapsTo w (Icc x z.re) (triangle a x y) := fun _ ht => hs.back hz ht
  have hd' (r : ℝ) (hr : r ∈ Icc x z.re) :
      HasDerivWithinAt (fun s => U (w s) i n d) (f r) (Icc x z.re) r := by
    have ht := hv.direction ha (b.load_cont hc i n d) hz hr
    rw [show f r = _ from (plain_exact (a := a) he hd χ X G (w r) (U (w r)) i n).symm]
    exact ht
  have hh : ContinuousOn f (Icc x z.re) := by
    have ht := (drift_cont b hc i n d).comp (show ContinuousOn w _ by unfold w along; fun_prop) hw
    exact ht.congr fun r _ => (plain_exact he hd χ X G (w r) (U (w r)) i n).symm
  have hi : IntervalIntegrable f volume x z.re :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hz.1])
  refine ⟨hi,?_⟩
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1
    ((hc.cont i n d).comp (show ContinuousOn w _ by unfold w along; fun_prop) hw)
    (fun r hr => (hd' r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)) hi
  have hz' : w z.re = z := along_top ..
  have he' : U (w x) i n d = initialJet a η F (w x) X i n d := by
    rw [hv.entry (foot hs hz)]
    exact ite_eq_left hd
  dsimp only [Function.comp_apply] at ht
  rw [hz',he'] at ht
  exact (eq_add_of_sub_eq' ht.symm)

lemma reflection_axis (h : Size a x y (params a η χ X m) c K)
    (hc : Good (triangle a x y) U) (hu : Exact a x y y (params a η χ X m) (entry a η X m F) U)
    (hr : r ∈ Icc x y) (n d) : U r .reflected n d = conj (U r .direct (-n) d) := by
  have hh := symmetry h (hc.mono (slab_sub ..)) hu
  have he := hh (show (r:ℂ) ∈ slab a x y y from ⟨axis h.valid hr,hr.2⟩)
  have hv := congrFun (congrFun (congrFun he Channel.reflected) n) d
  simpa [reflect,rev,Channel.other] using hv

lemma small_defect (h : Size a T.left T.right (params a η χ X (bigDegree p η)) c K)
    (hu : Exact a T.left T.right T.right (params a η χ X (bigDegree p η))
      (entry a η X (bigDegree p η) F) U)
    (hv : Regular a T.left (params a η χ X (bigDegree p η))
      (triangle a T.left T.right) U V)
    (hh : ∀ z ∈ triangle a T.left T.right,
      JetBound (bigDegree p η) (T.rad p η z.re) (Real.exp (-B/η))
        (defect a (params a η χ X (bigDegree p η)) U V z)) :
    SmallDefect a p η B T U :=
  ⟨fun _ hr => reflection_axis h hv.good hu hr,fun _ hz => ⟨_,hv.deriv _ hz,hh _ hz⟩⟩

end Tracks
end DelayedHopf
