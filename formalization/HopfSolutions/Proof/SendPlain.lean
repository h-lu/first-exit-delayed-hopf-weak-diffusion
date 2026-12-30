module

public import HopfSolutions.Proof.SendWeak

/-! Recover the damped integral equation on a single characteristic from the frozen integral. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

lemma undamp {v q : ℂ} {F₀ A₀ : ℂ → ℂ}
    (hv : Slope a v) (hz : z ∈ triangle a x y)
    (hf : ContinuousOn F₀ (triangle a x y))
    (hu : ContinuousOn A₀ (triangle a x y)) (g : ℂ → ℂ)
    (he : ∀ w ∈ triangle a x y, A₀ w = g (along w v x) +
      ∫ r in x..w.re, -q * A₀ (along w v r) + F₀ (along w v r)) :
    A₀ z = out x v q g F₀ z := by
  let w := along z v
  let G := fun r : ℝ => Complex.exp (q*r) * A₀ (w r)
  let H := fun r : ℝ => Complex.exp (q*r) * F₀ (w r)
  have hc : ContinuousOn G (Icc x z.re) := ContinuousOn.mul (by fun_prop) (on_ray hv hz hu)
  have hi : IntervalIntegrable H volume x z.re := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hz.1]
    exact ContinuousOn.mul (by fun_prop) (on_ray hv hz hf)
  have h₀ (s) (hs : s ∈ Icc x z.re) :
      A₀ (w s) = g (w x) + ∫ r in x..s, -q*A₀ (w r) + F₀ (w r) := by
    simpa only [w,hv.along_along,hv.re] using he _ (hv.back hz hs)
  have hd (s) (hs : s ∈ Ioo x z.re) : HasDerivAt G (H s) s := by
    have h₁ := Ioo_subset_Icc_self hs
    have h₂ := integral_deriv (((continuousOn_const (c := -q)).mul (on_ray hv hz hu)).add (on_ray hv hz hf))
      (x := x) (s := s) h₁
    have h₃ : HasDerivWithinAt (fun r => A₀ (w r)) (-q*A₀ (w s) + F₀ (w s)) (Icc x z.re) s :=
      (h₂.const_add (g (w x))).congr h₀ (h₀ s h₁)
    convert (((hasDerivAt_id' s).ofReal_comp.const_mul q).cexp).mul
      (h₃.hasDerivAt (Icc_mem_nhds hs.1 hs.2)) using 1
    simp only [H,Complex.ofReal_one]
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1 hc hd hi
  have hx : A₀ (w x) = g (w x) := by simpa using h₀ x (left_mem_Icc.mpr hz.1)
  have htop : w z.re = z := along_top ..
  dsimp only [G,H] at hh
  rw [hx,htop] at hh
  have ht := along_out hv x z.re q z F₀ g
  rw [along_top] at ht
  rw [ht, show (∫ r in x..z.re, Complex.exp (q*r) * F₀ (along z v r)) = _ from hh]
  rw [add_sub_cancel,← mul_assoc,← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero,one_mul]


lemma exact_transport {R₀ : ℝ → ℝ} (ha : a.Valid) (he : 0 < η)
    (hg : SectionOf a η u₀ x (a.p*(y-x)) G)
    (hu : TransportOn a b η χ X u₀ x y R₀ G' U)
    (hs : ∀ z ∈ triangle a x y, Short (bigDegree b η) (U z))
    (hw : WeakOn (triangle a x y) U K) :
    Exact a x y y (params a η χ X (bigDegree b η)) (entry a η X (bigDegree b η) G) U := by
  let m := bigDegree b η
  let P := params a η χ X m
  let E := entry a η X m G
  intro z hz
  funext i n d
  by_cases hd : d ≤ m
  · refine undamp (q := P.heat i n) (velocity_slope ha i n) hz.1
      (hw.load P i n d) (hw.cont i n d) (fun w => E w i n d) ?_
    intro w hw'
    have ht := ((hu.2.2.2 i n d hd).2 w hw').2
    dsimp only at ht ⊢
    rw [ht,show E _ = _ from entry_unique ha hu.1 hg hu.2.1 (foot (velocity_slope ha i n) hw') X m]
    congr 1
    · exact (ite_eq_left hd).symm
    apply intervalIntegral.integral_congr
    exact fun r _ => (plain_exact he hd χ X E _ _ i n).symm
  · rw [hs z hz.1 i n d (lt_of_not_ge hd)]
    simp only [Problem.step,out,Coeff.plain,Tracks.drive,Tracks.loadTerm,Coeff.load,entry,truncate,
      params,m,ite_eq_right hd,mul_zero,intervalIntegral.integral_zero,add_zero]

lemma improve {P₀ : Coeff} {T : ℂ → Jet} (h : Size a x y P₀ M K) (hd : 0 ≤ D)
    (hg : Good (wall a x y) T)
    (hw : WeakOn (triangle a x y) U D) (hu : Exact a x y y P₀ T U) :
    Good (slab a x y y) U := by
  obtain ⟨A,hA,ha⟩ := hg.bounded
  refine ⟨fun i n d => (hw.cont i n d).mono (slab_sub ..),
    A+amount K D P₀.m/M,add_nonneg hA (div_nonneg (amount_pos h.pos hd _).le h.damp.le),
    fun z hz => ?_⟩
  rw [hu hz]
  intro i n d
  have hv := velocity_slope h.valid i n
  exact fixed_decay hv hz (g := fun s => T s i n d)
    (f := fun s => P₀.load s (U s) i n d) h.damp (h.re i n) (amount_pos h.pos hd _).le
    (fun w hh => h.weak_load hh.1 (hw.bound w hh.1) i n d)
    (ha _ (foot hv hz.1) i n d)


theorem transport_unique {U' : ℂ → Jet}
    (h : Slice a b η χ χ₀ B X F G U V F.right)
    (hg : SectionOf a η u₀ F.left (a.p*(F.right-F.left)) G)
    (hu : TransportOn a b η χ X u₀ F.left F.right (F.rad b η) G' U') :
    EqOn U' U (triangle a F.left F.right) := by
  obtain ⟨D,hD,hj⟩ := hu.2.2.1
  have hp := mul_pos h.room.Rpos h.room.ep
  have hs (z) (hz : z ∈ triangle a F.left F.right) := short_iff.mpr (hj z hz).1
  have hw : WeakOn (triangle a F.left F.right) U'
      (D/floorWeight (b.Rstar*η) (bigDegree b η)) := by
    refine ⟨fun i n d => ?_, fun z hz => weak_jet (hj z hz) hp
      (rad_lower F h.room.Rpos h.room.ep h.room.spare hz.2.1)⟩
    by_cases hd : d ≤ bigDegree b η
    · exact (hu.2.2.2 i n d hd).1
    exact (continuousOn_const (c := (0:ℂ))).congr fun z hz => hs z hz i n d (lt_of_not_ge hd)
  have ht := exact_transport h.room.valid h.room.ep hg hu hs hw
  obtain ⟨_,_,hq⟩ := h.sol.size
  have hv := improve hq (div_nonneg hD.le (floor_pos hp _).le) h.sol.data.good hw ht
  have hc := h.solved.2.1.good
  rw [← slab_full]
  exact Tracks.unique (slab_back ..) hq hv hc (ht.law hv) (h.solved.1.law hc)

end Emission
end DelayedHopf
