module

public import HopfSolutions.Proof.TrackConstruct

/-! Integral identities on backward invariant subsets, including differences and translations. -/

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

structure Back (a : Data) (x y : ℝ) (S : Set ℂ) : Prop where
  sub : S ⊆ triangle a x y
  stays : ∀ {z v r}, z ∈ S → Slope a v → r ∈ Icc x z.re → along z v r ∈ S

lemma slab_back (a : Data) (x y t : ℝ) : Back a x y (slab a x y t) :=
  ⟨slab_sub ..,fun hz hv => backward hv hz⟩

structure Law (a : Data) (x : ℝ) (b : Coeff) (S : Set ℂ) (U G R : ℂ → Jet) : Prop where
  cont : ∀ i n d, ContinuousOn (fun z => R z i n d) S
  eq : ∀ z ∈ S, ∀ i n d, U z i n d = out x (velocity a i n) (b.heat i n)
    (fun w => G w i n d) (fun w => R w i n d) z

lemma Law.mono {T : Set ℂ} (h : Law a x b S U G R) (hs : T ⊆ S) : Law a x b T U G R :=
  ⟨fun i n d => (h.cont i n d).mono hs,fun z hz => h.eq z (hs hz)⟩

lemma Back.integrable (hs : Back a x y S) (hz : z ∈ S) (hv : Slope a v)
    (hc : ContinuousOn f S) (q : ℂ) :
    IntervalIntegrable (loadTerm v q f z) volume x z.re := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (hs.sub hz).1]
  exact (show Continuous fun r => kernel q z.re r by unfold kernel; fun_prop).continuousOn.mul
    (hc.comp (by unfold along; fun_prop) (fun _ => hs.stays hz hv))

lemma Law.sub (ha : a.Valid) (hs : Back a x y S)
    (h : Law a x b S U G R) (h' : Law a x b S V H R') :
    Law a x b S (U-V) (G-H) (R-R') := by
  refine ⟨fun i n d => (h.cont i n d).sub (h'.cont i n d),fun z hz i n d => ?_⟩
  have hv := velocity_slope ha i n
  simp only [Pi.sub_apply,h.eq z hz,h'.eq z hz,out,drive]
  rw [add_sub_add_comm,← intervalIntegral.integral_sub
    (hs.integrable hz hv (h.cont i n d) _) (hs.integrable hz hv (h'.cont i n d) _)]
  simp only [loadTerm,mul_sub]

lemma Law.smul (h : Law a x b S U G R) (t : ℂ) :
    Law a x b S (t • U) (t • G) (t • R) := by
  refine ⟨fun i n d => continuousOn_const.mul (h.cont i n d),fun z hz i n d => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,h.eq z hz,out,drive,mul_add,← intervalIntegral.integral_const_mul]
  congr 1
  · ring
  apply intervalIntegral.integral_congr
  intro r _
  dsimp [loadTerm]; ring

def up (δ : ℝ) (z : ℂ) := z + Complex.I * δ
def overlap (S : Set ℂ) (δ : ℝ) := S ∩ up δ ⁻¹' S

@[simp] lemma up_re (δ : ℝ) (z : ℂ) : (up δ z).re = z.re := by simp [up]
@[simp] lemma up_im (δ : ℝ) (z : ℂ) : (up δ z).im = z.im + δ := by simp [up]
lemma up_along (δ : ℝ) (z v : ℂ) (x : ℝ) :
    along (up δ z) v x = up δ (along z v x) := by
  rw [along,up_re,along]
  unfold up; ring

lemma Back.overlap (h : Back a x y S) (δ : ℝ) : Back a x y (overlap S δ) := by
  refine ⟨fun _ hz => h.sub hz.1,fun {z v r} hz hv hr => ⟨h.stays hz.1 hv hr,?_⟩⟩
  change up δ (along z v r) ∈ S
  rw [← up_along]
  exact h.stays hz.2 hv (by rwa [up_re])

lemma Law.up (h : Law a x b S U G R) (δ : ℝ) :
    Law a x b (overlap S δ) (U ∘ Tracks.up δ) (G ∘ Tracks.up δ) (R ∘ Tracks.up δ) := by
  refine ⟨fun i n d => (h.cont i n d).comp
    (show ContinuousOn (Tracks.up δ) _ by unfold Tracks.up; fun_prop) (fun _ hz => hz.2),?_⟩
  intro z hz i n d
  simp only [Function.comp_apply,h.eq _ hz.2,out,drive,loadTerm,up_re,up_along]

end Tracks
end DelayedHopf
