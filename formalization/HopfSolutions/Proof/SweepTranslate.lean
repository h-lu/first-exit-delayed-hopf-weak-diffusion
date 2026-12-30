module

public import HopfSolutions.Proof.SweepBounds

/-! Translation of the characteristic propagator and restriction of an entrance section. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Passage Tracks Carrier Scaled Modal
open DelayedHopf.Growth hiding amp part
open Segment
open Spectral hiding second

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c ξ : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}

variable {n : ℤ}

open ZeroMode
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

open Completion
variable {D Y w₀ R₀ M₀ : ℝ} {q : Bool} {u₀ : Trajectory} {J₀ : DiskFlow.Pair}

variable {h₀ g₀ : ℝ}

lemma move_back (hz : z ∈ triangle a (x+s) (y+s)) : z-s ∈ triangle a x y := by
  simp only [triangle,mem_ofPred,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,
    Complex.ofReal_im,sub_zero] at hz ⊢
  refine ⟨by linarith [hz.1],by linarith [hz.2.1],?_⟩
  rw [show y-(z.re-s) = y+s-z.re by ring]
  exact hz.2.2

lemma move_good (hs : Good (triangle a x y) U) (s : ℝ) :
    Good (triangle a (x+s) (y+s)) (fun z => U (z-s)) := by
  obtain ⟨T,hT,hb⟩ := hs.bounded
  exact ⟨fun i n d => (hs.cont i n d).comp (show ContinuousOn (fun z : ℂ => z-s) _ by
    fun_prop) (fun _ h => move_back h),T,hT,fun _ h => hb _ (move_back h)⟩

lemma move_section (he : Extension a η u₀ x Y w G) (hs : |s| ≤ w/2)
    (hy : a.p*(y-x) ≤ Y) : SectionOf a η u₀ (x+s) (a.p*((y+s)-(x+s))) G := by
  obtain ⟨hw,ha,hg⟩ := he
  have h {r : ℝ} (hr : |r-(x+s)| < w/2) : |r-x| < w := by
    rw [abs_lt] at hr ⊢
    rw [abs_le] at hs
    constructor <;> linarith
  rw [add_sub_add_right_eq_sub]
  exact ⟨w/2,half_pos hw,fun j => (ha j).mono fun _ hz =>
    ⟨h hz.1,hz.2.trans_le (add_le_add hy (half_le_self hw.le))⟩,fun _ ht => hg _ (h ht)⟩

lemma move_out (x s : ℝ) (v q z : ℂ) (g f : ℂ → ℂ) :
    out (x+s) v q g f (z+s) = out x v q (fun t => g (t+s)) (fun t => f (t+s)) z := by
  have hh (r : ℝ) : along (z+s) v (r+s) = along z v r + s := by
    simp only [along,Complex.add_re,Complex.ofReal_re,add_sub_add_right_eq_sub]
    ring
  simp only [out,Tracks.drive,Complex.add_re,Complex.ofReal_re,hh,
    ← intervalIntegral.integral_comp_add_right,loadTerm,Tracks.kernel,add_sub_add_right_eq_sub]


lemma move_load (he : delta a η X x = (s:ℂ)) (χ : ℝ) (m : ℕ) (t : ℂ) (u : Jet) :
    (params a η χ (X+(x:Space)) m).load (t+s) u = (param a η χ X x m).load t u := by
  funext i n d
  rw [← he]
  simp only [Coeff.load,truncate,Coeff.mix,diag_eq]
  simp only [param,params,Modulated.supply_real,Coeff.diag]
  rfl

lemma move_exact (he : delta a η X x = (s:ℂ))
    (hu : Exact a y r r (param a η χ X x m) (start a η X x m G) U) :
    Exact a (y+s) (r+s) (r+s) (params a η χ (X+(x:Space)) m)
      (entry a η (X+(x:Space)) m G) (fun z => U (z-s)) := by
  rw [Exact,slab_full] at hu ⊢
  intro z hz
  let w := z-(s:ℂ)
  have hw : w ∈ triangle a y r := move_back hz
  change U w = _
  rw [hu hw]
  funext i n d
  change _ = out _ _ _ _ _ z
  conv_rhs => arg 6; rw [show z = w+s by simp [w]]
  rw [move_out]
  simp only [Problem.step,Coeff.plain,add_sub_cancel_right,move_load he,start,he,
    Modulated.seed_real]
  rfl

end Sweep
end DelayedHopf
