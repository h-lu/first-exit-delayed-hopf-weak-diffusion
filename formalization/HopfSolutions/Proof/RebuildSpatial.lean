module

public import HopfSolutions.Proof.RebuildCubic

/-! Differentiation of the oscillatory physical series combined with the displacement polynomial. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rebuild

open Growth Tracks Passage Spectral Wiener Cells

variable {a : Data} {b : Setup} {η χ r R Z x y t s A B C D K : ℝ}
variable {m d k : ℕ} {i : Channel} {n j : ℤ} {X : Space} {P Q : ℕ → ℂ}
variable {p q : ℤ → ℂ} {u v : Jet} {J W : ℂ → Jet} {z w : ℂ}
variable {N₀ : ℤ} {F G H : ℕ → ℤ → ℂ}

def angle (N₀ : ℤ) (p : ℤ → ℂ) (n : ℤ) := Complex.I*((n:ℂ)*N₀)*p n

def spaceD (N₀ : ℤ) (F : ℕ → ℤ → ℂ) (d : ℕ) :=
  angle N₀ (F d) + ((d:ℂ)+1) • F (d+1)

def ShortRows (m : ℕ) (F : ℕ → ℤ → ℂ) := ∀ d, m < d → ∀ n, F d n = 0

lemma finite_next (hf : ShortRows m F) (N₀ : ℤ) : ShortRows m (spaceD N₀ F) := by
  intro d hd n
  simp [spaceD,angle,hf d hd,hf (d+1) (by omega)]

lemma phase_d (N₀ : ℤ) (X : Space) (Z : ℝ) (n : ℤ) :
    HasDerivAt (fun r => phase N₀ X r n)
      (phase N₀ X Z n * (Complex.I*((n:ℂ)*N₀))) Z := by
  simp only [phase,Band.wave_add]
  convert (character_deriv (n*N₀) Z).const_mul (fourier (n*N₀) X) using 1
  rw [Int.cast_mul]
  ring

lemma synth_d (hp : Summable p) (hs : Summable (angle N₀ p)) (X : Space) (Z : ℝ) :
    HasDerivAt (fun r => synth N₀ X r p) (synth N₀ X Z (angle N₀ p)) Z := by
  apply hasDerivAt_tsum (g := fun n r => phase N₀ X r n * p n)
    (g' := fun n r => phase N₀ X r n * angle N₀ p n) (y₀ := Z) hs.norm _ _
    (synth_sum hp N₀ X Z).summable Z
  · intro n r
    simpa only [angle,mul_assoc] using (phase_d N₀ X r n).mul_const (p n)
  intro n r; rw [norm_mul,phase_norm,one_mul]

lemma eval_vary {P Q : ℝ → ℕ → ℂ}
    (hp : ∀ d, HasDerivAt (fun r => P r d) (Q Z d) Z) (he : P Z (m+1) = 0) :
    HasDerivAt (fun r => eval m r (P r))
      (eval m Z (Q Z)+eval m Z (gradient (P Z))) Z := by
  have ht (d) := (hp d).mul ((hasDerivAt_id' Z).ofReal_comp.pow d)
  have hm (d) := (((hasDerivAt_id' Z).ofReal_comp.pow d).const_mul (P Z d))
  have hu := (eval_deriv he Z).unique
    (HasDerivAt.fun_sum (u := Finset.range (m+1)) (fun d _ => hm d))
  rw [hu,eval,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (u := Finset.range (m+1)) (fun d _ => ht d)

lemma synth_add (hp : Summable p) (hq : Summable q) (N₀ X Z) :
    synth N₀ X Z (p+q) = synth N₀ X Z p+synth N₀ X Z q := by
  refine (synth_sum (hp.add hq) ..).unique
    (((synth_sum hp N₀ X Z).add (synth_sum hq N₀ X Z)).congr_fun (fun n => ?_))
  rw [mul_add]

lemma synth_scale (c : ℂ) (p N₀ X Z) : synth N₀ X Z (c • p) = c*synth N₀ X Z p := by
  rw [synth,synth,← tsum_mul_left]
  exact tsum_congr fun n => by simp [mul_left_comm]

lemma value_d (hf : ∀ d, Summable (F d)) (hg : ∀ d, Summable (angle N₀ (F d)))
    (he : ShortRows m F) (X Z) :
    HasDerivAt (fun r => value m N₀ X r F) (value m N₀ X Z (spaceD N₀ F)) Z := by
  have hh : collapsed N₀ X Z F (m+1) = 0 := by
    simp [collapsed,synth,he (m+1) (by omega)]
  have ht := eval_vary (P := fun r => collapsed N₀ X r F)
    (Q := fun r d => synth N₀ X r (angle N₀ (F d)))
    (fun d => synth_d (hf d) (hg d) X Z) hh
  have hu : collapsed N₀ X Z (spaceD N₀ F) =
      (fun d => synth N₀ X Z (angle N₀ (F d))) + gradient (collapsed N₀ X Z F) := by
    funext d
    rw [collapsed,spaceD,synth_add (hg d) (show Summable (((d:ℂ)+1) • F (d+1)) from (hf (d+1)).mul_left _),synth_scale]
    rfl
  change HasDerivAt _ (eval m Z (collapsed N₀ X Z (spaceD N₀ F))) _
  rw [hu,eval_add]
  exact ht

end Rebuild
end DelayedHopf
