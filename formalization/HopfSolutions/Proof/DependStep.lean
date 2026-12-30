module

public import HopfSolutions.Proof.DependSolution
public import HopfSolutions.Proof.TrackConstruct

/-! Decay and contraction for the ordinary polynomial integral operator on bounded inputs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Dependence

open Tracks Cells Passage Metric
variable {a : Data} {b : Setup} {x y s t r k c L M C D A B K R T η χ : ℝ}
variable {z w ξ : ℂ} {i : Channel} {n : ℤ} {d m : ℕ} {u v : Jet} {S : Set ℂ}
variable {U V G : ℂ → Jet} {f g : ℂ → ℤ → ℂ}

variable {q : Coeff}

lemma step_decay (h : Size a x y q c K) (hd : 0 ≤ D)
    (hg : ∀ t ∈ wall a x y, Bound (G t) A)
    (hw : ∀ t ∈ triangle a x y, Weak (U t) D)
    (hz : z ∈ triangle a x y) :
    Bound ((q.plain G).step a x U z) (A+amount K D q.m/c) := by
  intro i n d
  have hv := velocity_slope h.valid i n
  exact fixed_decay hv (show z ∈ slab a x y y from ⟨hz,hz.2.1⟩)
    (g := fun s => G s i n d) (f := fun s => q.load s (U s) i n d)
    h.damp (h.re i n) (amount_pos h.pos hd _).le
    (fun w hh => h.weak_load hh.1 (hw w hh.1) i n d) (hg _ (foot hv hz) i n d)

lemma step_half (h : Size a x y q c K) (G : Path) (hu : Inside a x y A U)
    (hv : Inside a x y A V) (hd : 0 ≤ D)
    (he : Near a x y (rate c (Tracks.factor K A q.m)) D U V) :
    Near a x y (rate c (Tracks.factor K A q.m)) (D/2)
      ((q.plain G).step a x U) ((q.plain G).step a x V) := by
  intro z hz i n d
  have hs := velocity_slope h.valid i n
  have hn := sqTail_pos n
  simp only [Pi.sub_apply,Problem.step,Coeff.plain,out,add_sub_add_left_eq_sub]
  rw [drive_sub hs hz (q.load_cont hu.1 i n d) (q.load_cont hv.1 i n d),mul_right_comm (D/2)]
  apply drive_bound hs hz (by positivity)
  intro r hr
  have ha := hs.back hz hr
  have hh := h.load_diff ha (hu.2 _ ha) (hv.2 _ ha) (he _ ha) i n d
  rw [hs.re] at hh
  apply hh.trans
  have hb := budget h.damp (Tracks.factor K A q.m) n (h.re i n)
  linarith only [mul_le_mul_of_nonneg_right hb
    (show 0 ≤ D/2*sqTail n*pace x (rate c (Tracks.factor K A q.m)) r by
      have := pace_pos x (rate c (Tracks.factor K A q.m)) r; positivity)]

lemma load_size (h : Size a x y q c K) (hz : z ∈ triangle a x y) (hu : Bound u M) (i n d) :
    ‖q.load z u i n d‖ ≤ Tracks.factor K M q.m*freq n*M*sqTail n+K*sqTail n := by
  have hh := h.load_diff hz hu (zero_bound.mono hu.nn)
    (by simpa using hu : Bound (u-0) M) i n d
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hh (h.load_zero z i n d))

end Dependence
end DelayedHopf
