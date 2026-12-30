module

public import HopfSolutions.Proof.TrackSlab

/-! A solution on the whole triangle which solves the original system wherever the continuation bound holds. -/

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

def Exact (a : Data) (x y t : ℝ) (b : Coeff) (G U : ℂ → Jet) :=
  EqOn U ((b.plain G).step a x U) (slab a x y t)

structure Built (a : Data) (x y D : ℝ) (b : Coeff) (G U : ℂ → Jet) : Prop where
  good : Good (triangle a x y) U
  short : ∀ z ∈ triangle a x y, Short b.m (U z)
  start : EqOn U G (wall a x y)
  exactOn : ∀ t, (∀ z ∈ slab a x y t, Weak (U z) D) → Exact a x y t b G U

lemma clipped_short (ha : a.Valid) (hu : (b.clipped G M).Solves a x y U)
    (hg : ∀ z ∈ wall a x y, Short b.m (G z)) (hz : z ∈ triangle a x y) :
    Short b.m (U z) := by
  intro i n d hd
  have hv := velocity_slope ha i n
  rw [hu.2 hz]
  simp only [Problem.step,out,Coeff.clipped,drive,loadTerm,Coeff.load,truncate,
    ite_eq_right (not_le_of_gt hd),hg _ (foot hv hz) i n d hd,mul_zero,
    intervalIntegral.integral_zero,add_zero]

lemma clipped_exact (ha : a.Valid) (hu : (b.clipped G M).Solves a x y U) (hp : 0 < M)
    (h : ∀ z ∈ slab a x y t, Bound (U z) M) : Exact a x y t b G U := by
  intro z hz
  rw [hu.2 hz.1]
  funext i n d
  dsimp only [Problem.step,Coeff.clipped,Coeff.plain,out]
  congr 1
  exact drive_congr (velocity_slope ha i n) hz
    (f := fun w => b.load w (cut M (U w)) i n d)
    (g := fun w => b.load w (U w) i n d)
    (fun w hw => by dsimp only; rw [cut_fix hp (h w hw)]) (b.heat i n)

lemma Size.recover (h : Size a x y b c K) (hp : 0 < M) (hD : 0 ≤ D)
    (hu : (b.clipped G M).Solves a x y U)
    (hg : ∀ z ∈ wall a x y, Bound (G z) A)
    (hw : ∀ z ∈ slab a x y t, Weak (U z) D) (hz : z ∈ slab a x y t) :
    Bound (U z) (A + amount K D b.m / c) := by
  rw [hu.2 hz.1]
  intro i n d
  have hv := velocity_slope h.valid i n
  exact fixed_decay hv hz (g := fun s => G s i n d)
    (f := fun s => b.load s (cut M (U s)) i n d)
    h.damp (h.re i n) (amount_pos h.pos hD _).le
    (fun w hh => h.weak_load hh.1 ((hw w hh).cut hp) i n d)
    (hg _ (foot hv hz.1) i n d)

theorem Size.construct (h : Size a x y b c K) (hg : Good (wall a x y) G)
    (hs : ∀ z ∈ wall a x y, Short b.m (G z)) (hD : 0 ≤ D) :
    ∃ U, Built a x y D b G U := by
  obtain ⟨A,hA,ha⟩ := hg.bounded
  let M := A + amount K D b.m / c
  have hp : 0 < M := add_pos_of_nonneg_of_pos hA (div_pos (amount_pos h.pos hD _) h.damp)
  obtain ⟨U,hu⟩ := h.solve hp hg
  exact ⟨U,hu.1,fun _ => clipped_short h.valid hu hs,fun _ hz => hu.entry hz,
    fun _ hw => clipped_exact h.valid hu hp (fun _ => h.recover hp hD hu ha hw)⟩

theorem Built.full (hu : Built a x y D b G U) (hr : 0 < r) (R : ℝ → ℝ)
    (hs : ∀ z ∈ triangle a x y, r ≤ R z.re)
    (hw : ∀ z ∈ triangle a x y, JetBound b.m (R z.re) (D*floorWeight r b.m) (U z)) :
    (b.plain G).Solves a x y U := by
  refine ⟨hu.good,?_⟩
  rw [← slab_full]
  apply hu.exactOn
  rw [slab_full]
  intro z hz
  simpa only [mul_div_cancel_right₀ D (floor_pos hr b.m).ne'] using weak_jet (hw z hz) hr (hs z hz)

end Tracks
end DelayedHopf
