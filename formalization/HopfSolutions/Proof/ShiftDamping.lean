module

public import HopfSolutions.Proof.ShiftMode

/-! Absorbing linear transport with the high angular damping. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Shift

open Tracks Spectral Passage Growth Dependence Recenter
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

variable {Y Z : ℝ → Jet} {T : ℝ} {π₀ : Channel → ℤ → ℂ}

open Fast
variable {G₁ : Fast.System} {k₁ : ℕ}

def extraLoad (G₁ : Fast.System) (U : Jet) := G₁.react (cubic U) + G₁.feed

lemma mode_comparison {u : ℝ → ℕ → ℂ} (ht : t ∈ Icc 0 T)
    (h₀ : pnorm m r (u 0) ≤ B) (hc : ∀ d, ContinuousOn (fun s => u s d) (Icc 0 T))
    (hr : 0 < r) {g : ℝ → ℕ → ℂ} (z : ℂ)
    (hd : ∀ s ∈ Icc 0 T, ∀ d, d ≤ m → HasDerivWithinAt (fun x => u x d)
      (z*u s d + g s d) (Icc 0 T) s)
    (hl : ∀ s ∈ Icc 0 T, B < pnorm m r (u s) →
      z.re*pnorm m r (u s)+pnorm m r (g s) ≤ 0) :
    pnorm m r (u t) ≤ B := by
  have hi : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hv : ContinuousOn (fun s => pnorm m r (u s)) (Icc 0 t) :=
    pnorm_cont _ continuousOn_const fun d _ => (hc d).mono hi
  apply compare_le hv (g := fun _ => B) continuousOn_const h₀ ht.1 0
  intro s hs hp
  have hh := Ioc_subset_Icc_self hs
  exact ⟨_,_,fixed_support (u := u) (f := g s) (z := z) hr hh (fun d h =>
      (hd _ (hi hh) d h).mono hi),hasDerivWithinAt_const _ _ _,by
      simpa only [sub_zero,zero_mul] using hl s (hi hh) hp⟩

lemma dissipate (hk : 0 < K) (hD : 0 ≤ D) (hB : 0 ≤ B) (hw : 0 < A)
    (hg : r^2 ≤ K*x) (hc : 2*K*C ≤ r) (hr : 0 < r)
    (hz : (B+2*K*D)*(1/r^2)/A < y) (hf : A*s ≤ D) :
    -x*y + (C*r*y+s) ≤ 0 := by
  have hy : 0 ≤ y := le_trans (by positivity) hz.le
  rw [div_lt_iff₀ hw,mul_one_div,div_lt_iff₀ (sq_pos_of_pos hr)] at hz
  apply le_of_mul_le_mul_left _ (show 0 < 2*K*A by positivity)
  linarith only [mul_le_mul_of_nonneg_right hg (show 0 ≤ y*A by positivity),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ r*y*A by positivity),
    hz,hB,mul_le_mul_of_nonneg_left hf hk.le]

namespace Solution
variable (h : Solution G₁ m r T K C M H A P Y)
include h

lemma load_mode (hs : s ∈ Icc 0 T) (i n) :
    pnorm m r (G₁.load s (Y s) i n) ≤
      C*freq n*pnorm m r (Y s i n) + pnorm m r (extraLoad G₁ (Y s) i n) := by
  rw [Fast.System.load,add_assoc]
  exact (pnorm_add h.radius.le ..).trans (add_le_add
    (lin_mode h.radius (h.path.budget _ hs).cut (h.cost s hs i n)) le_rfl)

lemma high (ht : t ∈ Icc 0 T) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hw : 0 < L) (hg : 2 < freq n) (hc : 2*K*C ≤ freq n)
    (h₀ : L*pnorm m r (P i n) ≤ B*Cells.sqTail n)
    (hf : ∀ s ∈ Icc 0 T, L*pnorm m r (extraLoad G₁ (Y s) i n) ≤ D) :
    L*pnorm m r (Y t i n) ≤ (B+2*K*D)*Cells.sqTail n := by
  have hn : n ≠ 0 := by rintro rfl; norm_num [freq] at hg
  have hk := zero_lt_one.trans_le h.heat.one
  have he (d) (hd : d ≤ m) : Y 0 i n d = P i n d := by
    simpa only [start,datum,ite_eq_right hn] using (h.solves i n d hd).1
  rw [mul_comm L,← le_div_iff₀ hw]
  apply mode_comparison (u := fun s => Y s i n) (g := fun s => G₁.load s (Y s) i n)
    ht _ (h.path.cont i n) h.radius (-G₁.heat i n)
    (fun s hs d hd => (h.solves i n d hd).2 s hs)
  · intro s hs hp
    rw [Complex.neg_re]
    exact (add_le_add le_rfl (h.load_mode hs i n)).trans
      (dissipate hk hD hB hw (h.heat.gap i n hg) hc (freq_pos n) hp (hf s hs))
  have ha := pnorm_le h.radius.le (m := m) (P := Y 0 i n) (Q := P i n)
    (fun d hd => le_of_eq (congrArg norm (he d hd)))
  rw [le_div_iff₀ hw,mul_comm]
  exact ((mul_le_mul_of_nonneg_left ha hw.le).trans h₀).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Cells.sqTail_pos n).le)

end Solution

end Shift
end DelayedHopf
