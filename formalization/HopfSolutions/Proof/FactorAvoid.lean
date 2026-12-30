module

public import HopfSolutions.Proof.FactorCurvature

/-! Choosing a real point separated from every root with a quantitative spacing. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Factor

open Metric

variable {a : Data} {b : Setup} {η χ χ₀ B K M A s t r R v u x y ε δ : ℝ}
variable {z w c : ℂ} {f g G : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {m n d : ℕ}
variable {e p : ℕ → ℝ} {U : ℕ → Trajectory} {u₀ : Trajectory}

lemma spaced (x : ℝ) (hs : 0 < s) (Z : Fin n → ℂ) (hn : n ≤ d) :
    ∃ y : ℝ, |y-x| ≤ 2*d*s ∧ ∀ i, s ≤ ‖(y:ℂ)-Z i‖ := by
  let Y := fun j : Fin (d+1) => x+2*(j.val:ℝ)*s
  have hh (j : Fin (d+1)) : |Y j-x| ≤ 2*d*s := by
    simp only [Y,add_sub_cancel_left,abs_of_nonneg (by positivity : 0 ≤ 2*(j.val:ℝ)*s)]
    gcongr
    exact Nat.le_of_lt_succ j.isLt
  by_contra! he
  have hf (j) := he (Y j) (hh j)
  choose f hf' using hf
  have hsep {i j : Fin (d+1)} (hij : i < j) : f i ≠ f j := by
    intro heq
    have h₁ := hf' i
    rw [heq] at h₁
    have h₂ := hf' j
    have ht := dist_triangle_right (Y j:ℂ) (Y i:ℂ) (Z (f j))
    rw [Clock.dist_real,dist_eq_norm,dist_eq_norm] at ht
    have hw : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have hm := mul_le_mul_of_nonneg_right hw hs.le
    unfold Y at *
    linarith [le_abs_self (x+2*(j.val:ℝ)*s-(x+2*(i.val:ℝ)*s))]
  have hinj : Function.Injective f := by
    intro i j heq
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (hsep h heq)
    · exact h
    exact False.elim (hsep h heq.symm)
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin,Fintype.card_fin] at hc
  omega

lemma product_floor {Z : Fin n → ℂ} (hn : n ≤ d) (hs : 0 < s) (hs' : s ≤ 1)
    (hz : ∀ i, s ≤ ‖z-Z i‖) : s^d ≤ ‖∏ i, (z-Z i)‖ := by
  rw [norm_prod]
  refine (pow_le_pow_of_le_one hs.le hs' hn).trans ?_
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hs.le) (fun i _ => hz i)

lemma unit_bounds (hK : 0 < K) (h : w ≠ 0) (hu : ‖w‖ + ‖w‖⁻¹ + ‖z‖ ≤ K) :
    K⁻¹ ≤ ‖w‖ ∧ ‖w‖ ≤ K := by
  have hn := norm_pos_iff.mpr h
  have h₁ : ‖w‖⁻¹ ≤ K := by linarith [norm_nonneg z]
  exact ⟨(inv_le_comm₀ hK hn).mpr h₁,by linarith [inv_pos.mpr hn,norm_nonneg z]⟩


lemma large_value {D : ZeroDisk}
    (h : FactorDisk a b η χ u₀ d K D) (hK : 0 < K) (hx : |x-D.x| < D.R)
    (hs : 0 < s) (hs' : s ≤ 1) (hr : 2*d*s ≤ D.R) :
    ∃ y : ℝ, |y-x| ≤ 2*d*s ∧ K⁻¹*s^d ≤ ‖readout a b η χ u₀ y‖ := by
  obtain ⟨hd,_,f,G,_,_,ha,hf⟩ := h
  obtain ⟨y,hy,hz⟩ := spaced x hs D.Z hd
  have hm : |y-D.x| < 2*D.R := by linarith [abs_sub_le y x D.x]
  have hm' : (y:ℂ) ∈ ball (D.x:ℂ) (2*D.R) := by rwa [mem_ball,Clock.dist_real]
  obtain ⟨he,hn,hb⟩ := hf y hm'
  refine ⟨y,hy,?_⟩
  rw [readout,← (ha y hm).2,he,norm_mul]
  exact mul_le_mul (unit_bounds hK hn hb).1 (product_floor hd hs hs' hz)
    (pow_pos hs d).le (norm_nonneg _)

lemma minimum (hm : IsLeast (times a η) (tStar a η)) :
    ∃ x ∈ Icc 0 (2*π), (x:Space) ∈ sublevel a η 0 ∧ gap a η x = 0 := by
  obtain ⟨X,hX⟩ := hm.1
  let y := AddCircle.equivIco (2*π) 0 X
  have ey : ((y.val):Space) = X := AddCircle.coe_equivIco
  have hy : y.val ∈ Icc 0 (2*π) := ⟨y.property.1,by simpa using y.property.2.le⟩
  refine ⟨y,hy,?_⟩
  rw [ey,Clock.sublevel_iff,gap,tx,hX,WithTop.untopD_coe]
  simp

end Factor
end DelayedHopf
