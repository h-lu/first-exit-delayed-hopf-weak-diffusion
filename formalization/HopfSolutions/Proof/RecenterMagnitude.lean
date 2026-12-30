module

public import HopfSolutions.Proof.RecenterIdentity
public import HopfSolutions.Proof.FastResponse

/-! Fixed-scale domination for interchanging the two derivatives on a characteristic. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Recenter

open Tracks Spectral Passage Growth Dependence
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

def driftCost (K r : ℝ) (n : ℤ) (d : ℕ) :=
  K * freq n ^ 2 * (1/r^d) + (K * (1/r^d) + K * freq n * (1/r^(d+1)) +
    K * (1/r^(d+2)) + K * (1/r^d) + K)

lemma drift_le {b₀ : Coeff} (hs : Size a x y b₀ k K) (hz : z ∈ triangle a x y)
    (hr : 0 < r) (hp : Fast.Budget b₀.m r 1 P) (hd : d ≤ b₀.m) (i n) :
    ‖drift b₀ z P i n d‖ ≤ driftCost K r n d := by
  have hc : ‖cubic P i n d‖ ≤ 1/r^d := by
    simpa only [one_pow,truncate,ite_eq_left hd] using
      (Fast.cut_control hr.le (cubic_est (hp.lines hr) hr hp.bound)).point hr i n d
  have hf : ‖if n = (0:ℤ) then b₀.feed i d else 0‖ ≤ K := by
    split
    · exact hs.feed _ _ hd
    simpa using hs.pos.le
  have hk := hs.pos
  have hn := freq_pos n
  simp only [drift,Coeff.load,truncate,ite_eq_left hd,Coeff.mix,driftCost]
  refine (norm_add_le ..).trans (add_le_add ?_ ((norm_add_le ..).trans (add_le_add ?_ hf)))
  · rw [norm_mul,norm_neg]
    exact mul_le_mul (hs.heat ..) (hp.point hr ..) (norm_nonneg _) (by positivity)
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans ?_) ?_)) ?_)
  · rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (hs.diag _ hz ..) (hp.point hr ..) (norm_nonneg _) hk.le)
      (mul_le_mul (hs.first _ _ _ hd) (hp.point hr ..) (norm_nonneg _) (by positivity))
  · rw [norm_mul]
    exact mul_le_mul (hs.second _ _ _ hd) (hp.point hr ..) (norm_nonneg _) hk.le
  rw [norm_mul]
  exact mul_le_mul (hs.cub ..) hc (norm_nonneg _) hk.le

end Recenter
end DelayedHopf
