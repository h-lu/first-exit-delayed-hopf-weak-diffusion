module

public import HopfSolutions.Proof.RebuildBalance

/-! Evaluation of the projected equation and the three terms in the residual. -/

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
variable {c : Coeff} {χ₀ : ℝ} {T : Frame} {G₀ : Trace}

def Rows (F : ℕ → ℤ → ℂ) := ∀ d, Summable (F d)

lemma Rows.add (hf : Rows F) (hg : Rows G) : Rows (F+G) :=
  fun d => (hf d).add (hg d)

lemma Rows.smul (hf : Rows F) (z : ℂ) : Rows (z • F) :=
  fun d => (hf d).mul_left z

lemma split_balance (hl : Lines u) (hm : moments 2 (line u .direct)) (hv : Lines v)
    (a : Data) (m η χ X s Z) :
    let V := value m (N a η) X Z
    V (physical a η χ X s u v) =
      (s-Complex.I)*V (line u .direct) +
      eps η*(a.R-Complex.I*a.D)*V (spaceD (N a η) (spaceD (N a η) (line u .direct))) +
      (-beta χ)*V (line (cubic u) .direct) + (η:ℂ)^2*eval m Z (sourceTaylor a X) +
      η*V (line v .direct) := by
  have h₁ := Rows.smul (F := line u .direct) (hl .direct) ((s:ℂ)-Complex.I)
  have h₂ := Rows.smul ((hm.next (N a η)).next (N a η)).sum
    ((eps η:ℂ)*(a.R-Complex.I*a.D))
  have h₃ := Rows.smul (F := line (cubic u) .direct) (cube_lines hl .direct) (-beta χ)
  have h₄ := Rows.smul (central_lines a X) ((η:ℂ)^2)
  have h₅ := Rows.smul (F := line v .direct) (hv .direct) (η:ℂ)
  dsimp only [physical]
  rw [value_add (((h₁.add h₂).add h₃).add h₄) h₅,value_add ((h₁.add h₂).add h₃) h₄,
    value_add (h₁.add h₂) h₃,value_add h₁ h₂]
  simp only [value_smul,value_central]


def cost (a : Data) (χ₀ : ℝ) := 4*(1+χ₀) + a.μ * Initial.mass a.σ

lemma residual (ha : a.Valid) (he : η ∈ Ioc 0 1) (hc : |χ| ≤ χ₀)
    (hu : JetBound m r 1 u) (hm : moments 2 (line u .direct)) (hv : JetBound m r A v)
    (hx : ∀ n d, u .reflected n d = conj (u .direct (-n) d))
    (hr : 0 < r) (hz : |Z| ≤ r/2) (hZ : |Z| ≤ a.σ/4) (s : ℝ) (X : Space) :
    let V := value m (N a η) X Z
    let U := V (line u .direct)
    ‖V (physical a η χ X s u v) - (
      (s-Complex.I)*U +
      eps η*(a.R-Complex.I*a.D)*V (spaceD (N a η) (spaceD (N a η) (line u .direct))) -
      beta χ*(‖U‖^2:ℝ)*U + (η:ℂ)^2*DelayedHopf.forcing a (X+(Z:Space)))‖ ≤
      cost a χ₀*(1/2)^m + η*A := by
  have hl := jet_lines hu hr
  let V := value m (N a η) X Z
  let U := V (line u .direct)
  let err := V (line (cubic u) .direct) - (‖U‖^2:ℝ)*U
  let tail := eval m Z (sourceTaylor a X) - DelayedHopf.forcing a (X+(Z:Space))
  have hχ := (abs_nonneg χ).trans hc
  have h₁ : ‖(-beta χ)*err‖ ≤ 2*(1+χ₀)*(2*(1/2)^m) := by
    rw [norm_mul]
    exact mul_le_mul (Iteration.beta_range hc) (value_cubic hl hu hr hx hz _ _) (norm_nonneg _)
      (by positivity)
  have h₂ : ‖(η:ℂ)^2*tail‖ ≤ a.μ * Initial.mass a.σ * (1/2)^m := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ he.1.le he.2)).trans
      (force_tail ha hZ X m)
  have h₃ : ‖(η:ℂ)*V (line v .direct)‖ ≤ η*A := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he.1]
    exact mul_le_mul_of_nonneg_left (value_le (control hr.le hv _) hr (by linarith) _ _) he.1.le
  dsimp only
  rw [split_balance hl hm (jet_lines hv hr)]
  apply le_trans (b := ‖(-beta χ)*err + (η:ℂ)^2*tail + η*V (line v .direct)‖)
  · apply le_of_eq
    congr 1
    dsimp only [err,U,tail,V]
    ring
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add h₁ h₂)) h₃)
    |>.trans_eq (by unfold cost; ring)

end Rebuild
end DelayedHopf
