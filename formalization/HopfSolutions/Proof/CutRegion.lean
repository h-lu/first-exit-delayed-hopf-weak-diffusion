module

public import HopfSolutions.Proof.EarlyEnvelope

/-! Invariant bounds on the early closed sector. The whole cutoff section is included. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Iteration


open Contour Cells
variable {a : Data} {η b e C r M : ℝ} {u : Trace} {β z : ℂ}

def gate (a : Data) (η : ℝ) := slow a η (cut a η)
def linearSize (a : Data) (C : ℝ) := 2*C*mix a
def size (a : Data) (C : ℝ) := linearSize a C+1
def error (a : Data) (C : ℝ) := nonlinCost a (size a C) C

lemma size_pos (a : Data) (hc : 0 < C) : 0 < size a C := by
  have := mix_pos a
  unfold size linearSize; positivity

lemma error_pos (a : Data) (hc : 0 < C) : 0 < error a C :=
  cost_pos a (size_pos a hc) hc

lemma gate_limit (a : Data) : Tendsto (gate a) (𝓝[>] (0:ℝ)) (𝓝 a.p) := by
  have ht : Tendsto (fun η => -cutDepth a*(η^2*(η*L η))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((eta_tendsto.pow 2).mul tendsto_eta_L).const_mul (-cutDepth a)
  have hh := (tendsto_s₀ a).add ht
  rw [add_zero] at hh
  exact hh.congr (fun η => by unfold gate slow cut; ring)

lemma gate_window (ha : a.Valid) : ∀ᶠ η in 𝓝[>] (0:ℝ), gate a η ∈ a.window :=
  (gate_limit a).eventually (Icc_mem_nhds (by linarith [ha.p_pos,ha.T_pos]) (by linarith))

lemma early (ha : a.Valid) {B : ℝ} (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), Early a η (slow a η B) (gate a η) C ∧
      error a C * η ≤ 1 := by
  obtain ⟨K,hK,h⟩ := budgets ha hB
  have ht : Tendsto (fun η => error a K*η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using eta_tendsto.const_mul (error a K)
  refine ⟨K,hK,?_⟩
  filter_upwards [eta_small,h,opening ha B,gate_window ha,Band.N_bound ha,
    small_scale ha (price_pos ha).le,ht.eventually (ge_mem_nhds (zero_lt_one' ℝ))]
    with η he hv hb hg hn hs hd
  have hη := he.1
  refine ⟨⟨⟨hη,he.2.1⟩,hK,hg.1,hn.2.1,hb.toApex,hv,fun z hz => ?_⟩,hd⟩
  apply (hs _ _ hb z hz ?_).trans (pow_le_pow_of_le_one hη.le he.2.1 (by decide))
  apply hz.1.trans
  unfold gate slow
  linarith only [mul_pos (pow_pos hη 3) hB]

lemma Early.linear (ha : a.Valid) (h : Early a η b e C) (hr : r ∈ Icc 0 (a.σ/2)) :
    Ball a η b e r (linearSize a C) (Initial.exactMode a η) := by
  intro z hz j
  apply (linear_bound ha h.small.1 h.apex h.start h.budget hz j).trans
  rw [linearSize,mul_assoc (2*C)]
  exact mul_le_mul_of_nonneg_left (packet_le ha h.small.1 h.site hr _ _ _)
    (mul_nonneg zero_le_two h.pos.le)

lemma Early.enclose (ha : a.Valid) (h : Early a η b e C) (hr : r ∈ Icc 0 (a.σ/2))
    (hu : Ball a η b e r (size a C) u) (hf : Regular (wedge a b e) u)
    (hβ : ‖β‖ ≤ 2) (hs : error a C * η ≤ 1) :
    Ball a η b e r (size a C) (picard a η β u) := by
  have hh := hu.correct ha h hr (size_pos a h.pos).le hf hβ
  intro z hz j
  apply (norm_add_le_of_le (h.linear ha hr z hz j) (hh _ hz j)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hs)
    (envelope_pos h.small.1 ..).le

end Iteration
end DelayedHopf
