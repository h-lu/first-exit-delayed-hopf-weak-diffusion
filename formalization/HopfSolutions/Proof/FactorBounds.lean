module

public import HopfSolutions.Proof.FactorLog

/-! All pointwise and maximum bounds with a single order and two constants. -/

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

theorem bounds (q : Transfer.Choice a χ₀ B b)
    (hr : 0 < R) (hw : Extensions a b χ₀ R K) (hs : Smooth a b χ₀)
    {C : Covers} (ho : OrderWith a b δ d C) (hc : 0 < δ) (hδ : δ ≤ χ₀)
    (hl : a.p ∉ exceptional → Transfer.Lower a b δ) : SignalBounds a b δ d := by
  have ha := q.inner.margins.valid
  obtain ⟨M,hM,h⟩ := q.points
  obtain ⟨v,hv,hv'⟩ := floor_bound ha q.lattice ho
  obtain ⟨_,_,hmin⟩ := q.lattice.2.1
  let k := min v (min δ (Real.exp b.Kstar * δ))
  let U := Real.exp b.Kstar*M
  let V := max M (max U (logCost a d k U))
  have hk : 0 < k := lt_min hv (lt_min hc (by positivity))
  have h₁ : M ≤ V := le_max_left ..
  have h₂ : U ≤ V := le_max_of_le_right (le_max_left ..)
  have h₃ : logCost a d k U ≤ V := le_max_of_le_right (le_max_right ..)
  refine ⟨k,V,hk,hM.trans_le h₁,?_⟩
  filter_upwards [h,hv',hmin,maxima q hr hw hs,self_mem_nhdsWithin,
    eta_tendsto.eventually_lt_const hc,tendsto_L.eventually (eventually_ge_atTop 1)]
    with η hη hf hm hm' he he' hL χ hh u hu
  have he₀ : 0 < η := he
  have hp := hη _ (hh.trans hδ) _ hu
  have hq := hm' _ (hh.trans hδ) _ hu
  have hup (j) := max_upper ha he₀ hm.2.1 (hq j) (K := M)
    (fun X hx => ⟨(hp X hx).1,(hp X hx).2.1⟩)
  have hlo (hn : a.p ∉ exceptional) := hl hn η ⟨he,he'⟩ χ hh u hu
  have hlq (hn : a.p ∉ exceptional) (j) : k ≤ qStar a b η χ u j :=
    (min_le_of_right_le (min_le_right _ _)).trans (max_lower q.lattice.1 hm.2.1 (hq j) (hlo hn))
  have hmain : k*η^((d:ℝ)/2) ≤ qStar a b η χ u .mixed :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (hf _ hh _ hu (hq .mixed))
  obtain ⟨ha',hb',hc'⟩ := log_estimates ha he₀ hL hk hmain (hup .mixed)
  refine ⟨?_,hq .mixed,hmain,(hup .mixed).trans h₂,(neg_le_neg h₃).trans ha',
    hb'.trans (mul_le_mul_of_nonneg_right h₃ (by linarith)),fun hn =>
      ⟨(hc' (hlq hn .mixed)).trans h₃,hq .forced,hlq hn .forced,(hup .forced).trans h₂⟩⟩
  intro X hx
  obtain ⟨hu₁,hu₂,hu₃⟩ := hp X hx
  refine ⟨hu₁.trans h₁,hu₂.trans h₁,hu₃.trans (mul_le_mul_of_nonneg_right h₁
    (by positivity)),fun hn => ?_⟩
  exact le_min_iff.mp ((show k ≤ δ from min_le_of_right_le (min_le_left ..)).trans (hlo hn _ hx))


def Regular (a : Data) (b : Setup) (χ₀ : ℝ) : Prop :=
  Smooth a b χ₀ ∧ ∃ R K : ℝ, 0 < R ∧ 0 < K ∧ Extensions a b χ₀ R K

theorem consequence (q : Transfer.Choice a χ₀ B b) (law : ArcLaw) (hg : Regular a b χ₀) :
    ∃ (d : ℕ) (C : Covers), 0 < d ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),
      OrderWith a b δ d C ∧ SignalBounds a b δ d := by
  obtain ⟨hs,R,K,hr,hK,hw⟩ := hg
  obtain ⟨v,d,C,hv,hd,ho⟩ := order q law hr hK hw
  refine ⟨d,C,hd,?_⟩
  filter_upwards [q.lower law,eta_tendsto.eventually_le_const hv,
    eta_tendsto.eventually_le_const q.phase,self_mem_nhdsWithin] with δ hl hδ hc he
  have ho' := restrict ho hδ
  exact ⟨ho',bounds q hr hw hs ho' he hc hl⟩

end Factor
end DelayedHopf
