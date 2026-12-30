module

public import HopfSolutions.Proof.StabilityDomain

/-! Exclusion of first contact, including contact on either moving endpoint. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Stability

open DampingEnergy LocalPDE Persist Picard
variable {a : Data} {η χ s t r R x y z v δ ε A B C D H K M P c q b m j T : ℝ}
variable {u : Trajectory} {X : Space}
variable {w w' V V' g h e k Z W ξ ζ ω β : ℂ}
variable {U U' Y Y' F F' G G' : ℝ → ℝ → ℂ} {f g₀ h₀ : ℝ → ℂ}

lemma Context.guard (p : (Context a η χ u x s A K D H B M)) (hT : T ∈ Ico (0:ℝ) (1/η)) : Guard a η χ u x s B M T := by
  have hc := (transport_pos p.ground.valid M).le
  have hd := domain_compact hc η x T
  have hv := p.value_cont (mem_Icc_of_Ico hT) (transportCost a M)
  let Q := (2*B+2)*√η
  have hb := p.constants.bp
  have he := Real.sqrt_pos.mpr p.ground.small.1
  have hQ : 0 < Q := by unfold Q; positivity
  have hw := hd.of_isClosed_subset
    (hd.isClosed.isClosed_le (continuousOn_const (c := Q)) hv) (fun _ h => h.1)
  intro t ht y hy
  by_contra! h
  obtain ⟨⟨t₁,y₁⟩,⟨⟨ht₁,hy₁⟩,h₁⟩,hm⟩ := hw.exists_isMinOn
    ⟨(t,y),⟨ht,hy⟩,h.le⟩ continuous_fst.continuousOn
  have hi : t₁ ∈ Icc (0:ℝ) T := ht₁
  have h₂ : t₁ ∈ Ico (0:ℝ) (1/η) := ⟨hi.1,hi.2.trans_lt hT.2⟩
  have hg : Guard a η χ u x s B M t₁ := by
    intro r hr w hw
    by_contra! h₃
    have hi' : r ∈ Icc (0:ℝ) T := ⟨hr.1,hr.2.trans hi.2⟩
    have hf : ContinuousOn (fun v => separation a η χ u s v w) (Icc 0 r) :=
      hv.comp (f := fun v => (v,w)) (by fun_prop) (fun _ h => domain_prior hc hi' hw h)
    obtain ⟨v,hv₁,hv₂⟩ := intermediate_value_Icc hr.1 hf
      (show Q ∈ Icc _ _ from ⟨by rw [separation_zero]; exact hQ.le,h₃.le⟩)
    have h₄ : t₁ ≤ v := hm (show (v,w) ∈ {b | b ∈ domain η (transportCost a M) x T ∧
      Q ≤ value a η χ u s b} from ⟨domain_prior hc hi' hw hv₁,hv₂.ge⟩)
    have hx : v = r := le_antisymm hv₁.2 (hr.2.trans h₄)
    exact h₃.ne' (hx ▸ hv₂)
  exact h₁.not_gt ((p.improve hg h₂ hy₁).trans_lt (by
    change (2*B+1)*√η < (2*B+2)*√η
    linarith only [he]))

end Stability
end DelayedHopf
