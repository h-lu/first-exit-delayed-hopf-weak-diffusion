module

public import HopfSolutions.Proof.MobileAssemble

/-! One choice of center disk, time opening and bound works on the full near sublevel. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Mobile

open Branch Taylor Carrier DelayedHopf.Field
variable {a : Data} {η χ χ₀ r R K B C H θ δ ε R₀ : ℝ} {t z w e : ℂ}
variable {i : Channel} {j : Side} {Y X : Space} {A : Waves} {W : Space → Factors}
variable {u v h b D : Quad} {y : ℝ} {f g : ℝ → ℂ} {n m : ℕ}
variable {L N : ℝ} {U : ℝ → Quad}

variable {p : Patch} {κ ρ σ : ℝ}
open Passage Atlas Outer
variable {J M D₀ : ℝ} {b₀ : Setup} {F₀ : Frame}
def Available (a : Data) (h g χ₀ B ρ κ σ J K L : ℝ) :=
  ∀ b : Setup, b.h₀ = h → b.g₀ = g → L ≤ b.Kstar →
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ, |χ| ≤ χ₀ →
      ∀ A, CarrierPair a η χ A → ∀ W, ContinuedFamily a η χ A W →
        ∀ X, Shape a b η B (frame a b η χ X) →
          X ∈ sublevel a η b.g₀ → Shift (clock a η X) κ J ∧
            Sheets a η χ W (correctorVector a χ) X (frame a b η χ X) ρ κ σ K


theorem uniform_sheets {h g : ℝ} (hm : Margins a h g) (hc : 0 < χ₀) (B : ℝ) :
    ∃ ρ κ σ J K L : ℝ, Size a h ρ ∧ 0 < κ ∧ 0 < σ ∧ 0 < J ∧ 0 < K ∧ 0 < L ∧ Available a h g χ₀ B ρ κ σ J K L := by
  have ha := hm.valid
  obtain ⟨κ₁,K₁,r₀,ε,hκ₁,hK₁,hr,he,hu⟩ := core_family ha hm.lattice hc
  obtain ⟨ρ,hrp,hρ,hρ'⟩ := select ha hm.left hr
  let δ := min ρ g / 4
  have hd : 0 < δ := by have := hm.pos; unfold δ; positivity
  have h₀ : 4*δ ≤ g := by unfold δ; linarith [min_le_right ρ g]
  have h₁ : 4*δ ≤ ρ := by unfold δ; linarith [min_le_left ρ g]
  obtain ⟨R,C,D,hR,hC,hD,hb⟩ := boxes ha χ₀ (B+(2+a.Y/a.p)+3*a.Y/2) hd
  obtain ⟨R₀,N,hR₀,hN,hi⟩ := inputs ha hm.lattice
  obtain ⟨H,hH,hg⟩ := shift_bound a χ₀
  obtain ⟨L,hL,hv⟩ := corrector_bound a χ₀
  let κ' := min κ₁ (min R (min (R₀/2) ((C/4)/(N/(R₀/2)))))
  let κ := κ'/4
  let σ := min (C/4) (a.p/16)
  let J := max (C/4) ((C/4)/(κ'/4))
  let K := max K₁ (max (max D (price a χ₀ D)) (joinCost a χ₀ N H L ρ D (C/2)))
  have hk' : 0 < κ' := by unfold κ'; positivity
  have hk : 0 < κ := by unfold κ; positivity
  have hs : 0 < σ := by have := ha.p_pos; unfold σ; positivity
  have hj : 0 < J := by unfold J; positivity
  have hk₀ : κ ≤ κ' := by unfold κ; linarith
  have hk₁ : κ ≤ κ₁ := hk₀.trans (min_le_left ..)
  have hk₂ : κ ≤ R := hk₀.trans ((min_le_right ..).trans (min_le_left ..))
  have hk₃ : κ' ≤ R₀/2 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hk₄ : N/(R₀/2)*κ' ≤ C/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp
      ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have hK : 0 < K := lt_max_of_lt_left hK₁
  have ht : Tendsto (fun η : ℝ => η*H*(5-Real.log ρ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (eta_tendsto.mul_const H).mul_const (5-Real.log ρ)
  refine ⟨ρ,κ,σ,J,K,2/ε^2,hρ,hk,hs,hj,hK,by positivity,?_⟩
  intro b hbh hbg hbk
  subst h g
  filter_upwards [hu,hb,hi,shift_small a χ₀ hd,ht.eventually (ge_mem_nhds (by positivity : 0 < C/4))]
    with η hu' hb' hi' hf ht' χ hχ A hA W hW X hshape hnear
  have hx : X ∈ sublevel a η b.g₀ → X ∈ sublevel a η (3*b.g₀) :=
    fun h => Clock.sublevel_mono a η (by linarith [hm.pos] : b.g₀ ≤ 3*b.g₀) h
  have hi₀ := hi' X (hx hnear)
  have ht₀ := shifted_disk hi₀ hk₃ hk₄
  refine ⟨shift_of hk' (by positivity) ht₀,?_⟩
  apply gather hshape hρ hχ hs hC hD (hg χ hχ) (hv χ hχ) ht' _ _ hi₀
    (ht₀.mono hk₀ le_rfl) hk₂ (hk₀.trans (hk₃.trans (half_le_self hR₀.le)))
    (min_le_left ..) (min_le_right ..) ((le_max_left ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_right ..))
  · intro t ht hr
    exact hb' χ hχ A hA W hW X t (hshape.bounded ht)
      (outer_away hshape ht hd h₀ (hf χ hχ) (h₁.trans hr))
  intro t ht hp
  obtain ⟨hn,hh,hw⟩ := cone hshape hρ ht hp
  exact (hu' χ hχ A hA W hW X (hx hn) t _ hw (hh.trans hρ')
    (small_ratio hshape ht he hbk)).mono
      (mul_le_mul_of_nonneg_right (min_le_right ..) hw.pos.le) hshape.pos hw.pos hk₁ (le_max_left ..)

end Mobile
end DelayedHopf
