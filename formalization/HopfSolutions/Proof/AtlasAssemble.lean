module

public import HopfSolutions.Proof.AtlasCover

/-! Assembly with explicit radius, distance and smallness conditions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Atlas

open Passage Branch DelayedHopf.Field Taylor

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y : ℝ}
variable {t z w : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}

variable {D N J L : ℝ}
open Outer

lemma small_ratio (hs : Shape a b η B F₀) (ht : t ∈ triangle a F₀.left F₀.right)
    (he : 0 < ε) (hk : 2/ε^2 ≤ b.Kstar) :
    Real.sqrt (η/F₀.dist a t) ≤ ε := by
  rw [Real.sqrt_le_iff]
  refine ⟨he.le,(div_le_iff₀ (hs.dist_pos ht)).mpr ?_⟩
  have hb := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos he)).mp hk) hs.pos.le
  linarith only [hb,mul_le_mul_of_nonneg_left (hs.dist_lower ht) (sq_nonneg ε)]

lemma assemble (hs : Shape a b η B (frame a b η χ X)) (hρ : Size a b.h₀ ρ)
    (hc : |χ| ≤ χ₀) (hκ : 0 < κ) (hC : 0 < C) (hD : 0 < D)
    (hg : |gammaShift a χ| ≤ H) (hv : ∀ i j, ‖v i j‖ ≤ L)
    (hε : η*H*(5-Real.log ρ) ≤ C/2)
    (hbox : ∀ t ∈ triangle a (frame a b η χ X).left (frame a b η χ X).right,
      ρ ≤ (frame a b η χ X).dist a t → PairBox a η χ W X t R C D)
    (hin : ∀ t ∈ triangle a (frame a b η χ X).left (frame a b η χ X).right,
      Region a (frame a b η χ X) ρ t .upper →
      Interior a η χ W v X .upper t (κ*(frame a b η χ X).dist a t)
        ((frame a b η χ X).dist a t) K)
    (hi : X ∈ sublevel a η b.g₀ → Inputs a η X R₀ N)
    (h₁ : κ ≤ R) (h₂ : κ ≤ portion a R₀ N)
    (h₃ : max D (price a χ₀ D) ≤ K) (h₄ : joinCost a χ₀ N H L ρ D C ≤ K) :
    Cover a η χ W v X (frame a b η χ X) ρ κ K := by
  have he (z : ℂ) : κ*(frame a b η χ X).dist a z ≤ R :=
    (mul_le_of_le_one_right hκ.le (dist_cap ..)).trans h₁
  refine cover ?_ hin ?_
  · intro t ht hr
    filter_upwards [Metric.closedBall_mem_nhds t hC] with w hw
    rw [Metric.mem_closedBall,dist_eq_norm] at hw
    exact (outer_data hc hs.pos (hs.dist_pos ht) (dist_cap ..) hD (hbox t ht hr) hw v).mono
      hs.pos (hs.dist_pos ht) (he _) h₃
  intro t ht hr hu i j
  obtain ⟨hx,_,hp⟩ := cone hs hρ ht hu
  have hb := hbox t ht hr
  have hj := join_upper (hi hx) ⟨restrict_box hb.1 (he t),restrict_box hb.2 (he t)⟩ hp hs.pos
    hc hg hv hρ.pos hr (dist_cap ..) hC hε (mul_le_mul_of_nonneg_right h₂ (hs.dist_pos ht).le) i j
  exact hj.mono le_rfl (mul_le_mul_of_nonneg_right h₄ hs.pos.le)

def Applies (a : Data) (h g χ₀ B ρ κ K L : ℝ) :=
  ∀ b : Setup, b.h₀ = h → b.g₀ = g → L ≤ b.Kstar →
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ, |χ| ≤ χ₀ →
      ∀ A, CarrierPair a η χ A → ∀ W, ContinuedFamily a η χ A W →
        ∀ X, Shape a b η B (frame a b η χ X) →
          Cover a η χ W (correctorVector a χ) X (frame a b η χ X) ρ κ K


theorem uniform_cover {h g : ℝ} (hm : Margins a h g) (hc : 0 < χ₀) (B : ℝ) :
    ∃ ρ κ K L : ℝ, Size a h ρ ∧ 0 < κ ∧ 0 < K ∧ 0 < L ∧ Applies a h g χ₀ B ρ κ K L := by
  have ha := hm.valid
  obtain ⟨κ₁,K₁,r₀,ε,hκ₁,hK₁,hr,he,hu⟩ := inner_family ha hm.lattice hc
  obtain ⟨ρ,hrp,hρ,hρ'⟩ := select ha hm.left hr
  let δ := min ρ g / 4
  have hd : 0 < δ := by have := hm.pos; unfold δ; positivity
  have h₀ : 4*δ ≤ g := by unfold δ; linarith [min_le_right ρ g]
  have h₁ : 4*δ ≤ ρ := by unfold δ; linarith [min_le_left ρ g]
  obtain ⟨R,C,D,hR,hC,hD,hb⟩ := boxes ha χ₀ (B+(2+a.Y/a.p)+3*a.Y/2) hd
  obtain ⟨R₀,N,hR₀,hN,hi⟩ := inputs ha hm.lattice
  obtain ⟨H,hH,hg⟩ := shift_bound a χ₀
  obtain ⟨L,hL,hv⟩ := corrector_bound a χ₀
  let κ := min κ₁ (min R (portion a R₀ N))
  let K := max K₁ (max (max D (price a χ₀ D)) (joinCost a χ₀ N H L ρ D C))
  have hk : 0 < κ := lt_min hκ₁ (lt_min hR (portion_pos ha hR₀ hN))
  have hK : 0 < K := lt_max_of_lt_left hK₁
  have ht : Tendsto (fun η : ℝ => η*H*(5-Real.log ρ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (eta_tendsto.mul_const H).mul_const (5-Real.log ρ)
  refine ⟨ρ,κ,K,2/ε^2,hρ,hk,hK,by positivity,?_⟩
  intro b hbh hbg hbk
  subst h g
  filter_upwards [hu,hb,hi,shift_small a χ₀ hd,ht.eventually (ge_mem_nhds (half_pos hC))]
    with η hu' hb' hi' hf ht' χ hχ A hA W hW X hs
  have hx : X ∈ sublevel a η b.g₀ → X ∈ sublevel a η (3*b.g₀) :=
    fun h => Clock.sublevel_mono a η (by linarith [hm.pos] : b.g₀ ≤ 3*b.g₀) h
  apply assemble hs hρ hχ hk hC hD (hg χ hχ) (hv χ hχ) ht' _ _
    (fun hn => hi' X (hx hn)) ((min_le_right ..).trans (min_le_left ..))
    ((min_le_right ..).trans (min_le_right ..)) ((le_max_left ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_right ..))
  · intro t ht hr
    exact hb' χ hχ A hA W hW X t (hs.bounded ht)
      (outer_away hs ht hd h₀ (hf χ hχ) (h₁.trans hr))
  intro t ht hp
  obtain ⟨hn,hh,hw⟩ := cone hs hρ ht hp
  exact (hu' χ hχ A hA W hW X (hx hn) t _ hw (hh.trans hρ')
    (small_ratio hs ht he hbk)).mono hs.pos hw.pos
      (mul_le_mul_of_nonneg_right (min_le_left ..) hw.pos.le) (le_max_left ..)

end Atlas
end DelayedHopf
