module

public import HopfSolutions.Proof.MobilePiece

/-! The full translated polar neighborhood and diagonal, on both reflected triangles. -/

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
structure Core (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (p : Patch) (t : ℂ) (R σ r K : ℝ) : Prop where
  localData : ∀ w : ℂ, ‖w-t‖ ≤ σ → Piece a η χ W v X p w R r K
  side : p ≠ .outer
  slit : distance a η χ X t p ∈ Complex.slitPlane
  norm : ‖distance a η χ X t p‖ = r
  diag : ∀ x : ℝ, |x| ≤ R →
    Diag (reference a η χ (X+(x:Space)) (t+clock a η X x) p) (distance a η χ X t p)
  cost : ∀ i j, Disk R (K/Real.sqrt r)
    (fun x => reference a η χ (X+(x:Space)) (t+clock a η X x) p i j)
  lead : ∀ i j, Disk R (K/Real.sqrt r * weight η r)
    (fun x => model a η χ W v (X+(x:Space)) (t+clock a η X x) p i j -
      reference a η χ (X+(x:Space)) (t+clock a η X x) p i j)

lemma Core.flip (h : Core a η χ W v X .upper (conj t) R σ r K) :
    Core a η χ W v X .lower t R σ r K := by
  refine ⟨?_,by simp,?_,?_,?_,?_,?_⟩
  · intro w hw
    exact (h.localData (conj w) (by rwa [← map_sub,Complex.norm_conj])).flip
  · simpa [distance,Complex.mem_slitPlane_iff] using h.slit
  · rw [distance,Complex.norm_conj]; exact h.norm
  · intro x hx i j
    have he := congrArg conj (h.diag x hx i.other j)
    simpa only [distance,reference,pair,map_mul,map_div₀,map_neg,map_one,map_ofNat,map_add,
      clock_conj] using he
  · intro i j
    apply (h.cost i.other j).mirror.congr
    intro x _
    simp only [reference,map_add,clock_conj]
  intro i j
  apply (h.lead i.other j).mirror.congr
  intro x _
  simp only [model,reference,map_add,map_sub,clock_conj]

lemma core (hL : 0 < L) (hv : ∀ i j, ‖correctorVector a χ i j‖ ≤ L)
    (hN : 0 < N) (hc : Control a χ₀ N)
    (q : Tip a η χ χ₀ K R B C H δ θ r R₀ A W X (shiftedGap a η χ X t) t) :
    Core a η χ W (correctorVector a χ) X .upper t R (a.p/16*r) r (capacity a χ₀ K B C H L N) := by
  have hd := diagBound_pos a χ₀ q.inputs.cap
  have hs : diagBound a χ₀ K ≤ capacity a χ₀ K B C H L N :=
    (le_mul_of_one_le_right hd.le (by linarith : 1 ≤ 3+2*L)).trans (le_max_left ..)
  have h := upper_near (w := t) q (by
    have := q.sector.valid.p_pos
    have := q.sector.pos
    rw [sub_self,norm_zero]
    positivity)
  refine ⟨fun _ hw => upper_piece (upper_near q hw) hL hv hN hc,by simp,q.sector.slit,
    q.sector.norm,?_,fun i j => (h.leading i j).mono le_rfl
      (div_le_div_of_nonneg_right hs (Real.sqrt_nonneg _)),leading_bound h hL hv N⟩
  intro x hx i j
  rw [reference,← show offset a η χ X t x = shiftedGap a η χ (X+(x:Space)) (t+clock a η X x) from rfl,offset_eq]
  exact diag_pair a η χ _ j (q.inputs.nonzero hx j) q.sector.ne i

theorem core_family {g : ℝ} (ha : a.Valid) (hl : Lattice a g) (hc : 0 < χ₀) :
    ∃ κ K r₀ ε : ℝ, 0 < κ ∧ 0 < K ∧ 0 < r₀ ∧ 0 < ε ∧
      ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ →
        ∀ A, CarrierPair a η χ A → ∀ W, ContinuedFamily a η χ A W →
        ∀ X ∈ sublevel a η (3*g), ∀ t r,
          Cone a r (shiftedGap a η χ X t) → r ≤ r₀ → Real.sqrt (η/r) ≤ ε →
          Core a η χ W (correctorVector a χ) X .upper t κ (a.p/16*r) r K := by
  obtain ⟨R₀,K,hR,hK,h⟩ := inputs ha hl
  obtain ⟨B,C,H,δ,θ,r₀,ε,_,_,_,hr,he,hh⟩ := tip_family ha hK hc
  obtain ⟨L,hL,hv⟩ := corrector_bound a χ₀
  obtain ⟨N,hN,hn⟩ := residual_control a χ₀
  have hs := hR
  refine ⟨_,_,r₀,ε,hs,capacity_pos hK hL a χ₀ B C H N,hr,he,?_⟩
  filter_upwards [h,eta_small] with η hη h₀ χ hχ A hA W hW X hX t r ht hd hq
  exact core hL (hv χ hχ) hN hn (hh (hη X hX) hA hW h₀.1 hχ ht hd hq).self_of_nhds

end Mobile
end DelayedHopf
