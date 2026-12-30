module

public import HopfSolutions.Proof.FieldJet

/-! The diagonal reference and the exact comparison on both closed inner patches. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Field

open Branch Taylor Carrier

variable {a : Data} {η χ χ₀ r R K B C H θ δ ε R₀ : ℝ} {t z w e : ℂ}
variable {i : Channel} {j : Side} {Y X : Space} {A : Waves} {W : Space → Factors}
variable {u v h b D : Quad} {y : ℝ} {f g : ℝ → ℂ} {n m : ℕ}
variable {L N : ℝ} {U : ℝ → Quad}

variable {p : Patch}


def distance (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) (p : Patch) :=
  match p with
  | .upper => shiftedGap a η χ X t
  | .lower => conj (shiftedGap a η χ X (conj t))
  | .outer => 1

def reference (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) : Patch → Quad
  | .upper => diagonal a η χ X (shiftedGap a η χ X t)
  | .lower => fun i j => conj (diagonal a η χ X (shiftedGap a η χ X (conj t)) i.other j)
  | .outer => 1

lemma reference_D (ht : distance a η χ X t p ∈ Complex.slitPlane) (hp : p ≠ .outer) (i j) :
    let d := distance a η χ X t p
    HasDerivAt (fun s => reference a η χ X s p i j)
      (reference a η χ X t p i j*(i.coeff (beta χ)/2)/d) t := by
  cases p
  · exact False.elim (hp rfl)
  · exact leading_D ht i j
  · have hg : shiftedGap a η χ X (conj t) ∈ Complex.slitPlane := by
      simpa [distance,Complex.mem_slitPlane_iff] using ht
    have hd := (leading_D hg i.other j).conj_conj
    rw [starRingEnd_self_apply] at hd
    cases i <;> simpa only [Function.comp_def,reference,distance,Channel.other,Channel.coeff,
      map_div₀,map_mul,map_ofNat,starRingEnd_self_apply,id_eq] using hd

structure Interior (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (p : Patch) (t : ℂ) (R r K : ℝ) : Prop where
  localData : ∀ᶠ s in 𝓝 t, PatchData a η χ W v X p s R r K
  side : p ≠ .outer
  slit : distance a η χ X t p ∈ Complex.slitPlane
  norm : ‖distance a η χ X t p‖ = r
  diag : Diag (reference a η χ X t p) (distance a η χ X t p)
  cost : ∀ i j, ‖reference a η χ X t p i j‖ ≤ K/Real.sqrt r
  lead : ∀ i j, ‖model a η χ W v X t p i j - reference a η χ X t p i j‖ ≤
    K/Real.sqrt r*weight η r

lemma Interior.flip (h : Interior a η χ W v X .upper (conj t) R r K) :
    Interior a η χ W v X .lower t R r K := by
  refine ⟨?_,by simp,?_,?_,?_,?_,?_⟩
  · filter_upwards [(continuous_star.continuousAt (x := t)).tendsto.eventually h.localData] with w hw
    exact hw.flip
  · simpa [distance,Complex.mem_slitPlane_iff] using h.slit
  · rw [distance,Complex.norm_conj]; exact h.norm
  · intro i j
    have he := congrArg conj (h.diag i.other j)
    simpa only [distance,reference,pair,map_mul,map_div₀,map_neg,map_one,map_ofNat] using he
  · intro i j
    rw [reference,Complex.norm_conj]
    exact h.cost i.other j
  intro i j
  rw [model,reference,← map_sub,Complex.norm_conj]
  exact h.lead i.other j


lemma interior (hR : 0 < R) (hL : 0 < L) (hv : ∀ i j, ‖correctorVector a χ i j‖ ≤ L)
    (hN : 0 < N) (hc : Control a χ₀ N)
    (h : ∀ᶠ s in 𝓝 t, Tip a η χ χ₀ K R₀ B C H δ θ r R A W X (shiftedGap a η χ X t) s) :
    Interior a η χ W (correctorVector a χ) X .upper t R r (capacity a χ₀ K B C H L N) := by
  have q := h.self_of_nhds
  have hk := q.inputs.cap
  have hd := diagBound_pos a χ₀ hk
  have hr := q.sector.pos
  have hs : diagBound a χ₀ K ≤ capacity a χ₀ K B C H L N :=
    (le_mul_of_one_le_right hd.le (by linarith : 1 ≤ 3+2*L)).trans (le_max_left ..)
  have h₀ : |(0:ℝ)| ≤ R := by simpa using hR.le
  refine ⟨h.mono fun _ q => upper_patch q hL hv hN hc,by simp,q.sector.slit,q.sector.norm,?_,?_,?_⟩
  · intro i j
    have hn : Cwave a η j X ≠ 0 := by simpa using q.inputs.nonzero (h₀.trans q.span) j
    exact diag_pair a η χ X j hn q.sector.ne i
  · intro i j
    have hh := (q.leading i j).real_le h₀
    simp only [Branch.diag,gapShift,AddCircle.coe_zero,add_zero] at hh
    exact hh.trans (div_le_div_of_nonneg_right hs (Real.sqrt_nonneg _))
  intro i j
  have hh := (leading_bound q hL hv N i j).real_le h₀
  simp only [Branch.diag,gapShift,AddCircle.coe_zero,add_zero] at hh
  exact hh


theorem inner_family {g : ℝ} (ha : a.Valid) (hl : Lattice a g) (hc : 0 < χ₀) :
    ∃ κ K r₀ ε : ℝ, 0 < κ ∧ 0 < K ∧ 0 < r₀ ∧ 0 < ε ∧
      ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ →
        ∀ A, CarrierPair a η χ A → ∀ W, ContinuedFamily a η χ A W →
        ∀ X ∈ sublevel a η (3*g), ∀ t r,
          Cone a r (shiftedGap a η χ X t) → r ≤ r₀ → Real.sqrt (η/r) ≤ ε →
          Interior a η χ W (correctorVector a χ) X .upper t (κ*r) r K := by
  obtain ⟨R₀,K,hR,hK,h⟩ := inputs ha hl
  obtain ⟨B,C,H,δ,θ,r₀,ε,_,_,_,hr,he,hh⟩ := tip_family ha hK hc
  obtain ⟨L,hL,hv⟩ := corrector_bound a χ₀
  obtain ⟨N,hN,hn⟩ := residual_control a χ₀
  have hs := portion_pos ha hR hK
  refine ⟨_,_,r₀,ε,hs,capacity_pos hK hL a χ₀ B C H N,hr,he,?_⟩
  filter_upwards [h,eta_small] with η hη h₀ χ hχ A hA W hW X hX t r ht hd hq
  exact interior (mul_pos hs ht.pos) hL (hv χ hχ) hN hn (hh (hη X hX) hA hW h₀.1 hχ ht hd hq)

end Field
end DelayedHopf
