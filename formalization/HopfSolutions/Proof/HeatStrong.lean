module

public import HopfSolutions.Proof.HeatSmooth

/-! Regularity up to the traces and the physical equation wherever the cutoff is inactive. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Heat


open Wiener

def SpaceDeriv (u v : Profile) : Prop :=
  ∀ x : ℝ, HasDerivAt (fun y : ℝ => u y) (v x) x

structure Strong (a : Data) (η : ℝ) (b : ℂ) (K : ℝ) (u w : Trajectory) : Prop where
  cont : ContinuousOn u a.window
  grad_cont : ContinuousOn w a.window
  start : u (-a.T) = 0
  grad_start : w (-a.T) = 0
  pde : ∀ s ∈ Ioo (-a.T) (a.p+1), ‖u s‖ ≤ K →
    ∃ v d z : Profile, HasDerivAt u v s ∧ HasDerivAt w d s ∧
      SpaceDeriv (u s) (w s) ∧ SpaceDeriv (w s) z ∧ SpaceDeriv v d ∧
      ∀ x : ℝ, (eps η:ℂ) * v x = ((s:ℂ)-Complex.I) * u s x +
        eps η * (a.R - Complex.I*a.D) * z x +
        b * (‖u s x‖ ^ 2:ℝ) * u s x + (η:ℂ)^2 * forcing a x

variable {a : Data} {ha : a.Valid} {η K : ℝ} {b : ℂ} {u w : Trajectory}

lemma Sol.strong (hη : 0 < η) (hK : 0 < K) (hu : Sol a η (cut ha η b K) u) :
    ∃ w, Strong a η b K u w := by
  let F := cut ha η b K ∘ u
  let f := mode a η F
  let g := dt a η F
  let w : Trajectory := fun s => synth (grad (f s))
  have hc : Continuous F := hu.data_cont hK
  have hf : Regular a F 1 := regular_cut ha η b hK (hu.regular hη hK 1)
  have hm : Major a f (1+2) := gain ha hη hf
  have hd : Major a g 1 := dt_major ha hη hf
  have hw : ContinuousOn w a.window :=
    hm.grad.tsum_cont (fun j s _ => (dt_grad hc a η j s).continuousAt.continuousWithinAt)
  refine ⟨w,hu.1.continuousOn,hw,?_,?_,?_⟩
  · rw [hu.2 ha.start_mem]
    simp [apply,synth]
  · simp [w,f,grad,synth]
  intro s hs hsK
  have hi := mem_Icc_of_Ioo hs
  have eq : u s = synth (f s) := hu.2 hi
  have hd1 := synth_dt (hm.mono (show 1 ≤ 1+2 by decide)) hd
    (fun j t => deriv_mode hc a η t j) hs
  have hd2 := synth_dt (hm.grad.mono (Nat.zero_le _)) hd.grad (dt_grad hc a η) hs
  refine ⟨synth (g s),synth (grad (g s)),synth (grad (grad (f s))),
    hd1.congr_of_eventuallyEq (hu.2.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2)),hd2,
    ?_,?_,?_,?_⟩
  · rw [eq]
    exact synth_derive (hm.summable hi) (hm.grad.summable hi)
  · exact synth_derive (hm.grad.summable hi) (hm.grad.grad.summable hi)
  · exact synth_derive (hd.summable hi) (hd.grad.summable hi)
  intro x
  have hp := physical_rhs ha hη (F := F) (Major.mono hf (Nat.zero_le _)) hi x
  have he : apply a η F s = u s := eq.symm
  rw [he] at hp
  refine hp.trans ?_
  have hr : F s = reaction ha η b (u s) := by simp only [F,Function.comp_apply,cut,clip_id hK hsK]
  rw [hr]
  change _ + (eps η:ℂ)*((eps η:ℂ)⁻¹ *
    (b*((‖u s x‖^2:ℝ) • u s x)+(η:ℂ)^2*forcing a x)) = _
  rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (eps_pos hη).ne'),Complex.real_smul,
    ← mul_assoc b,← add_assoc]

lemma Strong.physical (hs : Strong a η b K u w)
    (h : ∀ s ∈ a.window, ‖u s‖ ≤ K) : Physical a η b u := by
  refine ⟨hs.cont,hs.start,fun s ht => ?_⟩
  obtain ⟨v,d,z,hv,_,hw,hz,_,he⟩ := hs.pde s ht (h _ (mem_Icc_of_Ioo ht))
  let U := fun x : ℝ => u s x
  have e : deriv U = fun x : ℝ => w s x := funext fun x => (hw x).deriv
  have ee : deriv (deriv U) = fun x : ℝ => z x := by rw [e]; exact funext fun x => (hz x).deriv
  have hc : ContDiff ℝ 2 U := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun x => (hw x).differentiableAt,by simp,?_⟩
    rw [contDiff_one_iff_deriv,ee,e]
    exact ⟨fun x => (hz x).differentiableAt,z.continuous.comp (AddCircle.continuous_mk' _)⟩
  refine ⟨hc,v,hv,fun x => ?_⟩
  have h2 : iteratedDeriv 2 U = fun y : ℝ => z y := by
    rw [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,ee]
  unfold U at h2
  rw [h2]
  exact he x


lemma extend (ha : a.Valid) (hc : ContinuousOn u a.window) :
    ∃ U : Trajectory, Continuous U ∧ EqOn U u a.window := by
  refine ⟨fun t => u (projIcc _ _ ha.start_mem.2 t),hc.domRestrict.comp continuous_projIcc,?_⟩
  intro t ht
  dsimp only
  rw [projIcc_of_mem _ ht]

lemma of_mild (ha : a.Valid) (hη : 0 < η) (hK : 0 < K)
    (hu : Mild a η b u) (hb : ∀ s ∈ a.window, ‖u s‖ ≤ K) :
    ∃ U, Sol a η (cut ha η b K) U ∧ EqOn U u a.window := by
  obtain ⟨U,hc,he⟩ := extend ha hu.1
  obtain ⟨_,hl⟩ := cut_lip ha η b hK
  refine ⟨U,⟨hc,?_⟩,he⟩
  intro s hs
  apply synth_recover _ (mode_summable ha hη (hl.continuous.comp hc) hs)
  ext1 j
  rw [he hs,(hu.2.2 s hs j).2,mode]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hs.1] at hr
  have hr' : r ∈ a.window := Icc_subset_Icc_right hs.2 hr
  dsimp only [drive,Function.comp_apply,cut]
  rw [he hr',clip_id hK (hb _ hr'),reaction_coeff,mul_div_assoc']
  push_cast
  rfl

lemma unique (ha : a.Valid) (hη : 0 < η) (hu : Mild a η b u) (hv : Mild a η b w) :
    EqOn u w a.window := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.1
  have hk : 0 < max 1 (max M N) := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨U,hu',he⟩ := of_mild ha hη hk hu (fun s h =>
    (hM s h).trans ((le_max_left _ _).trans (le_max_right _ _)))
  obtain ⟨V,hv',hf⟩ := of_mild ha hη hk hv (fun s h =>
    (hN s h).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨_,_,h⟩ := cut_solve ha hη b hk
  exact (he.symm.trans (h U hu').symm).trans ((h V hv').trans hf)

lemma wellPosed (ha : a.Valid) (hη : 0 < η) (hp : Physical a η b u) :
    WellPosed a η b := by
  have hm := hp.toMild ha hη
  refine ⟨source_hasSum ha,fun v => ⟨?_,fun hv => hv.toMild ha hη⟩,u,hm,
    fun _ hv => unique ha hη hm hv⟩
  intro hv
  have he := unique ha hη hv hm
  refine ⟨hv.1,hv.2.1,fun s hs => ?_⟩
  obtain ⟨hc,g,hg,heq⟩ := hp.2.2 s hs
  rw [he (mem_Icc_of_Ioo hs)]
  exact ⟨hc,g,hg.congr_of_eventuallyEq (he.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2)),heq⟩

end Heat
end DelayedHopf
