module

public import HopfSolutions.Proof.Observables

/-! Change of units in the physical PDE, the Duhamel equation, and both extended first equality times. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


def Data.scale (a : Data) (r : ℝ) : Data := {a with μ := r * a.μ}

namespace Units
variable {a : Data} {η r : ℝ} {b c : ℂ} {u : Trajectory}

lemma valid (ha : a.Valid) (hr : 0 < r) : (a.scale r).Valid :=
  ⟨ha.1,ha.2.1,mul_pos hr ha.μ_pos,ha.2.2.2⟩

lemma inv_scale (a : Data) (hr : 0 < r) : (a.scale r).scale r⁻¹ = a := by
  simp [Data.scale,inv_mul_cancel_left₀ hr.ne']

lemma fhat_scale (a : Data) (r : ℝ) (j : ℤ) : fhat (a.scale r) j = r * fhat a j := by
  simp only [fhat,Data.scale]
  ring

lemma force_scale (a : Data) (r : ℝ) (X : Space) :
    forcing (a.scale r) X = r * forcing a X := by
  unfold forcing
  simp_rw [fhat_scale,Complex.ofReal_mul,mul_assoc,tsum_mul_left]

lemma coeff_scale (r : ℝ) (f : Profile) (j : ℤ) :
    fourierCoeff (r • f) j = r * fourierCoeff f j := by
  simp only [ContinuousMap.coe_smul,Pi.smul_def,Complex.real_smul]
  exact fourierCoeff.const_mul _ _ _

lemma cubic_scale (f : Profile) (r : ℝ) (j : ℤ) :
    fourierCoeff (fun X => (‖(r • f) X‖^2:ℝ) • (r • f) X) j =
      (r:ℂ)^3 * fourierCoeff (fun X => (‖f X‖^2:ℝ) • f X) j := by
  rw [← fourierCoeff.const_mul]
  congr 1
  ext1 X
  rw [ContinuousMap.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  simp only [Complex.real_smul]
  push_cast
  ring

lemma drive_scale (a : Data) (η : ℝ) (hbc : c * (r:ℂ)^2 = b) (u : Trajectory) (j : ℤ)
    (s : ℝ) : drive (a.scale r) η c (r • u) j s =
    fun t => (r:ℂ) * drive a η b u j s t := by
  ext1 t
  unfold drive
  rw [Pi.smul_apply,cubic_scale,fhat_scale]
  change kernel a η j s t * _ / _ = _
  push_cast
  rw [← hbc]
  ring

lemma scale_mild (hbc : c * (r:ℂ)^2 = b) (hu : Mild a η b u) :
    Mild (a.scale r) η c (r • u) := by
  refine ⟨hu.1.const_smul _,?_,?_⟩
  · change r • u (-a.T) = 0
    rw [hu.2.1,smul_zero]
  · intro s hs j
    obtain ⟨hi,he⟩ := hu.2.2 s hs j
    rw [drive_scale a η hbc,Pi.smul_apply,coeff_scale,he,intervalIntegral.integral_const_mul]
    exact ⟨hi.const_mul _,rfl⟩

lemma scale_physical (hbc : c * (r:ℂ)^2 = b) (hu : Physical a η b u) :
    Physical (a.scale r) η c (r • u) := by
  refine ⟨hu.1.const_smul _,?_,?_⟩
  · change r • u (-a.T) = 0
    rw [hu.2.1,smul_zero]
  intro s hs
  obtain ⟨h₂,v,hd,hp⟩ := hu.2.2 s hs
  refine ⟨h₂.const_smul r,r • v, hd.const_smul r,?_⟩
  intro x
  let f : ℝ → ℂ := fun x => u s x
  have h₂' : ContDiffAt ℝ ((2:ℕ) : WithTop ℕ∞) f x := h₂.contDiffAt
  change (eps η:ℂ) * (r • v x) =
    (s-Complex.I) * (r • f x) +
      eps η * (a.R - Complex.I * a.D) * iteratedDeriv 2 (r • f) x +
      c * (‖r • f x‖^2:ℝ) * (r • f x) + η^2 * forcing (a.scale r) x
  rw [iteratedDeriv_const_smul h₂' r,force_scale,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  simp only [Complex.real_smul]
  push_cast
  have h := hp x
  change (eps η:ℂ) * v x = (s-Complex.I) * f x +
    eps η * (a.R - Complex.I * a.D) * iteratedDeriv 2 f x +
    b * (‖f x‖^2:ℝ) * f x + η^2 * forcing a x at h
  push_cast at h
  rw [← hbc] at h
  linear_combination (r:ℂ) * h

lemma reverse (hr : 0 < r) (hbc : c * (r:ℂ)^2 = b) : b * ((r⁻¹ : ℝ):ℂ)^2 = c := by
  have : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [← hbc,Complex.ofReal_inv]
  field_simp

lemma physical_iff (hr : 0 < r) (hbc : c * (r:ℂ)^2 = b) :
    Physical a η b u ↔ Physical (a.scale r) η c (r • u) := by
  refine ⟨scale_physical hbc,fun h => ?_⟩
  have hs := scale_physical (reverse hr hbc) h
  rw [inv_scale a hr, inv_smul_smul₀ hr.ne'] at hs
  exact hs

lemma mild_iff (hr : 0 < r) (hbc : c * (r:ℂ)^2 = b) :
    Mild a η b u ↔ Mild (a.scale r) η c (r • u) := by
  refine ⟨scale_mild hbc,fun h => ?_⟩
  have hs := scale_mild (reverse hr hbc) h
  rw [inv_scale a hr, inv_smul_smul₀ hr.ne'] at hs
  exact hs

lemma scaled_observe (hr : 0 < r) (j : Observer) (u : Trajectory) (s : ℝ) :
    observe j (r • u) s = r * observe j u s := by
  have h : r • u s = (r:ℂ) • u s := by
    ext1 X
    exact Complex.real_smul
  rw [observe_eq,observe_eq,Pi.smul_apply,h,obs_scale,Complex.norm_real,Real.norm_of_nonneg hr.le]

lemma scaled_hit (hr : 0 < r) (j : Observer) (u : Trajectory) (ρ : ℝ) :
    hitTime j u ρ = hitTime j (r • u) (r * ρ) := by
  simp only [hitTime,hittingAfter_def,mem_singleton_iff,scaled_observe hr,mul_right_inj' hr.ne']

lemma beta_relation (hb : b.re < 0) :
    -beta (b.im/b.re) * (Real.sqrt (-b.re):ℂ)^2 = b := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (neg_nonneg.mpr hb.le)]
  apply Complex.ext
  · simp [beta]
  · simp [beta]
    field_simp [hb.ne]

end Units

theorem rescaling {a : Data} (ha : a.Valid) : Rescaling a := by
  intro b hb
  let r := Real.sqrt (-b.re)
  have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hb)
  have hc := Units.beta_relation hb
  refine ⟨hr,Units.valid ha hr,rfl,(Real.sqrt_div ha.p_pos.le _).symm,?_⟩
  intro η _ u
  exact ⟨Units.physical_iff hr hc,Units.mild_iff hr hc,Units.mild_iff hr (zero_mul _),
    fun j ρ _ => Units.scaled_hit hr j u ρ⟩

end DelayedHopf
