module

public import HopfSolutions.Proof.SectionDifferential

/-! The physical Fourier equation throughout the analytic section, with the full cubic and source. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Section

open Contour Cells Late

variable {a : Data} {η B e χ h x Y w r K : ℝ} {F u : Trace} {t z : ℂ} {S : Set ℂ}

lemma J_D (a : Data) (η : ℝ) (j : ℤ) {f : ℂ → ℂ} (hf : Approximable S f)
    (hc : IsCompact S) (hs : Convex ℝ S) (hp : (-a.T:ℂ) ∈ S) (hz : S ∈ 𝓝 z) :
    HasDerivAt (J a η j f) ((z-zeta a η j)/eps η * J a η j f z + f z) z := by
  have hd := primitive_D (tiltIn_approx hc hf a η j) hs hp hz
  convert ((quad_D a η j z).cexp.mul hd) using 1
  · rfl
  rw [J,tiltIn,← mul_assoc (Complex.exp _) (Complex.exp _),← Complex.exp_add,add_neg_cancel,
    Complex.exp_zero]
  ring

open DiskFlow
variable {p : Wide.Params} {U : Pair}

def eqn (a : Data) (η χ : ℝ) (F : Trace) (t : ℂ) (j : ℤ) :=
  ((Initial.sectionTime a η t-zeta a η j)*F t j -
    beta χ * react F t j + (η:ℂ)^2*fhat a j) / η

lemma physical_D (q : Wide.Solution a η B e χ h p U u)
    (ht : t ∈ S) (ho : IsOpen S) (hs : S ⊆ region a η B e) (j : ℤ) :
    HasDerivAt (fun v => sectionTrace a η u v j)
      (eqn a η χ (sectionTrace a η u) t j) t := by
  let z := Initial.sectionTime a η t
  let Δ := slab a η B e
  have hb := q.roof.toApex
  have hc := compact q.ha hb (slow a η e)
  have ha := wedge_start q.ha hb (show -a.T ≤ slow a η e from
    q.past.start.trans ((slow_iff a q.he).mpr (le_trans (hs ht).1 (hs ht).2.1)))
  have hz : Δ ∈ 𝓝 z := by
    have hh : time a η z ∈ S := by unfold z; rwa [time_section a q.he]
    apply mem_of_superset ((show Continuous (time a η) by unfold time; fun_prop).continuousAt.preimage_mem_nhds (ho.mem_nhds hh))
    intro w hw
    simpa only [section_time _ q.he] using q.in_region (hs (show time a η w ∈ S from hw))
  have hr := q.reg.reaction hc (fun _ => wedge_reflect) q.fixed_weight
    (q.bounded q.toInvariant) q.upper (-beta χ) j
  have hd := (exact_D a η j z).add ((J_D a η j hr hc (wedge_convex ..) ha hz).div_const
    (eps η:ℂ))
  have he : (fun w => u w j) =ᶠ[𝓝 z]
      ((fun w => Initial.exactMode a η w j) + fun w => Iteration.response a η (-beta χ) u w j) :=
    Filter.eventually_of_mem hz fun _ hw => congrFun (q.fixed hw).symm j
  have hD := hd.congr_of_eventuallyEq he
  have hT : HasDerivAt (Initial.sectionTime a η) ((η:ℂ)^3) t := by
    unfold Initial.sectionTime
    simpa using! (((hasDerivAt_id' t).const_mul ((η:ℂ)^3)).const_add
      (s₀ a η:ℂ))
  have hR : react (sectionTrace a η u) t j = react u z j := by
    simp only [react,sectionTrace,Function.comp_apply,section_conj,z]
  convert hD.comp t hT using 1
  · rfl
  rw [eqn,hR,show sectionTrace a η u t j = u z j from rfl,he.eq_of_nhds]
  simp only [Pi.add_apply,Iteration.response,Cells.forcing,eps,Complex.ofReal_pow,z]
  have hp := Complex.ofReal_ne_zero.mpr q.he.ne'
  field_simp
  ring

end Section
end DelayedHopf
