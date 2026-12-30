module

public import HopfSolutions.Proof.TrackStability
public import HopfSolutions.Proof.ArcReflection

/-! Reflection of projected products, data, and the two rows. Both sign changes in the first derivative are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {a : Data} {x y s r k c L M C D : ℝ} {v q z : ℂ} {f g : ℂ → ℂ}
variable {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}
variable {P : Problem}
variable {η χ A E : ℝ} {X : Space} {F : Trace}
variable {b : Coeff} {K : ℝ}
variable {G H : ℂ → Jet} {t : ℝ}
variable {R W R' : ℂ → Jet} {δ J : ℝ}

def rev (u : Jet) : Jet := fun i n d => conj (u i.other (-n) d)
def reflect (U : ℂ → Jet) : ℂ → Jet := fun z => rev (U (conj z))

lemma rev_conv (p q : ℤ → ℂ) :
    conv (fun n => conj (p (-n))) (fun n => conj (q (-n))) =
      fun n => conj (conv p q (-n)) := by
  funext n
  rw [← Complex.star_def,← Pi.star_apply,← Arc.conj_conv,
    Wiener.conv_fiber,Wiener.conv_fiber,← (Arc.reflectFiber n).tsum_eq]
  rfl

lemma rev_cubic (u : Jet) : cubic (rev u) = rev (cubic u) := by
  funext i n d
  simp only [cubic,rev,map_sum]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  change conv (conv (fun n => conj (line u i.other j (-n)))
    (fun n => conj (line u i.other k (-n))))
    (fun n => conj (line u i.other.other (d-j-k) (-n))) n = _
  rw [rev_conv,rev_conv]; rfl

def entry (a : Data) (η : ℝ) (X : Space) (m : ℕ) (F : Trace) (z : ℂ) :=
  truncate m (initialJet a η F z X)

lemma entry_sym (a : Data) (η : ℝ) (X : Space) (m : ℕ) (F : Trace) :
    reflect (entry a η X m F) = entry a η X m F := by
  funext z i n d
  cases i <;> by_cases hd : d ≤ m <;>
    simp [reflect,rev,entry,truncate,initialJet,Channel.other,hd]

lemma velocity_conj (a : Data) (i n) : velocity a i n = conj (velocity a i.other (-n)) := by
  by_cases hn : n = 0
  · cases i <;> simp [hn,velocity,Channel.other,Channel.coeff,sub_eq_add_neg]
  simp [velocity,hn]

lemma coeff_conj (i : Channel) (t : ℂ) : conj (i.other.coeff t) = i.coeff t := by
  cases i <;> simp [Channel.other,Channel.coeff]

lemma heat_conj (a : Data) (η χ : ℝ) (X : Space) (m : ℕ) (i n) :
    (params a η χ X m).heat i n = conj ((params a η χ X m).heat i.other (-n)) := by
  simp [params,diffusion,coeff_conj]

lemma load_conj (a : Data) (η χ : ℝ) (X : Space) (m : ℕ) (z : ℂ) (u : Jet) :
    (params a η χ X m).load z (rev u) = rev ((params a η χ X m).load (conj z) u) := by
  funext i n d
  by_cases hd : d ≤ m
  · simp only [Coeff.load,params,Coeff.mix,Coeff.diag,diffusion,truncate,ite_eq_left hd,
      rev_cubic,rev,map_add,map_mul,map_div₀,map_sub,map_pow,map_neg,map_one,
      Complex.conj_ofReal,Complex.conj_ofNat,Complex.conj_I,Int.cast_neg,map_intCast,
      Complex.conj_natCast,coeff_conj,starRingEnd_self_apply,← velocity_conj,neg_eq_zero]
    by_cases hn : n = 0
    · subst n
      have h0 := velocity_conj a i 0
      rw [neg_zero] at h0
      simp [coeff_conj,← h0]
    simp [hn]
  simp [params,Coeff.load,rev,truncate,hd]

lemma along_conj (z v : ℂ) (x : ℝ) : along (conj z) (conj v) x = conj (along z v x) := by
  simp [along]

lemma out_conj (v q z : ℂ) (x : ℝ) (f g : ℂ → ℂ) :
    out x (conj v) (conj q) (fun w => conj (g (conj w))) (fun w => conj (f (conj w))) z =
      conj (out x v q g f (conj z)) := by
  have he (r : ℝ) : conj (along z (conj v) r) = along (conj z) v r := by
    rw [← along_conj,starRingEnd_self_apply]
  simp only [out,drive,loadTerm,kernel,Complex.conj_re,map_add,map_mul,← Complex.exp_conj,
    map_neg,Complex.conj_ofReal,he,← Arc.conj_integral]

end Tracks
end DelayedHopf
