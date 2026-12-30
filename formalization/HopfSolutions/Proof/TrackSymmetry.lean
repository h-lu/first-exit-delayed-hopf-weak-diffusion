module

public import HopfSolutions.Proof.TrackReflection
public import HopfSolutions.Proof.TrackVertical

/-! Uniqueness and the exact conjugation law, valid on every unmodified slab. -/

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

theorem unique (hs : Back a x y S) (h : Size a x y b c K) (hc : Good S U) (hv : Good S V)
    (h₁ : Law a x b S U G (forcing b U)) (h₂ : Law a x b S V G (forcing b V)) :
    EqOn U V S := by
  obtain ⟨A,hA,ha⟩ := hc.bounded
  obtain ⟨B,hB,hb⟩ := hv.bounded
  have hg : Growth S (U-V) (forcing b U-forcing b V) (factor K (max A B) b.m) 0 := by
    refine ⟨(factor_pos h.pos ..).le,le_rfl,fun z hz M hm i n d => ?_⟩
    exact (h.load_diff (hs.sub hz) ((ha z hz).mono (le_max_left A B))
      ((hb z hz).mono (le_max_right A B)) hm i n d).trans_eq (by ring)
  have ht := stability hs h (h₁.sub h.valid hs h₂) (A := 0) (fun z _ _ => by
    rw [Pi.sub_apply,sub_self]; exact zero_bound) hg le_rfl (hc.sub hv).bounded
  intro z hz
  funext i n d
  have hh := ht z hz i n d
  simpa [sub_eq_zero] using hh

lemma slab_mirror (hz : z ∈ slab a x y t) : conj z ∈ slab a x y t :=
  ⟨mirror hz.1,hz.2⟩

lemma Good.reflect_slab (hc : Good (slab a x y t) U) :
    Good (slab a x y t) (reflect U) := by
  obtain ⟨A,hA,ha⟩ := hc.bounded
  refine ⟨fun i n d => ?_,A,hA,fun z hz i n d => ?_⟩
  · exact Complex.continuous_conj.comp_continuousOn ((hc.cont i.other (-n) d).comp
      Complex.continuous_conj.continuousOn (fun _ => slab_mirror))
  simpa [reflect,rev,sqTail] using ha _ (slab_mirror hz) i.other (-n) d

lemma Exact.reflection (hu : Exact a x y t (params a η χ X m) (entry a η X m F) U) :
    Exact a x y t (params a η χ X m) (entry a η X m F) (reflect U) := by
  intro z hz
  let b := params a η χ X m
  let E := entry a η X m F
  have he (w : ℂ) (i n d) : E w i n d = conj (E (conj w) i.other (-n) d) :=
    congrFun (congrFun (congrFun (congrFun (entry_sym a η X m F).symm w) i) n) d
  funext i n d
  change conj (U (conj z) i.other (-n) d) =
    out x (velocity a i n) (b.heat i n) (fun w => E w i n d)
      (fun w => b.load w (reflect U w) i n d) z
  rw [show (fun w => E w i n d) = (fun w => conj (E (conj w) i.other (-n) d))
    from funext fun w => he w i n d]
  have hl (w : ℂ) : b.load w (reflect U w) i n d =
      conj (b.load (conj w) (U (conj w)) i.other (-n) d) := by
    unfold reflect b
    rw [load_conj]; rfl
  simp_rw [hl]
  rw [velocity_conj a i n,show b.heat i n = _ from heat_conj a η χ X m i n,
    hu (slab_mirror hz)]
  exact (out_conj (velocity a i.other (-n)) (b.heat i.other (-n)) z x
    (fun w => b.load w (U w) i.other (-n) d) (fun w => E w i.other (-n) d)).symm

lemma Exact.law (hu : Exact a x y t b G U) (hc : Good (slab a x y t) U) :
    Law a x b (slab a x y t) U G (forcing b U) :=
  ⟨b.load_cont hc,fun _ hz i n d => congrFun (congrFun (congrFun (hu hz) i) n) d⟩

theorem symmetry (h : Size a x y (params a η χ X m) c K)
    (hc : Good (slab a x y t) U) (hu : Exact a x y t (params a η χ X m) (entry a η X m F) U) :
    EqOn U (reflect U) (slab a x y t) :=
  unique (slab_back ..) h hc hc.reflect_slab (hu.law hc) (hu.reflection.law hc.reflect_slab)

end Tracks
end DelayedHopf
