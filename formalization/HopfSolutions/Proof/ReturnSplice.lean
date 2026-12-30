module

public import HopfSolutions.Proof.ReturnAnchor

/-! Single comparison from the moving sampling point to the vertex. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ReturnMap

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part
open ZeroMode ZeroMode.Estimates ZeroMode.Scalar

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}

lemma remove_power (hr : Range η r) (hp : 0 < ρ) (hd : ρ ≤ r) (hx : 0 ≤ x) :
    Link (1+1/power ρ) η (x*power r) x := by
  have ht := power_pos hp
  have hu := hr.ep
  have hw := power_pos hr.rp
  have hs : power ρ ≤ power r := Real.rpow_le_rpow hp.le hd (by norm_num)
  have hb : 1 ≤ 1+1/power ρ := le_add_of_nonneg_right (by positivity)
  refine ⟨by positivity,hu.le,by positivity,hx,?_,?_⟩
  · calc
      _ = 1/power ρ * (x*power ρ) := by field_simp
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left zero_le_one)
        ((mul_le_mul_of_nonneg_left hs hx).trans (le_add_of_nonneg_right hu.le))
        (by positivity) (by positivity)
  · exact (mul_le_of_le_one_right hx (power_cap hr)).trans
      ((le_add_of_nonneg_right hu.le).trans (le_mul_of_one_le_left (by positivity) hb))

def travel (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  chain (patchCost a b χ₀ ρ C K L H)
    (chain (1+1/power ρ) (exteriorK a b χ₀ ρ C K L H))

theorem splice (q : ZeroMode.Prepared h) (d : Anchor h x t) :
    Link (travel a b χ₀ ρ C K L H) (η*scale3 (F.dist a t))
      (moment0 h t) (raw0 h F.right) := by
  have hs := at_crossing h
  have hw := sub_le_sub_left (d.first.trans d.before) F.right
  have he := exterior_link q d.path hs (hw.trans h.slice.width)
    (fun _ hu => exterior_dist h hu)
  change Link _ _ (raw0 h (edge a F (crossing a F ρ))) (raw0 h (edge a F F.right)) at he
  rw [edge_end] at he
  have hb := remove_power (h.range d.flight.here.1) h.level.pos
    (exterior_dist h (left_mem_Icc.mpr hs)) he.left
  apply (d.inner q).join
  apply (hb.join he).loosen
  have hh := d.flight.route.triangle_at (show t.re ∈ Icc (x-ρ)
    (edge a F (crossing a F ρ)).re from ⟨d.after,d.before.trans_eq
      (edge_re h.valid F _).symm⟩)
  rw [edge_along h.valid,d.on_line] at hh
  exact le_mul_of_one_le_right h.ep.le (scale_ge (h.range hh).rp (h.range hh).cap)

end ReturnMap
end DelayedHopf
