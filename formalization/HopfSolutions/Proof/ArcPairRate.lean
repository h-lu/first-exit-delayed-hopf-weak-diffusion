module

public import HopfSolutions.Proof.ArcKernelTest

/-! Value and difference bounds for the double product, retaining its two separate moments. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w z : ℂ} {r t : ℝ}

def KTest.lin (L : KTest) := 0.0139 + L.a*0.08336
def KTest.rem (L : KTest) := 0.0292 + L.a*0.025

lemma KTest.slope (L : KTest) (hw : w ∈ zone) (i : Side) :
    ‖L.T (mul e (slope w i))‖ ≤ L.lin :=
  (L.on_e (slope_shape w i)).trans (add_le_add
    ((slope_P_bound hw i).trans (by norm_num))
    (mul_le_mul_of_nonneg_left ((slope_high_bound hw i).trans (by norm_num)) L.ha))

lemma KTest.shift (L : KTest) (hw : w ∈ zone) (i : Side) (hr : Small r)
    (ht : t ∈ Icc (0:ℝ) 1) :
    Rate r (fun z => L.T (mul e (delta (hat w) i (t*z))))
      (L.lin*t*r + L.rem*t^2*r^2) (L.lin*t + 2*L.rem*t^2*r) := by
  have h := hat_regular.ball hw
  have hs := hr.sub ht
  have hb := (h.low i _ hs).left_e (h.high i _ hs) L (fun z hz =>
    (h.shape i _ (hs.in_disk hz)).sub (start_shape w z i))
  have hl := (Rate.id _).smul ((Rate.constant _ _).mono (L.slope hw i) le_rfl) hs.1
  have hh := (hl.add hb).pre ht.1
  apply (hh.mono (a := L.lin*t*r + L.rem*t^2*r^2) (b := L.lin*t + 2*L.rem*t^2*r) ?_ ?_).congr
  · intro z _
    simp only [delta,residual,start,map_sub,map_add,map_smul]
    abel
  all_goals unfold rem; exact le_of_eq (by ring)

def prodHat (w : ℂ) (i j : Side) (z : ℂ) (t : ℝ) :=
  mul (hat w i (t*z)) (hat w j (((1-t:ℝ):ℂ)*z))

lemma prod_eq (w : ℂ) (i j : Side) (z : ℂ) (t : ℝ) :
    prodHat w i j z t - mul e e =
      mul e (delta (hat w) i (t*z)) + mul e (delta (hat w) j (((1-t:ℝ):ℂ)*z)) +
      mul (delta (hat w) i (t*z)) (delta (hat w) j (((1-t:ℝ):ℂ)*z)) := by
  simp only [prodHat,delta,map_sub,_root_.sub_apply]
  rw [mul_comm' (hat w i _) e]
  abel

def KTest.dev (L : KTest) (r t : ℝ) :=
  L.lin + (L.rem*r*(t^2+(1-t)^2)+L.k*0.152^2*r*(t*(1-t)))
def KTest.devD (L : KTest) (r t : ℝ) :=
  L.lin + (2*L.rem*r*(t^2+(1-t)^2)+2*L.k*0.152*0.206*r*(t*(1-t)))

lemma KTest.prod (L : KTest) (hw : w ∈ zone) (i j : Side)
    (hr : Small r) (ht : t ∈ Icc (0:ℝ) 1) :
    Rate r (fun z => L.T (prodHat w i j z t - mul e e)) (L.dev r t*r) (L.devD r t) := by
  have h := hat_regular.ball hw
  have hu := reflect_time ht
  have hp := (h.pre_delta hw i hr ht).kt (h.pre_delta hw j hr hu) L hr.1
    (fun z hz => (h.shape i _ (disk_shrink (hr.in_disk hz) ht)).sub shape_e)
  have hh := ((L.shift hw i hr ht).add (L.shift hw j hr hu)).add hp
  apply (hh.mono (a := L.dev r t*r) (b := L.devD r t) ?_ ?_).congr
  · intro z _
    rw [prod_eq,map_add,map_add]
  · exact le_of_eq (by unfold dev; ring)
  exact le_of_eq (by unfold devD; ring)

end Arc
end DelayedHopf
