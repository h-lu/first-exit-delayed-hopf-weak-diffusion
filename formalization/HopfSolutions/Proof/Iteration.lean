module

public import HopfSolutions.Proof.ScaleMix

/-! Successive approximations of the actual cubic equation in complex slow time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Iteration


open Contour Cells
variable {S : Set ℂ} {u v : Trace} {w : ℤ → ℝ} {a : Data}
  {K L M b η e : ℝ} {β : ℂ}

def Regular (S : Set ℂ) (u : Trace) := ∀ j, Approximable S (fun z => u z j)
def Bound (S : Set ℂ) (w : ℤ → ℝ) (M : ℝ) (u : Trace) :=
  ∀ z ∈ S, ∀ j, ‖u z j‖ ≤ M*w j
def refl (u : Trace) : Trace := fun z j => conj (u (conj z) (-j))
def multiply (u v : Trace) : Trace := fun z => conv (u z) (v z)
def response (a : Data) (η : ℝ) (β : ℂ) (u : Trace) : Trace :=
  fun z j => J a η j (Cells.forcing β u j) z / (eps η : ℂ)
def picard (a : Data) (η : ℝ) (β : ℂ) (u : Trace) : Trace :=
  fun z j => Initial.exactMode a η z j + response a η β u z j

lemma Regular.mono {T : Set ℂ} (h : Regular S u) (ht : T ⊆ S) : Regular T u :=
  fun j => (h j).mono ht

lemma Regular.refl (hu : Regular S u) (h : ∀ z ∈ S, conj z ∈ S) :
    Regular S (refl u) := fun j => (hu (-j)).reflect h

lemma Bound.refl (hu : Bound S w M u) (h : ∀ z ∈ S, conj z ∈ S) (hw : Cells.Cover w K) :
    Bound S w M (refl u) := by
  intro z hz j
  simpa only [Iteration.refl,Complex.norm_conj,hw.even] using hu (conj z) (h z hz) (-j)

lemma Bound.mul (hu : Bound S w M u) (hv : Bound S w L v)
    (hw : Cells.Cover w K) (hm : 0 ≤ M) (hl : 0 ≤ L) :
    Bound S w (M*L*K) (multiply u v) :=
  fun z hz j => hw.conv hm hl (hu z hz) (hv z hz) j

lemma Regular.mul (hu : Regular S u) (hv : Regular S v)
    (hs : IsCompact S) (hw : Cells.Cover w K) (hum : Bound S w M u) (hvm : Bound S w L v) :
    Regular S (multiply u v) := by
  intro j
  let f (p : Wiener.Fiber j) (z : ℂ) := u z p.val.1 * v z p.val.2
  have h : Approximable S (fun z => ∑' p, f p z) := by
    apply Approximable.tsum (((hw.fiber j).mul_left (M*L)).summable)
    · exact fun p => (hu _).mul (hv _) hs
    · intro p z hz
      unfold f
      rw [norm_mul,mul_mul_mul_comm M L]
      exact mul_le_mul (hum _ hz _) (hvm _ hz _) (norm_nonneg _)
        ((norm_nonneg _).trans (hum _ hz _))
  exact h.congr fun _ _ => (Wiener.conv_fiber ..).symm

lemma Regular.reaction (hu : Regular S u) (hs : IsCompact S) (hc : ∀ z ∈ S, conj z ∈ S)
    (hw : Cells.Cover w K) (hb : Bound S w M u) (hm : 0 ≤ M) (β : ℂ) (j : ℤ) :
    Approximable S (Cells.forcing β u j) := by
  have hv := hu.refl hc
  have hd := hb.refl hc hw
  have ht := hu.mul hv hs hw hb hd
  have hi := ht.mul hu hs hw (hb.mul hd hw hm hm) hb
  exact (Approximable.const β).mul (hi j) hs

lemma Regular.response (ha : a.Valid) (hb : Apex a b) (he : -a.T ≤ e)
    (hu : Regular (wedge a b e) u) (hw : Cells.Cover w K) (h : Bound (wedge a b e) w M u)
    (hm : 0 ≤ M) (η : ℝ) (β : ℂ) : Regular (wedge a b e) (response a η β u) := by
  intro j
  have hs := compact ha hb e
  have hf := hu.reaction hs (fun _ hz => wedge_reflect hz) hw h hm β j
  have ht := (J_approx ha hb he hf η j).mul (Approximable.const (eps η:ℂ)⁻¹) hs
  exact ht.congr fun _ _ => (div_eq_mul_inv ..).symm

lemma Regular.picard (ha : a.Valid) (hb : Apex a b) (he : -a.T ≤ e)
    (hu : Regular (wedge a b e) u) (hw : Cells.Cover w K) (h : Bound (wedge a b e) w M u)
    (hm : 0 ≤ M) (η : ℝ) (β : ℂ) : Regular (wedge a b e) (picard a η β u) :=
  fun j => (Approximable.of_entire (Initial.entire a η j)).add
    (hu.response ha hb he hw h hm η β j)

end Iteration
end DelayedHopf
