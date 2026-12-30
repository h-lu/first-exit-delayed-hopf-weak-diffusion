module

public import HopfSolutions.Proof.ScaledMass

/-! Exact insertion of zero and signed carrier harmonics with their full Taylor series. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Scaled

open Passage Tracks Growth Spectral Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}

variable {c : Channel → ℤ} {h : Channel → Field.Series} {k : ℤ}

def spike (c : Channel → ℤ) (h : Channel → Field.Series) : Jet :=
  fun i n => if n = c i then h i else 0

def tone (k : ℤ) (j : Side) (P : Field.Packet) : Jet :=
  spike (fun i => k*lane i j) (fun i => P i j)

def duo (k : ℤ) (P : Field.Packet) := tone k .plus P + tone k .minus P

lemma spike_lines (c : Channel → ℤ) (h : Channel → Field.Series) : Lines (spike c h) := by
  intro i d
  apply summable_of_ne_finset_zero (s := {c i})
  intro n hn
  simp only [Finset.mem_singleton] at hn
  simp [line,spike,hn]

lemma spike_bound (hb : 0 ≤ B) (hc : ∀ i, freq (c i) * pnorm m r (h i) ≤ B) :
    Mass m r (spike c h) B := by
  refine ⟨spike_lines _ _,fun i S => ?_⟩
  have hz (n) (hn : n ≠ c i) : spike c h i n = (0:Field.Series) := by simp [spike,hn]
  change ∑ n ∈ S, freq n * pnorm m r (spike c h i n) ≤ B
  by_cases hs : c i ∈ S
  · rw [Finset.sum_eq_single_of_mem (c i) hs (fun n _ hn => by rw [hz _ hn,pnorm_zero,mul_zero])]
    simpa [spike] using hc i
  rw [Finset.sum_eq_zero (fun n hn => by rw [hz _ (by rintro rfl; contradiction),pnorm_zero,mul_zero])]
  exact hb

lemma spike_mass (hr : 0 ≤ r) (hc : ∀ i, pnorm m r (h i) ≤ B) :
    Mass m r (spike 0 h) B := by
  apply spike_bound ((pnorm_nn hr _ _).trans (hc .direct))
  intro i
  simpa [freq] using hc i

lemma tone_lines (k : ℤ) (j : Side) (P : Field.Packet) : Lines (tone k j P) := spike_lines _ _

lemma duo_lines (k : ℤ) (P : Field.Packet) : Lines (duo k P) :=
  (tone_lines _ _ _).add (tone_lines _ _ _)

lemma tone_freq (k : ℤ) (i : Channel) (j : Side) : freq (k*lane i j) = freq k := by
  cases i <;> cases j <;> simp [lane,Side.sign,freq]

lemma Each.tone_mass (hp : Each m r P B) (hr : 0 ≤ r) (k : ℤ) (j : Side) :
    Mass m r (tone k j P) (freq k*B) := by
  apply spike_bound (mul_nonneg (freq_pos k).le (hp.nn hr))
  intro i
  rw [tone_freq]
  exact mul_le_mul_of_nonneg_left (hp i j) (freq_pos _).le

lemma Each.duo_mass (hp : Each m r P B) (hr : 0 ≤ r) (k : ℤ) :
    Mass m r (duo k P) (2*freq k*B) := by
  rw [mul_assoc,two_mul]
  exact (hp.tone_mass hr _ _).add (hp.tone_mass hr _ _) hr

lemma duo_at (hk : k ≠ 0) (P : Field.Packet) (i : Channel) (j : Side) :
    duo k P i (k*lane i j) = P i j := by
  cases i <;> cases j <;> simp [duo,tone,spike,lane,Side.sign] <;> intro <;> exfalso <;> omega

lemma duo_off (P : Field.Packet) (i : Channel) (hn : |n| ≠ |k|) :
    duo k P i n = 0 := by
  have hh (j : Side) : n ≠ k*lane i j := by
    intro h
    apply hn
    rw [h,abs_mul,lane_abs,mul_one]
  simp [duo,tone,spike,hh]

lemma duo_one (P : Field.Packet) (i : Channel) (n : ℤ) :
    duo 1 P i n = if |n| = 1 then P i (signAt i n) else 0 := by
  split
  next hn =>
    have he (j) := duo_at (by decide : (1:ℤ) ≠ 0) P i j
    rcases lane_cases hn i with h|h <;> rw [h,sign_lane] <;> simpa using he _
  next hn => exact duo_off _ _ (by simpa)

lemma duo_add (k : ℤ) (P Q : Field.Packet) : duo k (P+Q) = duo k P + duo k Q := by
  funext i n
  simp only [duo,tone,spike,Pi.add_apply]
  split_ifs <;> abel


lemma duo_sub (k : ℤ) (P Q : Field.Packet) : duo k (P-Q) = duo k P - duo k Q := by
  rw [eq_sub_iff_add_eq,← duo_add,sub_add_cancel]

lemma part_true (η : ℝ) (J : Jet) :
    part true η J = duo 1 (carriers η J) + tail true η J := by
  funext i n d
  rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,duo_one]
  by_cases hn : |n| = 1
  · have h : lane i (signAt i n) = n := by
      rcases lane_cases hn i with h|h <;> rw [h,sign_lane]
    have ho : Odd n := by rw [← h]; exact lane_odd _ _
    simp [hn,h,ho,carriers,part,tail,scale,accepts,high_odd]
  simp [part,tail,accepts,high_odd,hn]

lemma part_false (η : ℝ) (J : Jet) :
    part false η J = spike 0 (bottom η J) + tail false η J := by
  funext i n d
  by_cases hn : n = 0
  · subst n; simp [part,bottom,spike,tail,scale,accepts,high_even]
  simp [part,tail,accepts,high_even,spike,hn]

lemma odd_form (m : ℕ) (η : ℝ) (J : Jet) (P : Field.Packet) :
    oddDifference m η J P =
      truncate m (duo 1 (carriers η J-P) + tail true η J) := by
  rw [oddDifference,duo_sub,sub_add_eq_add_sub,← part_true]
  congr 1
  funext i n d
  simp only [Pi.sub_apply,duo_one,part,accepts,ite_true,scale]
  by_cases hn : |n| = 1
  · have hh : Odd n := by
      rcases lane_cases hn i with h|h <;> rw [h] <;> apply lane_odd
    simp [hh,hn]
  by_cases ho : Odd n <;> simp [ho,hn]

lemma Mass.trunc (h : Mass m r J B) (hr : 0 ≤ r) : JetBound m r (2*B) (truncate m J) := by
  apply from_finite hr (by intro i n d hd; simp [truncate,hd.not_ge])
  intro S
  have he (n : ℤ) : jetMass m r (truncate m J) n = jetMass m r J n := by
    unfold jetMass
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun d hd => ?_)
    simp only [truncate,ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hd))]
  simp only [he,jet_eq,Finset.sum_add_distrib,two_mul]
  exact add_le_add (h.bound .direct S) (h.bound .reflected S)

lemma odd_estimate (hr : 0 ≤ r) (hp : Each m r (carriers η J-P) B)
    (ht : Mass m r (tail true η J) C) :
    JetBound m r (2*(4*B+C)) (oddDifference m η J P) := by
  rw [odd_form]
  convert ((hp.duo_mass hr 1).add ht hr).trunc hr using 2
  norm_num [freq]

end Scaled
end DelayedHopf
