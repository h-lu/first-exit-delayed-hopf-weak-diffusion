module

public import HopfSolutions.Proof.ExactArithmetic

/-! Exact increments for 64 cells in the cubic time coordinate. The index counts down. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure.Cert

open EvenFlow


def tick (i : ℕ) : ℤ := S - 30720 * (i:ℤ) * i * i
def delta (i : ℕ) : ℤ := 15360 * (3*(i:ℤ)*i+3*i+1)
def d16 (i : ℕ) : ℤ := 1920 * (3*(i:ℤ)*i+3*i+1)
def mid (i : ℕ) : ℤ := tick i - delta i
def step (i : ℕ) : ℤ := 2*delta i
def df (i : ℕ) : ℤ := 2949120 * (2*(i:ℤ)+1)
def dg : ℤ := 377487360
def dg2 : ℤ := 188743680
def cell (i : ℕ) : Cell := ⟨lin (tick (i+1)),lin (tick i)⟩

lemma tick_eq (i : ℕ) : lin (tick i) = 1-((i:ℝ)/64)^3 := by
  unfold tick S lin; push_cast; ring

lemma start_tick : lin (tick 64) = 0 := by norm_num [tick_eq]
lemma end_tick : lin (tick 0) = 1 := by norm_num [tick_eq]

lemma tick_hi (i : ℕ) : lin (tick i) ≤ 1 := by
  rw [tick_eq]
  exact sub_le_self _ (by positivity)

lemma valid {i : ℕ} (hi : i < 64) : (cell i).Valid := by
  refine ⟨?_,?_,tick_hi i⟩
  · change 0 ≤ lin (tick (i+1))
    rw [tick_eq,sub_nonneg]
    apply pow_le_one₀ (by positivity)
    rw [div_le_one (by norm_num)]
    exact_mod_cast hi
  change lin (tick (i+1)) ≤ lin (tick i)
  rw [tick_eq,tick_eq]
  gcongr
  exact Nat.le_succ _

lemma rho_tick (i : ℕ) : rho (lin (tick i)) = (i:ℝ)/64 := by
  have he := rho_cube (tick_hi i)
  rw [tick_eq,sub_sub_cancel] at he
  rw [tick_eq]
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective he

lemma step_eq (i : ℕ) : lin (step i) = (cell i).width := by
  simp only [cell,Cell.width,tick_eq]
  unfold lin step delta
  push_cast; ring

lemma mid_eq (i : ℕ) : lin (mid i) = (cell i).mid := by
  simp only [cell,Cell.mid,mid,lin_sub,tick_eq]
  unfold lin delta
  push_cast; ring

lemma delta_eq (i : ℕ) : lin (delta i) = (cell i).gap := by
  rw [Cell.gap,← step_eq,step,lin_mul]
  push_cast; ring

lemma d16_eq (i : ℕ) : lin (d16 i) = (cell i).width/16 := by
  rw [← step_eq]
  unfold step d16 delta lin; push_cast; ring

lemma df_eq (i : ℕ) : lin (df i) = (cell i).df := by
  simp only [cell,Cell.df,rho_tick]
  unfold df lin; push_cast; ring

lemma dg_eq (i : ℕ) : lin dg = (cell i).dg := by
  simp only [cell,Cell.dg,rho_tick]
  unfold dg lin; push_cast; ring

lemma dg2_eq (i : ℕ) : lin dg2 = (cell i).dg/2 := by
  rw [← dg_eq]
  norm_num [dg,dg2,lin]

lemma tick_left (i : ℕ) : lin (tick (i+1)) = (cell i).l := rfl
lemma tick_right (i : ℕ) : lin (tick i) = (cell i).h := rfl

end Enclosure.Cert
end DelayedHopf
