module

public import HopfSolutions.Proof.GrowthSlice

/-! Uniform construction before continuation, with explicit dependence of the degree and radius restrictions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Growth

open Tracks Passage Spectral

variable {x y t s r a' b' c A B C D L M : ℝ} {I : Set ℝ} {f g ρ : ℝ → ℝ}
variable {u' : ℝ → ℂ} {z v w : ℂ} {m k d : ℕ} {i : Channel} {n : ℤ}
variable {P Q H : ℕ → ℂ} {U V : ℝ → ℕ → ℂ} {u₀ v₀ w₀ : Jet}
variable {a : Data} {b : Setup} {η χ χ₀ : ℝ} {X : Space} {F : Frame}
variable {S : Set ℂ} {J W : ℂ → Jet} {T : Finset ℤ} {p : ℤ → ℝ}
variable {H₀ Y R K : ℝ} {u : Trajectory} {G : Trace} {E : Waves} {P₀ : DiskFlow.Pair}
variable {w₁ H : ℝ}

def initialRoom (a : Data) (R : ℝ) := min R a.σ/32
def spatialRoom (a : Data) (R : ℝ) := initialRoom a R / 2 / (2:ℝ)^(5/4:ℝ)
lemma initialRoom_pos (ha : a.Valid) (hR : 0 < R) : 0 < initialRoom a R :=
  div_pos (lt_min hR ha.σ_pos) (by norm_num)
lemma spatialRoom_pos (ha : a.Valid) (hR : 0 < R) : 0 < spatialRoom a R :=
  div_pos (half_pos (initialRoom_pos ha hR)) (by positivity)

lemma entry_radius (ha : a.Valid) (hR : 0 < R) (h₁ : 0 < b.Rstar)
    (hk : b.κ ∈ Ioc 0 (spatialRoom a R)) (H : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ F, Shape a b η H F →
      F.rad b η F.left ∈ Ioc 0 (initialRoom a R) := by
  have hv := initialRoom_pos ha hR
  have ht : Tendsto (fun η : ℝ => b.Rstar*η*span a) (𝓝[>] 0) (𝓝 0) := by
    simpa using (eta_tendsto.const_mul b.Rstar).mul_const (span a)
  filter_upwards [ht.eventually (ge_mem_nhds (half_pos hv))] with η he F hs
  refine ⟨(mul_pos h₁ hs.pos).trans_le (rad_lower F h₁ hs.pos hk.1.le hs.ordered.le),?_⟩
  have hz := axis ha (left_mem_Icc.mpr hs.ordered.le)
  have hu := hs.radius_bound h₁ hk.1.le hz
  rw [Complex.ofReal_re] at hu
  have hd := Real.rpow_le_one (hs.dist_pos hz).le (dist_cap ..) (by norm_num : (0:ℝ) ≤ 5/4)
  have hκ := (le_div_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^(5/4:ℝ))).mp hk.2
  have hp := mul_le_of_le_one_right (mul_nonneg hk.1.le
    (show (0:ℝ) ≤ (2:ℝ)^(5/4:ℝ) by positivity)) hd
  linarith only [hu,he,hκ,hp]

lemma restricted_section (q : Section.Record a η χ F.left Y w₁ R K u E G P₀)
    (hy : a.p*(F.right-F.left) ≤ Y) :
    SectionOf a η u F.left (a.p*(F.right-F.left)) G := by
  obtain ⟨hp,ha,hv⟩ := q.extension
  exact ⟨w₁,hp,fun j => (ha j).mono fun _ hz =>
    ⟨hz.1,hz.2.trans_le (add_le_add hy le_rfl)⟩,hv⟩

theorem construct (ha : a.Valid) (hR : 0 < R) (hk : 0 < K)
    (hc : degreeFloor (reserve a χ₀ B) ≤ b.Cstar)
    (hr : radiusFloor a b.Cstar ≤ b.Rstar)
    (hκ : b.κ ∈ Ioc 0 (spatialRoom a R)) (H : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ →
      ∀ {F w₁ u E G P₀}, Shape a b η H F →
      Section.Record a η χ F.left (3*a.Y/2) w₁ R K u E G P₀ →
      ∀ X, ∃ J W, Construction a b η χ χ₀ B X F G J W ∧
        Starts a b η F J (4*(Real.sqrt η*K*momentSum R)) := by
  have hp := zero_lt_one.trans ((radiusFloor_gt ..).trans_le hr)
  filter_upwards [eta_small,Band.N_bound ha,Late.normal_range ha,
    eta_tendsto.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    time_small ha (H+(2+a.Y/a.p)+3*a.Y/2),entry_radius ha hR hp hκ H,
    wall_exponent ha hR hk (reserve a χ₀ B) χ₀] with η he hn ho ht ht' hE hW χ hχ
  intro F w₁ u E G P hs q X
  have hm : Room a b η := ⟨ha,⟨he.1,he.2.1⟩,hn.2.1,ho,(degreeFloor_gt _).trans_le hc,hr,hκ.1.le⟩
  have h₀ := q.data he.1 hR hk hs.height.le X (bigDegree b η)
  obtain ⟨J,W,hj⟩ := candidate ha he.1 hn.2.1 h₀ zero_le_one (mul_pos hp he.1)
  have hi := hE F hs
  refine ⟨J,W,⟨hm,ht,hχ,fun z hz => ht' z (hs.bounded hz),?_,?_,hj⟩,?_⟩
  · unfold span; linarith [hs.width.2]
  · exact fun z hz => hW b hc χ hχ q hj hs.height.le z hz _ ⟨hi.1.le,hi.2⟩
  intro z hz
  rw [hj.solution.start hz]
  apply entry_est q (Section.wall_strip q.extension.1 hs.height.le hz) he.1 hR hk hn.2.1
  refine ⟨hi.1.le,hi.2.trans ?_⟩
  unfold initialRoom
  linarith [min_le_left R a.σ]

end Growth
end DelayedHopf
