module

public import HopfSolutions.Proof.SweepHigh

/-! Third harmonics and projected carrier evolution under complex displacement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z ξ : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}
variable {U₀ V₀ : ℂ → Jet} {F : Frame} {G : Trace} {I : Set ℝ} {s u : ℝ} {c : ℂ}
variable {T D : ℝ → Jet} {L M A₀ : ℝ}
variable {P₀ Q₀ : ℂ → Field.Packet} {E : Field.Packet}

lemma Route.slaving (h : Route a b η χ χ₀ B X ξ F G U₀ V₀ u z 1 I)
    {Q₀ : ℂ → Field.Packet} (hd : ∀ s ∈ I, PacketD P₀ (Q₀ (along z 1 s)) (along z 1 s)) :
    HighLaw a η χ X ξ (bigDegree b η) z I true
      (fun s => truncate (bigDegree b η)
        (deviation a η χ (P₀ (along z 1 s)) (U₀ (along z 1 s))))
      (fun s => let t := along z 1 s
        slaveLoad a η χ X (bigDegree b η) (t+delta a η X ξ) (P₀ t) (Q₀ t) (U₀ t)) := by
  constructor
  · intro s _ i n hn
    funext d
    simp [truncate,deviation,tail,hn,slave_high hn]
  · intro s _ i n d hh
    simp [truncate,hh.not_ge]
  intro s hs i n hn d he
  have h₁ := h.tail_D hs hn he i
  have h₂ := ((hd s hs).slave a η χ i n).on_line d
  rw [one_mul] at h₂
  have hh := h₁.fun_sub h₂.hasDerivWithinAt
  rw [slave_split h.slice.room.ep hn he (h.short hs)] at hh
  simpa only [truncate,ite_eq_left he,deviation,Pi.sub_apply] using hh

def AlongStage (a : Data) (b : Setup) (η χ : ℝ) (e : ℂ) (F : Frame) (U₀ : ℂ → Jet)
    (z : ℂ) (I : Set ℝ) (κ K : ℝ) (P₀ Q₀ : ℂ → Field.Packet) : Prop :=
  ∀ s ∈ I, let t := along z 1 s
    Stage a b η χ (t+e) κ (F.rad b η s) (F.dist a t) K (P₀ t) (Q₀ t) (U₀ t) ∧
    PacketD P₀ (Q₀ t) t ∧
    Each (bigDegree b η) (F.rad b η s) (carriers η (U₀ t) - P₀ t)
      (provisional η (F.dist a t))

theorem Route.slaved (h : Route a b η χ χ₀ B X ξ F G U₀ V₀ u z 1 (Icc x y))
    (hh : Shape a b η H F) (hk : 2 ≤ b.Kstar) (hxy : x ≤ y)
    (hb : AlongStage a b η χ (delta a η X ξ) F U₀ z (Icc x y) κ K P₀ Q₀)
    (hm : 0 ≤ M) (hx : Mass (bigDegree b η) (F.rad b η x)
      (deviation a η χ (P₀ (along z 1 x)) (U₀ (along z 1 x))) (M*η)) :
    Mass (bigDegree b η) (F.rad b η y)
      (deviation a η χ (P₀ (along z 1 y)) (U₀ (along z 1 y)))
      (slaveCost a K M * slaveSize η (F.dist a (along z 1 y))) := by
  have hy : y ∈ Icc x y := ⟨hxy,le_rfl⟩
  have hu := (hb y hy).1
  have hr := hu.range
  have hK := hu.toBudget.Kpos
  have hL := slaveFee_nn hK.le
  have hc := damp_cost hr.ep hh.valid.p_pos hm (mul_nonneg hL (pow_nonneg
    (zero_le_one.trans (ratio_one hh.valid)) 6))
    (mul_nonneg (pow_nonneg hr.fp.le 3) (pow_nonneg hr.ap.le 3))
  rw [hr.slave,slaveCost]
  have hd := h.slaving (P₀ := P₀) (Q₀ := Q₀) (fun s hs => (hb s hs).2.1)
  apply mass_unproject ((tail_lines (h.lines hy) _ _).sub (slave_lines _ _ _ _))
  apply h.damp hxy hd hx.cut _ hc.1 hc.2
  intro s hs
  have he := (h.earlier hh hk hs hy hs.2).cost hK.le
  exact (((hb s hs).1.load (hb s hs).2.2 X).mono he).bound

theorem Route.carrier_law (h : Route a b η χ χ₀ B X ξ F G U₀ V₀ u z 1 I) (hs : s ∈ I)
    (hd : PacketD P₀ Q (along z 1 s))
    (hQ : ∀ i j, Q i j = Field.Fp a χ (P₀ (along z 1 s)) i j +
      (η:ℂ) • Field.Gp a χ (P₀ (along z 1 s)) i j + E i j) :
    let t := along z 1 s
    Evolution a η χ (bigDegree b η) (P₀ t)
      (driftError a η χ X (bigDegree b η) (t+delta a η X ξ) (P₀ t) E (U₀ t))
      (passageError η P₀ U₀ z) I s := by
  dsimp only
  intro i j d hw
  have hh := (hd i j).on_line d
  rw [one_mul] at hh
  have hc := (h.carrier_D hs hw i j).fun_sub hh.hasDerivWithinAt
  rw [carrier_split (h.lines hs) (h.short hs) hw (hQ i j)] at hc
  simpa only [Scaled.projected,project_at hw,passageError,error,Pi.sub_apply] using hc

end Sweep
end DelayedHopf
