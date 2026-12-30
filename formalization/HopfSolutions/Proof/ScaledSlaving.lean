module

public import HopfSolutions.Proof.ScaledTime

/-! Equation after subtracting the cubic third harmonics with their exact complex coefficient. -/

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


variable {U₀ V₀ : ℂ → Jet} {F : Frame} {G : Trace} {I : Set ℝ} {s u : ℝ} {c : ℂ}
variable {f₀ g₀ : ℂ → Field.Series} {P₀ : ℂ → Field.Packet}

def slave (a : Data) (η χ : ℝ) (P : Field.Packet) : Jet :=
  (η:ℂ) • duo 3 (thirdP a χ P)

def slaveD (a : Data) (η χ : ℝ) (P Q : Field.Packet) : Jet :=
  (η:ℂ) • duo 3 (thirdD a χ P Q)

def deviation (a : Data) (η χ : ℝ) (P : Field.Packet) (J : Jet) : Jet :=
  tail true η J - slave a η χ P

def restLinear (a : Data) (η χ : ℝ) (X : Space) (m : ℕ) (z : ℂ) (J : Jet) : Jet :=
  fun i n => (Growth.principal a η χ X m z i n + 8*i.coeff a.Λ/(η:ℂ)) • J i n

def spaceJet (a : Data) (η : ℝ) (m : ℕ) (J : Jet) : Jet :=
  fun i n => spaceTerm a η i n (project m (J i n))

def slaveLoad (a : Data) (η χ : ℝ) (X : Space) (m : ℕ) (z : ℂ)
    (P Q : Field.Packet) (J : Jet) : Jet :=
  betaLoad χ (reaction η true J - cubic (duo 1 P)) +
    restLinear a η χ X m z (slave a η χ P) + spaceJet a η m (slave a η χ P) -
      slaveD a η χ P Q

lemma slave_off (hn : |n| ≠ 3) (a : Data) (η χ : ℝ) (P : Field.Packet) (i : Channel) :
    slave a η χ P i n = 0 := by
  change (η:ℂ) • duo 3 _ i n = 0
  rw [duo_off _ _ (by simpa using hn),smul_zero]

lemma slave_cancel (he : 0 < η) (hn : high true n) (a : Data) (χ : ℝ)
    (P : Field.Packet) (i : Channel) (d : ℕ) :
    8*i.coeff a.Λ / (η:ℂ) * slave a η χ P i n d =
      -i.coeff (beta χ) * cubic (duo 1 P) i n d := by
  change 8*i.coeff a.Λ / (η:ℂ) * (η * duo 3 (thirdP a χ P) i n d) = _
  rw [← mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr he.ne')]
  exact congrFun (cancel_high hn.2 a χ P i) d

lemma slave_split (he : 0 < η) (hn : high true n) (hd : d ≤ m) (hJ : Short m J)
    (a : Data) (χ : ℝ) (X : Space) (z : ℂ) (P Q : Field.Packet) (i : Channel) :
    let f := truncate m (deviation a η χ P J) i n
    let L := Growth.principal a η χ X m z i n
    L * tail true η J i n d + (spaceTerm a η i n (tail true η J i n) d +
      loadPart η χ true J i n d) - slaveD a η χ P Q i n d =
        L * f d + (spaceTerm a η i n f d + slaveLoad a η χ X m z P Q J i n d) := by
  have heq : truncate m (deviation a η χ P J) i n =
      tail true η J i n - project m (slave a η χ P i n) := by
    funext l
    by_cases hl : l ≤ m
    · simp only [truncate,ite_eq_left hl,deviation,Pi.sub_apply,project_at hl]
    simp [truncate,hl,project,tail_short hJ η true i n l (not_le.mp hl)]
  simp only [heq,slaveLoad,Pi.add_apply,Pi.sub_apply,restLinear,spaceJet,loadPart,
    betaLoad,Pi.smul_apply,smul_eq_mul,project_at hd,spaceTerm,spatial_sub]
  linear_combination -(slave_cancel he hn a χ P i d)

lemma PacketD.slave (h : PacketD P₀ Q z) (a : Data) (η χ : ℝ) (i : Channel) (n : ℤ) :
    SeriesD (fun t => Scaled.slave a η χ (P₀ t) i n)
      (slaveD a η χ (P₀ z) Q i n) z := (((h.third a χ).duo 3 i n).scale η)


lemma slave_high {i : Channel} (hn : ¬high true n) (a : Data) (η χ : ℝ) (P : Field.Packet) :
    slave a η χ P i n = 0 := by
  apply slave_off
  intro ht
  apply hn
  rcases (abs_eq (by decide : (0:ℤ) ≤ 3)).mp ht with rfl|rfl <;>
    simp [high,accepts,Int.odd_iff]

lemma Route.slaving (h : Route a b η χ χ₀ B X F G U₀ V₀ u z 1 I)
    {Q₀ : ℂ → Field.Packet} (hd : ∀ s ∈ I, PacketD P₀ (Q₀ (along z 1 s)) (along z 1 s)) :
    HighLaw a η χ X (bigDegree b η) z I true
      (fun s => truncate (bigDegree b η)
        (deviation a η χ (P₀ (along z 1 s)) (U₀ (along z 1 s))))
      (fun s => let t := along z 1 s
        slaveLoad a η χ X (bigDegree b η) t (P₀ t) (Q₀ t) (U₀ t)) := by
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

lemma slave_lines (a : Data) (η χ : ℝ) (P : Field.Packet) : Lines (slave a η χ P) :=
  (duo_lines _ _).smul _

lemma mass_unproject (h : Lines J) (hh : Control m r freq (truncate m J) B) :
    Mass m r J B := by
  refine ⟨h,fun i S => le_trans ?_ (hh i S)⟩
  apply Finset.sum_le_sum
  intro n _
  change freq n * pnorm m r (J i n) ≤ freq n * pnorm m r (project m (J i n))
  rw [pnorm_project]

lemma Mass.cut (h : Mass m r J B) : Control m r freq (truncate m J) B := by
  intro i S
  apply le_trans _ (h.bound i S)
  apply Finset.sum_le_sum
  intro n _
  change freq n * pnorm m r (project m (J i n)) ≤ freq n * pnorm m r (J i n)
  rw [pnorm_project]
end Scaled
end DelayedHopf
