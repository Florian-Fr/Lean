module

public import TopComb.Vacancy.Uniqueness

/-!
# Compactness of the discrete square space

On a bounded board, grid separation is a finite union of closed
conditions. The vacancy is therefore a homeomorphism.
-/

@[expose] public section

noncomputable section

open TopComb.SquareBraids TopComb.SquareSnap TopComb.GridWire
open scoped Classical

namespace TopComb.Vacancy

variable {p q n : ℕ}

open Set

/-- Restrict the separating intervals to the board. -/
def Between (w : ℕ) (x y : ℝ) := ∃ k : Fin w, x ≤ k.val ∧ (k.val:ℝ) + 1 ≤ y

theorem interval_iff {w : ℕ} {x y : ℝ} (h : y ≤ w) : GridSep x y ↔ Between w x y := by
  constructor
  · rintro ⟨k,hl,hr⟩
    have he : k+1 ≤ w := by exact_mod_cast hr.trans h
    exact ⟨⟨k,he⟩,hl,hr⟩
  rintro ⟨k,hl,hr⟩
  exact ⟨_,hl,hr⟩

theorem interval_closed {X : Type} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (w : ℕ) :
    IsClosed {x | Between w (f x) (g x)} := by
  simp only [Between,ofPred_exists,ofPred_and]
  exact isClosed_iUnion_of_finite (fun _ =>
    (isClosed_le hf continuous_const).inter (isClosed_le continuous_const hg))

private theorem compactSubtype {X : Type} [TopologicalSpace X] {P : X → Prop}
    (hc : IsCompact {x | P x}) : CompactSpace {x // P x} :=
  isCompact_iff_compactSpace.mp hc

theorem compact (n p q : ℕ) : CompactSpace (Discrete n p q) := by
  let S := {a : Fin n → Pt | ∀ i, Box p q (a i)}
  have hs : IsCompact S :=
    isCompact_pi_infinite (s := fun _ =>
      Icc (0:ℝ) (p:ℝ) ×ˢ Icc (0:ℝ) (q:ℝ)) fun _ => isCompact_Icc.prod isCompact_Icc
  let G := {a : Fin n → Pt | ∀ i j, i ≠ j →
    Between p (a i).1 (a j).1 ∨ Between p (a j).1 (a i).1 ∨
    Between q (a i).2 (a j).2 ∨ Between q (a j).2 (a i).2}
  have hg : IsClosed G := by
    unfold G
    simp only [ofPred_forall,ofPred_or]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    have x (b c : Fin n) := interval_closed
      (continuous_fst.comp (continuous_apply (A := fun _ => Pt) b))
      (continuous_fst.comp (continuous_apply (A := fun _ => Pt) c)) p
    have y (b c : Fin n) := interval_closed
      (continuous_snd.comp (continuous_apply (A := fun _ => Pt) b))
      (continuous_snd.comp (continuous_apply (A := fun _ => Pt) c)) q
    exact (x i j).union ((x j i).union ((y i j).union (y j i)))
  unfold Discrete
  apply compactSubtype
  convert hs.inter_right hg using 1
  ext a
  change (_ ∧ _) ↔ (_ ∧ _)
  refine and_congr_right fun ha => ?_
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ =>
    or_congr (interval_iff (ha j).1.2) (or_congr (interval_iff (ha i).1.2)
      (or_congr (interval_iff (ha j).2.2) (interval_iff (ha i).2.2)))

/-- The unordered one-vacancy space with its quotient topology. -/
def vacancyHomeo (h : n+1 = (p+1)*(q+1)) : UX n p q ≃ₜ ↥(Wire p q) := by
  have := compact n p q
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective h))
    (continuous h)

end TopComb.Vacancy
