module

public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage

/-!
# Chapter 7: Semialgebraic sets

J. Matoušek, *Lectures on Discrete Geometry*, Section 7.7, pp. 189–190.
-/

public section

open MvPolynomial FirstOrder TauCeti

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- **Semialgebraic sets** (p. 189). A subset of `ℝ^d` is semialgebraic if and only if there are
polynomials `p_1, …, p_r` and a Boolean formula `Φ` in `r` variables such that the set consists of
the points `x` at which `Φ` is true for the truth values of `p_i(x) ≥ 0`. The Boolean formula is
given by its truth function. -/
theorem page_189_semialgebraic (A : Set (Fin d → ℝ)) :
    IsSemialgebraic A ↔ ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin d) ℝ) (Φ : (Fin r → Prop) → Prop),
      A = {x | Φ fun i => 0 ≤ eval x (p i)} := by
  constructor
  · intro h
    obtain ⟨m, p, Φ, rfl⟩ := h.exists_eq_setOf_sign_eval
    refine ⟨m + m, Fin.append p fun i => -p i, fun t => Φ fun i =>
      open scoped Classical in if t (Fin.castAdd m i) then
        (if t (Fin.natAdd m i) then 0 else 1) else -1, ?_⟩
    ext x
    refine iff_of_eq (congrArg Φ (funext fun i => ?_))
    simp only [Fin.append_left, Fin.append_right, map_neg, Left.nonneg_neg_iff]
    rcases lt_trichotomy (eval x (p i)) 0 with h | h | h
    · rw [ite_eq_right (not_le.2 h), sign_neg h]
    · rw [h]
      simp
    · rw [ite_eq_left h.le, ite_eq_right (not_le.2 h), sign_pos h]
  · rintro ⟨r, p, Φ, rfl⟩
    have h : {x : Fin d → ℝ | Φ fun i => 0 ≤ eval x (p i)} =
        ⋃ t : {t : Fin r → Prop // Φ t}, ⋂ i, {x | (0 ≤ eval x (p i)) ↔ t.1 i} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun h => ⟨⟨_, h⟩, fun i => Iff.rfl⟩, ?_⟩
      rintro ⟨⟨t, ht⟩, h⟩
      rwa [show (fun i => 0 ≤ eval x (p i)) = t from funext fun i => propext (h i)]
    rw [h]
    refine IsSemialgebraic.iUnion fun t => IsSemialgebraic.iInter fun i => ?_
    by_cases hi : t.1 i
    · simpa [hi] using isSemialgebraic_eval_nonneg (p i)
    · simpa [hi] using isSemialgebraic_eval_neg (p i)

/-- **Tarski's theorem** (p. 190). A set that is defined by a formula with quantifiers over the real
numbers is semialgebraic: this holds for every formula of the first-order language of ordered rings
with real parameters. In particular, for a semialgebraic set `A` in `ℝ^(d+1)` the set of the points
`x` with `(y, x) ∈ A` for some `y`, and the one with `(y, x) ∈ A` for all `y`, are semialgebraic. -/
theorem page_190_tarski :
    (letI := Ring.compatibleRingOfRing ℝ
     letI := Language.orderStructure ℝ
     ∀ s : Set (Fin d → ℝ),
      (Set.univ : Set ℝ).Definable (Language.ring.sum Language.order) s ↔ IsSemialgebraic s) ∧
    ∀ A : Set (Fin (d + 1) → ℝ), IsSemialgebraic A →
      IsSemialgebraic {x : Fin d → ℝ | ∃ y, Fin.cons y x ∈ A} ∧
      IsSemialgebraic {x : Fin d → ℝ | ∀ y, Fin.cons y x ∈ A} := by
  have h : ∀ A : Set (Fin (d + 1) → ℝ), IsSemialgebraic A →
      IsSemialgebraic {x : Fin d → ℝ | ∃ y, Fin.cons y x ∈ A} := by
    intro A hA
    convert HasSemialgebraicProjections.isSemialgebraic_image_tail hA using 1
    ext x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨_, hy, Fin.tail_cons _ _⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z 0, by rwa [Fin.cons_self_tail]⟩
  refine ⟨?_, fun A hA => ⟨h A hA, ?_⟩⟩
  · exact fun s => isSemialgebraic_iff_definable_real.symm
  convert (h _ hA.compl).compl using 1
  ext x
  simp

end LecturesOnDiscreteGeometry
