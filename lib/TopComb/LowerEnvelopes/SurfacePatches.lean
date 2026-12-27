module

public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination
public import TopComb.LowerEnvelopes.MinimizationDiagrams

/-!
# Algebraic surface patches and their minimization diagrams

An algebraic surface patch in `ℝ^d` is the intersection of a closed semialgebraic set with the set
of zeros of a polynomial. A semialgebraic set in `ℝ^d` has description complexity at most `b` if
`d ≤ b` and the set is defined by a Boolean combination of at most `b` polynomial inequalities of
degree at most `b`. The regions of the minimization diagram of finitely many semialgebraic sets are
semialgebraic.

## Main definitions

* `TopComb.LowerEnvelopes.HasDescriptionComplexityLE A b`: the description complexity of `A` is at
  most `b`.
* `TopComb.LowerEnvelopes.IsAlgebraicSurfacePatch A`: the set `A` is an algebraic surface patch.

## Main results

* `TopComb.LowerEnvelopes.isSemialgebraic_iff_exists_hasDescriptionComplexityLE`: the sets with some
  description complexity are the semialgebraic sets.
* `TopComb.LowerEnvelopes.isAlgebraicSurfacePatch_graph`: graphs of polynomials are patches.
* `TopComb.LowerEnvelopes.isSemialgebraic_minimizationRegion`: the regions of the minimization
  diagram are semialgebraic.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.7.
-/

@[expose] public section

open MvPolynomial TauCeti

namespace TopComb.LowerEnvelopes

variable {ι : Type*} {d : ℕ}

/-- **The description complexity** of the semialgebraic set `A` in `ℝ^d` is at most `b`: one has
`d ≤ b`, and there are `r ≤ b` polynomials `p_1, …, p_r` of degree at most `b` and a Boolean formula
`Φ` such that `A` is the set of the points `x` at which `Φ` is true for the truth values of
`p_i(x) ≥ 0`. -/
def HasDescriptionComplexityLE (A : Set (Fin d → ℝ)) (b : ℕ) : Prop :=
  d ≤ b ∧ ∃ r ≤ b, ∃ (p : Fin r → MvPolynomial (Fin d) ℝ) (Φ : (Fin r → Prop) → Prop),
    (∀ i, (p i).totalDegree ≤ b) ∧ A = {x | Φ fun i => 0 ≤ eval x (p i)}

/-- **An algebraic surface patch** in `ℝ^d`: the intersection of the set of zeros of a polynomial
that is not `0` with a closed semialgebraic set. -/
def IsAlgebraicSurfacePatch (A : Set (Fin d → ℝ)) : Prop :=
  ∃ (q : MvPolynomial (Fin d) ℝ) (B : Set (Fin d → ℝ)), q ≠ 0 ∧ IsClosed B ∧ IsSemialgebraic B ∧
    A = {x | eval x q = 0} ∩ B

/-- A set defined by a Boolean combination of polynomial inequalities is semialgebraic. -/
theorem isSemialgebraic_setOf_formula {r : ℕ} (p : Fin r → MvPolynomial (Fin d) ℝ)
    (Φ : (Fin r → Prop) → Prop) : IsSemialgebraic {x | Φ fun i => 0 ≤ eval x (p i)} := by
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

/-- A subset of `ℝ^d` is semialgebraic if and only if its description complexity is at most `b` for
some number `b`. -/
theorem isSemialgebraic_iff_exists_hasDescriptionComplexityLE {A : Set (Fin d → ℝ)} :
    IsSemialgebraic A ↔ ∃ b, HasDescriptionComplexityLE A b := by
  constructor
  · intro h
    obtain ⟨m, p, Φ, rfl⟩ := h.exists_eq_setOf_sign_eval
    let P : Fin (m + m) → MvPolynomial (Fin d) ℝ := Fin.append p fun i => -p i
    let D : ℕ := Finset.univ.sup fun i => (P i).totalDegree
    refine ⟨max d (max (m + m) D), le_max_left _ _, m + m, (le_max_left _ _).trans
      (le_max_right _ _), P, fun t => Φ fun i =>
        open scoped Classical in if t (Fin.castAdd m i) then
          (if t (Fin.natAdd m i) then 0 else 1) else -1,
      fun i => (Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_univ i)).trans
        ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
    ext x
    refine iff_of_eq (congrArg Φ (funext fun i => ?_))
    simp only [P, Fin.append_left, Fin.append_right, map_neg, Left.nonneg_neg_iff]
    rcases lt_trichotomy (eval x (p i)) 0 with h | h | h
    · rw [ite_eq_right (not_le.2 h), sign_neg h]
    · rw [h]
      simp
    · rw [ite_eq_left h.le, ite_eq_right (not_le.2 h), sign_pos h]
  · rintro ⟨b, -, r, -, p, Φ, -, rfl⟩
    exact isSemialgebraic_setOf_formula p Φ

theorem IsAlgebraicSurfacePatch.isClosed {A : Set (Fin d → ℝ)} (h : IsAlgebraicSurfacePatch A) :
    IsClosed A := by
  obtain ⟨q, B, -, hB, -, rfl⟩ := h
  exact (isClosed_eq (MvPolynomial.continuous_eval q) continuous_const).inter hB

theorem IsAlgebraicSurfacePatch.isSemialgebraic {A : Set (Fin d → ℝ)}
    (h : IsAlgebraicSurfacePatch A) : IsSemialgebraic A := by
  obtain ⟨q, B, -, -, hB, rfl⟩ := h
  exact (isSemialgebraic_eval_eq_zero q).inter hB

/-- The graph of a polynomial in `d` variables, as a subset of `ℝ^(d+1)`, is an algebraic surface
patch. -/
theorem isAlgebraicSurfacePatch_graph (p : MvPolynomial (Fin d) ℝ) :
    IsAlgebraicSurfacePatch
      {w : Fin (d + 1) → ℝ | w (Fin.last d) = eval (fun i => w i.castSucc) p} := by
  have h : ∀ w : Fin (d + 1) → ℝ, eval w (X (Fin.last d) - rename Fin.castSucc p) =
      w (Fin.last d) - eval (fun i => w i.castSucc) p := fun w => by
    rw [map_sub, eval_X, eval_rename]
    rfl
  refine ⟨X (Fin.last d) - rename Fin.castSucc p, Set.univ, fun h0 => ?_, isClosed_univ,
    isSemialgebraic_univ, ?_⟩
  · have h1 := h (Fin.snoc (α := fun _ => ℝ) 0 (eval 0 p + 1))
    rw [h0, map_zero, Fin.snoc_last] at h1
    have h2 : (fun i : Fin d => (Fin.snoc (α := fun _ => ℝ) 0 (eval 0 p + 1) : Fin (d + 1) → ℝ)
        i.castSucc) = 0 := funext fun i => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i
    rw [h2] at h1
    linarith
  · ext w
    simp only [Set.inter_univ, Set.mem_ofPred_eq, h, sub_eq_zero]

private theorem isSemialgebraic_exists_cons {A : Set (Fin (d + 1) → ℝ)} (hA : IsSemialgebraic A) :
    IsSemialgebraic {x : Fin d → ℝ | ∃ y, (Fin.cons y x : Fin (d + 1) → ℝ) ∈ A} := by
  convert HasSemialgebraicProjections.isSemialgebraic_image_tail hA using 1
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨_, hy, Fin.tail_cons _ _⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z 0, by rwa [Fin.cons_self_tail]⟩

private theorem isSemialgebraic_forall_cons {A : Set (Fin (d + 1) → ℝ)} (hA : IsSemialgebraic A) :
    IsSemialgebraic {x : Fin d → ℝ | ∀ y, (Fin.cons y x : Fin (d + 1) → ℝ) ∈ A} := by
  convert (isSemialgebraic_exists_cons hA.compl).compl using 1
  ext x
  simp

/-- **The regions of the minimization diagram are semialgebraic.** The last coordinate of a point of
`ℝ^(d+1)` is the height. For finitely many semialgebraic sets `γ i` in `ℝ^(d+1)`, for example for
algebraic surface patches, the set of the points `x` of `ℝ^d` for which the lowest point above `x`
of the union of the sets exists and belongs to `γ i` is semialgebraic. -/
theorem isSemialgebraic_minimizationRegion [Finite ι] {γ : ι → Set (Fin (d + 1) → ℝ)}
    (hγ : ∀ i, IsSemialgebraic (γ i)) (i : ι) : IsSemialgebraic
      (minimizationRegion (fun i => {p : (Fin d → ℝ) × ℝ |
        (Fin.snoc p.1 p.2 : Fin (d + 1) → ℝ) ∈ γ i}) i) := by
  have h1 : ∀ i, IsSemialgebraic {w : Fin (d + 1) → ℝ |
      (Fin.snoc (Fin.tail w) (w 0) : Fin (d + 1) → ℝ) ∈ γ i} := by
    intro i
    convert (hγ i).preimage_comp (Fin.snoc (α := fun _ => Fin (d + 1)) Fin.succ 0) using 1
    ext w
    refine iff_of_eq (congrArg (· ∈ γ i) (funext fun k => ?_))
    cases k using Fin.lastCases with
    | last => simp
    | cast k => simp [Fin.tail]
  have h2 : ∀ j, IsSemialgebraic {w : Fin (d + 1) → ℝ |
      ∀ z, (Fin.snoc (Fin.tail w) z : Fin (d + 1) → ℝ) ∈ γ j → w 0 ≤ z} := by
    intro j
    have h3 : IsSemialgebraic {u : Fin (d + 1 + 1) → ℝ |
        (Fin.snoc (Fin.tail (Fin.tail u)) (u 0) : Fin (d + 1) → ℝ) ∈ γ j} := by
      convert (hγ j).preimage_comp
        (Fin.snoc (α := fun _ => Fin (d + 1 + 1)) (fun k => k.succ.succ) 0) using 1
      ext w
      refine iff_of_eq (congrArg (· ∈ γ j) (funext fun k => ?_))
      cases k using Fin.lastCases with
      | last => simp
      | cast k => simp [Fin.tail]
    have h4 : IsSemialgebraic {u : Fin (d + 1 + 1) → ℝ | u 1 ≤ u 0} := by
      convert isSemialgebraic_eval_nonneg (X 0 - X 1 : MvPolynomial (Fin (d + 1 + 1)) ℝ) using 1
      ext u
      simp
    convert isSemialgebraic_forall_cons (h3.compl.union h4) using 1
    ext w
    refine forall_congr' fun z => ?_
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, Fin.tail_cons, Fin.cons_zero,
      Fin.cons_one, imp_iff_not_or]
  convert isSemialgebraic_exists_cons ((h1 i).inter (IsSemialgebraic.iInter h2)) using 1
  ext x
  simp only [minimizationRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
    Fin.tail_cons, Fin.cons_zero]

end TopComb.LowerEnvelopes
