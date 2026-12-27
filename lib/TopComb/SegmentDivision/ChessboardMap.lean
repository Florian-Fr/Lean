module

public import TopComb.SegmentDivision.Basic
public import TopComb.Spaces.Chessboard
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Divisions of a segment and chessboard complexes

Consider a board with rows `v = 0, …, N` and one column for each of `n` letters. A point `z` of the
chessboard complex is a set of weighted rooks, at most one in each row and one in each column. The
rows give an order of the letters of positive weight, so that `z` describes a division of a segment
into `n` parts together with an assignment of the letters to the parts, except that the order of the
empty parts is not determined.

Let `f` be a pseudo-equivariant map from the simplex to `ℝ^n`. The value `f x` at the division given
by `z` attaches a number to every part, and hence to every letter. By pseudo-equivariance this does
not depend on the order of the empty parts. The result is a continuous map `letterMap f` from the
chessboard complex to `ℝ^n` that is equivariant for all permutations of the letters.

* `IsLetterOrder τ z`: the bijection `τ` from letters to positions is increasing, for the order of
  the rows, on the letters of positive weight; `exists_isLetterOrder`;
* `letterValue f w τ`: the number attached to each letter when the letters have weights `w` and
  positions `τ`; `letterValue_eq_of_isLetterOrder`: it is the same for all orders of `z`;
* `letterMap f`: the resulting map, with `continuous_letterMap` and `letterMap_smul`.

The map is used for Theorem 4.1 of S. Avvakumov, R. Karasev, *Envy-free division using mapping
degree*, arXiv:1907.11183, in `SegmentDivision/PrimePower.lean`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.SegmentDivision

variable {n N : ℕ}

/-- The bijection `τ` from letters to positions is compatible with the weighted rooks `z`: if letter
`i` has weight in row `v`, letter `j` has weight in row `v'` and `v < v'`, then letter `i` stands
before letter `j`. -/
def IsLetterOrder (τ : Equiv.Perm (Fin n)) (z : Fin n → Fin (N + 1) → ℝ) : Prop :=
  ∀ i j v v', z i v ≠ 0 → z j v' ≠ 0 → v < v' → τ i < τ j

/-- For letters with weights `w` and positions `τ`, the numbers that `f` attaches to the letters:
letter `i` obtains the coordinate `τ i` of the value of `f` at the division `w ∘ τ⁻¹`. -/
def letterValue (f : (Fin n → ℝ) → Fin n → ℝ) (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    Fin n → ℝ :=
  f (w ∘ τ.symm) ∘ τ

theorem isClosed_setOf_isLetterOrder (τ : Equiv.Perm (Fin n)) :
    IsClosed {z : Fin n → Fin (N + 1) → ℝ | IsLetterOrder τ z} := by
  have h : {z : Fin n → Fin (N + 1) → ℝ | IsLetterOrder τ z} =
      ⋂ (i) (j) (v) (v') (_ : v < v' ∧ ¬ τ i < τ j), ({z | z i v = 0} ∪ {z | z j v' = 0}) := by
    ext z
    simp only [IsLetterOrder, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq]
    exact forall₄_congr fun i j v v' => by tauto
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun v =>
    isClosed_iInter fun v' => isClosed_iInter fun _ =>
      (isClosed_eq (by fun_prop) continuous_const).union
        (isClosed_eq (by fun_prop) continuous_const)

theorem isLetterOrder_tupAct {τ : Equiv.Perm (Fin n)} {z : Fin n → Fin (N + 1) → ℝ}
    (h : IsLetterOrder τ z) (π : Equiv.Perm (Fin n)) :
    IsLetterOrder (π.symm.trans τ) (tupAct π z) :=
  fun _ _ v v' hi hj hv => h _ _ v v' hi hj hv

/-- If each letter has at most one rook, then some order of the letters is compatible with the
rows. -/
theorem exists_isLetterOrder {z : Fin n → Fin (N + 1) → ℝ}
    (hz : ∀ i v v', z i v ≠ 0 → z i v' ≠ 0 → v = v') : ∃ τ, IsLetterOrder τ z := by
  classical
  let c : Fin n → Fin (N + 1) := fun i => if h : ∃ v, z i v ≠ 0 then h.choose else 0
  have hc : ∀ i v, z i v ≠ 0 → c i = v := fun i v h => by
    have h' : ∃ v, z i v ≠ 0 := ⟨v, h⟩
    simp only [c, dite_eq_left h']
    exact hz i _ _ h'.choose_spec h
  refine ⟨(Tuple.sort c).symm, fun i j v v' hi hj hv => ?_⟩
  by_contra hlt
  have := Tuple.monotone_sort c (not_lt.1 hlt)
  simp only [Function.comp_apply, Equiv.apply_symm_apply, hc i v hi, hc j v' hj] at this
  exact absurd hv (not_lt.2 this)

/-- If each row has at most one rook, then a pseudo-equivariant map attaches the same numbers to the
letters for all orders of the letters that are compatible with the rows. -/
theorem letterValue_eq_of_isLetterOrder {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : IsPseudoEquivariantOn f (simplex (Fin n))) {z : Fin n → Fin (N + 1) → ℝ}
    (hz : ∀ i j v, z i v ≠ 0 → z j v ≠ 0 → i = j) (hw : tw z ∈ simplex (Fin n))
    {τ ρ : Equiv.Perm (Fin n)} (hτ : IsLetterOrder τ z) (hρ : IsLetterOrder ρ z) :
    letterValue f (tw z) τ = letterValue f (tw z) ρ := by
  have hsupp : ∀ i, tw z i ≠ 0 → ∃ v, z i v ≠ 0 := fun i hi => by
    by_contra! h
    exact hi (sum_eq_zero fun v _ => h v)
  have hmono : StrictMonoOn (τ.symm.trans ρ) {s | (tw z ∘ τ.symm) s ≠ 0} := by
    intro s hs t ht hst
    obtain ⟨v, hv⟩ := hsupp _ hs
    obtain ⟨v', hv'⟩ := hsupp _ ht
    rcases lt_trichotomy v v' with h | h | h
    · exact hρ _ _ v v' hv hv' h
    · subst h
      have := hz _ _ v hv hv'
      simp only [EmbeddingLike.apply_eq_iff_eq] at this
      exact absurd this hst.ne
    · have := hτ _ _ v' v hv' hv h
      simp only [Equiv.apply_symm_apply] at this
      exact absurd hst this.not_gt
  have hmem : tw z ∘ τ.symm ∈ simplex (Fin n) :=
    ⟨fun s => hw.1 _, (Equiv.sum_comp τ.symm (tw z)).trans hw.2⟩
  have h := hf (τ.symm.trans ρ) _ hmem hmono
  have h₁ : (tw z ∘ τ.symm) ∘ (τ.symm.trans ρ).symm = tw z ∘ ρ.symm := by
    funext s
    simp
  rw [h₁] at h
  funext i
  simp [letterValue, h]

/-! ### The chessboard complex -/

/-- The chessboard complex with `N + 1` rows and one column for each of `n` letters. -/
abbrev letterCx (n N : ℕ) : AbstractSimplicialComplex (Σ _ : Fin (N + 1), Fin n) :=
  sigmaCx n N fun _ => 0

theorem eq_of_sigmaToSet_ne_zero (x : (letterCx n N).Realization) (i : Fin n) (v v' : Fin (N + 1))
    (h : sigmaToSet x i v ≠ 0) (h' : sigmaToSet x i v' ≠ 0) : v = v' := by
  obtain ⟨π, hπ⟩ := (sigmaToSet_mem x).2
  exact card_le_one.1 (hπ i) v (mem_supp.2 h) v' (mem_supp.2 h')

theorem eq_of_sigmaToSet_ne_zero' (x : (letterCx n N).Realization) (i j : Fin n) (v : Fin (N + 1))
    (h : sigmaToSet x i v ≠ 0) (h' : sigmaToSet x j v ≠ 0) : i = j := by
  by_contra hij
  exact disjoint_left.1 ((sigmaToSet_mem x).1.2.2 i j hij) (mem_supp.2 h) (mem_supp.2 h')

theorem tw_sigmaToSet_mem (x : (letterCx n N).Realization) :
    tw (sigmaToSet x) ∈ simplex (Fin n) :=
  ⟨fun i => sum_nonneg fun v _ => (sigmaToSet_mem x).1.1 i v, (sigmaToSet_mem x).1.2.1⟩

/-- The map from the chessboard complex to `ℝ^n` that attaches to every letter the coordinate of
`f x` at the position of the letter, where `x` is the division that is given by the weights of the
letters in the order of the rows. -/
def letterMap (f : (Fin n → ℝ) → Fin n → ℝ) (x : (letterCx n N).Realization) : Fin n → ℝ :=
  letterValue f (tw (sigmaToSet x)) (exists_isLetterOrder (eq_of_sigmaToSet_ne_zero x)).choose

/-- The values of `letterMap f` are, up to the order of the coordinates, values of `f` on the
simplex. -/
theorem exists_letterMap_eq (f : (Fin n → ℝ) → Fin n → ℝ) (x : (letterCx n N).Realization) :
    ∃ y ∈ simplex (Fin n), ∃ τ : Equiv.Perm (Fin n), letterMap f x = f y ∘ τ :=
  ⟨_, ⟨fun _ => (tw_sigmaToSet_mem x).1 _,
    (Equiv.sum_comp (Equiv.symm _) (tw (sigmaToSet x))).trans (tw_sigmaToSet_mem x).2⟩, _, rfl⟩

theorem letterMap_eq {f : (Fin n → ℝ) → Fin n → ℝ} (hf : IsPseudoEquivariantOn f (simplex (Fin n)))
    (x : (letterCx n N).Realization) {τ : Equiv.Perm (Fin n)}
    (hτ : IsLetterOrder τ (sigmaToSet x)) :
    letterMap f x = letterValue f (tw (sigmaToSet x)) τ :=
  letterValue_eq_of_isLetterOrder hf (eq_of_sigmaToSet_ne_zero' x) (tw_sigmaToSet_mem x)
    (exists_isLetterOrder (eq_of_sigmaToSet_ne_zero x)).choose_spec hτ

/-- For a continuous pseudo-equivariant map `f` the map `letterMap f` is continuous: the complex is
the union of the closed sets of points with a given order of the letters. -/
theorem continuous_letterMap {f : (Fin n → ℝ) → Fin n → ℝ}
    (hc : ContinuousOn f (simplex (Fin n))) (hf : IsPseudoEquivariantOn f (simplex (Fin n))) :
    Continuous (letterMap (N := N) f) := by
  refine (locallyFinite_of_finite fun τ : Equiv.Perm (Fin n) =>
    {x : (letterCx n N).Realization | IsLetterOrder τ (sigmaToSet x)}).continuous ?_
    (fun τ => (isClosed_setOf_isLetterOrder τ).preimage continuous_sigmaToSet) fun τ => ?_
  · exact Set.iUnion_eq_univ_iff.2 fun x => exists_isLetterOrder (eq_of_sigmaToSet_ne_zero x)
  · have htw : Continuous fun x : (letterCx n N).Realization => tw (sigmaToSet x) ∘ τ.symm := by
      refine continuous_pi fun s => ?_
      show Continuous fun x : (letterCx n N).Realization => ∑ v, sigmaToSet x (τ.symm s) v
      exact continuous_finsetSum univ fun v _ =>
        (continuous_apply v).comp ((continuous_apply (τ.symm s)).comp continuous_sigmaToSet)
    have hcont : Continuous fun x : (letterCx n N).Realization =>
        letterValue f (tw (sigmaToSet x)) τ := by
      have h := hc.comp_continuous htw fun x => ⟨fun _ => (tw_sigmaToSet_mem x).1 _,
        (Equiv.sum_comp τ.symm (tw (sigmaToSet x))).trans (tw_sigmaToSet_mem x).2⟩
      exact continuous_pi fun i => (continuous_apply (τ i)).comp h
    exact hcont.continuousOn.congr fun x hx => letterMap_eq hf x hx

/-- The map `letterMap f` is equivariant for the permutations of the letters. -/
theorem letterMap_smul {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : IsPseudoEquivariantOn f (simplex (Fin n))) (π : Equiv.Perm (Fin n))
    (x : (letterCx n N).Realization) : letterMap f (π • x) = tupAct π (letterMap f x) := by
  obtain ⟨τ, hτ⟩ := exists_isLetterOrder (eq_of_sigmaToSet_ne_zero x)
  have h : IsLetterOrder (π.symm.trans τ) (sigmaToSet (π • x)) := by
    rw [sigmaToSet_smul]
    exact isLetterOrder_tupAct hτ π
  rw [letterMap_eq hf x hτ, letterMap_eq hf (π • x) h, sigmaToSet_smul]
  funext i
  have hw : tw (tupAct π (sigmaToSet x)) ∘ (π.symm.trans τ).symm = tw (sigmaToSet x) ∘ τ.symm := by
    funext s
    simp [tw, tupAct]
  simp only [letterValue, hw, Function.comp_apply, tupAct, Equiv.trans_apply]

end TopComb.SegmentDivision
