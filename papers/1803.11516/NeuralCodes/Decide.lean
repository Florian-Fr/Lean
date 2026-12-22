module

public import NeuralCodes.Collapse

/-!
# Deciding collapsibility and local greatness

The decidability half of Theorem 5.18: an explicit search for collapse sequences, with a proof
that it decides collapsibility, and the resulting decision procedure for local greatness
(Definition 5.11) of codes. The search tries every free pair at every step, so it decides
collapsibility exactly (a greedy choice of free pairs would not). The NP-hardness in Theorem 5.18
comes from Lemma 5.17 (Tancer), which is proved in this package (`NeuralCodes.lemma_5_17`,
with `NeuralCodes.theorem_5_18` in `NeuralCodes.TableHardness`). The reduction is in
`NeuralCodes.Reductions`, its polynomial time
implementation in `NeuralCodes.PolynomialReduction`, and the proof of primitive recursiveness of
the decision procedure on lists of codewords in `NeuralCodes.ComputableGreat`.

## Main definitions

* `NeuralCodes.collapsibleSearch`: the search, on the finite set of faces of a complex.
* `NeuralCodes.locallyGreatDecide`: the decision procedure for local greatness.

## Main results

* `NeuralCodes.collapsibleSearch_eq_true_iff`: the search decides collapsibility.
* `NeuralCodes.locallyGreatDecide_eq_true_iff`: the decision procedure decides local greatness.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes

variable {ι : Type*} [DecidableEq ι]

/-- A finite set of faces is a single vertex. -/
def IsPointFaces (F : Finset (Finset ι)) : Prop :=
  ∃ σ ∈ F, F = {σ} ∧ σ.card = 1

instance (F : Finset (Finset ι)) : Decidable (IsPointFaces F) := by
  unfold IsPointFaces
  infer_instance

/-- `(σ, τ)` is a free pair of the finite set of faces `F`. -/
def IsFreeIn (F : Finset (Finset ι)) (σ τ : Finset ι) : Prop :=
  σ ⊂ τ ∧ ∀ ω ∈ F, σ ⊆ ω → ω = σ ∨ ω = τ

instance (F : Finset (Finset ι)) (σ τ : Finset ι) : Decidable (IsFreeIn F σ τ) := by
  unfold IsFreeIn
  infer_instance

/-- The search for a collapse to a point, with `k` the number of elementary collapses still
allowed: either the complex is a point, or some free pair `(σ, τ)` leads to a complex for which
the search succeeds. -/
def collapsibleSearch : ℕ → Finset (Finset ι) → Bool
  | 0, F => decide (IsPointFaces F)
  | k + 1, F => decide (IsPointFaces F) ||
      decide (∃ σ ∈ F, ∃ τ ∈ F, IsFreeIn F σ τ ∧
        collapsibleSearch k (F.filter fun ω => ¬ σ ⊆ ω) = true)

omit [DecidableEq ι] in
theorem isPointFaces_iff {K : _root_.PreAbstractSimplicialComplex ι} {F : Finset (Finset ι)}
    (hKF : ∀ ω, ω ∈ K ↔ ω ∈ F) : IsPointFaces F ↔ ∃ v, K = point v := by
  constructor
  · rintro ⟨σ, -, rfl, hσ⟩
    obtain ⟨v, rfl⟩ := card_eq_one.mp hσ
    refine ⟨v, SetLike.ext fun ω => ?_⟩
    rw [hKF, mem_singleton, mem_point]
  · rintro ⟨v, rfl⟩
    refine ⟨{v}, (hKF _).mp (mem_point.mpr rfl), ?_, card_singleton v⟩
    ext ω
    rw [← hKF, mem_singleton, mem_point]

omit [DecidableEq ι] in
theorem isFreePair_iff_isFreeIn {K : _root_.PreAbstractSimplicialComplex ι}
    {F : Finset (Finset ι)} (hKF : ∀ ω, ω ∈ K ↔ ω ∈ F) {σ τ : Finset ι} :
    IsFreePair K σ τ ↔ σ ∈ F ∧ τ ∈ F ∧ IsFreeIn F σ τ := by
  constructor
  · intro h
    exact ⟨(hKF σ).mp h.lower_mem, (hKF τ).mp h.upper_mem, h.lower_ssubset_upper,
      fun ω hω => h.eq_lower_or_eq_upper ((hKF ω).mpr hω)⟩
  · rintro ⟨hσ, hτ, hστ, h⟩
    exact ⟨(hKF σ).mpr hσ, (hKF τ).mpr hτ, hστ, fun ω hω => h ω ((hKF ω).mp hω)⟩

theorem mem_deletion_iff_mem_filter {K : _root_.PreAbstractSimplicialComplex ι}
    {F : Finset (Finset ι)} (hKF : ∀ ω, ω ∈ K ↔ ω ∈ F) (σ ω : Finset ι) :
    ω ∈ deletion K σ ↔ ω ∈ F.filter fun ω => ¬ σ ⊆ ω := by
  rw [mem_deletion, mem_filter, hKF]

/-- **The search decides collapsibility**: for a complex `K` with face set `F` and at least
`|F|` steps allowed, the search succeeds exactly when `K` is collapsible. -/
theorem collapsibleSearch_eq_true_iff (k : ℕ) :
    ∀ (K : _root_.PreAbstractSimplicialComplex ι) (F : Finset (Finset ι)),
      (∀ ω, ω ∈ K ↔ ω ∈ F) → F.card ≤ k + 1 →
      (collapsibleSearch k F = true ↔ Collapsible K) := by
  induction k with
  | zero =>
    intro K F hKF hcard
    simp only [collapsibleSearch, decide_eq_true_eq, isPointFaces_iff hKF]
    constructor
    · rintro ⟨v, rfl⟩
      exact Collapsible.point v
    · intro hK
      obtain ⟨v, hv⟩ := collapsible_iff.mp hK
      rcases hv.eq_or_exists_head with rfl | ⟨P, hKP, -⟩
      · exact ⟨v, rfl⟩
      · -- an elementary collapse removes two faces, so `F` has at least two elements
        obtain ⟨σ, τ, hfree, -, -⟩ := hKP.exists_pair
        have hσ := (hKF σ).mp hfree.lower_mem
        have hτ := (hKF τ).mp hfree.upper_mem
        have : 1 < F.card := one_lt_card.mpr ⟨σ, hσ, τ, hτ, hfree.lower_ssubset_upper.ne⟩
        omega
  | succ k ih =>
    intro K F hKF hcard
    simp only [collapsibleSearch, Bool.or_eq_true, decide_eq_true_eq, isPointFaces_iff hKF]
    constructor
    · rintro (⟨v, rfl⟩ | ⟨σ, hσ, τ, hτ, hfree, hrec⟩)
      · exact Collapsible.point v
      · have hfree' : IsFreePair K σ τ := (isFreePair_iff_isFreeIn hKF).mpr ⟨hσ, hτ, hfree⟩
        have hlt : (F.filter fun ω => ¬ σ ⊆ ω).card < F.card :=
          card_lt_card (filter_ssubset.mpr ⟨σ, hσ, fun h => h subset_rfl⟩)
        have hL := (ih (deletion K σ) _ (mem_deletion_iff_mem_filter hKF σ) (by omega)).mp hrec
        exact Collapsible.of_elementaryCollapsesTo
          (ElementaryCollapsesTo.of_isFreePair hfree' rfl) hL
    · intro hK
      obtain ⟨v, hv⟩ := collapsible_iff.mp hK
      rcases hv.eq_or_exists_head with rfl | ⟨P, hKP, hP⟩
      · exact Or.inl ⟨v, rfl⟩
      · right
        obtain ⟨σ, τ, hfree, -, hmem⟩ := hKP.exists_pair
        obtain ⟨hσ, hτ, hfree'⟩ := (isFreePair_iff_isFreeIn hKF).mp hfree
        refine ⟨σ, hσ, τ, hτ, hfree', ?_⟩
        have hPF : ∀ ω, ω ∈ P ↔ ω ∈ F.filter fun ω => ¬ σ ⊆ ω := by
          intro ω
          rw [hmem, ← mem_deletion_of_isFreePair K hfree, mem_filter, hKF]
        have hlt : (F.filter fun ω => ¬ σ ⊆ ω).card < F.card :=
          card_lt_card (filter_ssubset.mpr ⟨σ, hσ, fun h => h subset_rfl⟩)
        exact (ih P _ hPF (by omega)).mpr (collapsible_iff.mpr ⟨v, hP⟩)

section Fintype

variable [Fintype ι]

/-- The finite set of faces of a complex with decidable faces on a finite vertex type. -/
def faceSet (K : _root_.PreAbstractSimplicialComplex ι) [DecidablePred (· ∈ K)] :
    Finset (Finset ι) :=
  univ.filter (· ∈ K)

omit [DecidableEq ι] in
theorem mem_faceSet {K : _root_.PreAbstractSimplicialComplex ι} [DecidablePred (· ∈ K)]
    {ω : Finset ι} : ω ∈ faceSet K ↔ ω ∈ K := by
  simp [faceSet]

/-- Collapsibility of a complex with decidable faces on a finite vertex type, by the search. -/
def collapsibleDecide (K : _root_.PreAbstractSimplicialComplex ι) [DecidablePred (· ∈ K)] :
    Bool :=
  collapsibleSearch (faceSet K).card (faceSet K)

theorem collapsibleDecide_eq_true_iff (K : _root_.PreAbstractSimplicialComplex ι)
    [DecidablePred (· ∈ K)] : collapsibleDecide K = true ↔ Collapsible K :=
  collapsibleSearch_eq_true_iff _ K _ (fun _ => mem_faceSet.symm) (by omega)

end Fintype

instance linkDecidable {K : _root_.PreAbstractSimplicialComplex ι} [DecidablePred (· ∈ K)]
    (σ : Finset ι) : DecidablePred (· ∈ link K σ) := fun ρ =>
  decidable_of_iff (ρ ∈ K ∧ Disjoint ρ σ ∧ ρ ∪ σ ∈ K) mem_link.symm

/-- **Theorem 5.18**, decidability: an explicit decision procedure for local greatness. -/
def locallyGreatDecide {n : ℕ} (C : Code n) : Bool :=
  decide (∀ σ ∈ faceSet C.complex, σ ∉ C → collapsibleDecide (link C.complex σ) = true)

theorem locallyGreatDecide_eq_true_iff {n : ℕ} (C : Code n) :
    locallyGreatDecide C = true ↔ C.LocallyGreat := by
  simp only [locallyGreatDecide, decide_eq_true_eq, mem_faceSet, collapsibleDecide_eq_true_iff,
    Code.LocallyGreat, proposition_B_2]

end NeuralCodes
