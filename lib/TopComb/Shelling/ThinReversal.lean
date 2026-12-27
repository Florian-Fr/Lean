module

public import TopComb.Shelling.PartialShellings
public import TopComb.CellShelling.RegularSpheres
public import TopComb.Polytopes.Eulerian

/-!
# Shellings of thin posets can be reversed

A graded poset is thin if every interval of rank two has four elements. The poset of the faces of a
regular cell decomposition of a sphere, with a least and a greatest element, is thin.

* `TopComb.CellShelling.isEulerianRank_grade`: the rank function of an Eulerian poset is an Eulerian
  rank in the sense of `TopComb.CellShelling.IsEulerianRank`.
* `TopComb.CellShelling.isEulerianPoset_of_isShellable`: **a finite thin poset with a greatest
  element `⊤` is Eulerian if `P ∖ {⊤}` is shellable** as a poset of faces.
* `TopComb.CellShelling.isShelling_reverse_iff_of_isThinPoset`: **in a thin poset the reverse of a
  shelling of the boundary of `⊤` is a shelling.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Lemma 8.10.
* G. Danaraj, V. Klee, *Shellings of spheres and polytopes*, Duke Math. J. 41 (1974), 443–451.
-/

@[expose] public section

open Set OrderDual TopComb.LexShelling TauCeti.AbstractSimplicialComplex

namespace TopComb.CellShelling

variable {P : Type*} [PartialOrder P] [GradeOrder ℕ P]

/-- The rank function of an Eulerian poset is an Eulerian rank: every interval `[y, z]` with `y < z`
has as many elements of even rank as of odd rank. -/
theorem isEulerianRank_grade [LocallyFiniteOrder P] [DecidableEq P] (h : IsEulerianPoset P) :
    IsEulerianRank (grade ℕ : P → ℕ) := by
  intro y z hyz
  have h₁ := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) y z
  rw [ite_eq_right hyz.ne] at h₁
  rw [signedCard, ← Finset.coe_Icc, finsum_mem_coe_finset]
  have h₂ : ∑ x ∈ Finset.Icc y z, (-1 : ℤ) ^ grade ℕ x =
      (-1) ^ grade ℕ y * ∑ x ∈ Finset.Icc y z, IncidenceAlgebra.mu ℤ y x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hx, -⟩ := Finset.mem_Icc.1 hx
    rw [h y x hx, ← pow_add, Nat.add_sub_of_le (grade_mono hx)]
  rw [h₂, h₁, mul_zero]

variable [Finite P] [OrderTop P]

omit [GradeOrder ℕ P] in
/-- The intervals of a poset `P` with a shelling of `P ∖ {⊤}` have such shellings. -/
theorem isShellable_Iio_top_Icc (h : IsShellable (Iio (⊤ : P))) (y z : P) [Fact (y ≤ z)] :
    IsShellable (Iio (⊤ : Icc y z)) := by
  have : Fact (toDual z ≤ toDual y) := ⟨toDual_le_toDual.mpr (Fact.out : y ≤ z)⟩
  let φ : (Icc y z)ᵒᵈ ≃o Icc (toDual z) (toDual y) :=
    { toFun := fun x => ⟨toDual (ofDual x).1, (ofDual x).2.2, (ofDual x).2.1⟩
      invFun := fun x => toDual ⟨ofDual x.1, x.2.2, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  refine isShellable_Iio_top_iff.mpr (((isShellable_Iio_top_iff.mp h).Icc _ _).of_orderEmbedding
    φ.toOrderEmbedding ?_)
  rw [show range φ.toOrderEmbedding = univ from φ.surjective.range_eq]
  exact ordConnected_univ

/-- The open intervals of a finite thin poset with a shelling of `P ∖ {⊤}` are combinatorial
spheres. -/
theorem isCombinatorialSphere_orderComplex_Ioo [DecidableEq P] (hP : Order.IsThinPoset P)
    (h : IsShellable (Iio (⊤ : P))) {y z : P} (hyz : y ≤ z) {d : ℕ}
    (hd : grade ℕ z = grade ℕ y + d + 2) :
    (orderComplex (Ioo y z)).toPreAbstractSimplicialComplex.IsCombinatorialSphere d := by
  have : Fact (y ≤ z) := ⟨hyz⟩
  let _ : GradeOrder ℕ (Icc y z) := Order.gradeOrderOrdConnected ordConnected_Icc
  let e : Ioo y z ≃o Ioo (⊥ : Icc y z) ⊤ :=
    { toFun := fun x => ⟨⟨x.1, x.2.1.le, x.2.2.le⟩, x.2.1, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.2.1, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  refine isCombinatorialSphere_orderComplex_Ioo_of_isThinPoset hP hyz hd
    ((Order.OrderIso.isShellable_orderComplex_iff e).mpr ?_)
  rw [AbstractSimplicialComplex.isShellable_def, isShellable_iff_isNonpureShellable]
  refine ⟨(isShellable_Iio_top_Icc h y z).isNonpureShellable_orderComplex_Ioo, ?_⟩
  have h := Order.isPure_orderComplex_Ioo (⊥ : Icc y z) ⊤
  rwa [show grade ℕ (⊤ : Icc y z) - grade ℕ (⊥ : Icc y z) - 2 = d by
    change grade ℕ z - grade ℕ y - 2 = d
    omega] at h

/-- **Shellable thin posets are Eulerian.** Let `P` be a finite graded thin poset with a greatest
element, and let `P ∖ {⊤}` have a shelling as a poset of faces. Then `P` is Eulerian. -/
theorem isEulerianPoset_of_isShellable [LocallyFiniteOrder P] [DecidableEq P]
    (hP : Order.IsThinPoset P) (h : IsShellable (Iio (⊤ : P))) : IsEulerianPoset P := by
  intro y z hyz
  rcases hyz.eq_or_lt with rfl | hlt
  · simp
  · have hr : grade ℕ y < grade ℕ z := grade_strictMono hlt
    rw [AcyclicCat.mu_eq_reducedEulerChar ℤ hlt, Int.cast_id,
      AbstractSimplicialComplex.reducedEulerChar_def,
      PreAbstractSimplicialComplex.reducedEulerChar_def]
    obtain ⟨k, hk⟩ : ∃ k, grade ℕ z = grade ℕ y + k + 1 := ⟨grade ℕ z - grade ℕ y - 1, by omega⟩
    rw [show grade ℕ z - grade ℕ y = k + 1 by omega]
    rcases k with _ | d
    · have : IsEmpty (Ioo y z) := ⟨fun x => by
        have h₁ : grade ℕ y < grade ℕ x.1 := grade_strictMono x.2.1
        have h₂ : grade ℕ x.1 < grade ℕ z := grade_strictMono x.2.2
        omega⟩
      have hbot : (orderComplex (Ioo y z)).toPreAbstractSimplicialComplex = ⊥ := by
        refine SetLike.ext fun σ => ⟨fun h => ?_, fun h => False.elim h⟩
        obtain ⟨x, -⟩ := (mem_orderComplex_iff.1 h).1
        exact isEmptyElim x
      rw [hbot, PreAbstractSimplicialComplex.eulerChar_bot]
      norm_num
    · rw [PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.eulerChar_eq
        (isCombinatorialSphere_orderComplex_Ioo hP h hyz (d := d) (by omega))]
      ring

/-- The rank function of a finite thin poset with a shelling of `P ∖ {⊤}` is an Eulerian rank. -/
theorem isEulerianRank_grade_of_isShellable (hP : Order.IsThinPoset P)
    (h : IsShellable (Iio (⊤ : P))) : IsEulerianRank (grade ℕ : P → ℕ) := by
  classical
  have := Fintype.ofFinite P
  let _ : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  exact isEulerianRank_grade (isEulerianPoset_of_isShellable hP h)

/-- **Reversal of shellings** (G. M. Ziegler, *Lectures on Polytopes*, Lemma 8.10, for polytopes).
Let `P` be a finite graded thin poset with a greatest element, for instance the poset of the faces
of a regular cell decomposition of a sphere with two elements added. A list is a shelling of
`P ∖ {⊤}` if and only if the reversed list is. -/
theorem isShelling_reverse_iff_of_isThinPoset (hP : Order.IsThinPoset P) {l : List P} :
    IsShelling (Iio (⊤ : P)) l.reverse ↔ IsShelling (Iio (⊤ : P)) l :=
  ⟨fun h => by simpa using h.reverse (isEulerianRank_grade_of_isShellable hP ⟨_, h⟩),
    fun h => h.reverse (isEulerianRank_grade_of_isShellable hP ⟨_, h⟩)⟩

end TopComb.CellShelling
