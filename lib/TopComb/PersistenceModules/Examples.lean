module

public import TopComb.PersistenceModules.Isometry
public import TopComb.PersistenceModules.SimplexBars

/-!
# Two examples of barcodes

* `interleavingDist_Ico_Ico`: the interleaving distance of the interval modules of `[0, 6)` and
  `[1, 8)` over the real line is `2`, by the isometry theorem.
* `nonempty_edgeDecomposition`: the edge with two vertices of weight `0` and the 1-simplex of
  weight `1` has the barcode `[0, ∞)`, `[0, 1)` in degree zero, by the pairing of simplices.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Set PreAbstractSimplicialComplex
open scoped ENNReal NNReal

namespace TopComb.PersistenceModules

/-- The bottleneck distance of the barcodes that consist of the bar `[0, 6)` and of the bar `[1, 8)`
is `2`: the end points differ by `1` and `2`, and the bars are not `δ`-short for `δ < 3`. -/
theorem bottleneckDist_Ico_Ico :
    bottleneckDist (fun _ : Unit ↦ Ico (0 : ℝ) 6) (fun _ : Unit ↦ Ico (1 : ℝ) 8) = 2 := by
  refine le_antisymm ?_ (le_of_not_gt fun h ↦ ?_)
  · refine bottleneckDist_le (δ := 2) (m := PEquiv.refl Unit)
      ⟨fun _ ↦ ?_, fun a h ↦ ?_, fun a h ↦ ?_⟩
    · exact (isClose_Ico_iff (by norm_num) (by norm_num)).2 (by norm_num [abs_le])
    · exact absurd rfl (h a)
    · exact absurd rfl (h a)
  · obtain ⟨δ, hδ, m, hm⟩ := bottleneckDist_lt_iff.1 h
    have hδ' : (δ : ℝ) < 2 := by exact_mod_cast hδ
    by_cases hab : ∃ a b, b ∈ m a
    · obtain ⟨a, b, hab⟩ := hab
      have h1 := ((isClose_Ico_iff (by norm_num) (by norm_num)).1 (hm.isClose hab)).2
      norm_num [abs_le] at h1
      linarith
    · have h1 : (6 : ℝ) - 0 ≤ 2 * (δ : ℝ) := (isShort_Ico_iff (by norm_num) δ.2).1
        (hm.isShort_left () fun b hb ↦ hab ⟨_, b, hb⟩)
      linarith

/-- The interleaving distance of the interval modules of `[0, 6)` and `[1, 8)` is `2`. -/
theorem interleavingDist_Ico_Ico (k : Type) [Field k] :
    realInterleavingDist (intervalModule k (Ico (0 : ℝ) 6)) (intervalModule k (Ico (1 : ℝ) 8)) =
      2 := by
  have h1 := (barcodeDecomposition k fun _ : Unit ↦ Ico (0 : ℝ) 6).isPointwiseFinite
    fun _ ↦ toFinite _
  have h2 := (barcodeDecomposition k fun _ : Unit ↦ Ico (1 : ℝ) 8).isPointwiseFinite
    fun _ ↦ toFinite _
  exact (interleavingDist_eq_bottleneckDist (barcodeDecomposition k _)
    (barcodeDecomposition k _)).trans bottleneckDist_Ico_Ico

/-! ### An edge -/

/-- The simplicial complex of an edge with the vertices `0` and `1`. -/
abbrev edgeComplex : PreAbstractSimplicialComplex (Fin 2) := ⊤

/-- The weight of a simplex of the edge is its dimension. -/
def edgeWeight (σ : Finset (Fin 2)) : ℝ := σ.card - 1

theorem isFaceMonotone_edgeWeight : edgeComplex.IsFaceMonotone edgeWeight :=
  fun _ _ _ _ h ↦ sub_le_sub_right (Nat.cast_le.2 (Finset.card_le_card h)) 1

/-- An order of the simplices of the edge: `{0}`, `{1}`, `{0, 1}`. -/
def edgeOrder (σ : Finset (Fin 2)) : ℕ := 2 * σ.card + if 1 ∈ σ then 1 else 0

theorem edgeOrder_injOn : InjOn edgeOrder edgeComplex.faces := by
  have : ∀ σ τ : Finset (Fin 2), edgeOrder σ = edgeOrder τ → σ = τ := by decide
  exact fun σ _ τ _ ↦ this σ τ

/-- The two vertices of the edge. -/
def edgeVertex (i : Fin 2) : edgeComplex.Simplex 0 :=
  ⟨{i}, Finset.singleton_nonempty i, Finset.card_singleton i⟩

theorem edgeVertex_bijective : Function.Bijective edgeVertex := by
  constructor
  · exact fun i j h ↦ Finset.singleton_injective (congrArg Subtype.val h)
  · rintro ⟨σ, hσ, h⟩
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
    exact ⟨i, rfl⟩

/-- The 1-simplex of the edge. -/
def edgeSimplex : edgeComplex.Simplex 1 := ⟨Finset.univ, Finset.univ_nonempty, rfl⟩

theorem eq_edgeSimplex (τ : edgeComplex.Simplex 1) : τ = edgeSimplex :=
  Subtype.ext ((Finset.card_eq_iff_eq_univ _).1 τ.2.2)

theorem zmodTwoBoundary_edge (c : edgeComplex.ZModTwoChain 1) (i : Fin 2) :
    edgeComplex.zmodTwoBoundary 0 c (edgeVertex i) = c edgeSimplex := by
  have hc : c = Finsupp.single edgeSimplex (c edgeSimplex) := by
    ext τ
    rw [eq_edgeSimplex τ, Finsupp.single_eq_same]
  rw [hc, zmodTwoBoundary_single, Finsupp.smul_apply,
    zmodTwoBoundaryCell_apply_of_subset (Finset.subset_univ _), Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

/-- The vertex `0` has no partner. -/
theorem not_isPersistencePair_edge (τ : edgeComplex.Simplex 1) :
    ¬ IsPersistencePair edgeOrder (edgeVertex 0) τ := by
  rintro ⟨⟨c, ⟨e, -, rfl⟩, h1, h2⟩, -⟩
  have h3 := h2 (edgeVertex 1) (by decide)
  rw [zmodTwoBoundary_edge] at h1 h3
  exact h1 h3

/-- The vertex `1` is paired with the 1-simplex. -/
theorem isPersistencePair_edge : IsPersistencePair edgeOrder (edgeVertex 1) edgeSimplex := by
  have hK : edgeComplex.faces.Finite := toFinite _
  have h : ¬ IsPositive edgeOrder edgeSimplex := by
    rintro ⟨c, hc, h1, -⟩
    rw [simplicialCycles_succ, LinearMap.mem_ker] at hc
    exact h1 (by rw [← zmodTwoBoundary_edge c 0, hc]; rfl)
  obtain ⟨σ, hσ⟩ := (exists_isPersistencePair_iff hK edgeOrder_injOn edgeSimplex).2 h
  obtain ⟨i, rfl⟩ := edgeVertex_bijective.2 σ
  fin_cases i
  · exact (not_isPersistencePair_edge _ hσ).elim
  · exact hσ

/-- **The barcode of an edge.** The persistent homology in degree zero of the edge, filtered by the
dimension of the simplices, has the bars `[0, ∞)` and `[0, 1)`: at `0` there are two components, and
one of them disappears at `1`. -/
theorem nonempty_edgeDecomposition :
    Nonempty (IntervalDecomposition
      (edgeComplex.persistentHomologyDiagram isFaceMonotone_edgeWeight 0)
      ![Ici (0 : ℝ), Ico (0 : ℝ) 1]) := by
  obtain ⟨D⟩ := nonempty_simplexDecomposition (toFinite _) isFaceMonotone_edgeWeight
    edgeOrder_injOn (fun σ _ τ _ h ↦ by
      have h' : σ.card < τ.card := by
        rw [edgeWeight, edgeWeight, sub_lt_sub_iff_right] at h
        exact_mod_cast h
      rw [edgeOrder, edgeOrder]
      split_ifs <;> omega) 0
  let e : {σ : edgeComplex.Simplex 0 // IsPositive edgeOrder σ} ≃ Fin 2 :=
    (Equiv.subtypeUnivEquiv isPositive_zero).trans (Equiv.ofBijective _ edgeVertex_bijective).symm
  refine ⟨D.reindex e fun σ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := e.symm.surjective σ
  rw [e.apply_symm_apply]
  have hv (i : Fin 2) : edgeWeight (edgeVertex i).1 = 0 := by simp [edgeWeight, edgeVertex]
  have he : edgeWeight edgeSimplex.1 = 1 := by norm_num [edgeWeight, edgeSimplex]
  fin_cases i
  · exact ((simplexBar_eq_Ici not_isPersistencePair_edge).trans (congrArg Ici (hv 0))).symm
  · exact ((simplexBar_eq_Ico edgeOrder_injOn isPersistencePair_edge).trans
      (congrArg₂ Ico (hv 1) he)).symm

end TopComb.PersistenceModules
