module

public import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
public import TopComb.KTheory.HopfInvariantOne.CupProducts

/-!
# The restriction of cohomology classes to the sphere

Let `T` be the space which is obtained from the sphere `S^V` by attaching a cell of dimension `d`.

* `TopComb.KTheory.TwoCellSpace.cohomologyMap_base_surjective`: the restriction
  `Hᵐ(T; K) → Hᵐ(S^V; K)` is surjective for `m + 1 ≠ d`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Module TauCeti Topology Set Metric
open scoped OnePoint unitInterval

namespace TopComb.KTheory.TwoCellSpace

variable {V E T : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace T]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [T2Space T] (X : TwoCellSpace V E T)

/-- The open cell is an open subset of `T`. -/
theorem isOpenEmbedding_cell :
    IsOpenEmbedding fun x : ball (0 : E) 1 ↦ X.cell ⟨x, ball_subset_closedBall x.2⟩ := by
  have : ProperSpace V := FiniteDimensional.proper ℝ _
  have : ProperSpace E := FiniteDimensional.proper ℝ _
  have hx (x : ball (0 : E) 1) : ‖(x : E)‖ < 1 := mem_ball_zero_iff.1 x.2
  refine .of_continuous_injective_isOpenMap (by fun_prop) (fun x y h ↦ ?_) fun U hU ↦ ?_
  · exact Subtype.ext (congrArg (fun z : closedBall (0 : E) 1 ↦ (z : E))
      (X.cell_injective _ _ (hx x) h))
  · obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
    let C : Set T := range X.base ∪ X.cell '' {x | (x : E) ∉ U' ∩ ball (0 : E) 1}
    have hC : IsClosed C := (isCompact_range X.base.continuous).isClosed.union
      ((IsClosed.isCompact ((hU'.inter isOpen_ball).isClosed_compl.preimage
        continuous_subtype_val)).image X.cell.continuous).isClosed
    convert hC.isOpen_compl using 1
    ext t
    constructor
    · rintro ⟨x, hxU, rfl⟩ (⟨v, hv⟩ | ⟨y, hy, hxy⟩)
      · exact X.cell_ne_base _ v (hx x) hv.symm
      · rw [← X.cell_injective _ _ (hx x) hxy.symm] at hy
        exact hy ⟨hxU, x.2⟩
    · intro ht
      rcases X.exists_or t with ⟨v, rfl⟩ | ⟨x, rfl⟩
      · exact absurd (.inl ⟨v, rfl⟩) ht
      · have h : (x : E) ∈ U' ∩ ball (0 : E) 1 := not_not.1 fun h ↦ ht (.inr ⟨x, h, rfl⟩)
        exact ⟨⟨x, h.2⟩, h.1, rfl⟩

/-- The complement of the ball of radius `1 / 3` in the cell. -/
def collar : Set T := (X.cell '' {x | ‖(x : E)‖ ≤ 1 / 3})ᶜ

omit [FiniteDimensional ℝ V] in
theorem isOpen_collar : IsOpen X.collar := by
  have : ProperSpace E := FiniteDimensional.proper ℝ _
  exact (((isClosed_le (by fun_prop) continuous_const).isCompact).image
    X.cell.continuous).isClosed.isOpen_compl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [T2Space T] in
theorem base_mem_collar (v : OnePoint V) : X.base v ∈ X.collar := by
  rintro ⟨x, hx, h⟩
  exact X.cell_ne_base x v (lt_of_le_of_lt hx (by norm_num)) h

variable {K : Type} [CommRing K]

/-- The cohomology of `T` relative to the complement of a ball in the cell is zero outside the
dimension of the cell. -/
theorem subsingleton_cohomology_collar {m : ℕ} (hm : m ≠ finrank ℝ E) :
    Subsingleton ((TopPair.ofSubset (X := TopCat.of T) X.collar).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) m) := by
  let R := ModuleCat.of K K
  let g : TopCat.of (ball (0 : E) 1) ⟶ TopCat.of T :=
    TopCat.ofHom ⟨fun x ↦ X.cell ⟨x, ball_subset_closedBall x.2⟩, by fun_prop⟩
  let i : TopCat.of (ball (0 : E) 1) ⟶ TopCat.of E := TopCat.ofHom ⟨Subtype.val, by fun_prop⟩
  let B : Set (TopCat.of E) := (closedBall (0 : E) (1 / 3))ᶜ
  have hB : g ⁻¹' X.collar = i ⁻¹' B := by
    ext x
    refine not_congr ⟨?_, fun h ↦ ⟨⟨x.1, ball_subset_closedBall x.2⟩, mem_closedBall_zero_iff.1 h,
      rfl⟩⟩
    rintro ⟨y, hy, h⟩
    have h1 := X.cell_injective _ _ (mem_ball_zero_iff.1 x.2) h.symm
    rw [← h1] at hy
    exact mem_closedBall_zero_iff.2 hy
  have h1 := bijective_singularCohomologyMap_of_isOpenEmbedding R K R g X.isOpenEmbedding_cell
    X.isOpen_collar (eq_univ_of_forall fun t ↦ by
      by_contra h
      rw [mem_union, not_or] at h
      obtain ⟨x, hx, rfl⟩ := not_not.1 h.2
      exact h.1 ⟨⟨x, mem_ball_zero_iff.2 (lt_of_le_of_lt hx (by norm_num))⟩, rfl⟩) m
  have h2 := bijective_singularCohomologyMap_of_isOpenEmbedding R K R i
    isOpen_ball.isOpenEmbedding_subtypeVal (B := B) isClosed_closedBall.isOpen_compl
    (eq_univ_of_forall fun x ↦ by
      by_cases h : x ∈ B
      · exact .inr h
      · exact .inl ⟨⟨x, closedBall_subset_ball (by norm_num) (not_not.1 h)⟩, rfl⟩) m
  have h3 := isIso_singularCohomologyMap_compl_of_starConvex R K R
    ((convex_closedBall (0 : E) (1 / 3)).starConvex (mem_closedBall_self (by norm_num)))
    (mem_closedBall_self (by norm_num)) isBounded_closedBall m
  have h4 : Subsingleton ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularCohomology R
      K R m) := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_complSingleton_of_ne R R
      (OpenPartialHomeomorph.refl E) (mem_univ _) rfl hm)
  have h5 : Subsingleton ((TopPair.ofSubset B).singularCohomology R K R m) :=
    ((ConcreteCategory.isIso_iff_bijective _).1 h3).2.subsingleton
  have h6 : Subsingleton ((TopPair.ofSubset (g ⁻¹' X.collar)).singularCohomology R K R m) := by
    rw [hB]
    exact h2.2.subsingleton
  exact h1.1.subsingleton

/-- **The restriction to `S^V` is surjective** in cohomology in the degrees `m` with `m + 1 ≠ d`,
where `d` is the dimension of the cell. -/
theorem cohomologyMap_base_surjective {m : ℕ} (hm : m + 1 ≠ finrank ℝ E) :
    Function.Surjective (cohomologyMap (K := K) (TopCat.ofHom X.base) m) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ _
  obtain ⟨u, -, hu, hu', -⟩ := X.exists_pushSelfMap ⟨fun p ↦ p.2, by fun_prop⟩ fun _ ↦ rfl
  have hr (t : X.collar) : ∃ v, X.base v = u t := by
    obtain ⟨t, ht⟩ := t
    rcases X.base_or_polar t with ⟨v, rfl⟩ | ⟨r, x, -, rfl⟩
    · exact ⟨v, (hu v).symm⟩
    · refine ⟨_, (hu' r x ?_).symm⟩
      by_contra h
      exact ht ⟨_, (norm_polar r x).le.trans (not_le.1 h).le, rfl⟩
  choose r hr using hr
  have hrc : Continuous r := by
    rw [(X.base.continuous.isClosedEmbedding X.base_injective).isEmbedding.continuous_iff]
    exact (u.continuous.comp continuous_subtype_val).congr fun t ↦ (hr t).symm
  let P := TopPair.ofSubset (X := TopCat.of T) X.collar
  let ρ : TopCat.of X.collar ⟶ TopCat.of (OnePoint V) := TopCat.ofHom ⟨r, hrc⟩
  let i : TopCat.of (OnePoint V) ⟶ TopCat.of X.collar :=
    TopCat.ofHom ⟨fun v ↦ ⟨X.base v, X.base_mem_collar v⟩, by fun_prop⟩
  have hi : i ≫ ρ = 𝟙 _ := TopCat.ext fun v ↦ X.base_injective ((hr _).trans (hu v))
  intro y
  have hz : IsZero (P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (m + 1)) :=
    have := X.subsingleton_cohomology_collar (K := K) hm
    ModuleCat.isZero_of_subsingleton _
  have he : Epi (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) P.map m) :=
    (P.singularCohomology_exact_subspace (ModuleCat.of K K) K (ModuleCat.of K K) m (m + 1)).epi_f
      (hz.eq_of_tgt _ _)
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective _).1 he (cohomologyMap ρ m y)
  refine ⟨z, ?_⟩
  have h1 := ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (R := ModuleCat.of K K)
    (k := K) (M := ModuleCat.of K K) i P.map m) z
  have h2 := ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (R := ModuleCat.of K K)
    (k := K) (M := ModuleCat.of K K) i ρ m) y
  rw [hi, TopCat.singularCohomologyMap_id] at h2
  exact h1.trans ((congrArg (cohomologyMap i m) hz).trans h2.symm)

end TopComb.KTheory.TwoCellSpace
