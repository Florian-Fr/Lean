module

public import TopComb.EulerCharacteristicFibrations.ProperFibration
public import TauCeti.Topology.Homotopy.HurewiczFibration.LocallyTrivial
public import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# The Euler characteristic of a fibration over finitely many open cells

Let `(Y, B)` be a compact pair such that `Y` is obtained from `B` by adding finitely many open cells
one after the other: there are closed sets `B = Y₀ ⊆ Y₁ ⊆ ⋯ ⊆ Y_m = Y` with
`Y_i ∖ Y_{i-1} ≅ ℝ^{n_i}`
(`TopComb.IsCellExtension`). Finite relative CW-complexes are examples
(`TopComb.IsCellExtension.of_relCWComplex`).

Let `F : X → Y` be a map of compact Hausdorff spaces that is a Hurewicz fibration over `Y ∖ B`, with
all fibres over `Y ∖ B` homotopy equivalent to the compact Euclidean neighbourhood retract `Z`. Then
`(X, F⁻¹(B))` is of finite type and `χ(X, F⁻¹(B)) = χ(Z) χ(Y, B)`
(`TopComb.Cech.eulerChar_of_isHurewiczFibration`). Fibre bundles are a special case
(`TopComb.isHurewiczFibration_restrictPreimage_compl`), without a hypothesis on the structure group.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory TauCeti

universe u v

namespace TopComb

/-- **Extensions by open cells**: `IsCellExtension B C` means that there are sets
`B = C₀ ⊆ C₁ ⊆ ⋯ ⊆ C_m = C`, with `C₁, …, C_m` closed, such that every difference `C_i ∖ C_{i-1}` is
homeomorphic to some `ℝⁿ`. -/
inductive IsCellExtension {Y : Type u} [TopologicalSpace Y] (B : Set Y) : Set Y → Prop
  | base : IsCellExtension B B
  | attach {C D : Set Y} (n : ℕ) (hC : IsCellExtension B C) (hD : IsClosed D) (hCD : C ⊆ D)
      (e : Nonempty (↥(D \ C) ≃ₜ (Fin n → ℝ))) : IsCellExtension B D

namespace IsCellExtension

variable {Y : Type u} [TopologicalSpace Y] {B C : Set Y}

/-- The base is contained in an extension by cells. -/
theorem subset (h : IsCellExtension B C) : B ⊆ C := by
  induction h with
  | base => exact subset_rfl
  | attach n _ _ hCD _ ih => exact ih.trans hCD

/-- An extension by cells of a closed set is closed. -/
theorem isClosed (h : IsCellExtension B C) (hB : IsClosed B) : IsClosed C := by
  cases h with
  | base => exact hB
  | attach n _ hD _ _ => exact hD

open Topology.RelCWComplex Metric in
/-- **Finite relative CW-complexes are extensions by open cells** of their base. -/
theorem of_relCWComplex [T2Space Y] (C : Set Y) {D : Set Y} [RelCWComplex C D]
    [RelCWComplex.Finite C] : IsCellExtension D C := by
  classical
  have hfin (n : ℕ) : _root_.Finite (cell C n) := RelCWComplex.FiniteType.finite_cell n
  let S (m : ℕ) : Set Y := D ∪ ⋃ (k < m) (j : cell C k), closedCell k j
  -- an open cell is homeomorphic to `ℝⁿ`
  have hcell (n : ℕ) (j : cell C n) : Nonempty (↥(openCell n j) ≃ₜ (Fin n → ℝ)) := by
    have hs : (map n j).source = ball 0 1 := source_eq n j
    have ht : (map n j).target = openCell n j := by
      rw [openCell, ← hs, PartialEquiv.image_source_eq_target]
    let a : ↥(openCell n j) ≃ₜ ball (0 : Fin n → ℝ) 1 :=
      { toFun := fun x ↦ ⟨(map n j).symm x, hs.subset ((map n j).map_target (ht.superset x.2))⟩
        invFun := fun x ↦ ⟨map n j x, mem_image_of_mem _ x.2⟩
        left_inv := fun x ↦ Subtype.ext ((map n j).right_inv (ht.superset x.2))
        right_inv := fun x ↦ Subtype.ext ((map n j).left_inv (hs.superset x.2))
        continuous_toFun := ((continuousOn_symm n j).comp_continuous continuous_subtype_val
          fun x ↦ ht.superset x.2).subtype_mk _
        continuous_invFun := ((continuousOn n j).comp_continuous continuous_subtype_val
          fun x ↦ ball_subset_closedBall x.2).subtype_mk _ }
    exact ⟨a.trans Homeomorph.unitBall.symm⟩
  have hS (m : ℕ) (t : Finset (cell C m)) :
      IsClosed (S m ∪ ⋃ j ∈ t, closedCell m j) := by
    refine ((isClosedBase C).union ?_).union
      (t.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closedCell)
    exact (finite_lt_nat m).isClosed_biUnion fun k _ ↦
      isClosed_iUnion_of_finite fun _ ↦ isClosed_closedCell
  have hfront (m : ℕ) (j : cell C m) : cellFrontier m j ⊆ S m := by
    obtain ⟨I, hI⟩ := cellFrontier_subset_base_union_finite_closedCell m j
    refine hI.trans (union_subset_union_right _ ?_)
    exact iUnion₂_mono fun k _ ↦ iUnion_mono fun i ↦ iUnion_subset fun _ ↦ subset_rfl
  -- a cell meets the union of the base and the other cells of dimension `≤ m` in its boundary
  have hdisj (m : ℕ) (t : Finset (cell C m)) (j : cell C m) (hj : j ∉ t) :
      Disjoint (openCell m j) (S m ∪ ⋃ i ∈ t, closedCell m i) := by
    have hlt (k : ℕ) (hk : k < m ∨ k = m) (i : cell C k)
        (hne : (⟨m, j⟩ : Σ n, cell C n) ≠ ⟨k, i⟩) : Disjoint (openCell m j) (openCell k i) :=
      disjoint_openCell_of_ne hne
    have hSm : Disjoint (openCell m j) (S m) := by
      suffices h : ∀ k ≤ m, Disjoint (openCell m j) (S k) from h m le_rfl
      intro k
      induction k with
      | zero =>
        intro _
        simpa [S] using disjointBase m j
      | succ k ih =>
        intro hk
        refine disjoint_left.2 fun y hy h ↦ ?_
        rcases h with h | h
        · exact disjoint_left.1 (disjointBase m j) hy h
        · simp only [mem_iUnion] at h
          obtain ⟨l, hl, i, hi⟩ := h
          rw [← cellFrontier_union_openCell_eq_closedCell] at hi
          rcases hi with hi | hi
          · refine disjoint_left.1 (ih (by lia)) hy ?_
            refine (hfront l i hi).imp id fun h ↦ ?_
            simp only [mem_iUnion] at h ⊢
            obtain ⟨l', hl', h⟩ := h
            exact ⟨l', by lia, h⟩
          · refine disjoint_left.1 (disjoint_openCell_of_ne ?_) hy hi
            rintro h
            have := congrArg Sigma.fst h
            simp only at this
            lia
    refine disjoint_union_right.2 ⟨hSm, disjoint_iUnion₂_right.2 fun i hi ↦ ?_⟩
    rw [← cellFrontier_union_openCell_eq_closedCell]
    refine disjoint_union_right.2 ⟨hSm.mono_right (hfront m i), disjoint_openCell_of_ne ?_⟩
    rintro h
    obtain rfl : j = i := by simpa using h
    exact hj hi
  have hstep (m : ℕ) (h : IsCellExtension D (S m)) (t : Finset (cell C m)) :
      IsCellExtension D (S m ∪ ⋃ j ∈ t, closedCell m j) := by
    induction t using Finset.induction_on with
    | empty => simpa using h
    | insert j t hj ih =>
      refine ih.attach m (hS m _) (union_subset_union_right _ (biUnion_subset_biUnion_left
        fun i hi ↦ Finset.mem_insert_of_mem hi)) ?_
      have : (S m ∪ ⋃ i ∈ insert j t, closedCell m i) \ (S m ∪ ⋃ i ∈ t, closedCell m i) =
          openCell m j := by
        rw [Finset.set_biUnion_insert, ← cellFrontier_union_openCell_eq_closedCell]
        ext y
        have h₁ : y ∈ openCell m j → y ∉ S m ∪ ⋃ i ∈ t, closedCell m i :=
          fun hy ↦ disjoint_left.1 (hdisj m t j hj) hy
        have h₂ : y ∈ cellFrontier m j → y ∈ S m := fun hy ↦ hfront m j hy
        simp only [mem_sdiff, mem_union] at h₁ ⊢
        tauto
      rw [this]
      exact hcell m j
  have hSm (m : ℕ) : IsCellExtension D (S m) := by
    induction m with
    | zero => simpa [S] using IsCellExtension.base (B := D)
    | succ m ih =>
      have := Fintype.ofFinite (cell C m)
      convert hstep m ih Finset.univ using 1
      ext y
      simp only [S, mem_union, mem_iUnion, Finset.mem_univ, exists_prop, true_and,
        Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro (h | ⟨k, hk | rfl, h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨k, hk, h⟩)
        · exact Or.inr h
      · rintro ((h | ⟨k, hk, h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨k, Or.inl hk, h⟩
        · exact Or.inr ⟨m, Or.inr rfl, h⟩
  have hdim : ∀ᶠ n in Filter.atTop, IsEmpty (cell C n) :=
    RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 hdim
  have h : S m = C := by
    rw [← union (C := C)]
    refine congrArg (D ∪ ·) (Subset.antisymm ?_ ?_)
    · exact iUnion_mono fun k ↦ iUnion_subset fun _ ↦ subset_rfl
    · refine iUnion_subset fun k ↦ iUnion_subset fun j ↦ ?_
      have hk : k < m := by
        by_contra hk
        exact (hm k (by lia)).false j
      exact subset_iUnion₂_of_subset k hk (subset_iUnion _ j)
  exact h ▸ hSm m

end IsCellExtension

section Fibrations

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {F : X → Y} {S T : Set Y}

/-- A Hurewicz fibration over `T` restricts to one over every subset `S` of `T`. -/
theorem isHurewiczFibration_restrictPreimage_mono (hST : S ⊆ T)
    (h : IsHurewiczFibration.{u} (T.restrictPreimage F)) :
    IsHurewiczFibration.{u} (S.restrictPreimage F) := by
  let i : F ⁻¹' S → F ⁻¹' T := fun x ↦ ⟨x.1, hST x.2⟩
  have hi : Continuous i := by fun_prop
  refine isHurewiczFibration_iff.2 ⟨?_, fun A _ f H hH ↦ ?_⟩
  · exact continuous_induced_rng.2
      (continuous_subtype_val.comp (h.continuous.comp hi) : Continuous fun x ↦ F (i x).1)
  · obtain ⟨G, hG, hG₀⟩ := h.hasHomotopyLiftingProperty A ⟨fun a ↦ i (f a), by fun_prop⟩
      ⟨fun y ↦ ⟨(H y).1, hST (H y).2⟩, by fun_prop⟩ fun a ↦
        Subtype.ext (congrArg (fun y : S ↦ y.1) (hH a))
    have hG' (y) : F (G y).1 = (H y).1 := congrArg Subtype.val (congrFun hG y)
    exact ⟨⟨fun y ↦ ⟨(G y).1, by rw [mem_preimage, hG']; exact (H y).2⟩, by fun_prop⟩,
      funext fun y ↦ Subtype.ext (hG' y),
      fun a ↦ Subtype.ext (congrArg (fun x : F ⁻¹' T ↦ x.1) (hG₀ a))⟩

/-- **A fibre bundle over the complement of a set** is a Hurewicz fibration there, if the complement
is paracompact and normal. -/
theorem isHurewiczFibration_restrictPreimage_compl {B : Set Y} [NormalSpace ↥Bᶜ]
    [ParacompactSpace ↥Bᶜ] {Z : Type*} [TopologicalSpace Z]
    (h : ∀ y : ↥Bᶜ, ∃ e : Bundle.Trivialization Z (Bᶜ.restrictPreimage F), y ∈ e.baseSet) :
    IsHurewiczFibration.{u} (Bᶜ.restrictPreimage F) :=
  isHurewiczFibration_of_exists_trivialization h

end Fibrations

namespace Cech

section Pieces

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {A C D : Set X}

/-- For closed sets `C ⊆ D` the pair `(D, C)` is of finite type if and only if `((D ∖ C)⁺, ∞)` is,
and `χ(D, C) = χ((D ∖ C)⁺, ∞)`. -/
theorem eulerChar_diff (hC : IsClosed C) (hD : IsClosed D) :
    (CohomologyFG (OnePoint ↥(D \ C)) {OnePoint.infty} intCoeff.{u} ↔
      CohomologyFG ↥D (Subtype.val ⁻¹' C) intCoeff.{u}) ∧
      eulerChar ↥D (Subtype.val ⁻¹' C) = eulerChar (OnePoint ↥(D \ C)) {OnePoint.infty} := by
  have : CompactSpace ↥D := isCompact_iff_compactSpace.1 hD.isCompact
  let a : ↥(Subtype.val ⁻¹' C : Set ↥D)ᶜ ≃ₜ ↥(D \ C) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hC' : IsClosed (Subtype.val ⁻¹' C : Set ↥D) := hC.preimage continuous_subtype_val
  exact ⟨(cohomologyFG_iff_of_homeomorph a.onePointCongr
    (onePointCongr_preimage_infty a)).symm.trans (cohomologyFG_compactification_iff hC'),
    (eulerChar_compactification hC').trans (eulerChar_eq_of_homeomorph a.onePointCongr
      (onePointCongr_preimage_infty a))⟩

omit [CompactSpace X] in
/-- **Additivity** for `A ⊆ C ⊆ D` with `C` closed: if `(D, C)` and `(C, A)` are of finite type, so
is `(D, A)`, and `χ(D, A) = χ(D, C) + χ(C, A)`. -/
theorem eulerChar_triple_subsets (hC : IsClosed C) (hAC : A ⊆ C) (hCD : C ⊆ D)
    (h₁ : CohomologyFG ↥D (Subtype.val ⁻¹' C) intCoeff.{u})
    (h₂ : CohomologyFG ↥C (Subtype.val ⁻¹' A) intCoeff.{u}) :
    CohomologyFG ↥D (Subtype.val ⁻¹' A) intCoeff.{u} ∧
      eulerChar ↥D (Subtype.val ⁻¹' A) =
        eulerChar ↥D (Subtype.val ⁻¹' C) + eulerChar ↥C (Subtype.val ⁻¹' A) := by
  let a : ↥(Subtype.val ⁻¹' C : Set ↥D) ≃ₜ ↥C :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, hCD x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hC' : IsClosed (Subtype.val ⁻¹' C : Set ↥D) := hC.preimage continuous_subtype_val
  have hAC' : (Subtype.val ⁻¹' A : Set ↥D) ⊆ Subtype.val ⁻¹' C := preimage_mono hAC
  have h₃ := cohomologyFG_of_homeomorph a
    (A := Subtype.val ⁻¹' (Subtype.val ⁻¹' A : Set ↥D)) rfl h₂
  exact ⟨cohomologyFG_triple_middle hC' hAC' h₁ h₃, (eulerChar_triple hC' hAC' h₁ h₃).trans
    (congrArg _ (eulerChar_eq_of_homeomorph a rfl))⟩

omit [CompactSpace X] [T2Space X] in
/-- The pair `(X, X)` has zero cohomology. -/
theorem eulerChar_self (A : Set X) : CohomologyFG ↥A (Subtype.val ⁻¹' A) intCoeff.{u} ∧
    eulerChar ↥A (Subtype.val ⁻¹' A) = 0 := by
  have h (n : ℕ) := subsingleton_cohomology_of_eq_univ (G := PUnit.{1})
    (eq_univ_of_forall fun x : ↥A ↦ x.2 : (Subtype.val ⁻¹' A : Set ↥A) = univ) .rel intCoeff.{u} n
  refine ⟨⟨fun n ↦ ?_, 0, fun n _ ↦ h n⟩, ?_⟩
  · have := h n
    infer_instance
  · rw [eulerChar_eq_sum 0 fun n _ ↦ h n, Finset.sum_range_zero]

end Pieces

variable {X Y Z : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
  [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [CompactSpace Z]

/-- The product formula over the pieces of an extension by cells: if `C` is obtained from the closed
set `B` by adding finitely many open cells, then `(F⁻¹(C), F⁻¹(B))` and `(C, B)` are of finite type
and `χ(F⁻¹(C), F⁻¹(B)) = χ(Z) χ(C, B)`. -/
theorem eulerChar_of_isCellExtension (hZ : IsENR Z) (F : C(X, Y)) {B C : Set Y} (hB : IsClosed B)
    (hF : IsHurewiczFibration.{u} (Bᶜ.restrictPreimage F))
    (hFZ : ∀ y ∉ B, Nonempty (ContinuousMap.HomotopyEquiv {x // F x = y} Z))
    (hC : IsCellExtension B C) :
    CohomologyFG ↥(F ⁻¹' C) (Subtype.val ⁻¹' (F ⁻¹' B)) intCoeff.{u} ∧
      CohomologyFG ↥C (Subtype.val ⁻¹' B) intCoeff.{u} ∧
        eulerChar ↥(F ⁻¹' C) (Subtype.val ⁻¹' (F ⁻¹' B)) =
          eulerChar Z ∅ * eulerChar ↥C (Subtype.val ⁻¹' B) := by
  induction hC with
  | base =>
    refine ⟨(eulerChar_self _).1, (eulerChar_self _).1, ?_⟩
    rw [(eulerChar_self _).2, (eulerChar_self _).2, mul_zero]
  | @attach C D n hBC hD hCD e ih =>
    obtain ⟨e⟩ := e
    obtain ⟨h₁, h₂, h₃⟩ := ih
    have hCc := hBC.isClosed hB
    have hXC : IsClosed (F ⁻¹' C) := hCc.preimage F.continuous
    have hXD : IsClosed (F ⁻¹' D) := hD.preimage F.continuous
    have hsub : D \ C ⊆ Bᶜ := fun y hy h ↦ hy.2 (hBC.subset h)
    -- the cell itself
    have hpt : IsENR PUnit.{u + 1} := by
      refine isENR_of_retraction (F := Fin 0 → ℝ) (g := fun _ ↦ 0) (U := univ)
        (r := fun _ ↦ PUnit.unit) continuous_const isOpen_univ (fun _ ↦ mem_univ _)
        continuousOn_const fun _ ↦ rfl
    have hcell := eulerChar_onePoint_prod e hpt
    let j := Homeomorph.prodPUnit ↥(D \ C)
    have hU : CohomologyFG (OnePoint ↥(D \ C)) {OnePoint.infty} intCoeff.{u} :=
      (cohomologyFG_iff_of_homeomorph j.onePointCongr (onePointCongr_preimage_infty _)).1 hcell.1
    have hDC := eulerChar_diff hCc hD
    have hD' := eulerChar_triple_subsets hCc hBC.subset hCD (hDC.1.1 hU) h₂
    -- the part of the fibration over the cell
    have hp : IsHurewiczFibration.{u} ((D \ C).restrictPreimage F) :=
      isHurewiczFibration_restrictPreimage_mono hsub hF
    have hpp : IsProperMap ((D \ C).restrictPreimage F) :=
      F.continuous.isProperMap.restrictPreimage _
    let u₀ : ↥(D \ C) := e.symm 0
    obtain ⟨a⟩ := hFZ u₀ (hsub u₀.2)
    let b : ((D \ C).restrictPreimage F ⁻¹' {u₀}) ≃ₜ {x // F x = u₀} :=
      { toFun := fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, by rw [mem_preimage, x.2]; exact u₀.2⟩, Subtype.ext x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hO : IsLocallyClosed (F ⁻¹' (D \ C)) :=
      (hD.isLocallyClosed.inter hCc.isOpen_compl.isLocallyClosed).preimage F.continuous
    have : LocallyCompactSpace ↥(F ⁻¹' (D \ C)) := hO.locallyCompactSpace
    obtain ⟨h₄, h₅⟩ := eulerChar_onePoint_of_isHurewiczFibration e hZ hp hpp u₀
      (b.toHomotopyEquiv.trans a)
    have hXDC := eulerChar_diff hXC hXD
    have hX' := eulerChar_triple_subsets hXC (preimage_mono hBC.subset) (preimage_mono hCD)
      (hXDC.1.1 h₄) h₁
    refine ⟨hX'.1, hD'.1, ?_⟩
    rw [hX'.2, hD'.2, h₃, hXDC.2, hDC.2, mul_add,
      mul_comm (eulerChar Z ∅) (eulerChar (OnePoint _) _)]
    exact congrArg (· + _) h₅

/-- **The product formula for fibrations over finitely many open cells**: let `F : X → Y` be a map
of compact Hausdorff spaces and `B ⊆ Y` closed such that `Y` is obtained from `B` by adding finitely
many open cells. Suppose that `F` is a Hurewicz fibration over `Y ∖ B` whose fibres are homotopy
equivalent to a compact Euclidean neighbourhood retract `Z`. Then `(X, F⁻¹(B))` and `(Y, B)` are of
finite type and `χ(X, F⁻¹(B)) = χ(Z) χ(Y, B)`. -/
theorem eulerChar_of_isHurewiczFibration (hZ : IsENR Z) (F : C(X, Y)) {B : Set Y}
    (hB : IsClosed B) (hF : IsHurewiczFibration.{u} (Bᶜ.restrictPreimage F))
    (hFZ : ∀ y ∉ B, Nonempty (ContinuousMap.HomotopyEquiv {x // F x = y} Z))
    (hY : IsCellExtension B univ) :
    CohomologyFG X (F ⁻¹' B) intCoeff.{u} ∧ CohomologyFG Y B intCoeff.{u} ∧
      eulerChar X (F ⁻¹' B) = eulerChar Z ∅ * eulerChar Y B := by
  obtain ⟨h₁, h₂, h₃⟩ := eulerChar_of_isCellExtension hZ F hB hF hFZ hY
  refine ⟨(cohomologyFG_iff_of_homeomorph (Homeomorph.Set.univ X) rfl).1 h₁,
    (cohomologyFG_iff_of_homeomorph (Homeomorph.Set.univ Y) rfl).1 h₂, ?_⟩
  rw [← eulerChar_eq_of_homeomorph (Homeomorph.Set.univ X) (B := F ⁻¹' B) rfl,
    ← eulerChar_eq_of_homeomorph (Homeomorph.Set.univ Y) (B := B) rfl]
  exact h₃

end Cech

end TopComb
