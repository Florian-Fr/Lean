module

public import TopComb.Buildings.Basic
public import TopComb.Shelling.SimplicialComplex

/-!
# Shellings of buildings

Let `b` be a building of type `(W, S)` with `|S| = n + 1`, and `c₀` a chamber.

* `TopComb.Building.IsGeodesicFamily b c₀ F`: a finite list `F` of different chambers is geodesic if
  it is compatible with the weak order with least element `c₀` and contains with a chamber `c` and a
  descent `i` of `δ(c₀, c)` also a chamber adjacent to `c` that is closer to `c₀`.
* `TopComb.Building.IsGeodesicFamily.isShellingOrder`: the facets of such a family form a shelling.
  The restriction of the facet of `c` consists of the vertices whose types are descents of
  `δ(c₀, c)` (`TopComb.Building.IsGeodesicFamily.restrictionSet_eq`), and the facet of `c` is
  spanning if and only if every simple reflection is a descent of `δ(c₀, c)`.
* `TopComb.Building.isShellingOrder_of_linearExtension`: **if the set of the chambers is finite,
  then every linear extension of the weak order is a shelling** (A. Björner).
* `TopComb.Building.isShellable_complex`: a building with finitely many chambers is shellable.
* `TopComb.Building.hNumber_complex`: the `h`-numbers of the complex count the chambers `c` by the
  number of the descents of `δ(c₀, c)`.

## References

* A. Björner, *Some combinatorial and algebraic properties of Coxeter complexes and Tits buildings*,
  Adv. Math. 52 (1984), 173–212.
* P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Springer, 2008.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace TopComb

open Coxeter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

namespace Building

variable {cs : CoxeterSystem M W} {C : Type*} (b : Building cs C)

/-- A finite list of different chambers is **geodesic** with respect to the chamber `c₀` if it is
compatible with the weak order and if for every chamber `c` of the list and every descent `i` of
`δ(c₀, c)` it contains a chamber that is adjacent to `c` and closer to `c₀`. -/
structure IsGeodesicFamily (c₀ : C) {m : ℕ} (F : Fin m → C) : Prop where
  injective : Function.Injective F
  le_of_weakLE : ∀ i j, b.WeakLE c₀ (F i) (F j) → i ≤ j
  exists_adj : ∀ j, ∀ i ∈ descentSet cs (b.dist c₀ (F j)), ∃ k, b.dist (F j) (F k) = cs.simple i ∧
    b.WeakLE c₀ (F k) (F j)

variable {b}

namespace IsGeodesicFamily

variable {c₀ : C} {m : ℕ} {F : Fin m → C} [Fintype B]

variable (b) in
theorem _root_.TopComb.Building.vertexAt_mem_facet (c : C) (i : B) :
    ChamberSystem.vertexAt (fun i => b.residue {i}ᶜ) c i ∈ b.facet c :=
  b.vertexAt_mem_facet_iff.mpr ((b.residue _).refl _)

/-- Two adjacent chambers share all vertices except one. -/
theorem _root_.TopComb.Building.facet_diff_subset {c d : C} {i : B}
    (h : b.dist c d = cs.simple i) :
    (b.facet c : Set _) \ {ChamberSystem.vertexAt (fun i => b.residue {i}ᶜ) c i} ⊆ b.facet d := by
  rintro v ⟨hv, hvi⟩
  obtain ⟨-, hv⟩ := ChamberSystem.mem_face.mp hv
  rw [hv] at hvi ⊢
  refine b.vertexAt_mem_facet_iff.mpr ?_
  rw [residue_iff, h]
  refine cs.simple_mem_parabolic fun e => hvi ?_
  rw [Set.mem_singleton_iff.mp e]
  rfl

/-- For `j` and a descent `i` of `F j` an earlier chamber of the family shares all vertices of `F j`
except that of type `i`. -/
theorem exists_lt (hF : b.IsGeodesicFamily c₀ F) {j : Fin m} {i : B}
    (hi : i ∈ descentSet cs (b.dist c₀ (F j))) : ∃ k < j,
      (b.facet (F j) : Set _) \ {ChamberSystem.vertexAt (fun i => b.residue {i}ᶜ) (F j) i} ⊆
        b.facet (F k) := by
  obtain ⟨k, hk, hle⟩ := hF.exists_adj j i hi
  refine ⟨k, lt_of_le_of_ne (hF.le_of_weakLE _ _ hle) ?_, facet_diff_subset hk⟩
  rintro rfl
  rw [b.dist_self] at hk
  exact cs.simple_ne_one i hk.symm

/-- For `i < j` there is a descent of `F j` whose vertex does not belong to `F i`. -/
theorem exists_notMem (hF : b.IsGeodesicFamily c₀ F) {i j : Fin m} (hij : i < j) :
    ∃ s ∈ descentSet cs (b.dist c₀ (F j)),
      ChamberSystem.vertexAt (fun i => b.residue {i}ᶜ) (F j) s ∉ b.facet (F i) := by
  by_contra hno
  push Not at hno
  refine hij.not_ge (hF.le_of_weakLE j i (b.weakLE_of_disjoint
    (J := (descentSet cs (b.dist c₀ (F j)))ᶜ) disjoint_compl_right (b.residue_iff_forall.mpr
      fun s hs => ?_)))
  exact b.vertexAt_mem_facet_iff.mp (hno s (not_not.mp hs))

theorem isNonpureShellingOrder [Nonempty B] (hF : b.IsGeodesicFamily c₀ F) :
    IsNonpureShellingOrder fun j => b.facet (F j) := by
  refine ⟨fun j => ChamberSystem.face_nonempty.mpr univ_nonempty, fun i j hij => ?_,
    fun i j hij => ?_⟩
  · exact hF.injective (b.facet_injective (eq_of_subset_of_card_le hij (by simp)))
  · obtain ⟨s, hs, hsi⟩ := hF.exists_notMem hij
    obtain ⟨k, hk, hsub⟩ := hF.exists_lt hs
    exact ⟨k, hk, _, b.vertexAt_mem_facet _ _, hsi, hsub⟩

/-- **The facets of a geodesic family of chambers form a shelling.** -/
theorem isShellingOrder {n : ℕ} (hB : Fintype.card B = n + 1) (hF : b.IsGeodesicFamily c₀ F) :
    IsShellingOrder n fun j => b.facet (F j) := by
  have : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  exact isShellingOrder_iff_isNonpureShellingOrder.mpr ⟨hF.isNonpureShellingOrder, fun j => by
    rw [ChamberSystem.card_face, card_univ, hB]⟩

/-- **The restriction of a facet** consists of its vertices whose types are descents. -/
theorem mem_restrictionSet_iff (hF : b.IsGeodesicFamily c₀ F) {j : Fin m} {i : B} :
    ChamberSystem.vertexAt (fun i => b.residue {i}ᶜ) (F j) i ∈
      restrictionSet (fun j => b.facet (F j)) j ↔ i ∈ descentSet cs (b.dist c₀ (F j)) := by
  rw [PreAbstractSimplicialComplex.mem_restrictionSet_iff]
  refine ⟨fun ⟨_, k, hk, hsub⟩ => by_contra fun hi => ?_, fun hi =>
    ⟨b.vertexAt_mem_facet _ _, hF.exists_lt hi⟩⟩
  refine hk.not_ge (hF.le_of_weakLE j k (b.weakLE_of_disjoint (J := {i})
    (Set.disjoint_singleton_right.mpr hi) (b.residue_iff_forall.mpr fun s hs => ?_)))
  refine b.vertexAt_mem_facet_iff.mp (hsub ⟨?_, fun e => hs ?_⟩)
  · exact b.vertexAt_mem_facet _ _
  · exact (ChamberSystem.vertexAt_eq_vertexAt_iff.mp e).1

/-- The restriction of a facet is the face whose types are the descents. -/
theorem restrictionSet_eq (hF : b.IsGeodesicFamily c₀ F) (j : Fin m) {I : Finset B}
    (hI : (I : Set B) = descentSet cs (b.dist c₀ (F j))) :
    restrictionSet (fun j => b.facet (F j)) j = b.face (F j) I := by
  ext v
  constructor
  · intro hv
    obtain ⟨-, e⟩ := ChamberSystem.mem_face.mp (restrictionSet_subset _ j hv)
    rw [e] at hv ⊢
    exact ChamberSystem.vertexAt_mem_face.mpr
      ⟨hI.superset (hF.mem_restrictionSet_iff.mp hv), (b.residue _).refl _⟩
  · intro hv
    obtain ⟨hi, e⟩ := ChamberSystem.mem_face.mp hv
    rw [e]
    exact hF.mem_restrictionSet_iff.mpr (hI.subset hi)

/-- The facet of a chamber `c` is spanning if and only if every simple reflection is a descent of
`δ(c₀, c)`. -/
theorem restrictionSet_eq_facet_iff (hF : b.IsGeodesicFamily c₀ F) {j : Fin m} :
    restrictionSet (fun j => b.facet (F j)) j = b.facet (F j) ↔
      descentSet cs (b.dist c₀ (F j)) = Set.univ := by
  constructor
  · intro h
    exact Set.eq_univ_of_forall fun i => hF.mem_restrictionSet_iff.mp
      (h.superset (b.vertexAt_mem_facet _ _))
  · intro h
    exact hF.restrictionSet_eq j (by rw [h, coe_univ])

end IsGeodesicFamily

variable (b)

/-- Every finite set of chambers can be listed such that the lengths of the distances from `c₀` do
not decrease. Such a list is compatible with the weak order. -/
theorem exists_enumeration (c₀ : C) (T : Finset C) : ∃ F : Fin T.card → C, Function.Injective F ∧
    (∀ c, c ∈ T ↔ ∃ j, F j = c) ∧ ∀ i j, b.WeakLE c₀ (F i) (F j) → i ≤ j := by
  let e := T.equivFin.symm
  let ℓ (j : Fin T.card) : ℕ := cs.length (b.dist c₀ (e j))
  let σ := Tuple.sort ℓ
  have hinj : Function.Injective fun j => (e (σ j) : C) :=
    Subtype.val_injective.comp (e.injective.comp σ.injective)
  refine ⟨fun j => e (σ j), hinj, fun c => ⟨fun hc => ⟨σ.symm (e.symm ⟨c, hc⟩), by simp⟩, ?_⟩,
    fun i j hij => ?_⟩
  · rintro ⟨j, rfl⟩
    exact (e (σ j)).2
  · by_contra hlt
    have h₁ : ℓ (σ j) ≤ ℓ (σ i) := Tuple.monotone_sort ℓ (not_le.mp hlt).le
    have h₂ : ℓ (σ j) = ℓ (σ i) + cs.length (b.dist (e (σ i)) (e (σ j))) := hij
    have h₃ : cs.length (b.dist (e (σ i)) (e (σ j))) = 0 := by omega
    exact hlt (hinj (b.dist_eq_one_iff.mp (cs.length_eq_zero_iff.mp h₃))).le

section Finite

variable [Fintype B]

theorem mem_complex_iff {σ : Finset (ChamberSystem.Vertex fun i => b.residue {i}ᶜ)} :
    σ ∈ b.complex ↔ σ.Nonempty ∧ ∃ c, σ ⊆ b.facet c :=
  ChamberSystem.mem_complex_iff_exists_subset

/-- The complex of a building with `n + 1` types of vertices is pure of dimension `n`. -/
theorem isPure_complex {n : ℕ} (hB : Fintype.card B = n + 1) :
    b.complex.toPreAbstractSimplicialComplex.IsPure n :=
  ChamberSystem.isPure_complex hB

theorem complex_eq_ofFacets {m : ℕ} {F : Fin m → C} (hF : Function.Surjective F) :
    b.complex.toPreAbstractSimplicialComplex = ofFacets fun j => b.facet (F j) :=
  SetLike.ext fun _ => b.mem_complex_iff.trans
    ((and_congr_right fun _ => hF.exists.trans Iff.rfl).trans mem_ofFacets_iff.symm)

omit [Fintype B] in
/-- A list of all chambers that is compatible with the weak order is geodesic. -/
theorem isGeodesicFamily_of_surjective {c₀ : C} {m : ℕ} {F : Fin m → C}
    (hF : Function.Bijective F) (h : ∀ i j, b.WeakLE c₀ (F i) (F j) → i ≤ j) :
    b.IsGeodesicFamily c₀ F where
  injective := hF.1
  le_of_weakLE := h
  exists_adj j i hi := by
    obtain ⟨c, h₁, -, h₂, -⟩ := b.exists_weakLE_of_mem_descentSet hi
    obtain ⟨k, rfl⟩ := hF.2 c
    exact ⟨k, h₁, h₂⟩

/-- **Shellings of buildings.** Let `c₀` be a chamber of a building with finitely many chambers
`F 0, …, F (m - 1)`, listed in an order that extends the weak order with least element `c₀`. Then
the facets of these chambers in this order form a shelling. This is due to A. Björner, *Some
combinatorial and algebraic properties of Coxeter complexes and Tits buildings* (1984). -/
theorem isShellingOrder_of_linearExtension {n : ℕ} (hB : Fintype.card B = n + 1) {c₀ : C} {m : ℕ}
    {F : Fin m → C} (hF : Function.Bijective F)
    (h : ∀ i j, b.WeakLE c₀ (F i) (F j) → i ≤ j) : IsShellingOrder n fun j => b.facet (F j) :=
  (b.isGeodesicFamily_of_surjective hF h).isShellingOrder hB

omit [Fintype B] in
/-- For every chamber `c₀` of a building with finitely many chambers there is a list of the chambers
that is compatible with the weak order. -/
theorem exists_linearExtension [Finite C] (c₀ : C) : ∃ (m : ℕ) (F : Fin m → C),
    Function.Bijective F ∧ ∀ i j, b.WeakLE c₀ (F i) (F j) → i ≤ j := by
  have := Fintype.ofFinite C
  obtain ⟨F, h₁, h₂, h₃⟩ := b.exists_enumeration c₀ univ
  exact ⟨_, F, ⟨h₁, fun c => (h₂ c).mp (mem_univ c)⟩, h₃⟩

/-- **A building with finitely many chambers is shellable.** -/
theorem isShellable_complex [Finite C] {n : ℕ} (hB : Fintype.card B = n + 1) :
    b.complex.IsShellable n := by
  refine AbstractSimplicialComplex.isShellable_iff.mpr ?_
  rcases isEmpty_or_nonempty C with hC | ⟨⟨c₀⟩⟩
  · refine ⟨0, Fin.elim0, isShellingOrder_iff.mpr ⟨Fin.rec0, Fin.rec0⟩, ?_⟩
    exact SetLike.ext fun σ => ⟨fun hσ => ((b.mem_complex_iff.mp hσ).2.elim fun c _ => hC.elim c),
      fun hσ => (mem_ofFacets_iff.mp hσ).2.elim fun j _ => j.elim0⟩
  · obtain ⟨m, F, hF, h⟩ := b.exists_linearExtension c₀
    exact ⟨m, _, b.isShellingOrder_of_linearExtension hB hF h, b.complex_eq_ofFacets hF.2⟩

/-- **The `h`-numbers of a building** with finitely many chambers: `h_k` is the number of the
chambers `c` for which `δ(c₀, c)` has `k` descents. For the Coxeter complex of the symmetric group
these are the Eulerian numbers. -/
theorem hNumber_complex [Finite C] {n : ℕ} (hB : Fintype.card B = n + 1) (c₀ : C) (k : ℕ) :
    b.complex.toPreAbstractSimplicialComplex.hNumber (n + 1) k =
      (Nat.card {c : C // (descentSet cs (b.dist c₀ c)).ncard = k} : ℤ) := by
  classical
  obtain ⟨m, F, hF, h⟩ := b.exists_linearExtension c₀
  have hm : 0 < m := (hF.2 c₀).elim fun j _ => j.pos
  have hG := b.isGeodesicFamily_of_surjective hF h
  rw [b.complex_eq_ofFacets hF.2, (hG.isShellingOrder hB).hNumber_ofFacets hm, Nat.cast_inj,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((Equiv.ofBijective F hF).subtypeEquiv fun j => ?_)
  rw [hG.restrictionSet_eq j (I := (descentSet cs (b.dist c₀ (F j))).toFinset) (by simp),
    ChamberSystem.card_face, Set.ncard_eq_toFinset_card']
  rfl

end Finite

end Building

end TopComb
