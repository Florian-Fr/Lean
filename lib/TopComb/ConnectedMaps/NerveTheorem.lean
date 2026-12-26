module

public import TopComb.Carriers.NerveTheorem
public import TopComb.CW.BarycentricSubdivision
public import TopComb.ConnectedMaps.Gluing
public import TopComb.ConnectedMaps.Relations

/-!
# The nerve theorem for highly connected intersections

Let a simplicial complex or a regular CW complex `X` be the union of a family of subcomplexes such
that every nonempty intersection of `t` of them is `(k - t + 1)`-connected, for all `t ≥ 1`. Then
there is a `(k + 1)`-connected map from `X` to the nerve of the family. In particular, `X` and the
nerve have isomorphic homotopy groups `π_j` for `j ≤ k`, and `X` is `k`-connected if and only if the
nerve is. The complex and the family may be infinite, and a cell may lie in infinitely many of the
subcomplexes.

In the statements `n` is `k + 1`, and `IsConnBelow n` is `(n - 1)`-connectedness.

* `TopComb.ConnectedMaps.exists_isNConnected_nerve_of_isLowerSet`: a poset that is covered by lower
  sets.
* `TopComb.ConnectedMaps.exists_isNConnected_subcomplexNerve`,
  `TopComb.ConnectedMaps.exists_isNConnected_nerve_of_cover`: simplicial complexes.
* `TopComb.ConnectedMaps.exists_isNConnected_nerve_of_subcomplexes`: regular CW complexes.

If all intersections are contractible, then the complex is homotopy equivalent to the nerve
(`TopComb.Carriers.NerveTheorem`). For finite families and vertex sets in `Type`, the equivalence of
`k`-connectedness is also `TopComb.Nerve.connGE_realization_iff_nerve`.

For the proof consider the relation between the faces `σ` of the complex and the faces `J` of the
nerve that `σ` lies in `A i` for some `i ∈ J`. For fixed `σ` the faces `J` form a contractible
poset. For fixed `J` the faces `σ` form the union of the `A i` with `i ∈ J`, which is
`k`-connected by the gluing lemma for finite covers.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Theorem 10.6 (ii) and p. 1850.
* A. Björner, *Nerves, fibers and homotopy groups*, J. Combin. Theory Ser. A 102 (2003), 88–93.
-/

@[expose] public section

noncomputable section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike
open TauCeti.AbstractSimplicialComplex TopologicalSpace TopComb.Nerve TopComb.Carriers
open scoped ContinuousMap

namespace TopComb.ConnectedMaps

attribute [local instance] Classical.decEq Classical.propDecidable

/-! ### Posets covered by lower sets -/

section Poset

variable {X ι : Type*} [PartialOrder X]

/-- A union of finitely many lower sets, such that every intersection of `t ≥ 1` of them is
`(n - t)`-connected, is `(n - 1)`-connected. -/
theorem isConnBelow_orderComplex_biUnion {A : ι → Set X} (hA : ∀ i, IsLowerSet (A i))
    {J : Finset ι} (hJ : J.Nonempty) {n : ℕ} (h : ∀ T ⊆ J, T.Nonempty →
      IsConnBelow (n + 1 - T.card) (orderComplex {x // ∀ i ∈ T, x ∈ A i}).Realization) :
    IsConnBelow n (orderComplex {x // ∃ i ∈ J, x ∈ A i}).Realization := by
  let C := (orderComplex X).toPreAbstractSimplicialComplex
  have h1 := isConnBelow_poly_biSup (V := X) ⊤ hJ (A := fun i => fullSub C (A i)) (c := n)
    fun T hT hTne _ => by
      have hT' : (⨅ i ∈ T, fullSub C (A i)) = fullSub C {x | ∀ i ∈ T, x ∈ A i} := by
        refine SetLike.ext fun σ => ?_
        rw [Nerve.mem_iInf_finset]
        constructor
        · rintro ⟨-, hσ⟩
          obtain ⟨i, hi⟩ := hTne
          exact ⟨(hσ i hi).1, fun x hx j hj => (hσ j hj).2 hx⟩
        · exact fun hσ => ⟨(C.isRelLowerSet_faces hσ.1).1, fun i hi =>
            ⟨hσ.1, fun x hx => hσ.2 hx i hi⟩⟩
      rw [hT']
      exact isConnBelow_poly_fullSub_iff.2 (h T hT hTne)
  have hU : (⨆ i ∈ J, fullSub C (A i)) = fullSub C {x | ∃ i ∈ J, x ∈ A i} := by
    refine SetLike.ext fun σ => ?_
    simp only [mem_iSup_iff, exists_prop]
    constructor
    · rintro ⟨i, hi, hσ⟩
      exact ⟨hσ.1, fun x hx => ⟨i, hi, hσ.2 hx⟩⟩
    · rintro ⟨hσ, hσJ⟩
      have hσ' := mem_orderComplex_iff'.1 hσ
      obtain ⟨m, hm, hmax⟩ := σ.exists_maximal hσ'.1
      obtain ⟨i, hi, hmi⟩ := hσJ hm
      exact ⟨i, hi, hσ, fun x hx => hA i ((hσ'.2 x hx m hm).elim id fun h => hmax hx h) hmi⟩
  rw [hU] at h1
  exact isConnBelow_poly_fullSub_iff.1 h1

/-- **The nerve theorem for posets with highly connected intersections.** Let a poset `X` be the
union of a family of lower sets `A i`, and let `N` be the nerve of the family: a nonempty finite set
`J` of indices is a face if the sets `A i` with `i ∈ J` have a common element. If for every
face `J` of the nerve with `t` elements the intersection of the `A i` with `i ∈ J` is
`(n - t)`-connected, then there is an `n`-connected map from the order complex of `X` to `N`. The
poset and the family may be infinite. -/
theorem exists_isNConnected_nerve_of_isLowerSet {A : ι → Set X} (hA : ∀ i, IsLowerSet (A i))
    (hcover : ∀ x, ∃ i, x ∈ A i) {N : PreAbstractSimplicialComplex ι}
    (hN : ∀ J, J ∈ N ↔ J.Nonempty ∧ ∃ x, ∀ i ∈ J, x ∈ A i) {n : ℕ}
    (h : ∀ J ∈ N,
      IsConnBelow (n + 1 - J.card) (orderComplex {x // ∀ i ∈ J, x ∈ A i}).Realization) :
    ∃ f : C((orderComplex X).Realization, Poly N), f.IsNConnected n := by
  obtain ⟨f, hf⟩ := exists_isNConnected_of_relation' (n := n)
    (R := fun (x : X) (J : Face N) => ∃ i ∈ J.1, x ∈ A i)
    (fun hx hJ ⟨i, hi, hxi⟩ => ⟨i, face_le_iff.1 hJ hi, hA i hx hxi⟩) (fun x => by
      -- the faces of the nerve all of whose members contain `x`
      let D : Type _ := {J : Face N // ∀ i ∈ J.1, x ∈ A i}
      have : Nonempty D := by
        obtain ⟨i, hi⟩ := hcover x
        have hi' : ∀ j ∈ ({i} : Finset ι), x ∈ A j := fun j hj => Finset.mem_singleton.1 hj ▸ hi
        exact ⟨⟨⟨{i}, (hN _).2 ⟨Finset.singleton_nonempty i, x, hi'⟩⟩, hi'⟩⟩
      have : IsDirectedOrder D := ⟨by
        rintro ⟨⟨J, hJ⟩, hxJ⟩ ⟨⟨I, hI⟩, hxI⟩
        have h : ∀ i ∈ J ∪ I, x ∈ A i := fun i hi =>
          (Finset.mem_union.1 hi).elim (hxJ i) (hxI i)
        exact ⟨⟨⟨J ∪ I, (hN _).2 ⟨((hN J).1 hJ).1.mono Finset.subset_union_left, x, h⟩⟩, h⟩,
          (Finset.subset_union_left : J ⊆ J ∪ I), (Finset.subset_union_right : I ⊆ J ∪ I)⟩⟩
      have : ContractibleSpace (orderComplex D).Realization :=
        contractibleSpace_orderComplex_of_isDirected
      let inc : D →o {J : Face N // ∃ i ∈ J.1, x ∈ A i} :=
        ⟨fun J => ⟨J.1, ((hN _).1 J.1.2).1.choose, ((hN _).1 J.1.2).1.choose_spec,
          J.2 _ ((hN _).1 J.1.2).1.choose_spec⟩, fun _ _ h => h⟩
      let ret : {J : Face N // ∃ i ∈ J.1, x ∈ A i} →o D :=
        ⟨fun J => ⟨⟨J.1.1.filter (x ∈ A ·), (hN _).2 ⟨by
            obtain ⟨i, hi, hx⟩ := J.2
            exact ⟨i, Finset.mem_filter.2 ⟨hi, hx⟩⟩, x, fun i hi => (Finset.mem_filter.1 hi).2⟩⟩,
          fun i hi => (Finset.mem_filter.1 hi).2⟩, fun _ _ h => Finset.filter_subset_filter _ h⟩
      exact contractibleSpace_orderComplex_of_ge inc ret fun J => Finset.filter_subset _ _)
    fun J => isConnBelow_orderComplex_biUnion hA ((hN _).1 J.2).1 fun T hT hTne =>
      h T ((N.isRelLowerSet_faces J.2).2 hT hTne)
  exact ⟨ContinuousMap.comp ⟨_, (orderComplexFaceHomeomorph N).continuous⟩ f,
    ((orderComplexFaceHomeomorph N).toHomotopyEquiv.isWeakHomotopyEquivalence
      |>.isNConnected_comp_iff).2 hf⟩

end Poset

/-! ### Simplicial complexes -/

section Simplicial

variable {V ι : Type*}

/-- **The nerve theorem for simplicial complexes with highly connected intersections**
(A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, Theorem 10.6 (ii) and p. 1850).
Let `A` be a family of subcomplexes of a simplicial complex `K` such that every face of `K` is a
face of some `A i`. If for every face `J` of the nerve with `t` elements the intersection of the
`A i` with `i ∈ J` is `(n - t)`-connected, then there is an `n`-connected map from `K` to the nerve.
The complex and the family may be infinite. -/
theorem exists_isNConnected_subcomplexNerve {K : PreAbstractSimplicialComplex V}
    (A : ι → PreAbstractSimplicialComplex V) (hA : ∀ i, A i ≤ K) (hcover : ∀ σ ∈ K, ∃ i, σ ∈ A i)
    {n : ℕ} (h : ∀ J ∈ subcomplexNerve A, IsConnBelow (n + 1 - J.card) (Poly (commonFaces A J))) :
    ∃ f : C(Poly K, Poly (subcomplexNerve A)), f.IsNConnected n := by
  obtain ⟨f, hf⟩ := exists_isNConnected_nerve_of_isLowerSet (X := Face K) (n := n)
    (A := fun i => {σ | σ.1 ∈ A i}) (N := subcomplexNerve A)
    (fun i σ τ hτσ hσ => ((A i).isRelLowerSet_faces hσ).2 hτσ (K.isRelLowerSet_faces τ.2).1)
    (fun σ => hcover σ.1 σ.2) (fun J => and_congr_right fun ⟨j, hj⟩ =>
      ⟨fun ⟨σ, hσ⟩ => ⟨⟨σ, hA j (hσ j hj)⟩, hσ⟩, fun ⟨σ, hσ⟩ => ⟨σ.1, hσ⟩⟩) fun J hJ => by
      let e : {σ : Face K // ∀ i ∈ J, σ.1 ∈ A i} ≃o Face (commonFaces A J) :=
        { toFun := fun σ => ⟨σ.1.1, (K.isRelLowerSet_faces σ.1.2).1, σ.2⟩
          invFun := fun σ => ⟨⟨σ.1, hA _ (σ.2.2 _ hJ.1.choose_spec)⟩, σ.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact (IsConnBelow.homeomorph_iff ((orderComplexHomeomorphOfOrderIso e).trans
        (orderComplexFaceHomeomorph _)) _).2 (h J hJ)
  exact ⟨f.comp ⟨_, (orderComplexFaceHomeomorph K).symm.continuous⟩,
    ((orderComplexFaceHomeomorph K).symm.toHomotopyEquiv.isWeakHomotopyEquivalence
      |>.isNConnected_comp_iff').2 hf⟩

/-- **The nerve theorem for simplicial complexes with highly connected intersections**, for the
realizations (A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, Theorem 10.6 (ii)
and p. 1850). Let `K` be a simplicial complex, and let `A` be a family of nonempty subcomplexes such
that every face of `K` is a face of some `A i`. If every nonempty intersection of `t ≥ 1` of the
`A i` is `(n - t)`-connected, then there is an `n`-connected map from `|K|` to the realization of
the nerve of the family. The complex and the family may be infinite. -/
theorem exists_isNConnected_nerve_of_cover (K : AbstractSimplicialComplex V)
    (A : ι → PreAbstractSimplicialComplex V) (hA : ∀ i, A i ≤ K.toPreAbstractSimplicialComplex)
    (hne : ∀ i, (A i).faces.Nonempty) (hcover : ∀ σ ∈ K, ∃ i, σ ∈ A i) {n : ℕ}
    (h : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, (A i).faces).Nonempty →
      IsConnBelow (n + 1 - J.card) (Poly (⨅ i ∈ J, A i))) :
    ∃ f : C(K.Realization, (nerve (fun i => (A i).faces) hne).Realization), f.IsNConnected n := by
  have hN : (nerve (fun i => (A i).faces) hne).toPreAbstractSimplicialComplex =
      subcomplexNerve A := by
    refine SetLike.ext fun J => ?_
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_nerve_iff, mem_subcomplexNerve]
    exact and_congr_right fun _ => ⟨fun ⟨σ, hσ⟩ => ⟨σ, fun i hi => mem_iInter₂.1 hσ i hi⟩,
      fun ⟨σ, hσ⟩ => ⟨σ, mem_iInter₂.2 hσ⟩⟩
  have key := exists_isNConnected_subcomplexNerve A hA hcover (n := n) fun J hJ => by
    have h1 : commonFaces A J = ⨅ i ∈ J, A i := SetLike.ext fun σ => by
      rw [Nerve.mem_iInf_finset, mem_commonFaces]
    rw [h1]
    obtain ⟨hJne, σ, hσ⟩ := hJ
    exact h J hJne ⟨σ, mem_iInter₂.2 hσ⟩
  rw [← hN] at key
  obtain ⟨f, hf⟩ := key
  exact ⟨ContinuousMap.comp ⟨_, (realizationHomeomorph _).symm.continuous⟩
      (f.comp ⟨_, (realizationHomeomorph K).continuous⟩),
    ((realizationHomeomorph _).symm.toHomotopyEquiv.isWeakHomotopyEquivalence
      |>.isNConnected_comp_iff).2
      (((realizationHomeomorph K).toHomotopyEquiv.isWeakHomotopyEquivalence
        |>.isNConnected_comp_iff').2 hf)⟩

end Simplicial

/-! ### Regular CW complexes -/

section CW

open Topology TopComb.CW

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [IsRegularCW (univ : Set X)]

/-- A subcomplex that contains a point contains the closed cell whose interior contains the
point. -/
theorem carrier_subset_of_mem (E : CWComplex.Subcomplex (univ : Set X)) {x : X}
    (hx : x ∈ (E : Set X)) : (FacePoset.carrier x).1 ⊆ (E : Set X) := by
  have hx' := hx
  rw [← CWComplex.Subcomplex.union_closedCell E] at hx'
  obtain ⟨n, hx'⟩ := mem_iUnion.1 hx'
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
  have h1 : x ∈ (FacePoset.mk j.1).1 := hj
  have h2 : (FacePoset.carrier x).1 ⊆ (FacePoset.mk j.1).1 := FacePoset.mem_iff_carrier_le.1 h1
  exact h2.trans
    (RelCWComplex.Subcomplex.closedCell_subset_of_mem E j.2)

/-- Let `E` be a subset of a regular CW complex that contains, with every point, the closed cell
whose interior contains the point. The order complex of the poset of the closed cells in `E` has the
connectivity of `E`. -/
theorem isConnBelow_orderComplex_cells_iff {E : Set X}
    (hE : ∀ x ∈ E, (FacePoset.carrier x).1 ⊆ E) {m : ℕ} :
    IsConnBelow m (orderComplex {F : FacePoset X // F.1 ⊆ E}).Realization ↔ IsConnBelow m E := by
  let h := FacePoset.realizationHomeomorph X
  have hset : poly (orderComplex (FacePoset X))
      (fullSub (orderComplex (FacePoset X)).toPreAbstractSimplicialComplex {F | F.1 ⊆ E}) =
        h ⁻¹' E := by
    ext x
    have hx := (FacePoset.realizationHomeomorph_mem_iff x (FacePoset.carrier (h x))).1
      (FacePoset.mem_carrier _)
    constructor
    · rintro ⟨-, hxE⟩
      obtain ⟨F, hF, hFmax⟩ := x.1.support.exists_maximal
        ((orderComplex (FacePoset X)).isRelLowerSet_faces (support_mem _ x)).1
      refine hxE hF ((FacePoset.realizationHomeomorph_mem_iff x F).2 fun e he => ?_)
      exact ((mem_orderComplex_iff'.1 (support_mem _ x)).2 e (Finsupp.mem_support_iff.2 he) F
        hF).elim id fun h' => hFmax (Finsupp.mem_support_iff.2 he) h'
    · exact fun hxE => ⟨support_mem _ x, fun F hF =>
        (show F.1 ⊆ _ from hx F (Finsupp.mem_support_iff.1 hF)).trans (hE _ hxE)⟩
  refine (isConnBelow_poly_fullSub_iff (S := {F : FacePoset X | F.1 ⊆ E})).symm.trans ?_
  rw [IsConnBelow.homeomorph_iff (polyHomeomorph _ (fullSub_le _ _)), hset]
  exact IsConnBelow.homeomorph_iff (h.subtype fun _ => Iff.rfl) m

/-- **The nerve theorem for regular CW complexes with highly connected intersections**
(A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, Theorem 10.6 (ii) and p. 1850).
Let a regular CW complex `X` be the union of a family of nonempty subcomplexes `A i`. If every
nonempty intersection of `t ≥ 1` of them is `(n - t)`-connected, then there is an `n`-connected map
from `X` to the realization of the nerve. The complex and the family may be infinite. -/
theorem exists_isNConnected_nerve_of_subcomplexes {ι : Type*}
    (A : ι → CWComplex.Subcomplex (univ : Set X)) (hne : ∀ i, (A i : Set X).Nonempty)
    (hcover : ⋃ i, (A i : Set X) = univ) {n : ℕ}
    (h : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, (A i : Set X)).Nonempty →
      IsConnBelow (n + 1 - J.card) ↥(⋂ i ∈ J, (A i : Set X))) :
    ∃ f : C(X, (nerve (fun i => (A i : Set X)) hne).Realization), f.IsNConnected n := by
  have key : ∃ f : C((orderComplex (FacePoset X)).Realization,
      Poly (nerve (fun i => (A i : Set X)) hne).toPreAbstractSimplicialComplex),
      f.IsNConnected n := by
    refine exists_isNConnected_nerve_of_isLowerSet (A := fun i => {F | F.1 ⊆ (A i : Set X)})
      (fun i F G hGF hF => (show G.1 ⊆ F.1 from hGF).trans hF) (fun F => ?_) (fun J => ?_)
      fun J hJ => ?_
    · -- the centre of the cell `F` lies in some `A i`
      have hc := RelCWComplex.map_zero_mem_openCell F.dim F.cell
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.ge (mem_univ (RelCWComplex.map F.dim F.cell 0)))
      have := carrier_subset_of_mem (A i) hi
      rw [FacePoset.carrier_eq_of_mem hc] at this
      exact ⟨i, this⟩
    · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        AbstractSimplicialComplex.mem_nerve_iff]
      refine and_congr_right fun _ => ⟨fun ⟨x, hx⟩ => ⟨FacePoset.carrier x, fun i hi =>
        carrier_subset_of_mem (A i) (mem_iInter₂.1 hx i hi)⟩, fun ⟨F, hF⟩ => ?_⟩
      have hc : RelCWComplex.map F.dim F.cell 0 ∈ F.1 :=
        F.closedCell_cell ▸ RelCWComplex.map_zero_mem_closedCell _ _
      exact ⟨_, mem_iInter₂.2 fun i hi => hF i hi hc⟩
    · obtain ⟨hJne, hJ⟩ := AbstractSimplicialComplex.mem_nerve_iff.1 hJ
      have h1 := (isConnBelow_orderComplex_cells_iff (E := ⋂ i ∈ J, (A i : Set X)) fun x hx =>
        subset_iInter₂ fun i hi => carrier_subset_of_mem (A i) (mem_iInter₂.1 hx i hi)).2
          (h J hJne hJ)
      let e : {F : FacePoset X // F.1 ⊆ ⋂ i ∈ J, (A i : Set X)} ≃o
          {F : FacePoset X // ∀ i ∈ J, F.1 ⊆ (A i : Set X)} :=
        { toEquiv := Equiv.subtypeEquivRight fun F => subset_iInter₂_iff
          map_rel_iff' := Iff.rfl }
      exact (IsConnBelow.homeomorph_iff (orderComplexHomeomorphOfOrderIso e) _).1 h1
  obtain ⟨f, hf⟩ := key
  exact ⟨ContinuousMap.comp ⟨_, (realizationHomeomorph _).symm.continuous⟩
      (f.comp ⟨_, (FacePoset.realizationHomeomorph X).symm.continuous⟩),
    ((realizationHomeomorph _).symm.toHomotopyEquiv.isWeakHomotopyEquivalence
      |>.isNConnected_comp_iff).2
      (((FacePoset.realizationHomeomorph X).symm.toHomotopyEquiv.isWeakHomotopyEquivalence
        |>.isNConnected_comp_iff').2 hf)⟩

end CW

end TopComb.ConnectedMaps
