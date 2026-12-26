module

public import TopComb.Carriers.VertexCarrier
public import TopComb.Connectivity.Skeleton
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy

/-!
# A carrier criterion for `n`-connected inclusions of simplicial complexes

A map `f` is `n`-connected (`ContinuousMap.IsNConnected f n`) if it induces injections on the
homotopy groups `π_j` for `j < n` and surjections for `j ≤ n`, at all base points, and if every
point of the target is joined by a path to a point of the image.

* `TopComb.ConnectedMaps.isNConnected_poly_of_carriers`: let `L` be a subcomplex of a simplicial
  complex `K`. Let `Φ` and `Ψ` be carriers from `K` to `|L|` and to `|K|` that contain the closed
  simplices and satisfy `Φ σ ⊆ Ψ σ`. If for every face `σ` of `K` outside of `L` with
  `dim σ ≤ n` the set `Φ σ` is `(dim σ - 1)`-connected and `Ψ σ` is `dim σ`-connected, then the
  inclusion of `|L|` into `|K|` is `n`-connected.
* `TopComb.ConnectedMaps.isNConnected_poly_fullSub_of_vertexSets`: the same for a full
  subcomplex and carriers that are given by sets of vertices.
* `TopComb.ConnectedMaps.isNConnected_poly_of_card`: if `L` contains the `n`-skeleton of `K`, then
  the inclusion of `|L|` is `n`-connected.

For the proof let `N` be the union of `L` and the `n`-skeleton of `K`. The relative carrier lemma
gives a retraction of `|N|` onto `|L|`, and a homotopy relative to `|L|` from this retraction,
as a map to `|K|`, to the inclusion of `|N|`.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872.
* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28
  (1978), 101–128, Proposition 7.6.
-/

@[expose] public section

noncomputable section

open Set Topology AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike
open TopologicalSpace TopComb.Nerve TopComb.Carriers
open scoped ContinuousMap

namespace TopComb.ConnectedMaps

/-! ### Connected maps -/

section Maps

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Let `j : N → X` be `n`-connected and let `r : N → A` be a retraction for `ι : A → N`. If
`j ∘ ι ∘ r` is homotopic to `j` relative to the image of `ι`, then `j ∘ ι` is `n`-connected. -/
theorem isNConnected_comp_of_retraction {ι : C(X, Y)} {j : C(Y, Z)} {r : C(Y, X)} {n : ℕ}
    (hr : ∀ x, r (ι x) = x) (H : ((j.comp ι).comp r).HomotopicRel j (range ι))
    (hj : j.IsNConnected n) : (j.comp ι).IsNConnected n where
  exists_joined z := by
    obtain ⟨y, hy⟩ := hj.exists_joined z
    exact ⟨r y, Joined.trans ⟨H.some.toHomotopy.evalAt y⟩ hy⟩
  injective k hk x := by
    have h1 : Function.Injective (HomotopyGroup.map (N := Fin k) ι (rfl : ι x = ι x)) :=
      Function.LeftInverse.injective fun a =>
        HomotopyGroup.map_map_of_comp_eq_id r ι rfl (hr x) (ContinuousMap.ext hr) a
    exact HomotopyGroup.map_comp_map j rfl ι rfl ▸ (hj.injective k hk (ι x)).comp h1
  surjective k hk x := by
    have hb : ((j.comp ι).comp r) (ι x) = (j.comp ι) x := by
      rw [ContinuousMap.comp_apply, hr]
    have h1 := HomotopyGroup.map_eq_of_homotopicRel (N := Fin k) hb (mem_range_self x) H
    have h2 := HomotopyGroup.map_comp_map (N := Fin k) (j.comp ι) (rfl : _ = (j.comp ι) x) r (hr x)
    intro c
    obtain ⟨b, hb⟩ := hj.surjective k hk (ι x) c
    refine ⟨HomotopyGroup.map r (hr x) b, ?_⟩
    exact (congrFun h2 b).trans ((congrFun h1 b).trans hb)

end Maps

/-! ### Skeleta -/

variable {V : Type*} {K : AbstractSimplicialComplex V}

section Skeleton

attribute [local instance] realizationCWComplex

private theorem exists_face_of_cell [LinearOrder V] (P : PreAbstractSimplicialComplex V) {m : ℕ}
    (j : @RelCWComplex.cell _ _ (univ : Set K.Realization) _
      (HomotopyExtension.supportSubcomplex K P).relCWComplex m) :
    ∃ σ ∈ K, σ ∉ P ∧ σ.card = m + 1 := by
  let c := realizationCellEquiv K m
    ((HomotopyExtension.supportSubcomplex K P).relCWComplexCellEquiv m j).1
  exact ⟨c.1.1, c.1.2, ((HomotopyExtension.supportSubcomplex K P).relCWComplexCellEquiv m j).2,
    c.2⟩

/-- If a subcomplex `P` of `K` contains all faces of dimension at most `n`, then the inclusion of
the polyhedron of `P` into `|K|` is `n`-connected. -/
theorem isNConnected_poly_of_card (P : PreAbstractSimplicialComplex V) {n : ℕ}
    (hP : ∀ σ ∈ K, σ.card ≤ n + 1 → σ ∈ P) :
    (⟨Subtype.val, continuous_subtype_val⟩ : C(poly K P, K.Realization)).IsNConnected n := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let _ := realizationCWComplex K
  let S : CWComplex.Subcomplex (univ : Set K.Realization) := HomotopyExtension.supportSubcomplex K P
  let E : Set K.Realization := S
  let _ : RelCWComplex (univ : Set K.Realization) E := S.relCWComplex
  have hA : (RelCWComplex.skeletonLT (univ : Set K.Realization) ((n : ℕ∞) + 1) : Set _) =
      poly K P := by
    have h := RelCWComplex.iUnion_openCell_eq_skeletonLT (C := (univ : Set K.Realization))
      (D := E) ((n : ℕ∞) + 1)
    rw [← h]
    refine union_eq_left.2 (iUnion₂_subset fun m hm => iUnion_subset fun j => ?_)
    obtain ⟨σ, hσ, hσP, hc⟩ := exists_face_of_cell P j
    have hm' : m < n + 1 := by exact_mod_cast hm
    exact absurd (hP σ hσ (by omega)) hσP
  have hf := TauCeti.isNConnected_inclusion_skeletonLT hA (subset_univ _)
  have hu : (⟨Subtype.val, continuous_subtype_val⟩ :
      C((univ : Set K.Realization), K.Realization)).IsWeakHomotopyEquivalence :=
    (Homeomorph.Set.univ K.Realization).toHomotopyEquiv.isWeakHomotopyEquivalence
  exact hu.isNConnected_comp_iff.2 hf

end Skeleton

/-! ### The criterion -/

/-- The subcomplex of the faces of `K` that are faces of `P` or have dimension at most `n`. -/
def withSkeleton (K : AbstractSimplicialComplex V) (P : PreAbstractSimplicialComplex V) (n : ℕ) :
    AbstractSimplicialComplex V where
  faces := {σ | σ ∈ K ∧ (σ ∈ P ∨ σ.card ≤ n + 1)}
  isRelLowerSet_faces := fun _ hσ => ⟨(K.isRelLowerSet_faces hσ.1).1, fun _ hτσ hτ =>
    ⟨(K.isRelLowerSet_faces hσ.1).2 hτσ hτ, hσ.2.imp (fun h => (P.isRelLowerSet_faces h).2 hτσ hτ)
      fun h => (Finset.card_le_card hτσ).trans h⟩⟩
  singleton_mem v := ⟨K.singleton_mem v, .inr (by simp)⟩

theorem mem_withSkeleton {P : PreAbstractSimplicialComplex V} {n : ℕ} {σ : Finset V} :
    σ ∈ withSkeleton K P n ↔ σ ∈ K ∧ (σ ∈ P ∨ σ.card ≤ n + 1) := Iff.rfl

/-- **A carrier criterion for `n`-connected inclusions.** Let `P` be a subcomplex of a simplicial
complex `K`, and let `Φ` and `Ψ` be carriers from `K` to the polyhedron of `P` and to `|K|` such
that `Φ σ ⊆ Ψ σ`, that `Φ` contains the closed simplices of `P`, and that `Ψ` contains the closed
simplices of `K`. Suppose that for every face `σ` of `K` with `dim σ ≤ n` that is no face of `P`
the set `Φ σ` is `(dim σ - 1)`-connected and the set `Ψ σ` is `dim σ`-connected. Then the inclusion
of the polyhedron of `P` into `|K|` is `n`-connected. -/
theorem isNConnected_poly_of_carriers {P : PreAbstractSimplicialComplex V} {n : ℕ}
    (Φ : Face K →o Set (poly K P)) (Ψ : Face K →o Set K.Realization)
    (hΦ : ∀ σ : Face K, σ.1 ∉ P → σ.1.card ≤ n + 1 → IsConnBelow (σ.1.card - 1) (Φ σ))
    (hΨ : ∀ σ : Face K, σ.1 ∉ P → σ.1.card ≤ n + 1 → IsConnBelow σ.1.card (Ψ σ))
    (hidΦ : ∀ x : poly K P, x ∈ Φ (carrier K x.1)) (hidΨ : ∀ x, x ∈ Ψ (carrier K x))
    (hle : ∀ σ, ∀ y ∈ Φ σ, y.1 ∈ Ψ σ) :
    (⟨Subtype.val, continuous_subtype_val⟩ : C(poly K P, K.Realization)).IsNConnected n := by
  let N := withSkeleton K P n
  have hNK : N ≤ K := fun σ hσ => hσ.1
  let j : C(N.Realization, K.Realization) := ⟨realizationMap hNK, continuous_realizationMap hNK⟩
  have hjval : ∀ x : N.Realization, (j x).1 = x.1 := realizationMap_val hNK
  have hcar : ∀ x : N.Realization, (carrier K (j x)) = ⟨(carrier N x).1, hNK (carrier N x).2⟩ :=
    fun x => Subtype.ext (by rw [carrier_val, carrier_val, hjval])
  -- the two copies of the polyhedron of `P`
  have hemb : IsClosedEmbedding j := isClosedEmbedding_realizationMap hNK
  have hPN : ∀ x : poly K P, x.1 ∈ range j := fun x => by
    rw [show range j = _ from rfl]
    exact (mem_range_realizationMap hNK x.1).2 ⟨support_mem K x.1, .inl x.2⟩
  let ι : C(poly K P, N.Realization) :=
    ⟨fun x => hemb.isEmbedding.toHomeomorph.symm ⟨x.1, hPN x⟩, by fun_prop⟩
  have hι : ∀ x, j (ι x) = x.1 := fun x =>
    congrArg Subtype.val (hemb.isEmbedding.toHomeomorph.apply_symm_apply ⟨x.1, hPN x⟩)
  let f : C(poly N P, poly K P) :=
    ⟨fun x => ⟨j x.1, show (j x.1).1.support ∈ P by rw [hjval]; exact x.2⟩, by fun_prop⟩
  obtain ⟨r, hr, hrΦ⟩ := exists_extension_carries P (restrict hNK Φ) (fun σ hσ =>
    hΦ ⟨σ.1, hNK σ.2⟩ hσ (σ.2.2.resolve_left hσ)) f (fun x => by
      rw [Carriers.restrict_apply, ← hcar]
      exact hidΦ (f x))
  have hιP : ∀ x, (ι x).1.support ∈ P := fun x => by
    rw [← hjval, hι]
    exact x.2
  have hrι : ∀ x, r (ι x) = x := fun x =>
    (hr ⟨ι x, hιP x⟩).trans (Subtype.ext (hι x))
  have hj : j.IsNConnected n := by
    -- the image of `j` is the polyhedron of the complex `N`
    have h := isNConnected_poly_of_card (K := K) N.toPreAbstractSimplicialComplex (n := n)
      fun σ hσ hc => ⟨hσ, .inr hc⟩
    have hrange : range j = poly K N.toPreAbstractSimplicialComplex := by
      ext x
      exact mem_range_realizationMap hNK x
    let e : N.Realization ≃ₜ poly K N.toPreAbstractSimplicialComplex :=
      hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
    exact (e.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected_comp_iff').2 h
  have hcomp : (⟨Subtype.val, continuous_subtype_val⟩ : C(poly K P, K.Realization)) =
      j.comp ι := ContinuousMap.ext fun x => (hι x).symm
  obtain ⟨H, -⟩ := exists_homotopyRel_carries P (restrict hNK Ψ) (fun σ hσ =>
      hΨ ⟨σ.1, hNK σ.2⟩ hσ (σ.2.2.resolve_left hσ))
    (f₀ := (j.comp ι).comp r) (f₁ := j)
    (fun x => by
      rw [Carriers.restrict_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply, hι]
      exact hle _ _ (hrΦ x))
    (fun x => by
      rw [Carriers.restrict_apply, ← hcar]
      exact hidΨ _)
    fun x hx => by
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hι]
      exact congrArg Subtype.val (hr ⟨x, hx⟩)
  rw [hcomp]
  refine isNConnected_comp_of_retraction hrι ⟨⟨H.toHomotopy, fun t x hx => ?_⟩⟩ hj
  obtain ⟨y, rfl⟩ := hx
  exact H.prop t _ (hιP y)

/-! ### Full subcomplexes -/

/-- The points of the polyhedron of `P` with support in `Q ≤ P` form the polyhedron of `Q`. -/
def polyInPolyHomeomorph {P Q : PreAbstractSimplicialComplex V} (h : Q ≤ P) :
    {x : poly K P | x.1.1.support ∈ Q} ≃ₜ poly K Q where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The criterion for full subcomplexes and sets of vertices.** Let `A` be a set of vertices of
`K`, and let `S` assign to every face `σ` of `K` a set of vertices with `σ ⊆ S σ`, monotone in `σ`.
Suppose that for every face `σ ⊄ A` with `dim σ ≤ n` the full subcomplex on `S σ ∩ A` is
`(dim σ - 1)`-connected and the full subcomplex on `S σ` is `dim σ`-connected. Then the inclusion
of the full subcomplex on `A` into `K` is `n`-connected. -/
theorem isNConnected_poly_fullSub_of_vertexSets (A : Set V) {n : ℕ} (S : Face K →o Set V)
    (hS : ∀ σ : Face K, ∀ v ∈ σ.1, v ∈ S σ)
    (h₁ : ∀ σ : Face K, ¬ (σ.1 : Set V) ⊆ A → σ.1.card ≤ n + 1 → IsConnBelow (σ.1.card - 1)
      (Poly (fullSub K.toPreAbstractSimplicialComplex (S σ ∩ A))))
    (h₂ : ∀ σ : Face K, ¬ (σ.1 : Set V) ⊆ A → σ.1.card ≤ n + 1 → IsConnBelow σ.1.card
      (Poly (fullSub K.toPreAbstractSimplicialComplex (S σ)))) :
    (⟨Subtype.val, continuous_subtype_val⟩ :
      C(poly K (fullSub K.toPreAbstractSimplicialComplex A), K.Realization)).IsNConnected n := by
  let K' := K.toPreAbstractSimplicialComplex
  have hA : ∀ σ : Face K, σ.1 ∉ fullSub K' A → ¬ (σ.1 : Set V) ⊆ A := fun σ h h' => h ⟨σ.2, h'⟩
  let Φ : Face K →o Set (poly K (fullSub K' A)) :=
    ⟨fun σ => {x | x.1.1.support ∈ fullSub K' (S σ ∩ A)}, fun σ τ h x hx =>
      fullSub_mono K' (inter_subset_inter_left A (S.monotone h)) hx⟩
  refine isNConnected_poly_of_carriers Φ (vertexCarrier K S) (fun σ hσ hc => ?_)
    (fun σ hσ hc => ?_) (fun x => ⟨x.2.1, fun v hv => ⟨hS _ v ?_, x.2.2 hv⟩⟩)
    (fun x => mem_vertexCarrier.2 fun v hv => hS _ v ?_)
    fun σ y hy => mem_vertexCarrier.2 (hy.2.trans inter_subset_left)
  · exact (IsConnBelow.homeomorph_iff ((polyInPolyHomeomorph
      (fullSub_mono K' inter_subset_right)).trans (polyHomeomorph _ (fullSub_le _ _)).symm) _).2
      (h₁ σ (hA σ hσ) hc)
  · exact (IsConnBelow.homeomorph_iff (polyHomeomorph _ (fullSub_le _ _)) _).1 (h₂ σ (hA σ hσ) hc)
  · rwa [carrier_val]
  · rwa [carrier_val]

/-- Let `i : L → K` be an injective simplicial map onto the full subcomplex on `A`. If the inclusion
of this full subcomplex is `n`-connected, then `|i|` is `n`-connected. -/
theorem isNConnected_realizationMap_of_injective {W : Type*} [DecidableEq V]
    {L : AbstractSimplicialComplex W} (i : SimplicialMap L.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex) (hi : Function.Injective i)
    (hL : ∀ σ : Finset W, σ.image i ∈ K → σ ∈ L) {n : ℕ}
    (h : (⟨Subtype.val, continuous_subtype_val⟩ : C(poly K (fullSub K.toPreAbstractSimplicialComplex
      (range i)), K.Realization)).IsNConnected n) : i.realizationMap.IsNConnected n := by
  classical
  have hmap : L.toPreAbstractSimplicialComplex.map i =
      fullSub K.toPreAbstractSimplicialComplex (range i) := by
    refine SetLike.ext fun τ => ?_
    rw [mem_map_iff]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨i.map_face hσ, by rw [Finset.coe_image]; exact image_subset_range _ _⟩
    · rintro ⟨hτ, hr⟩
      have h1 : (τ.preimage i hi.injOn).image i = τ := by
        rw [Finset.image_preimage]
        exact Finset.filter_true_of_mem fun p hp => hr hp
      exact ⟨τ.preimage i hi.injOn, hL _ (by rw [h1]; exact hτ), h1⟩
  let e : L.Realization ≃ₜ poly K (fullSub K.toPreAbstractSimplicialComplex (range i)) :=
    L.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph (L := K) ⟨i, hi⟩
      hmap rfl (fullSub_le _ _)
  have he : i.realizationMap = ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
      ⟨e, e.continuous⟩ := by
    refine ContinuousMap.ext fun x => Subtype.ext ?_
    rw [SimplicialMap.realizationMap_val]
    exact (realizationRelabelingHomeomorph_val _ ⟨i, hi⟩ hmap rfl _ x).symm
  rw [he]
  exact (e.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected_comp_iff').2 h

end TopComb.ConnectedMaps
