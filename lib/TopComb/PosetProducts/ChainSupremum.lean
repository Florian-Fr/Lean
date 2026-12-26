module

public import TopComb.CohenMacaulay.Poset
public import TopComb.Nerve.OrderComplex
public import TopComb.PosetFibers.HomologyFiber

/-!
# Comparison of order complexes by the suprema of chains

Let `W` and `X` be finite posets and `j : W → X` a function, which need not be monotone, such that
the image of every nonempty chain of `W` has a supremum in `X`, and such that for every `x` in `X`
some element `v` with `j v ≤ x` is comparable to all elements `w` with `j w ≤ x`. Then the order
complexes of `W` and `X` are homotopy equivalent.

* `TopComb.PosetProducts.SameConnectivity K L`: the polyhedra of the complexes `K` and `L` are
  highly connected to the same degrees, and their reduced homology with coefficients in any
  commutative ring vanishes up to the same degrees.
* `TopComb.PosetProducts.isAcyclicBelow_iff_of_acyclic_fibers`,
  `TopComb.PosetProducts.sameConnectivity_of_contractible_fibers`: this relation for the order
  complexes of `P` and `Q`, if `P → Q` is an order-preserving map such that the order complexes of
  its fibers `f⁻¹(Q_{≤ q})` are contractible.
* `TopComb.PosetProducts.sameConnectivity_of_isLUB`: this relation for `W` and `X` as above.
* `TopComb.PosetProducts.nonempty_homotopyEquiv_of_isLUB`: the homotopy equivalence.

Both posets are compared with the poset of the faces of `Δ(W)`, by the map that sends a chain to its
greatest element, and by the map that sends a chain to the supremum of its image.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial `p`-subgroups of a group*, Adv. Math.
  28 (1978), 101–128.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti TopComb.Nerve
  TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TauCeti.SetLike TopologicalSpace
open scoped ContinuousMap

universe u v w x

namespace TopComb.PosetProducts

/-! ### The relation -/

section Relation

variable {α : Type u} {β : Type v} {γ : Type x}

/-- Two complexes have the *same connectivity* if their polyhedra are highly connected to the same
degrees and their reduced homology, with coefficients in any commutative ring, vanishes below the
same degrees. -/
def SameConnectivity (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    Prop :=
  ∀ m, (IsConnBelow m (Poly K) ↔ IsConnBelow m (Poly L)) ∧
    ∀ (R : Type w) [CommRing R], IsAcyclicBelow R K m ↔ IsAcyclicBelow R L m

variable {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
  {M : PreAbstractSimplicialComplex γ}

theorem SameConnectivity.symm (h : SameConnectivity.{u, v, w} K L) :
    SameConnectivity.{v, u, w} L K :=
  fun m => ⟨(h m).1.symm, fun R _ => ((h m).2 R).symm⟩

theorem SameConnectivity.trans (h : SameConnectivity.{u, v, w} K L)
    (h' : SameConnectivity.{v, x, w} L M) : SameConnectivity.{u, x, w} K M :=
  fun m => ⟨(h m).1.trans (h' m).1, fun R _ => ((h m).2 R).trans ((h' m).2 R)⟩

/-- A complex has the same connectivity as its image under an injective map of the vertices. -/
theorem sameConnectivity_map [DecidableEq β] {f : α → β} (hf : Function.Injective f) :
    SameConnectivity.{u, v, w} K (K.map f) :=
  fun m => ⟨IsConnBelow.homeomorph_iff (relabelHomeomorph K ⟨f, hf⟩) m,
    fun _ _ => (isAcyclicBelow_map_iff hf).symm⟩

/-- If `L` has the same connectivity as `K` and at most the same dimension, the vanishing of the
homology below the dimension carries over from `K` to `L`. -/
theorem SameConnectivity.isAcyclicBelowDim {R : Type w} [CommRing R]
    (h : SameConnectivity.{u, v, w} K L) (hd : ∀ τ ∈ L, ∃ σ ∈ K, τ.card ≤ σ.card)
    (hK : IsAcyclicBelowDim R K) : IsAcyclicBelowDim R L := fun τ hτ =>
  have ⟨σ, hσ, hle⟩ := hd τ hτ
  (((h _).2 R).1 (hK σ hσ)).mono hle

/-- If `L` has the same connectivity as `K` and at most the same dimension, the connectivity up to
the dimension carries over from `K` to `L`. -/
theorem SameConnectivity.isConnBelowDim (h : SameConnectivity.{u, v, w} K L)
    (hd : ∀ τ ∈ L, ∃ σ ∈ K, τ.card ≤ σ.card) (hK : IsConnBelowDim K) : IsConnBelowDim L :=
  fun τ hτ =>
    have ⟨σ, hσ, hle⟩ := hd τ hτ
    ((h _).1.1 (hK σ hσ)).mono (Nat.sub_le_sub_right hle 1)

end Relation

/-! ### Maps with contractible fibers -/

/-- The order complex of a subset, as a subcomplex of the order complex of the poset. -/
theorem map_val_orderComplex {P : Type*} [PartialOrder P] [DecidableEq P] (S : Set P) :
    (orderComplex S).toPreAbstractSimplicialComplex.map Subtype.val =
      fullSub (orderComplex P).toPreAbstractSimplicialComplex S := by
  have h := map_orderComplex_eq_fullSub (OrderEmbedding.subtype (· ∈ S))
  rwa [show Set.range (OrderEmbedding.subtype (· ∈ S)) = S from Subtype.range_coe] at h

section Fibers

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q]

/-- **Acyclic fibers.** Let `f : P → Q` be an order-preserving map of finite posets such that the
reduced homology of the order complex of `f⁻¹(Q_{≤ q})` vanishes for every `q`. Then the homology of
the order complexes of `P` and `Q` vanishes below the same degrees. -/
theorem isAcyclicBelow_iff_of_acyclic_fibers {R : Type w} [CommRing R] (f : P →o Q)
    (hacy : ∀ q n, IsAcyclicBelow R
      (orderComplex {p | f p ≤ q}).toPreAbstractSimplicialComplex n) (m : ℕ) :
    IsAcyclicBelow R (orderComplex P).toPreAbstractSimplicialComplex m ↔
      IsAcyclicBelow R (orderComplex Q).toPreAbstractSimplicialComplex m := by
  classical
  have := Fintype.ofFinite P
  rcases subsingleton_or_nontrivial R with hR | hR
  · have h {V : Type u} (K : PreAbstractSimplicialComplex V) : IsAcyclicBelow R K m :=
      fun _ _ _ _ _ _ => ⟨0, SetChain.supp_zero R _ _, Subsingleton.elim _ _⟩
    exact iff_of_true (h _) (h _)
  have hacy' (q : Q) (n : ℕ) : IsAcyclicBelow R
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex {p | f p ≤ q}) n := by
    rw [← map_val_orderComplex]
    exact (isAcyclicBelow_map_iff Subtype.val_injective).2 (hacy q n)
  rw [isAcyclicBelow_orderComplex_iff_fiberJoin f (fun _ => Fintype.card P)
    (fun q σ _ => σ.card_le_univ) (fun q => hacy' q _) m]
  exact and_iff_left fun q => (hacy' q m).join isAcyclicBelow_zero

/-- The reduced homology of a contractible complex vanishes, for coefficients in any ring. -/
theorem isAcyclicBelow_of_contractibleSpace {V : Type v} [Small.{0} V] {R : Type w} [CommRing R]
    (K : AbstractSimplicialComplex V) [ContractibleSpace K.Realization] (n : ℕ) :
    IsAcyclicBelow R K.toPreAbstractSimplicialComplex n :=
  have := (realizationHomeomorph K).symm.contractibleSpace
  (isAcyclicBelow_of_isConnBelow (IsConnBelow.of_contractibleSpace n)).mono (Nat.le_succ n)

/-- **Contractible fibers.** Let `f : P → Q` be an order-preserving map of finite posets such that
the order complex of `f⁻¹(Q_{≤ q})` is contractible for every `q`. Then the order complexes of `P`
and `Q` have the same connectivity. -/
theorem sameConnectivity_of_contractible_fibers (f : P →o Q)
    (hf : ∀ q, ContractibleSpace (orderComplex {p // f p ≤ q}).Realization) :
    SameConnectivity.{u, u, w} (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex Q).toPreAbstractSimplicialComplex := by
  classical
  intro m
  obtain ⟨e, -⟩ := exists_homotopyEquiv_orderComplexMap f hf
  exact ⟨IsConnBelow.homotopyEquiv_iff (((realizationHomeomorph _).symm.toHomotopyEquiv.trans
    e).trans (realizationHomeomorph _).toHomotopyEquiv) m, fun R _ =>
      isAcyclicBelow_iff_of_acyclic_fibers f (fun q n =>
        isAcyclicBelow_of_contractibleSpace (orderComplex {p // f p ≤ q}) n) m⟩

end Fibers

/-! ### The poset of the faces -/

section Faces

variable {V X : Type u} [PartialOrder X] {K : PreAbstractSimplicialComplex V}

/-- The faces `σ` with `φ σ ≤ x` have a contractible order complex, if some vertex `v` can be added
to all these faces. -/
theorem contractibleSpace_face_fiber [DecidableEq V] (φ : Face K →o X) (x : X) (v : V)
    (hv : {v} ∈ K) (hvx : φ ⟨{v}, hv⟩ ≤ x)
    (h : ∀ σ : Face K, φ σ ≤ x → ∃ hσ : insert v σ.1 ∈ K, φ ⟨insert v σ.1, hσ⟩ ≤ x) :
    ContractibleSpace (orderComplex {σ // φ σ ≤ x}).Realization := by
  classical
  refine contractibleSpace_realization_orderComplex_of_zigzag'
    ⟨fun σ => ⟨⟨insert v σ.1.1, (h σ.1 σ.2).1⟩, (h σ.1 σ.2).2⟩, fun σ τ hστ =>
      Finset.insert_subset_insert v hστ⟩ (OrderHom.const _ ⟨⟨{v}, hv⟩, hvx⟩) ⟨⟨{v}, hv⟩, hvx⟩
    (fun σ => Finset.subset_insert v σ.1.1)
    (fun σ => Finset.singleton_subset_iff.2 (Finset.mem_insert_self v σ.1.1)) fun σ => le_rfl

variable {W : Type u} [PartialOrder W]

/-- The order-preserving map that sends a chain to the supremum of its image. -/
noncomputable def chainSupremum (j : W → X)
    (hsup : ∀ σ ∈ orderComplex W, ∃ x, IsLUB (j '' (σ : Set W)) x) :
    Face (orderComplex W).toPreAbstractSimplicialComplex →o X where
  toFun σ := (hsup σ.1 σ.2).choose
  monotone' σ τ h := (hsup σ.1 σ.2).choose_spec.mono (hsup τ.1 τ.2).choose_spec
    (Set.image_mono (Finset.coe_subset.2 h))

theorem chainSupremum_le_iff {j : W → X}
    {hsup : ∀ σ ∈ orderComplex W, ∃ x, IsLUB (j '' (σ : Set W)) x}
    {σ : Face (orderComplex W).toPreAbstractSimplicialComplex} {x : X} :
    chainSupremum j hsup σ ≤ x ↔ ∀ w ∈ σ.1, j w ≤ x := by
  change (hsup σ.1 σ.2).choose ≤ x ↔ _
  rw [isLUB_le_iff (hsup σ.1 σ.2).choose_spec, mem_upperBounds, Set.forall_mem_image]
  rfl

/-- The fibers of the map that sends a chain to the supremum of its image are contractible. -/
theorem contractibleSpace_chainSupremum_fiber (j : W → X)
    (hsup : ∀ σ ∈ orderComplex W, ∃ x, IsLUB (j '' (σ : Set W)) x)
    (hv : ∀ x, ∃ v, j v ≤ x ∧ ∀ w, j w ≤ x → w ≤ v ∨ v ≤ w) (x : X) :
    ContractibleSpace (orderComplex {σ // chainSupremum j hsup σ ≤ x}).Realization := by
  classical
  obtain ⟨v, hvx, hvw⟩ := hv x
  refine contractibleSpace_face_fiber _ x v ((orderComplex W).singleton_mem v)
    (chainSupremum_le_iff.2 (by simpa using hvx)) fun σ hσ => ?_
  rw [chainSupremum_le_iff] at hσ
  have hmem : insert v σ.1 ∈ (orderComplex W).toPreAbstractSimplicialComplex := by
    refine mem_orderComplex_iff.2 ⟨Finset.insert_nonempty _ _, ?_⟩
    rw [Finset.coe_insert]
    exact (mem_orderComplex_iff.1 σ.2).2.insert fun w hw _ => (hvw w (hσ w hw)).symm
  exact ⟨hmem, chainSupremum_le_iff.2 fun w hw => (Finset.mem_insert.1 hw).elim (· ▸ hvx) (hσ w)⟩

theorem exists_isLUB_image_id (σ : Finset W) (hσ : σ ∈ orderComplex W) :
    ∃ x, IsLUB (id '' (σ : Set W)) x := by
  obtain ⟨hne, hch⟩ := mem_orderComplex_iff.1 hσ
  obtain ⟨m, hm⟩ := IsChain.exists_isGreatest hch σ.finite_toSet hne
  exact ⟨m, by rw [Set.image_id]; exact hm.isLUB⟩

variable [Finite W] [Finite X]

/-- **The suprema of chains.** Let `W` and `X` be finite posets and `j : W → X` a function such that
the image of every nonempty chain has a supremum, and such that for every `x` some element `v` with
`j v ≤ x` is comparable to all `w` with `j w ≤ x`. Then the order complexes of `W` and `X` have the
same connectivity. -/
theorem sameConnectivity_of_isLUB (j : W → X)
    (hsup : ∀ σ ∈ orderComplex W, ∃ x, IsLUB (j '' (σ : Set W)) x)
    (hv : ∀ x, ∃ v, j v ≤ x ∧ ∀ w, j w ≤ x → w ≤ v ∨ v ≤ w) :
    SameConnectivity.{u, u, w} (orderComplex W).toPreAbstractSimplicialComplex
      (orderComplex X).toPreAbstractSimplicialComplex :=
  (sameConnectivity_of_contractible_fibers _ (contractibleSpace_chainSupremum_fiber id
    exists_isLUB_image_id fun x => ⟨x, le_rfl, fun _ h => .inl h⟩)).symm.trans
      (sameConnectivity_of_contractible_fibers _ (contractibleSpace_chainSupremum_fiber j hsup hv))

/-- **The suprema of chains, homotopy type.** Under the hypotheses of
`TopComb.PosetProducts.sameConnectivity_of_isLUB` the order complexes of `W` and `X` are homotopy
equivalent. -/
theorem nonempty_homotopyEquiv_of_isLUB (j : W → X)
    (hsup : ∀ σ ∈ orderComplex W, ∃ x, IsLUB (j '' (σ : Set W)) x)
    (hv : ∀ x, ∃ v, j v ≤ x ∧ ∀ w, j w ≤ x → w ≤ v ∨ v ≤ w) :
    Nonempty ((orderComplex W).Realization ≃ₕ (orderComplex X).Realization) := by
  classical
  obtain ⟨e₁, -⟩ := exists_homotopyEquiv_orderComplexMap _ (contractibleSpace_chainSupremum_fiber
    (W := W) id exists_isLUB_image_id fun x => ⟨x, le_rfl, fun _ h => .inl h⟩)
  obtain ⟨e₂, -⟩ := exists_homotopyEquiv_orderComplexMap _
    (contractibleSpace_chainSupremum_fiber j hsup hv)
  exact ⟨e₁.symm.trans e₂⟩

end Faces

end TopComb.PosetProducts
