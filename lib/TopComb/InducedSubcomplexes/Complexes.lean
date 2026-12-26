module

public import TopComb.CohenMacaulay.Basic
public import TopComb.InducedSubcomplexes.Posets

/-!
# Induced subcomplexes and highly connected links

Let `K` be a simplicial complex and `A` a set of vertices such that the links of the faces that
have no vertex in `A` are highly connected. Then the inclusion of the subcomplex that is induced on
`A` is a highly connected map. The complex may be infinite; only the faces without vertices in `A`
need a bounded number of vertices.

`IsConnBelow n X` says that `X` is `(n - 1)`-connected. For an abstract simplicial complex the
induced subcomplex is `K.restrict A`; for a precomplex, whose space is `Nerve.Poly K`, it is
`Nerve.fullSub K A`, a complex on all vertices, or `K.restrict A`.

* `TopComb.InducedSubcomplexes.isNConnected_restrictInclusion`: if the links are
  `(n - 1)`-connected, the inclusion of the induced subcomplex is an `n`-connected map.
* `TopComb.InducedSubcomplexes.isConnBelow_fullSub_iff`, `…_restrict_iff`: then the induced
  subcomplex is `(n - 1)`-connected if and only if `K` is.
* `TopComb.InducedSubcomplexes.isConnBelow_of_fullSub`: if the induced subcomplex is `n`-connected,
  then so is `K`.
* `TopComb.InducedSubcomplexes.exists_homotopyEquiv_restrictInclusion`,
  `TopComb.InducedSubcomplexes.nonempty_homotopyEquiv_fullSub`: if the links are contractible, the
  inclusion is a homotopy equivalence.

For the proof, the face poset of the induced subcomplex is compared with the poset `Q` of the faces
that have a vertex in `A`, by the map `σ ↦ σ ∩ A`, and the results of
`TopComb.InducedSubcomplexes.Posets` apply to the inclusion of `Q` into the face poset of `K`.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Lemma 11.11.
-/

@[expose] public section

noncomputable section

open Set AbstractSimplicialComplex TauCeti TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex
  TauCeti.PreAbstractSimplicialComplex.SimplicialMap TauCeti.AbstractSimplicialComplex
  PreAbstractSimplicialComplex TopologicalSpace TopComb.Nerve TopComb.Carriers
  TopComb.ConnectedMaps
open scoped ContinuousMap

namespace TopComb.InducedSubcomplexes

section FacePoset

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {A : Set ι} {n : ℕ}

/-- The faces that contain the face `σ` properly correspond to the faces of the link of `σ`. -/
def ioiFaceLinkIso (σ : Face K) : Ioi σ ≃o Face (link K σ.1) where
  toFun ρ := ⟨ρ.1.1 \ σ.1, mem_link_nonempty.2 ⟨Finset.sdiff_nonempty.2 fun h =>
    ρ.2.not_ge h, Finset.sdiff_disjoint, by
      rw [Finset.sdiff_union_of_subset ρ.2.le]
      exact ρ.1.2⟩⟩
  invFun τ := ⟨⟨τ.1 ∪ σ.1, (mem_link_nonempty.1 τ.2).2.2⟩, lt_of_le_of_ne
    (show σ.1 ⊆ τ.1 ∪ σ.1 from Finset.subset_union_right) fun h => by
      obtain ⟨⟨v, hv⟩, hd, -⟩ := mem_link_nonempty.1 τ.2
      have h' : σ.1 = τ.1 ∪ σ.1 := by simpa using h
      exact Finset.disjoint_left.1 hd hv (h' ▸ Finset.mem_union_left _ hv)⟩
  left_inv ρ := Subtype.ext (Subtype.ext (Finset.sdiff_union_of_subset ρ.2.le))
  right_inv τ := Subtype.ext (Finset.union_sdiff_cancel_right (mem_link_nonempty.1 τ.2).2.1)
  map_rel_iff' {ρ ρ'} := by
    rw [Equiv.coe_fn_mk]
    change ρ.1.1 \ σ.1 ⊆ ρ'.1.1 \ σ.1 ↔ ρ.1.1 ⊆ ρ'.1.1
    refine ⟨fun h => ?_, fun h => Finset.sdiff_subset_sdiff h subset_rfl⟩
    rw [← Finset.sdiff_union_of_subset ρ.2.le, ← Finset.sdiff_union_of_subset ρ'.2.le]
    exact Finset.union_subset_union_left h

/-- The space of the link of `σ` is the space of the poset of the faces above `σ`. -/
def ioiFaceLinkHomeomorph (σ : Face K) :
    (orderComplex (Ioi σ)).Realization ≃ₜ Poly (link K σ.1) :=
  (orderComplexHomeomorphOfOrderIso (ioiFaceLinkIso σ)).trans (orderComplexFaceHomeomorph _)

omit [DecidableEq ι] in
theorem wellFoundedGT_face {N : ℕ} (hN : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N) :
    WellFoundedGT ↥({σ : Face K | ∃ v ∈ σ.1, v ∈ A}ᶜ) := by
  refine StrictAnti.wellFoundedGT (f := fun σ => N - σ.1.1.card) fun σ τ h => ?_
  have h₁ : σ.1.1.card < τ.1.1.card := Finset.card_lt_card h
  have h₂ := hN τ.1.1 τ.1.2 fun v hv hvA => τ.2 ⟨v, hv, hvA⟩
  change N - τ.1.1.card < N - σ.1.1.card
  omega

variable {M : PreAbstractSimplicialComplex A} (φ : SimplicialMap M K) (hφ : ⇑φ = Subtype.val)

/-- The faces of a complex on the vertices in `A`, as faces of `K` with a vertex in `A`. -/
def restrictFaceHom : Face M →o {σ : Face K | ∃ v ∈ σ.1, v ∈ A} where
  toFun ρ := ⟨faceOrderHom φ ρ, by
    obtain ⟨v, hv⟩ := (M.isRelLowerSet_faces ρ.2).1
    refine ⟨v.1, ?_, v.2⟩
    rw [coe_faceOrderHom_apply, hφ]
    exact Finset.mem_image_of_mem _ hv⟩
  monotone' _ _ h := (faceOrderHom φ).monotone h

/-- The inclusion of the faces of the induced subcomplex into the faces with a vertex in `A` is a
homotopy equivalence, with homotopy inverse `σ ↦ σ ∩ A`. -/
theorem isNConnected_restrictFaceHom (hM : ∀ σ : Finset A, σ.image Subtype.val ∈ K → σ ∈ M)
    (n : ℕ) : (orderComplexMap (restrictFaceHom φ hφ)).realizationMap.IsNConnected n := by
  have : DecidablePred (· ∈ A) := Classical.decPred _
  refine isNConnected_orderComplexMap_of_isConnBelow_Iic _ fun τ => ?_
  have hc : τ.1.1.subtype (· ∈ A) ∈ M := by
    refine hM _ ?_
    rw [← Function.Embedding.coe_subtype, ← Finset.map_eq_image, Finset.subtype_map]
    obtain ⟨v, hv, hvA⟩ := τ.2
    exact (K.isRelLowerSet_faces τ.1.2).2 (Finset.filter_subset _ _)
      ⟨v, Finset.mem_filter.2 ⟨hv, hvA⟩⟩
  have key : ∀ ρ : Face M, restrictFaceHom φ hφ ρ ≤ τ ↔
      ρ ≤ ⟨τ.1.1.subtype (· ∈ A), hc⟩ := fun ρ => by
    change (faceOrderHom φ ρ).1 ⊆ τ.1.1 ↔ ρ.1 ⊆ τ.1.1.subtype (· ∈ A)
    rw [coe_faceOrderHom_apply, hφ, Finset.image_subset_iff]
    exact ⟨fun h v hv => Finset.mem_subtype.2 (h v hv), fun h v hv => Finset.mem_subtype.1 (h hv)⟩
  have := contractibleSpace_poly_fullSub_iff.1 (contractibleSpace_poly_fullSub_of_comparable
    (S := {ρ : Face M | restrictFaceHom φ hφ ρ ≤ τ}) (c := ⟨_, hc⟩)
    ((key _).2 le_rfl) fun ρ hρ => .inl ((key ρ).1 hρ))
  exact IsConnBelow.of_contractibleSpace
    (X := (orderComplex {ρ : Face M // restrictFaceHom φ hφ ρ ≤ τ}).Realization) n

include hφ in
/-- The map between the face posets of the induced subcomplex and of the complex. -/
theorem isNConnected_orderComplexMap_faceOrderHom {N : ℕ}
    (hM : ∀ σ : Finset A, σ.image Subtype.val ∈ K → σ ∈ M)
    (hN : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N)
    (hlk : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → IsConnBelow n (Poly (link K σ))) :
    (orderComplexMap (faceOrderHom φ)).realizationMap.IsNConnected n := by
  have := wellFoundedGT_face hN
  have h := (isNConnected_orderComplexMap_subtype (A := {σ : Face K | ∃ v ∈ σ.1, v ∈ A})
    (n := n) fun σ hσ => (IsConnBelow.homeomorph_iff (ioiFaceLinkHomeomorph σ) n).2
      (hlk σ.1 σ.2 fun v hv hvA => hσ ⟨v, hv, hvA⟩)).comp (isNConnected_restrictFaceHom φ hφ hM n)
  rw [← SimplicialMap.realizationMap_comp, ← orderComplexMap_comp] at h
  exact h

end FacePoset

attribute [local instance 2000] Classical.decEq

/-! ### Abstract simplicial complexes -/

section Abstract

variable {V : Type*} {K : AbstractSimplicialComplex V} {A : Set V} {n : ℕ}

/-- **Induced subcomplexes** (A. Björner, *Topological methods*, Handbook of Combinatorics, 1995,
Lemma 11.11 and its proof). Let `A` be a set of vertices of a simplicial complex `K` such that the
faces without vertices in `A` have at most `N` vertices and `(n - 1)`-connected links. Then the
inclusion of the subcomplex that is induced on `A` is an `n`-connected map. -/
theorem isNConnected_restrictInclusion {N : ℕ} (hN : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N)
    (hlk : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) →
      IsConnBelow n (Poly (link K.toPreAbstractSimplicialComplex σ))) :
    (K.restrictInclusion A).realizationMap.IsNConnected n := by
  have h := isNConnected_orderComplexMap_faceOrderHom (K.restrictInclusion A)
    (AbstractSimplicialComplex.coe_restrictInclusion K A)
    (fun σ => (AbstractSimplicialComplex.mem_restrict_iff K A σ).2) hN hlk
  have h₁ := (barycentricSubdivisionRealizationHomeomorph (K.restrict A)).toHomotopyEquiv
    |>.isWeakHomotopyEquivalence
  have h₂ := (barycentricSubdivisionRealizationHomeomorph K).toHomotopyEquiv
    |>.isWeakHomotopyEquivalence
  exact h₁.isNConnected_comp_iff'.1 ((h₂.isNConnected_comp_iff.2 h).of_homotopic
    (homotopic_realizationMap_comp_barycentricSubdivision (K.restrictInclusion A)).symm)

/-- **Induced subcomplexes with contractible links** (A. Björner, *Topological methods*, Handbook of
Combinatorics, 1995, p. 1858). If the links of the faces without vertices in `A` are contractible,
the inclusion of the subcomplex that is induced on `A` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_restrictInclusion {N : ℕ}
    (hN : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N)
    (hlk : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) →
      ContractibleSpace (Poly (link K.toPreAbstractSimplicialComplex σ))) :
    ∃ e : (K.restrict A).Realization ≃ₕ K.Realization,
      e.toFun = (K.restrictInclusion A).realizationMap := by
  have hw := ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun n =>
    isNConnected_restrictInclusion (n := n) hN fun σ hσ hA => by
      have := hlk σ hσ hA
      exact IsConnBelow.of_contractibleSpace n
  have := cwType_realization (K.restrict A)
  have := cwType_realization K
  exact ⟨hw.homotopyEquiv, hw.homotopyEquiv_toFun⟩

end Abstract

/-! ### Precomplexes -/

section Pre

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {A : Set ι} {n : ℕ}

omit [DecidableEq ι] in
theorem isConnBelow_poly_map_iff {κ : Type*} [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) {m : ℕ} :
    IsConnBelow m (Poly (K.map f)) ↔ IsConnBelow m (Poly K) :=
  (IsConnBelow.homeomorph_iff (relabelHomeomorph K ⟨f, hf⟩) m).symm

/-- The subcomplex on `A` as a restriction of the complex on the vertices of `K`. -/
def restrictToCxHomeomorph (K : PreAbstractSimplicialComplex ι) (A : Set ι) :
    ((PreCx.toCx K).restrict (Subtype.val ⁻¹' A)).Realization ≃ₜ Poly (fullSub K A) :=
  (realizationHomeomorph _).trans ((relabelHomeomorph _ (Function.Embedding.subtype _)).trans
    ((relabelHomeomorph _ (Function.Embedding.subtype _)).trans (congrHomeomorph (by
      have : DecidablePred (· ∈ (Subtype.val ⁻¹' A : Set {a : ι // ({a} : Finset ι) ∈ K})) :=
        Classical.decPred _
      refine SetLike.ext fun σ => ?_
      rw [mem_map_iff]
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.1 hτ
        rw [AbstractSimplicialComplex.restrict_toPreAbstractSimplicialComplex,
          mem_restrict_iff_map] at hρ
        refine ⟨?_, fun v hv => ?_⟩
        · rw [← Finset.map_eq_image, ← Finset.map_eq_image]
          exact hρ
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hw
          exact u.2
      · rintro ⟨hσ, hA⟩
        rw [← PreCx.toCx_map K, mem_map_iff] at hσ
        obtain ⟨τ, hτ, rfl⟩ := hσ
        have hτA : (τ.subtype (· ∈ (Subtype.val ⁻¹' A : Set _))).map
            (Function.Embedding.subtype _) = τ := Finset.subtype_map_of_mem fun v hv =>
          hA (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv))
        refine ⟨τ, mem_map_iff.2 ⟨τ.subtype (· ∈ (Subtype.val ⁻¹' A : Set _)), ?_, ?_⟩, rfl⟩
        · rw [AbstractSimplicialComplex.restrict_toPreAbstractSimplicialComplex,
            mem_restrict_iff_map, hτA]
          exact hτ
        · rw [← Finset.map_eq_image, hτA]))))

/-- The links of `K` and of the complex on the vertices of `K` have the same space. -/
def linkToCxHomeomorph (K : PreAbstractSimplicialComplex ι)
    (σ : Finset {a : ι // ({a} : Finset ι) ∈ K}) :
    Poly (link (PreCx.toCx K).toPreAbstractSimplicialComplex σ) ≃ₜ
      Poly (link K (σ.map (Function.Embedding.subtype _))) :=
  (relabelHomeomorph _ (Function.Embedding.subtype _)).trans (congrHomeomorph (by
    rw [map_link _ (Function.Embedding.subtype _).injective, PreCx.toCx_map,
      Finset.map_eq_image]))

theorem isNConnected_restrictInclusion_toCx {N : ℕ}
    (hN : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N)
    (hlk : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → IsConnBelow n (Poly (link K σ))) :
    ((PreCx.toCx K).restrictInclusion (Subtype.val ⁻¹' A)).realizationMap.IsNConnected n := by
  have hA : ∀ σ : Finset {a : ι // ({a} : Finset ι) ∈ K}, (∀ v ∈ σ, v ∉ Subtype.val ⁻¹' A) →
      ∀ v ∈ σ.map (Function.Embedding.subtype _), v ∉ A := fun σ h v hv => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
    exact h w hw
  refine isNConnected_restrictInclusion (N := N) (fun σ hσ h => ?_) fun σ hσ h => ?_
  · rw [← Finset.card_map (Function.Embedding.subtype _)]
    exact hN _ hσ (hA σ h)
  · exact (IsConnBelow.homeomorph_iff (linkToCxHomeomorph K σ) n).2 (hlk _ hσ (hA σ h))

/-- **Induced subcomplexes** (A. Björner, *Topological methods*, Handbook of Combinatorics, 1995,
Lemma 11.11). Let `A` be a set of vertices of a simplicial complex `K` such that the faces without
vertices in `A` have at most `N` vertices and `(n - 1)`-connected links. Then the subcomplex that is
induced on `A` is `(m - 1)`-connected if and only if `K` is, for every `m ≤ n`. -/
theorem isConnBelow_fullSub_iff {N : ℕ} (hN : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N)
    (hlk : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → IsConnBelow n (Poly (link K σ))) {m : ℕ} (hm : m ≤ n) :
    IsConnBelow m (Poly (fullSub K A)) ↔ IsConnBelow m (Poly K) := by
  rw [← IsConnBelow.homeomorph_iff (restrictToCxHomeomorph K A),
    ← IsConnBelow.homeomorph_iff (PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K))]
  exact isConnBelow_iff_of_isNConnected (isNConnected_restrictInclusion_toCx hN hlk) hm

/-- If the links of the faces without vertices in `A` are `(n - 1)`-connected and the subcomplex
that is induced on `A` is `n`-connected, then `K` is `n`-connected. -/
theorem isConnBelow_of_fullSub {N : ℕ} (hN : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N)
    (hlk : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → IsConnBelow n (Poly (link K σ)))
    (hA : IsConnBelow (n + 1) (Poly (fullSub K A))) : IsConnBelow (n + 1) (Poly K) := by
  rw [← IsConnBelow.homeomorph_iff (restrictToCxHomeomorph K A)] at hA
  rw [← IsConnBelow.homeomorph_iff
    (PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K))]
  exact isConnBelow_succ_of_isNConnected (isNConnected_restrictInclusion_toCx hN hlk) hA

/-- The induced subcomplex as a complex on all vertices or on the vertices in `A`. -/
def restrictHomeomorph (K : PreAbstractSimplicialComplex ι) (A : Set ι) :
    Poly (K.restrict A) ≃ₜ Poly (fullSub K A) :=
  (relabelHomeomorph _ (Function.Embedding.subtype _)).trans (congrHomeomorph
    (SetLike.ext fun σ => PreAbstractSimplicialComplex.mem_map_restrict_iff K A σ))

/-- **Induced subcomplexes** (A. Björner, *Topological methods*, Handbook of Combinatorics, 1995,
Lemma 11.11), for the restriction `K.restrict A`, whose vertices are the elements of `A`. -/
theorem isConnBelow_restrict_iff {N : ℕ} (hN : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N)
    (hlk : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → IsConnBelow n (Poly (link K σ))) {m : ℕ} (hm : m ≤ n) :
    IsConnBelow m (Poly (K.restrict A)) ↔ IsConnBelow m (Poly K) := by
  rw [IsConnBelow.homeomorph_iff (restrictHomeomorph K A), isConnBelow_fullSub_iff hN hlk hm]

/-- **Induced subcomplexes with contractible links** (A. Björner, *Topological methods*, Handbook of
Combinatorics, 1995, p. 1858). If the links of the faces without vertices in `A` are contractible,
the subcomplex that is induced on `A` is homotopy equivalent to `K`. -/
theorem nonempty_homotopyEquiv_fullSub {N : ℕ}
    (hN : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N)
    (hlk : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ A) → ContractibleSpace (Poly (link K σ))) :
    Nonempty (Poly (fullSub K A) ≃ₕ Poly K) := by
  have hw := ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun n =>
    isNConnected_restrictInclusion_toCx (n := n) hN fun σ hσ hA => by
      have := hlk σ hσ hA
      exact IsConnBelow.of_contractibleSpace n
  have := cwType_realization ((PreCx.toCx K).restrict (Subtype.val ⁻¹' A))
  have := cwType_realization (PreCx.toCx K)
  exact ⟨(restrictToCxHomeomorph K A).symm.toHomotopyEquiv.trans (hw.homotopyEquiv.trans
    (PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K)).toHomotopyEquiv)⟩

end Pre

end TopComb.InducedSubcomplexes
