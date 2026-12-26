module

public import TopComb.Carriers.SimplicialCarrier
public import TopComb.Nerve.FiberLemma

/-!
# Carriers with values in induced subcomplexes

Let `K` and `L` be simplicial complexes on the vertex sets `V` and `W`, and let `S` assign to every
face of `K` a subset of `W`, monotone in the face. The polyhedra of the subcomplexes of `L` that are
induced on the sets `S σ` form a carrier from `K` to `|L|` (`TopComb.Carriers.vertexCarrier`).

* `TopComb.Carriers.exists_homotopyRel_of_vertexCarrier`: two simplicial maps `f, g : K → L` that
  map every face `σ` into `S σ` are homotopic if the subcomplexes induced on the sets `S σ` are
  contractible. The homotopy fixes the points whose vertices have the same images under `f` and `g`.
* `TopComb.Carriers.exists_homotopyEquiv_realizationMap_of_vertexSets`: let `φ : K → L` be a
  simplicial map, and let `S` assign to every face `τ` of `L` a set `S τ ⊇ τ` of vertices, monotone
  in `τ`. If the subcomplexes induced on `S τ` in `L` and on `φ⁻¹(S τ)` in `K` are contractible,
  then `|φ| : |K| → |L|` is a homotopy equivalence.

All complexes may be infinite. The second theorem contains the fiber theorems for simplicial maps
and for maps to posets in `TopComb.Carriers.Fibers`; the first contains the order homotopy theorems
in `TopComb.Carriers.OrderHomotopy`.
-/

@[expose] public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike TopComb.Nerve
open scoped ContinuousMap

namespace TopComb.Carriers

variable {V W : Type*} {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}

/-! ### Polyhedra of subcomplexes -/

/-- The polyhedron of a subcomplex `M` in the realization of a complex `K ⊇ M` is contractible if
and only if the polyhedron `Poly M` is contractible. -/
theorem contractibleSpace_poly_iff {M : PreAbstractSimplicialComplex V}
    (hM : M ≤ K.toPreAbstractSimplicialComplex) :
    ContractibleSpace (poly K M) ↔ ContractibleSpace (Poly M) :=
  ⟨fun _ => (polyHomeomorph M hM).contractibleSpace,
    fun _ => (polyHomeomorph M hM).symm.contractibleSpace⟩

/-- The polyhedron of a complex, seen as a precomplex, is contractible if and only if its
realization is. -/
theorem contractibleSpace_poly_self_iff :
    ContractibleSpace (Poly K.toPreAbstractSimplicialComplex) ↔ ContractibleSpace K.Realization :=
  ⟨fun _ => (realizationHomeomorph K).contractibleSpace,
    fun _ => (realizationHomeomorph K).symm.contractibleSpace⟩

/-! ### The carrier of a family of vertex sets -/

/-- The carrier with values in the polyhedra of the subcomplexes of `L` that are induced on the
vertex sets `S σ`. -/
def vertexCarrier (L : AbstractSimplicialComplex W) (S : Face K →o Set W) :
    Face K →o Set L.Realization where
  toFun σ := poly L (fullSub L.toPreAbstractSimplicialComplex (S σ))
  monotone' _ _ h := poly_mono L (fullSub_mono _ (S.monotone h))

/-- The points of the value of `vertexCarrier L S` at `σ` are the points with support in `S σ`. -/
theorem mem_vertexCarrier {S : Face K →o Set W} {σ : Face K} {y : L.Realization} :
    y ∈ vertexCarrier L S σ ↔ (y.1.support : Set W) ⊆ S σ :=
  ⟨fun h => h.2, fun h => ⟨support_mem L y, h⟩⟩

theorem contractibleSpace_vertexCarrier {S : Face K →o Set W} {σ : Face K}
    (h : ContractibleSpace (Poly (fullSub L.toPreAbstractSimplicialComplex (S σ)))) :
    ContractibleSpace (vertexCarrier L S σ) :=
  (contractibleSpace_poly_iff (fullSub_le _ _)).2 h

variable [DecidableEq W]

/-- A simplicial map that maps every face `σ` into `S σ` is carried by `vertexCarrier L S`. -/
theorem carries_realizationMap {S : Face K →o Set W}
    {f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hf : ∀ σ : Face K, ∀ v ∈ σ.1, f v ∈ S σ) :
    Carries (vertexCarrier L S) f.realizationMap := fun x => by
  rw [mem_vertexCarrier, TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
  exact hf _ v (by rwa [carrier_val])

/-- **Homotopies of simplicial maps.** Let `f, g : K → L` be simplicial maps, and let `S` assign to
every face `σ` of `K` a set of vertices of `L` that contains `f σ` and `g σ` and is monotone in `σ`.
If the subcomplexes of `L` that are induced on the sets `S σ` are contractible, then `|f|` and `|g|`
are homotopic through maps carried by `S`, relative to the points of the subcomplex of `K` that is
induced on the vertices `v` with `f v = g v`. -/
theorem exists_homotopyRel_of_vertexCarrier (S : Face K →o Set W)
    (f g : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : ∀ σ : Face K, ∀ v ∈ σ.1, f v ∈ S σ) (hg : ∀ σ : Face K, ∀ v ∈ σ.1, g v ∈ S σ)
    (hS : ∀ σ : Face K,
      ContractibleSpace (Poly (fullSub L.toPreAbstractSimplicialComplex (S σ)))) :
    ∃ H : f.realizationMap.HomotopyRel g.realizationMap
      (poly K (fullSub K.toPreAbstractSimplicialComplex {v | f v = g v})),
      ∀ t, Carries (vertexCarrier L S) fun x => H (t, x) := by
  refine exists_homotopyRel_carries _ _ (fun σ _ => ?_) (carries_realizationMap hf)
    (carries_realizationMap hg) fun x hx => ?_
  · have := contractibleSpace_vertexCarrier (hS σ)
    exact TopologicalSpace.IsConnBelow.of_contractibleSpace _
  · refine Subtype.ext ?_
    rw [SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val]
    exact Finsupp.mapDomain_congr fun v hv => hx.2 hv

/-- **A criterion for homotopy equivalences.** Let `φ : K → L` be a simplicial map of arbitrary
simplicial complexes, and let `S` assign to every face `τ` of `L` a set of vertices of `L` with
`τ ⊆ S τ`, monotone in `τ`. If for every `τ` the subcomplex of `L` that is induced on `S τ` and the
subcomplex of `K` that is induced on `φ⁻¹(S τ)` are contractible, then `|φ| : |K| → |L|` is a
homotopy equivalence. There is a homotopy inverse that maps every closed simplex `τ` into the
polyhedron of the subcomplex induced on `φ⁻¹(S τ)`. -/
theorem exists_homotopyEquiv_realizationMap_of_vertexSets
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (S : Face L →o Set W) (hS : ∀ τ : Face L, ∀ w ∈ τ.1, w ∈ S τ)
    (hL : ∀ τ : Face L, ContractibleSpace (Poly (fullSub L.toPreAbstractSimplicialComplex (S τ))))
    (hK : ∀ τ : Face L,
      ContractibleSpace (Poly (fullSub K.toPreAbstractSimplicialComplex (φ ⁻¹' S τ)))) :
    ∃ e : K.Realization ≃ₕ L.Realization, e.toFun = φ.realizationMap ∧
      ∀ y, ((e.invFun y).1.support : Set V) ⊆ φ ⁻¹' S (carrier L y) := by
  classical
  -- the preimages of the sets `S τ`, for the faces `τ` of `L`
  let T : Face L →o Set V := ⟨fun τ => φ ⁻¹' S τ, fun _ _ h => preimage_mono (S.monotone h)⟩
  -- the preimages of the sets `S (φ σ)`, for the faces `σ` of `K`
  let im : Face K →o Face L :=
    ⟨fun σ => ⟨σ.1.image φ, φ.map_face σ.2⟩, fun _ _ h => Finset.image_subset_image h⟩
  obtain ⟨g, hg⟩ := exists_carries_of_contractibleSpace (Φ := vertexCarrier K T)
    fun τ => contractibleSpace_vertexCarrier (hK τ)
  have hid₁ : Carries (vertexCarrier L S) (ContinuousMap.id L.Realization) := fun y => by
    rw [mem_vertexCarrier]
    exact fun w hw => hS _ w (by rwa [carrier_val])
  have hid₂ : Carries (vertexCarrier K (T.comp im)) (ContinuousMap.id K.Realization) := fun x => by
    rw [mem_vertexCarrier]
    exact fun v hv => hS _ _ (Finset.mem_image_of_mem φ (by rwa [carrier_val]))
  have h₁ : Carries (vertexCarrier L S) (φ.realizationMap.comp g) := fun y => by
    rw [mem_vertexCarrier, ContinuousMap.comp_apply,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    exact mem_vertexCarrier.1 (hg y) hv
  have h₂ : Carries (vertexCarrier K (T.comp im)) (g.comp φ.realizationMap) := fun x => by
    have h := hg (φ.realizationMap x)
    have hc : carrier L (φ.realizationMap x) = im (carrier K x) := Subtype.ext (by
      rw [carrier_val, TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
      change _ = (carrier K x).1.image φ
      rw [carrier_val])
    rw [hc] at h
    exact h
  refine ⟨{ toFun := φ.realizationMap
            invFun := g
            left_inv := homotopic_of_carries_of_contractibleSpace
              (fun σ => contractibleSpace_vertexCarrier (hK (im σ))) h₂ hid₂
            right_inv := homotopic_of_carries_of_contractibleSpace
              (fun τ => contractibleSpace_vertexCarrier (hL τ)) h₁ hid₁ }, rfl,
    fun y => mem_vertexCarrier.1 (hg y)⟩

end TopComb.Carriers
