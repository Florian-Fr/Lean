module

public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone

/-!
# Polyhedra of precomplexes

For an abstract simplicial complex `K` on `ι` and a precomplex `P` (a set of nonempty finite
sets of vertices, closed under nonempty subsets), `TopComb.poly K P` is the set of points of the
realization `|K|` whose barycentric support is a face of `P`. When `P ≤ K` it is the polyhedron of
`P`, with the subspace topology of `|K|`.

* `TopComb.poly_sup`, `TopComb.poly_inf`: `poly K (A ⊔ B) = poly K A ∪ poly K B` and
  `poly K (A ⊓ B) = poly K A ∩ poly K B`.
* `TopComb.PreCx.toCx`: a precomplex as an abstract simplicial complex on its vertex subtype;
  `TopComb.PreCx.polyHomeomorph`: its realization is homeomorphic to `poly K P`.
* `TopComb.contractibleSpace_poly_of_isCone`: the polyhedron of a cone is contractible.
* `TopComb.isConnBelow_poly_relabel`: connectivity of polyhedra is invariant under injective
  relabeling of the vertices and change of the ambient complex.
-/

@[expose] public section

noncomputable section

open TopologicalSpace AbstractSimplicialComplex

namespace TopComb

variable {ι : Type*}

/-- The polyhedron of a precomplex `P` in the realization of `K`: the points whose barycentric
support is a face of `P`. -/
def poly (K : AbstractSimplicialComplex ι) (P : PreAbstractSimplicialComplex ι) :
    Set K.Realization :=
  {y | y.1.support ∈ P}

variable (K : AbstractSimplicialComplex ι)

@[simp]
theorem mem_poly {P : PreAbstractSimplicialComplex ι} {y : K.Realization} :
    y ∈ poly K P ↔ y.1.support ∈ P :=
  Iff.rfl

theorem poly_mono {P Q : PreAbstractSimplicialComplex ι} (h : P ≤ Q) : poly K P ⊆ poly K Q :=
  fun _ hy => h hy

theorem poly_sup (A B : PreAbstractSimplicialComplex ι) :
    poly K (A ⊔ B) = poly K A ∪ poly K B :=
  rfl

theorem poly_inf (A B : PreAbstractSimplicialComplex ι) :
    poly K (A ⊓ B) = poly K A ∩ poly K B :=
  rfl

/-- The polyhedron of `K` itself is the whole realization. -/
theorem poly_self : poly K K.toPreAbstractSimplicialComplex = Set.univ :=
  Set.eq_univ_of_forall fun y => support_mem K y

theorem isClosed_poly {P : PreAbstractSimplicialComplex ι}
    (hP : P ≤ K.toPreAbstractSimplicialComplex) : IsClosed (poly K P) :=
  isClosed_setOf_support_mem hP

namespace PreCx

variable (P : PreAbstractSimplicialComplex ι)

/-- A precomplex as an abstract simplicial complex on its vertex subtype. -/
def toCx : AbstractSimplicialComplex {a : ι // ({a} : Finset ι) ∈ P} where
  faces := {s | s.map (Function.Embedding.subtype _) ∈ P}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨?_, fun t hts ht => ?_⟩
    · exact Finset.map_nonempty.1 (P.isRelLowerSet_faces hs).1
    · exact (P.isRelLowerSet_faces hs).2 (Finset.map_subset_map.2 hts) (ht.map)
  singleton_mem v := by
    change ({v} : Finset _).map _ ∈ P
    simpa using v.2

theorem mem_toCx {s : Finset {a : ι // ({a} : Finset ι) ∈ P}} :
    s ∈ toCx P ↔ s.map (Function.Embedding.subtype _) ∈ P :=
  Iff.rfl

theorem toCx_map [DecidableEq ι] :
    (toCx P).toPreAbstractSimplicialComplex.map (Function.Embedding.subtype _) = P := by
  classical
  ext σ
  change σ ∈ (toCx P).toPreAbstractSimplicialComplex.map _ ↔ σ ∈ P
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [← Finset.map_eq_image]
    exact hs
  · intro hσ
    have hv : ∀ a ∈ σ, ({a} : Finset ι) ∈ P := fun a ha =>
      (P.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 ha) (Finset.singleton_nonempty a)
    refine ⟨σ.subtype _, ?_, ?_⟩
    · change (σ.subtype _).map _ ∈ P
      rw [Finset.subtype_map, Finset.filter_true_of_mem hv]
      exact hσ
    · rw [← Finset.map_eq_image, Finset.subtype_map, Finset.filter_true_of_mem hv]

/-- The realization of `toCx P` is the polyhedron of `P` in any ambient complex containing `P`. -/
def polyHomeomorph {P : PreAbstractSimplicialComplex ι}
    (hP : P ≤ K.toPreAbstractSimplicialComplex) :
    (toCx P).Realization ≃ₜ poly K P :=
  letI := Classical.decEq ι
  (toCx P).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (Function.Embedding.subtype _) (toCx_map P) rfl hP

end PreCx

/-- A cone (every face extends by the apex `v`) has contractible polyhedron. -/
theorem contractibleSpace_poly_of_isCone [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    (hP : P ≤ K.toPreAbstractSimplicialComplex) {v : ι}
    (hv : PreAbstractSimplicialComplex.IsCone P v) :
    ContractibleSpace (poly K P) := by
  have hc : PreAbstractSimplicialComplex.IsCone (PreCx.toCx P).toPreAbstractSimplicialComplex
      ⟨v, hv.apex_mem⟩ := by
    refine ⟨(PreCx.toCx P).singleton_mem _, fun s hs => ?_⟩
    change (insert _ s).map _ ∈ P
    rw [Finset.map_insert]
    exact hv.insert_mem hs
  have := contractibleSpace_realization_of_isCone hc
  exact (PreCx.polyHomeomorph K hP).symm.toHomotopyEquiv.contractibleSpace

/-- The polyhedron of a cone is `IsConnBelow m` for every `m`. -/
theorem isConnBelow_poly_of_isCone [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    (hP : P ≤ K.toPreAbstractSimplicialComplex) {v : ι}
    (hv : PreAbstractSimplicialComplex.IsCone P v) (m : ℕ) : IsConnBelow m (poly K P) :=
  have := contractibleSpace_poly_of_isCone K hP hv
  IsConnBelow.of_contractibleSpace m

/-- Injective relabeling and change of ambient complex preserve the polyhedron of a precomplex up
to homeomorphism. -/
def polyRelabelHomeomorph {α β : Type*} [DecidableEq β] {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} (P : PreAbstractSimplicialComplex α) (f : α ↪ β)
    (hK : P ≤ K.toPreAbstractSimplicialComplex)
    (hL : P.map f ≤ L.toPreAbstractSimplicialComplex) :
    poly K P ≃ₜ poly L (P.map f) :=
  P.relabelingHomeomorph f hK hL

/-- Connectivity of polyhedra is invariant under injective relabeling of the vertices and change
of the ambient complex. -/
theorem isConnBelow_poly_relabel {α β : Type*} [DecidableEq β] {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} (P : PreAbstractSimplicialComplex α) (f : α ↪ β)
    (hK : P ≤ K.toPreAbstractSimplicialComplex)
    (hL : P.map f ≤ L.toPreAbstractSimplicialComplex) {m : ℕ} :
    IsConnBelow m (poly K P) ↔ IsConnBelow m (poly L (P.map f)) :=
  IsConnBelow.homeomorph_iff (polyRelabelHomeomorph P f hK hL) m

/-- Connectivity of the polyhedron of `K` in itself is connectivity of `|K|`. -/
theorem isConnBelow_poly_self_iff {m : ℕ} :
    IsConnBelow m (poly K K.toPreAbstractSimplicialComplex) ↔ IsConnBelow m K.Realization :=
  IsConnBelow.homeomorph_iff ((Homeomorph.setCongr (poly_self K)).trans
    (Homeomorph.Set.univ _)) m

end TopComb
