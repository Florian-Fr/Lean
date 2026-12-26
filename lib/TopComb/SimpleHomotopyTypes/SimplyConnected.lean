module

public import TopComb.SimpleHomotopyTypes.Whitehead
import TopComb.Nerve.FiniteSubcomplexes

/-!
# Whitehead's theorem for simply connected complexes

* `TopComb.SimpleHomotopy.isSimple_of_isEquiv`: every homotopy equivalence between the polyhedra of
  finite simply connected complexes is simple;
* `TopComb.SimpleHomotopy.sameSimpleHomotopyType_iff_nonempty_homotopyEquiv`: two finite simply
  connected complexes have the same simple homotopy type if and only if their polyhedra are homotopy
  equivalent;
* `TopComb.SimpleHomotopy.formalDeformation_iff_nonempty_homotopyEquiv`: for complexes on the same
  infinite vertex type, the same with a sequence of elementary collapses and expansions on this
  vertex type;
* `TopComb.SimpleHomotopy.contractibleSpace_iff_formalDeformation`: a finite complex is contractible
  if and only if it can be transformed into a point.

## References

* J. H. C. Whitehead, *Simplicial spaces, nuclei and m-groups*, 1939.
* M. M. Cohen, *A Course in Simple-Homotopy Theory*, 1973.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve TauCeti.SetLike
open scoped ContinuousMap

namespace TopComb.SimpleHomotopy

section Subdivision

variable {τ : Type} {T : AbstractSimplicialComplex τ}

/-- The map of the barycentric subdivision that sends each face to one of its vertices is simple. -/
theorem isSimple_pick [DecidableEq τ] (hT : T.faces.Finite) :
    IsSimple (sd T) T.toPreAbstractSimplicialComplex (cls (polyMap (pick T) mapsFaces_pick)) := by
  have h₁ : IsSimple T.toPreAbstractSimplicialComplex (sdCyl T) (cls (polyMap Sum.inl fun _ hσ =>
      map_inl_le_sdCyl (S := T) (mem_map_iff.2 ⟨_, hσ, rfl⟩))) :=
    (IsSimple.incl (finite_sdCyl hT) (collapsesTo_sdCyl_left hT)).comp
      (IsSimple.relabel hT (Sum.inl : τ → τ ⊕ Face T) Sum.inl_injective.injOn)
  have h₂ : IsSimple (sd T) (sdCyl T) (cls (polyMap Sum.inr fun _ hσ =>
      map_inr_le_sdCyl (S := T) (mem_map_iff.2 ⟨_, hσ, rfl⟩))) :=
    (IsSimple.incl (finite_sdCyl hT) (collapsesTo_sdCyl_right hT)).comp
      (IsSimple.relabel (finite_sd hT) (Sum.inr : Face T → τ ⊕ Face T) Sum.inr_injective.injOn)
  rw [cls_inr_sdCyl hT] at h₂
  exact h₂.of_comp_left h₁

/-- The class of the homeomorphism from the iterated barycentric subdivision is simple. -/
theorem isSimple_iterHomeo (hT : T.faces.Finite) (r : ℕ) :
    IsSimple (iter T r) T.toPreAbstractSimplicialComplex (cls (iterHomeo T r : C(_, _))) := by
  classical
  induction r generalizing τ with
  | zero =>
    have h : cls (iterHomeo T 0 : C(Poly (iter T 0), Poly T.toPreAbstractSimplicialComplex)) =
        one (Poly (iter T 0)) :=
      congrArg cls (ContinuousMap.ext fun x => iterHomeo_zero T x)
    rw [h]
    exact .refl hT
  | succ r ih =>
    have h₁ := isSimple_pick hT
    rw [cls_pick hT] at h₁
    have h₂ := h₁.comp (ih (T := T.barycentricSubdivision) (finite_sd hT))
    have h₃ : (iterHomeo T (r + 1) :
        C(Poly (iter T (r + 1)), Poly T.toPreAbstractSimplicialComplex)) =
          (sdHomeo T : C(Poly (sd T), Poly T.toPreAbstractSimplicialComplex)).comp
          (iterHomeo T.barycentricSubdivision r : C(Poly (iter T.barycentricSubdivision r),
            Poly T.barycentricSubdivision.toPreAbstractSimplicialComplex)) :=
      ContinuousMap.ext fun x => iterHomeo_succ T r x
    rw [h₃]
    exact h₂

end Subdivision

variable {α β : Type} {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}

/-- Homotopy equivalences are simple, for complexes on a finite vertex type all of whose elements
are vertices. -/
theorem isSimple_of_isEquiv_aux {τ : Type} [Finite τ] {T : AbstractSimplicialComplex τ}
    (hL : L.faces.Finite) [SimplyConnectedSpace (Poly T.toPreAbstractSimplicialComplex)]
    {φ : Cls (Poly T.toPreAbstractSimplicialComplex) (Poly L)} (hφ : IsEquiv φ) :
    IsSimple T.toPreAbstractSimplicialComplex L φ := by
  classical
  have hT : T.faces.Finite := Set.toFinite _
  obtain ⟨g, rfl⟩ := exists_cls φ
  obtain ⟨r, f, hf⟩ := exists_approx g
  have hs := isSimple_iterHomeo hT r
  have hS := finite_iter T hT r
  let S := iter T r
  let M := cyl f S L
  have hM : M.faces.Finite := finite_cyl hS hL
  let l : IteratedVertex r τ T → IteratedVertex r τ T ⊕ β := Sum.inl
  have hl : Function.Injective l := Sum.inl_injective
  have hle : S.map l ≤ M := map_inl_le_cyl hf.maps
  have hinr : IsSimple L M (cls (polyMap Sum.inr (mapsFaces_of_map_le map_inr_le_cyl))) :=
    (IsSimple.incl hM (collapsesTo_cyl_base hS hL)).comp
      (.relabel hL Sum.inr Sum.inr_injective.injOn)
  have hinl : IsSimple S (S.map l) (cls (polyMap l (mapsFaces_map l S))) :=
    .relabel hS l hl.injOn
  -- the inclusion of the upper end of the mapping cylinder
  have key : cls (polyIncl hle) ⊚ cls (polyMap l (mapsFaces_map l S)) =
      cls (polyMap Sum.inr (mapsFaces_of_map_le map_inr_le_cyl)) ⊚ cls (polyMap f hf.maps) := by
    rw [cls_polyMap_comp, cls_comp, polyIncl_comp_polyMap]
    refine cls_polyMap_eq hS _ _ fun σ hσ => ?_
    have h₁ : (σ.image l ∪ σ.image (Sum.inr ∘ f)).toLeft = σ := by ext; simp [l]
    have h₂ : (σ.image l ∪ σ.image (Sum.inr ∘ f)).toRight = σ.image f := by ext; simp [l]
    refine ⟨((nonempty_of_mem hσ).image _).mono Finset.subset_union_left, ?_, ?_⟩
    · rw [h₁]
      exact aug_of_mem hσ
    · rw [h₁, h₂, Finset.union_self]
      exact aug_of_mem (hf.maps σ hσ)
  have hfe : IsEquiv (cls (polyMap f hf.maps)) := by
    rw [hf.cls_eq hT]
    exact hφ.comp hs.isEquiv
  have hincl : IsEquiv (cls (polyIncl hle)) := by
    obtain ⟨l', -, h₁, h₂⟩ := hinl.exists_inv
    have h₃ := (hinr.isEquiv.comp hfe).comp (φ := l') ⟨_, h₂, h₁⟩
    rwa [← key, comp_assoc, h₂, comp_one] at h₃
  have : SimplyConnectedSpace (Poly S) := by
    obtain ⟨e, -⟩ := hs.isEquiv.nonempty
    exact e.simplyConnectedSpace
  have := simplyConnectedSpace_of_isSimple hinl
  obtain ⟨c, hc⟩ := exists_built_of_le hle hM
  have h₁ := (hc.isSimple hincl).comp hinl
  rw [key] at h₁
  have h₂ := h₁.of_comp_left hinr
  rw [hf.cls_eq hT] at h₂
  exact h₂.of_comp_right hs

/-- **Homotopy equivalences are simple.** Every homotopy equivalence between the polyhedra of finite
simply connected complexes is, up to homotopy, a composition of inclusions given by collapses, their
homotopy inverses, and isomorphisms. -/
theorem isSimple_of_isEquiv (hK : K.faces.Finite) (hL : L.faces.Finite)
    [SimplyConnectedSpace (Poly K)] {φ : Cls (Poly K) (Poly L)} (hφ : IsEquiv φ) :
    IsSimple K L φ := by
  classical
  have : Finite {a : α // ({a} : Finset α) ∈ K} := (finite_vertices_of_finite_faces hK).to_subtype
  have hmap := PreCx.toCx_map K
  have hs : IsSimple (PreCx.toCx K).toPreAbstractSimplicialComplex K
      (cls (polyMap Subtype.val (mapsFaces_of_map_le hmap.le))) :=
    .relabel' (Set.toFinite _) _ Subtype.val_injective.injOn hmap _
  have : SimplyConnectedSpace (Poly (PreCx.toCx K).toPreAbstractSimplicialComplex) := by
    obtain ⟨e, -⟩ := hs.isEquiv.nonempty
    exact e.simplyConnectedSpace
  exact (isSimple_of_isEquiv_aux hL (hφ.comp hs.isEquiv)).of_comp_right hs

/-- A finite complex has an isomorphic copy with vertices in `ℕ`. -/
theorem exists_nat_copy {α : Type*} {K : PreAbstractSimplicialComplex α} (hK : K.faces.Finite) :
    ∃ K' : PreAbstractSimplicialComplex ℕ, K'.faces.Finite ∧ SameSimpleHomotopyType K K' ∧
      Nonempty (Poly K ≃ₜ Poly K') := by
  classical
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.1 (finite_vertices_of_finite_faces hK).countable
  exact ⟨K.map f, finite_faces_map hK f, .map_of_injOn hK hf, nonempty_homeomorph_map hf⟩

/-- **Whitehead's theorem.** Two finite simply connected complexes have the same simple homotopy
type if and only if their polyhedra are homotopy equivalent. -/
theorem sameSimpleHomotopyType_iff_nonempty_homotopyEquiv {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : L.faces.Finite) [SimplyConnectedSpace (Poly K)] :
    SameSimpleHomotopyType K L ↔ Nonempty (Poly K ≃ₕ Poly L) := by
  refine ⟨fun h => h.nonempty_homotopyEquiv, fun ⟨e⟩ => ?_⟩
  obtain ⟨K', hK', h₁, ⟨e₁⟩⟩ := exists_nat_copy hK
  obtain ⟨L', hL', h₂, ⟨e₂⟩⟩ := exists_nat_copy hL
  have : SimplyConnectedSpace (Poly K') := e₁.symm.toHomotopyEquiv.simplyConnectedSpace
  exact (h₁.trans (isSimple_of_isEquiv hK' hL' (isEquiv_cls
    ((e₁.symm.toHomotopyEquiv.trans e).trans e₂.toHomotopyEquiv))).sameSimpleHomotopyType).trans
      h₂.symm

variable {ι : Type*} [Infinite ι] {K L : PreAbstractSimplicialComplex ι}

/-- **Whitehead's theorem** for complexes on the same infinite vertex type: two finite simply
connected complexes are joined by a sequence of elementary collapses and expansions if and only if
their polyhedra are homotopy equivalent. -/
theorem formalDeformation_iff_nonempty_homotopyEquiv (hK : K.faces.Finite) (hL : L.faces.Finite)
    [SimplyConnectedSpace (Poly K)] :
    FormalDeformation K L ↔ Nonempty (Poly K ≃ₕ Poly L) := by
  rw [← sameSimpleHomotopyType_iff_formalDeformation hK,
    sameSimpleHomotopyType_iff_nonempty_homotopyEquiv hK hL]

/-- **Contractible complexes** are the complexes that can be transformed into a point by a sequence
of elementary collapses and expansions. -/
theorem contractibleSpace_iff_formalDeformation (hK : K.faces.Finite) (v : ι) :
    ContractibleSpace (Poly K) ↔ FormalDeformation K (point v) := by
  have hv := contractibleSpace_poly_of_collapsible (collapsible_iff.2 ⟨v, .refl _⟩)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (formalDeformation_iff_nonempty_homotopyEquiv hK
      ((Set.finite_singleton ({v} : Finset ι)).subset fun σ hσ => mem_point.1 hσ)).2 ?_
    exact ⟨(ContractibleSpace.hequiv (Poly K) (Poly (point v))).some⟩
  · obtain ⟨e⟩ := h.nonempty_homotopyEquiv
    exact e.contractibleSpace

end TopComb.SimpleHomotopy
