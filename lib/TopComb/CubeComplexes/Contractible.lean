module

public import TopComb.CubeComplexes.CubicalComplex
public import TopComb.Nerve.RetractionCollapse
public import TopComb.Nerve.FiniteSubcomplexes
import Mathlib.Data.Finset.Option
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map

/-!
# The cube complex of a median graph is contractible

The realization of a cubical complex `K` is the realization of the order complex of the poset
`K.Cell` of its cubes, ordered by inclusion; this is the barycentric subdivision of the complex.

* `TopComb.CubeComplexes.IsMedianGraph.collapsible`: **the barycentric subdivision of the cube
  complex of a finite median graph is collapsible.**
* `TopComb.CubeComplexes.IsMedianGraph.contractibleSpace_realization`: **the cube complex of a
  median graph is contractible.** The graph may be infinite.

The median graph is the graph of consistent ideals of a poset with inconsistent pairs. For a maximal
element `p` of a finite set `Q`, the map that removes `p` from the ideals contained in `Q` is a
retraction. A cube `C` lies in the cube that is spanned by `C` and its image, so there is a closure
operator between the identity and the retraction.

## References

* F. Ardila, M. Owen, S. Sullivant, *Geodesics in CAT(0) cubical complexes*, arXiv:1101.2428.
* M. Sageev, *CAT(0) cube complexes and groups*, lecture notes.
-/

@[expose] public section

open Set Function AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open PreAbstractSimplicialComplex TopComb.Nerve

namespace TopComb.CubeComplexes

/-- The poset of the cubes of a cubical complex, ordered by inclusion. -/
abbrev CubicalComplex.Cell {V : Type*} (K : CubicalComplex V) : Type _ := {C : Set V // C ∈ K.cubes}

/-- The realization of a cubical complex: the realization of the order complex of the poset of its
cubes. -/
abbrev CubicalComplex.Realization {V : Type*} (K : CubicalComplex V) : Type _ :=
  AbstractSimplicialComplex.Realization (orderComplex K.Cell)

section Ideals

variable {P : Type*} [PosetWithInconsistentPairs P]

/-- The ideals that arise from the ideals in `C` by removing `p`. -/
def eraseImage (p : P) (C : Set (ConsistentIdeal P)) : Set (ConsistentIdeal P) :=
  {T | ∃ S ∈ C, (T.elems : Set P) = (S.elems : Set P) \ {p}}

theorem eraseImage_mono (p : P) {C D : Set (ConsistentIdeal P)} (h : C ⊆ D) :
    eraseImage p C ⊆ eraseImage p D := fun _ ⟨S, hS, h'⟩ => ⟨S, h hS, h'⟩

theorem notMem_of_mem_eraseImage {p : P} {C : Set (ConsistentIdeal P)} {T : ConsistentIdeal P}
    (hT : T ∈ eraseImage p C) : p ∉ T.elems := by
  obtain ⟨S, -, h⟩ := hT
  rw [← Finset.mem_coe, h]
  simp

theorem eraseImage_eq_self {p : P} {C : Set (ConsistentIdeal P)} (h : ∀ S ∈ C, p ∉ S.elems) :
    eraseImage p C = C := by
  ext T
  constructor
  · rintro ⟨S, hS, h'⟩
    rw [sdiff_singleton_eq_self (by simpa using h S hS), Finset.coe_inj] at h'
    rwa [ConsistentIdeal.ext h']
  · intro hT
    exact ⟨T, hT, (sdiff_singleton_eq_self (by simpa using h T hT)).symm⟩

theorem eraseImage_union (p : P) (C D : Set (ConsistentIdeal P)) :
    eraseImage p (C ∪ D) = eraseImage p C ∪ eraseImage p D := by
  ext T
  simp only [eraseImage, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨S, hS | hS, h⟩
    exacts [Or.inl ⟨S, hS, h⟩, Or.inr ⟨S, hS, h⟩]
  · rintro (⟨S, hS, h⟩ | ⟨S, hS, h⟩)
    exacts [⟨S, Or.inl hS, h⟩, ⟨S, Or.inr hS, h⟩]

/-- If `p` is maximal in the ideals of a cube, then the cube and its image under the removal of `p`
together form a cube. -/
theorem union_eraseImage_mem {p : P} {C : Set (ConsistentIdeal P)}
    (hC : C ∈ cubesOf (idealGraph P)) (hp : ∀ S ∈ C, ∀ q ∈ S.elems, p ≤ q → q = p) :
    C ∪ eraseImage p C ∈ cubesOf (idealGraph P) := by
  classical
  have h := isMedianGraph_idealGraph P
  by_cases hex : ∃ T ∈ C, p ∉ T.elems
  · -- the image lies in the cube
    obtain ⟨T, hT, hpT⟩ := hex
    rwa [union_eq_self_of_subset_right]
    rintro U ⟨S, hS, hU⟩
    refine h.isGeodConvex_of_mem_cubesOf hC hS hT (mem_geodInterval_idealGraph.2 ⟨?_, ?_⟩)
    · intro q hq
      rw [Finset.mem_inter] at hq
      rw [← Finset.mem_coe, hU]
      exact ⟨hq.1, by rintro rfl; exact hpT hq.2⟩
    · intro q hq
      rw [← Finset.mem_coe, hU] at hq
      exact Finset.mem_union_left _ hq.1
  · -- the image is a parallel face
    push Not at hex
    obtain ⟨n, φ, hφ, rfl⟩ := hC
    have hpφ (A : Finset (Fin n)) : p ∈ (φ A).elems := hex _ ⟨A, rfl⟩
    let ε (A : Finset (Fin n)) : ConsistentIdeal P := (φ A).erase p (hp _ ⟨A, rfl⟩)
    have hε (A : Finset (Fin n)) : (ε A).elems = (φ A).elems.erase p := rfl
    let ψ (X : Finset (Option (Fin n))) : ConsistentIdeal P :=
      if none ∈ X then φ X.eraseNone else ε X.eraseNone
    have hψp (X : Finset (Option (Fin n))) : p ∈ (ψ X).elems ↔ none ∈ X := by
      by_cases hX : none ∈ X
      · simp [ψ, hX, hpφ]
      · simp [ψ, hX, hε]
    have hcov {S T : ConsistentIdeal P} (hS : p ∈ S.elems) (hST : S.elems ⋖ T.elems) :
        S.elems.erase p ⋖ T.elems.erase p := by
      obtain ⟨a, ha, h'⟩ := Finset.covBy_iff_exists_insert.1 hST
      rw [← h', Finset.erase_insert_of_ne (by rintro rfl; exact ha hS)]
      exact Finset.covBy_insert fun h => ha (Finset.mem_of_mem_erase h)
    have hψ : IsCubeMap (idealGraph P) ψ := by
      constructor
      · intro X Y hXY
        have h₁ : none ∈ X ↔ none ∈ Y := by rw [← hψp X, ← hψp Y, hXY]
        have h₂ : X.eraseNone = Y.eraseNone := by
          refine hφ.injective ?_
          by_cases hX : none ∈ X
          · simpa [ψ, hX, h₁.1 hX] using hXY
          · have h₃ : ε X.eraseNone = ε Y.eraseNone := by
              simpa [ψ, hX, mt h₁.2 hX] using hXY
            refine ConsistentIdeal.ext ?_
            rw [← Finset.insert_erase (hpφ X.eraseNone), ← Finset.insert_erase (hpφ Y.eraseNone),
              ← hε, ← hε, h₃]
        ext a
        cases a with
        | none => exact h₁
        | some a => rw [← Finset.mem_eraseNone, ← Finset.mem_eraseNone, h₂]
      · intro X i hi
        cases i with
        | none =>
          have h₁ : (insert none X).eraseNone = X.eraseNone := by ext; simp
          have h₂ : ψ (insert none X) = φ X.eraseNone := by simp [ψ, h₁]
          have h₃ : ψ X = ε X.eraseNone := by simp [ψ, hi]
          rw [h₂, h₃]
          exact Or.inr (hε _ ▸ Finset.erase_covBy (hpφ _))
        | some i =>
          have h₁ : (insert (some i) X).eraseNone = insert i X.eraseNone := by ext; simp
          have h₂ := hφ.adj X.eraseNone i (by simpa using hi)
          by_cases hX : none ∈ X
          · simpa [ψ, hX, h₁] using h₂
          · have h₃ : ψ (insert (some i) X) = ε (insert i X.eraseNone) := by simp [ψ, hX, h₁]
            have h₄ : ψ X = ε X.eraseNone := by simp [ψ, hX]
            rw [h₃, h₄]
            exact h₂.imp (hcov (hpφ _)) (hcov (hpφ _))
    convert hψ.range_mem using 1
    ext T
    constructor
    · rintro (⟨A, rfl⟩ | ⟨_, ⟨A, rfl⟩, hT⟩)
      · refine ⟨insert none (A.map Embedding.some), ?_⟩
        have : (insert none (A.map Embedding.some)).eraseNone = A := by ext; simp
        simp only [ψ, Finset.mem_insert_self, ite_true, this]
      · refine ⟨A.map Embedding.some, ?_⟩
        have : (A.map Embedding.some).eraseNone = A := by ext; simp
        have h₁ : ψ (A.map Embedding.some) = ε A := by simp [ψ, this]
        rw [h₁]
        refine ConsistentIdeal.ext ?_
        rw [hε, ← Finset.coe_inj, hT, Finset.coe_erase]
    · rintro ⟨X, rfl⟩
      by_cases hX : none ∈ X
      · exact Or.inl ⟨X.eraseNone, by simp [ψ, hX]⟩
      · refine Or.inr ⟨_, ⟨X.eraseNone, rfl⟩, ?_⟩
        have h₁ : ψ X = ε X.eraseNone := by simp [ψ, hX]
        rw [h₁, hε, Finset.coe_erase]

/-- If `p` is maximal in the ideals of a cube, then the removal of `p` maps the cube to a cube. -/
theorem eraseImage_mem {p : P} {C : Set (ConsistentIdeal P)} (hC : C ∈ cubesOf (idealGraph P))
    (hp : ∀ S ∈ C, ∀ q ∈ S.elems, p ≤ q → q = p) : eraseImage p C ∈ cubesOf (idealGraph P) := by
  classical
  have h := isMedianGraph_idealGraph P
  have hD := union_eraseImage_mem hC hp
  have hE : eraseImage p C = (C ∪ eraseImage p C) ∩ {S | p ∈ S.elems}ᶜ := by
    refine Subset.antisymm (fun T hT => ⟨Or.inr hT, notMem_of_mem_eraseImage hT⟩) ?_
    rintro T ⟨hT | hT, hpT⟩
    · exact ⟨T, hT, (sdiff_singleton_eq_self (by simpa using hpT)).symm⟩
    · exact hT
  have hne : (eraseImage p C).Nonempty := by
    obtain ⟨S, hS⟩ := IsMedianGraph.nonempty_of_mem_cubesOf hC
    exact ⟨S.erase p (hp S hS), S, hS, Finset.coe_erase _ _⟩
  refine h.mem_cubesOf_of_subset hD ?_ hne subset_union_right
  rw [hE]
  exact (h.isGeodConvex_of_mem_cubesOf hD).inter (isHalfspace_mem_elems p).2

variable (P) in
/-- The poset of the cubes in the graph of consistent ideals whose vertices are contained in `Q`. -/
abbrev BoundedCell (Q : Finset P) : Type _ :=
  {C : Set (ConsistentIdeal P) // C ∈ cubesOf (idealGraph P) ∧ ∀ S ∈ C, S.elems ⊆ Q}

instance (Q : Finset P) : Finite (BoundedCell P Q) := by
  have h₁ : {S : ConsistentIdeal P | S.elems ⊆ Q}.Finite :=
    Finite.of_finite_image (f := ConsistentIdeal.elems)
      (Q.powerset.finite_toSet.subset (by rintro _ ⟨S, hS, rfl⟩; simpa using hS))
      fun _ _ _ _ => ConsistentIdeal.ext
  have h₂ : {C | C ∈ cubesOf (idealGraph P) ∧ ∀ S ∈ C, S.elems ⊆ Q}.Finite :=
    h₁.finite_subsets.subset fun C hC => hC.2
  exact h₂.to_subtype

/-- The removal of a maximal element `p` of `Q` is a retraction of the poset of the cubes in `Q` to
that of the cubes in `Q \ p`. -/
theorem exists_closureRetraction [DecidableEq P] {Q : Finset P} {p : P}
    (hp : ∀ q ∈ Q, p ≤ q → q = p) :
    ∃ (e : BoundedCell P (Q.erase p) ↪o BoundedCell P Q)
      (ρ : BoundedCell P Q →o BoundedCell P (Q.erase p)), ClosureRetraction e ρ := by
  have hmax (C : BoundedCell P Q) : ∀ S ∈ C.1, ∀ q ∈ S.elems, p ≤ q → q = p :=
    fun S hS q hq => hp q (C.2.2 S hS hq)
  have hsub (C : BoundedCell P Q) {T : ConsistentIdeal P} (hT : T ∈ eraseImage p C.1) :
      T.elems ⊆ Q.erase p := by
    intro q hq
    refine Finset.mem_erase.2 ⟨fun h => notMem_of_mem_eraseImage hT (h ▸ hq), ?_⟩
    obtain ⟨S, hS, hTS⟩ := hT
    rw [← Finset.mem_coe, hTS] at hq
    exact C.2.2 S hS hq.1
  have hfix (C : BoundedCell P (Q.erase p)) : eraseImage p C.1 = C.1 :=
    eraseImage_eq_self fun S hS h => Finset.notMem_erase p Q (C.2.2 S hS h)
  refine ⟨⟨⟨fun C => ⟨C.1, C.2.1, fun S hS => (C.2.2 S hS).trans (Finset.erase_subset _ _)⟩,
    fun C D h => Subtype.ext (congrArg (fun C : BoundedCell P Q => C.1) h)⟩, Iff.rfl⟩,
    ⟨fun C => ⟨eraseImage p C.1, eraseImage_mem C.2.1 (hmax C), fun T => hsub C⟩,
      fun C D h => eraseImage_mono p h⟩, fun C => Subtype.ext (hfix C),
    ⟨fun C => ⟨C.1 ∪ eraseImage p C.1, union_eraseImage_mem C.2.1 (hmax C), ?_⟩, fun C D h => ?_⟩,
    fun C => subset_union_left, fun C => Subtype.ext ?_, fun C => subset_union_right,
    fun C => Subtype.ext ?_⟩
  · rintro S (hS | hS)
    · exact C.2.2 S hS
    · exact (hsub C hS).trans (Finset.erase_subset _ _)
  · exact union_subset_union h (eraseImage_mono p h)
  · change (C.1 ∪ eraseImage p C.1) ∪ eraseImage p (C.1 ∪ eraseImage p C.1) =
      C.1 ∪ eraseImage p C.1
    rw [eraseImage_union, eraseImage_eq_self (C := eraseImage p C.1)
      fun S => notMem_of_mem_eraseImage, union_self, union_assoc, union_self]
  · change C.1 ∪ eraseImage p C.1 = C.1
    rw [hfix, union_self]

/-- The order complex of the poset of the cubes in a finite set `Q` is collapsible. -/
theorem collapsible_boundedCell (Q : Finset P) :
    Collapsible (orderComplex (BoundedCell P Q)).toPreAbstractSimplicialComplex := by
  classical
  induction hn : Q.card generalizing Q with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hn
    let v : BoundedCell P ∅ := ⟨{⊥}, singleton_mem_cubesOf _, by rintro _ rfl; simp⟩
    have hv (C : BoundedCell P ∅) : C = v := by
      refine Subtype.ext (Set.eq_singleton_iff_nonempty_unique_mem.2
        ⟨IsMedianGraph.nonempty_of_mem_cubesOf C.2.1, fun S hS => ConsistentIdeal.ext ?_⟩)
      exact Finset.subset_empty.1 (C.2.2 S hS)
    refine collapsible_iff.2 ⟨v, ?_⟩
    have : (orderComplex (BoundedCell P ∅)).toPreAbstractSimplicialComplex = point v := by
      refine SetLike.ext fun σ => ?_
      rw [mem_point, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        mem_orderComplex_iff']
      constructor
      · rintro ⟨h, -⟩
        exact Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨h, fun C _ => hv C⟩
      · rintro rfl
        exact ⟨Finset.singleton_nonempty v, fun C _ D _ => Or.inl (by rw [hv C, hv D])⟩
    rw [this]
  | succ n ih =>
    have hne : Q.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨p, hp⟩ := Q.exists_maximal hne
    obtain ⟨e, ρ, h⟩ := exists_closureRetraction fun q hq hpq => hp.eq_of_ge hq hpq
    refine Collapsible.of_collapsesTo h.collapsesTo ?_
    rw [← map_orderComplex_eq_fullSub]
    exact (ih _ (by rw [Finset.card_erase_of_mem hp.1, hn, Nat.add_sub_cancel])).map e e.injective

end Ideals

/-! ### Median graphs -/

/-- Isomorphic graphs have isomorphic posets of cubes. -/
def cellCongr {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    {C // C ∈ cubesOf G} ≃o {C // C ∈ cubesOf G'} where
  toFun C := ⟨e '' C.1, image_mem_cubesOf e C.2⟩
  invFun C := ⟨e.symm '' C.1, image_mem_cubesOf e.symm C.2⟩
  left_inv C := Subtype.ext (by ext x; simp)
  right_inv C := Subtype.ext (by ext x; simp)
  map_rel_iff' := image_subset_image_iff e.injective

namespace IsMedianGraph

variable {V : Type*} {G : SimpleGraph V} (h : IsMedianGraph G)

/-- **The barycentric subdivision of the cube complex of a finite median graph is collapsible.** -/
theorem collapsible [Finite V] :
    Collapsible (orderComplex h.cubicalComplex.Cell).toPreAbstractSimplicialComplex := by
  classical
  obtain ⟨v⟩ := h.connected.nonempty
  let e := rootedIso v h
  have : Finite (RootedHalfspace G v) := inferInstanceAs (Finite {H : Set V // _})
  have := Fintype.ofFinite (RootedHalfspace G v)
  let f : BoundedCell (RootedHalfspace G v) Finset.univ ↪o h.cubicalComplex.Cell :=
    (OrderIso.toOrderEmbedding ⟨⟨fun C => ⟨C.1, C.2.1⟩,
      fun C => ⟨C.1, C.2, fun _ _ => Finset.subset_univ _⟩, fun _ => rfl, fun _ => rfl⟩,
      Iff.rfl⟩).trans (cellCongr e.symm).toOrderEmbedding
  have hf : range f = univ := by
    refine eq_univ_of_forall fun C => ⟨⟨(cellCongr e C).1, (cellCongr e C).2,
      fun _ _ => Finset.subset_univ _⟩, ?_⟩
    exact (cellCongr e).symm_apply_apply C
  have h₁ := (collapsible_boundedCell (P := RootedHalfspace G v) Finset.univ).map f f.injective
  rwa [map_orderComplex_eq_fullSub, hf, fullSub_univ] at h₁

/-- **The cube complex of a median graph is contractible.** -/
theorem contractibleSpace_realization : ContractibleSpace h.cubicalComplex.Realization := by
  classical
  obtain ⟨v⟩ := h.connected.nonempty
  let e := rootedIso v h
  let X := orderComplex h.cubicalComplex.Cell
  suffices ContractibleSpace (Poly X.toPreAbstractSimplicialComplex) from
    (Nerve.realizationHomeomorph X).toHomotopyEquiv.contractibleSpace
  refine contractibleSpace_poly_of_finite_faces
    ⟨{⟨{v}, singleton_mem_cubesOf v⟩}, X.singleton_mem _⟩ fun W hW hWX => ?_
  -- the vertices of the given cubes are ideals in a finite set `Q`
  have hfin : (⋃ σ ∈ W, ⋃ C ∈ σ, ⋃ x ∈ C.1, ((e x).elems : Set (RootedHalfspace G v))).Finite :=
    hW.biUnion fun σ _ => σ.finite_toSet.biUnion fun C _ =>
      (CubicalComplex.finite_of_mem C.2).biUnion fun x _ => (e x).elems.finite_toSet
  let Q := hfin.toFinset
  let g : BoundedCell (RootedHalfspace G v) Q ↪o
      {C // C ∈ cubesOf (idealGraph (RootedHalfspace G v))} :=
    ⟨⟨fun C => ⟨C.1, C.2.1⟩, fun C D hCD => Subtype.ext
      (congrArg (fun C : {C // C ∈ cubesOf (idealGraph (RootedHalfspace G v))} => C.1) hCD)⟩,
      Iff.rfl⟩
  let f : BoundedCell (RootedHalfspace G v) Q ↪o h.cubicalComplex.Cell :=
    g.trans (cellCongr e.symm).toOrderEmbedding
  refine ⟨fullSub X.toPreAbstractSimplicialComplex (range f), fullSub_le _ _, fun σ hσ =>
    ⟨hWX σ hσ, fun C hC => ?_⟩, ?_⟩
  · refine ⟨⟨(cellCongr e C).1, (cellCongr e C).2, ?_⟩, (cellCongr e).symm_apply_apply C⟩
    rintro _ ⟨x, hx, rfl⟩ p hp
    refine hfin.mem_toFinset.2 ?_
    simp only [mem_iUnion]
    exact ⟨σ, hσ, C, hC, x, hx, hp⟩
  · refine contractibleSpace_poly_of_collapsible ?_
    rw [← map_orderComplex_eq_fullSub]
    exact (collapsible_boundedCell Q).map f f.injective

end IsMedianGraph

end TopComb.CubeComplexes
