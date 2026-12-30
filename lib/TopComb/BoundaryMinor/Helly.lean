module

public import TopComb.BoundaryMinor.Minor
public import TopComb.BoundaryMinor.Topological
public import TopComb.AlgebraicHelly.ShatterReducedBetti
public import TopComb.Nerve.Polyhedron
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood

/-!
# Fractional Helly theorems in complexes with a forbidden homological minor

Let `X` be a finite simplicial complex that does not have the boundary of the `(d + 1)`-simplex,
or a subcomplex `K₀` of it, as a homological minor, and let `P i` be a finite family of
subcomplexes of `X` (possibly empty). The open simplicial neighborhoods of the `P i` commute with
finite intersections and unions, and they deformation retract onto the subcomplexes, so they have
the same singular homology. By `TopComb.BoundaryMinor.hereditary_hZero_of_forbidden` all these
neighborhoods have zero homology in the degrees `q ≥ d`, and the Čech–Koszul argument of
`TopComb.BoundaryMinor.top_open_fractionalHelly` applies without further assumptions.

## Main results

* `TopComb.BoundaryMinor.boundary_minor_fractionalHelly`: Betti numbers over `ZMod 2` at most `B` in
  the degrees `q` with `|S| + q ≤ d`.
* `TopComb.BoundaryMinor.forbidden_boundary_subcomplex_fractionalHelly`: reduced Betti numbers at
  most `C |S|^t` in the degrees `q < d`, for `n ≥ d + 1` members and `0 < α ≤ 1`.
* `TopComb.BoundaryMinor.forbidden_source_dplus2_fractionalHelly`: the same for a forbidden complex
  on `d + 2` vertices whose faces have at most `d + 1` vertices.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TopologicalSpace
open TopComb.SetChain TopComb.AlgebraicHelly
open scoped Topology

namespace TopComb.BoundaryMinor

variable {V : Type} [LinearOrder V] [Fintype V] (X : AbstractSimplicialComplex V)
variable {J : Type} [LinearOrder J] [Fintype J]

/-- The union of the subcomplexes with indices in `T`. -/
def subUniverse (P : J → PreAbstractSimplicialComplex V) (T : Finset J) :
    PreAbstractSimplicialComplex V where
  faces := {s | ∃ i ∈ T, s ∈ P i}
  isRelLowerSet_faces := by
    rintro s ⟨i,hi,hs⟩
    exact ⟨(P i).isRelLowerSet_faces.prop_of_mem hs,fun t ht htne =>
      ⟨i,hi,(P i).isRelLowerSet_faces.mem_of_le hs ht htne⟩⟩

/-- The intersection of the subcomplexes with indices in `T`, inside `X`. -/
def subIntersection (P : J → PreAbstractSimplicialComplex V) (T : Finset J) :
    PreAbstractSimplicialComplex V where
  faces := {s | s ∈ X ∧ ∀ i ∈ T, s ∈ P i}
  isRelLowerSet_faces := by
    rintro s ⟨hs,h⟩
    exact ⟨X.isRelLowerSet_faces.prop_of_mem hs,fun t ht htne =>
      ⟨X.isRelLowerSet_faces.mem_of_le hs ht htne,fun i hi =>
        (P i).isRelLowerSet_faces.mem_of_le (h i hi) ht htne⟩⟩

omit [LinearOrder V] [Fintype V] [LinearOrder J] [Fintype J] in
theorem subUniverse_le (P : J → PreAbstractSimplicialComplex V)
    (hP : ∀ i, P i ≤ X.toPreAbstractSimplicialComplex)
    (T : Finset J) : subUniverse P T ≤ X.toPreAbstractSimplicialComplex := by
  rintro s ⟨i,hi,hs⟩
  exact hP i hs

omit [LinearOrder V] [Fintype V] [LinearOrder J] [Fintype J] in
theorem subIntersection_le (P : J → PreAbstractSimplicialComplex V) (T : Finset J) :
    subIntersection X P T ≤ X.toPreAbstractSimplicialComplex := fun _ h => h.1

/-- The open simplicial neighborhood of a subcomplex in the realization of `X`. -/
def subOpen (P : J → PreAbstractSimplicialComplex V) (i : J) :
    Opens X.Realization :=
  ⟨X.openSimplicialNeighborhood (P i),X.isOpen_openSimplicialNeighborhood (P i)⟩

omit [LinearOrder V] [Fintype V] [Fintype J] in
theorem subOpen_union (P : J → PreAbstractSimplicialComplex V) (T : Finset J) :
    (topCechUnion (maskedCechOpen (TopCat.of X.Realization) (subOpen X P) T) :
      Set X.Realization) = X.openSimplicialNeighborhood (subUniverse P T) := by
  ext x
  change x ∈ (⋃ i, (maskedCechOpen (TopCat.of X.Realization) (subOpen X P) T i :
    Set X.Realization)) ↔ _
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    by_cases h : i ∈ T
    · rw [maskedCechOpen,ite_eq_left h] at hi
      obtain ⟨s,hs,hmax⟩ := (X.mem_openSimplicialNeighborhood_iff (P i)).mp hi
      exact (X.mem_openSimplicialNeighborhood_iff _).mpr ⟨s,⟨i,h,hs⟩,hmax⟩
    · rw [maskedCechOpen,ite_eq_right h] at hi
      exact False.elim hi
  · intro hx
    obtain ⟨s,⟨i,hi,hs⟩,hmax⟩ := (X.mem_openSimplicialNeighborhood_iff _).mp hx
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    rw [maskedCechOpen,ite_eq_left hi]
    exact (X.mem_openSimplicialNeighborhood_iff (P i)).mpr ⟨s,hs,hmax⟩

omit [LinearOrder V] [Fintype V] [LinearOrder J] [Fintype J] in
theorem subOpen_intersection (P : J → PreAbstractSimplicialComplex V)
    (T : Finset J) :
    familyIntersection (TopCat.of X.Realization) (fun i => (subOpen X P i : Set X.Realization)) T =
      X.openSimplicialNeighborhood (subIntersection X P T) := by
  ext x
  constructor
  · intro hx
    have hb : x ∈ X.openSimplicialNeighborhood X.toPreAbstractSimplicialComplex :=
      X.setOf_support_mem_subset_openSimplicialNeighborhood _ (X.support_mem x)
    obtain ⟨s,hs,hmax⟩ := (X.mem_openSimplicialNeighborhood_iff _).mp hb
    refine (X.mem_openSimplicialNeighborhood_iff _).mpr ⟨s,⟨hs,?_⟩,hmax⟩
    intro i hi
    have hxi := Set.mem_iInter₂.mp hx i hi
    obtain ⟨t,ht,htmax⟩ := (X.mem_openSimplicialNeighborhood_iff (P i)).mp hxi
    have he : t=s := Finset.ext fun v => (htmax v).trans (hmax v).symm
    exact he ▸ ht
  · intro hx
    obtain ⟨s,⟨hs,hP⟩,hmax⟩ := (X.mem_openSimplicialNeighborhood_iff _).mp hx
    exact Set.mem_iInter₂.mpr fun i hi =>
      (X.mem_openSimplicialNeighborhood_iff (P i)).mpr ⟨s,hP i hi,hmax⟩

omit [LinearOrder V] [Fintype V] [LinearOrder J] [Fintype J] in
theorem poly_intersection (P : J → PreAbstractSimplicialComplex V) (T : Finset J) :
    familyIntersection (TopCat.of X.Realization) (fun i => TopComb.poly X (P i)) T =
      TopComb.poly X (subIntersection X P T) := by
  ext x
  exact ⟨fun hx => ⟨X.support_mem x,fun i hi => Set.mem_iInter₂.mp hx i hi⟩,
    fun hx => Set.mem_iInter₂.mpr hx.2⟩

/-- The open simplicial neighborhood of a subcomplex is homotopy equivalent to its realization.
-/
def subOpenHomotopyEquiv (P : PreAbstractSimplicialComplex V) :
    ContinuousMap.HomotopyEquiv (X.openSimplicialNeighborhood P) (TopComb.poly X P) where
  toFun := X.openSimplicialNeighborhoodRetraction P
  invFun := ContinuousMap.inclusion (X.setOf_support_mem_subset_openSimplicialNeighborhood P)
  left_inv := ⟨(X.openSimplicialNeighborhoodDeformation P).toHomotopy.symm⟩
  right_inv := by
    have h : (X.openSimplicialNeighborhoodRetraction P).comp
        (ContinuousMap.inclusion (X.setOf_support_mem_subset_openSimplicialNeighborhood P)) =
          ContinuousMap.id (TopComb.poly X P) := by
      apply ContinuousMap.ext
      intro y
      exact X.openSimplicialNeighborhoodRetraction_inclusion P y
    exact h ▸ ContinuousMap.Homotopic.refl _

omit [LinearOrder V] [Fintype V] in
theorem subOpen_nonempty_iff (P : PreAbstractSimplicialComplex V) :
    (X.openSimplicialNeighborhood P).Nonempty ↔ (TopComb.poly X P).Nonempty := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(subOpenHomotopyEquiv X P ⟨x,hx⟩).property⟩
  · exact (fun h => h.mono (X.setOf_support_mem_subset_openSimplicialNeighborhood P))

/-- The inclusion of the vertices of a subcomplex. -/
def subVertexEmbedding (P : PreAbstractSimplicialComplex V) :
    {v : V // ({v} : Finset V) ∈ P} ↪o V where
  toEmbedding := Function.Embedding.subtype _
  map_rel_iff' := Iff.rfl

theorem subcomplex_homology_zero {P : PreAbstractSimplicialComplex V}
    {d q : ℕ} (hq : d ≤ q+1)
    (hNo : ¬HasMinor (simplexBoundary (d+2)) (cxFaces X))
    (hP : P ≤ X.toPreAbstractSimplicialComplex)
    (K : Type) [Field K] [Algebra F K] :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} K) (q+1)).obj (ModuleCat.of K K)).obj
      (TopCat.of (TopComb.poly X P))) := by
  classical
  let C := TopComb.PreCx.toCx P
  have hC : HZero K (cxFaces C) (q+1) := by
    intro z hz hb
    let j := subVertexEmbedding P
    let w := cmap K j z
    have hw : TopComb.SetChain.supp K (cxFaces X) (q+2) w := by
      rw [supp_iff]
      intro t ht
      obtain ⟨s,hs,rfl⟩ := exists_of_cmap_ne_zero ht
      obtain ⟨hsC,hcard⟩ := (supp_iff K).mp hz _ hs
      refine ⟨?_,by rwa [Finset.card_map]⟩
      rcases hsC with h0|hC
      · exact Or.inl (by rw [h0,Finset.map_empty])
      · exact Or.inr (hP hC)
    have hbw : bd K w=0 := by rw [show w=cmap K j z from rfl,bd_cmap,hb,map_zero]
    have hw0 := hereditary_cycle_zero_over_extension (cxFaces_down X) hNo (fun _ h => h) hq hw hbw
    refine ⟨0,TopComb.SetChain.supp_zero K _ _,?_⟩
    rw [map_zero]
    ext s
    have hs := congrArg (fun x : Finset V →₀ K => x (s.map j.toEmbedding)) hw0
    rw [show w=cmap K j z from rfl,cmap_apply_map] at hs
    exact hs.symm
  have hZ := (TopComb.SetChain.isZero_singularHomology_iff_hZero (K := C) K q).mpr hC
  exact hZ.of_iso ((TopComb.PreCx.polyHomeomorph X hP).toHomotopyEquiv.singularHomologyIso
      (ModuleCat.of K K) (q+1)).symm

theorem subOpen_homology_zero {P : PreAbstractSimplicialComplex V}
    {d q : ℕ} (hq : d ≤ q+1)
    (hNo : ¬HasMinor (simplexBoundary (d+2)) (cxFaces X))
    (hP : P ≤ X.toPreAbstractSimplicialComplex)
    (K : Type) [Field K] [Algebra F K] :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} K) (q+1)).obj (ModuleCat.of K K)).obj
      (TopCat.of (X.openSimplicialNeighborhood P))) :=
  (subcomplex_homology_zero X hq hNo hP K).of_iso
    ((subOpenHomotopyEquiv X P).singularHomologyIso (ModuleCat.of K K) (q+1))

omit [LinearOrder V] in
theorem subPoly_finiteCWType {P : PreAbstractSimplicialComplex V}
    (hP : P ≤ X.toPreAbstractSimplicialComplex) :
    TauCeti.FiniteCWType (TopComb.poly X P) := by
  have hf : (TopComb.PreCx.toCx P).faces.Finite := Set.toFinite _
  have := AbstractSimplicialComplex.finiteCWType_realization_of_finite_faces hf
  exact (TopComb.PreCx.polyHomeomorph X hP).symm.finiteCWType

/-- The intersection of open simplicial neighborhoods is homotopy equivalent to the realization of
the intersection of the subcomplexes. -/
def subIntersectionOpenEquiv (P : J → PreAbstractSimplicialComplex V) (S : Finset J) :
    ContinuousMap.HomotopyEquiv
      (familyIntersection (TopCat.of X.Realization)
          (fun i => (subOpen X P i : Set X.Realization)) S)
      (TopComb.poly X (subIntersection X P S)) :=
  (Homeomorph.setCongr (subOpen_intersection X P S)).toHomotopyEquiv.trans
    (subOpenHomotopyEquiv X (subIntersection X P S))

/-- The intersection of open simplicial neighborhoods is homotopy equivalent to the intersection of
the realizations of the subcomplexes. -/
def familyOpenPolyEquiv (P : J → PreAbstractSimplicialComplex V) (S : Finset J) :
    ContinuousMap.HomotopyEquiv
      (familyIntersection (TopCat.of X.Realization)
          (fun i => (subOpen X P i : Set X.Realization)) S)
      (familyIntersection (TopCat.of X.Realization) (fun i => TopComb.poly X (P i)) S) :=
  (subIntersectionOpenEquiv X P S).trans
    ((Homeomorph.setCongr (poly_intersection X P S)).symm.toHomotopyEquiv)

omit [LinearOrder V] [Fintype V] [LinearOrder J] in
theorem topFaces_subOpen_eq (P : J → PreAbstractSimplicialComplex V) (d : ℕ) :
    topFaces (X := TopCat.of X.Realization) (fun i => (subOpen X P i : Set X.Realization)) d =
      topFaces (X := TopCat.of X.Realization) (fun i => TopComb.poly X (P i)) d := by
  classical
  ext S
  change S ∈ Finset.univ.filter _ ↔ S ∈ Finset.univ.filter _
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [subOpen_intersection,poly_intersection,subOpen_nonempty_iff]

omit [Fintype J] in
theorem subSelectedUnion_homology_zero (P : J → PreAbstractSimplicialComplex V)
    (hP : ∀ i, P i ≤ X.toPreAbstractSimplicialComplex)
    (K : Type) [Field K] [Algebra F K]
    {d q : ℕ} (hd0 : 0 < d) (hq : d ≤ q)
    (hNo : ¬HasMinor (simplexBoundary (d+2)) (cxFaces X)) (T : Finset J) :
    selectedUnionVanishing (X := TopCat.of X.Realization) (K := K) (subOpen X P) T q := by
  have hq0 : 0 < q := lt_of_lt_of_le hd0 hq
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0.ne'
  let e := Homeomorph.setCongr (subOpen_union X P T)
  exact (subOpen_homology_zero X hq hNo (subUniverse_le X P hP T) K).of_iso
    (e.toHomotopyEquiv.singularHomologyIso (ModuleCat.of K K) (q+1))

omit [LinearOrder J] [Fintype J] in
theorem subIntersection_homology_zero (P : J → PreAbstractSimplicialComplex V)
    (K : Type) [Field K] [Algebra F K]
    {d q : ℕ} (hd0 : 0 < d) (hq : d ≤ q)
    (hNo : ¬HasMinor (simplexBoundary (d+2)) (cxFaces X)) (T : Finset J) :
    Subsingleton (intersectionHomology (TopCat.of X.Realization) K
      (fun i => (subOpen X P i : Set X.Realization)) T q) := by
  have hq0 : 0 < q := lt_of_lt_of_le hd0 hq
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0.ne'
  exact ModuleCat.subsingleton_of_isZero
    ((subcomplex_homology_zero X hq hNo (subIntersection_le X P T) K).of_iso
      ((subIntersectionOpenEquiv X P T).singularHomologyIso (ModuleCat.of K K) (q+1)))

omit [LinearOrder V] [LinearOrder J] [Fintype J] in
theorem subIntersection_finite (P : J → PreAbstractSimplicialComplex V)
    (K : Type) [Field K] (S : Finset J) (q : ℕ) :
    Module.Finite K (intersectionHomology (TopCat.of X.Realization) K
      (fun i => (subOpen X P i : Set X.Realization)) S q) := by
  have := subPoly_finiteCWType X (subIntersection_le X P S)
  let _ : Module.Finite K (fieldHomology (TopCat.of
      (TopComb.poly X (subIntersection X P S))) q K) :=
    TauCeti.finite_singularHomology_of_finiteCWType _ (ModuleCat.of K K) _
  exact ((subIntersectionOpenEquiv X P S).singularHomologyIso (ModuleCat.of K K)
      q).symm.toLinearEquiv.finiteDimensional

omit [LinearOrder V] [Fintype V] [LinearOrder J] [Fintype J] in
theorem subIntersection_finrank (P : J → PreAbstractSimplicialComplex V)
    (K : Type) [Field K] (S : Finset J) (q : ℕ) :
    Module.finrank K (intersectionHomology (TopCat.of X.Realization) K
      (fun i => (subOpen X P i : Set X.Realization)) S q) =
    Module.finrank K (intersectionHomology (TopCat.of X.Realization) K
      (fun i => TopComb.poly X (P i)) S q) :=
  ((familyOpenPolyEquiv X P S).singularHomologyIso (ModuleCat.of K K) q).toLinearEquiv.finrank_eq

/-- **Fractional Helly theorem in complexes without a boundary minor.** Let `X` be a complex that
does not have the boundary of the `(d + 1)`-simplex as a homological minor, and let `P` be a family
of `n ≥ 2 (d + 1)` subcomplexes whose intersections have Betti numbers over `ZMod 2` at most `B` in
the degrees `q` with `|S| + q ≤ d`. If at least `α n.choose (d + 1)` of the `(d + 1)`-element
subfamilies intersect, then some `α n / (B d 2^(d+1) (d+1)!)` members intersect. No assumption on
the homology of unions or intersections in higher degrees is needed. -/
theorem boundary_minor_fractionalHelly [Nonempty V]
    (P : J → PreAbstractSimplicialComplex V)
    (hP : ∀ i, P i ≤ X.toPreAbstractSimplicialComplex)
    (d B : ℕ) (hd0 : 0 < d) (hBpos : 0 < B)
    (hNo : ¬HasMinor (simplexBoundary (d+2)) (cxFaces X))
    (hB : ∀ S : Finset J, S ≠ ∅ → ∀ q : ℕ, S.card+q ≤ d →
      Module.finrank F (intersectionHomology (TopCat.of X.Realization) F
        (fun i => TopComb.poly X (P i)) S q) ≤ B)
    (α : ℝ) (hα : 0 ≤ α) (hn : 2*(d+1) ≤ Fintype.card J)
    (hfaces : α * ((Fintype.card J).choose (d+1) : ℝ) ≤
      (topFaces (X := TopCat.of X.Realization) (fun i => TopComb.poly X (P i)) d).card) :
    ∃ S : Finset J, (familyIntersection (TopCat.of X.Realization)
        (fun i => TopComb.poly X (P i)) S).Nonempty ∧
      α * Fintype.card J ≤ (B:ℝ)*d*2^(d+1)*(d+1).factorial*S.card := by
  let L := RatFunc F
  have : Infinite L := (RatFunc.transcendental_X (K := F)).infinite
  let a : J → L := fun i => Infinite.natEmbedding L ((Fintype.equivFin J i).val)
  have ha : Function.Injective a :=
    (Infinite.natEmbedding L).injective.comp (Fin.val_injective.comp (Fintype.equivFin J).injective)
  let _ : Nonempty X.Realization := ⟨X.vertex (Classical.choice inferInstance)⟩
  have hBL (S : Finset J) (hs : S ≠ ∅) (q : ℕ) (hq : S.card+q≤d) :
      Module.finrank L (intersectionHomology (TopCat.of X.Realization) L
        (fun i => (subOpen X P i : Set X.Realization)) S q) ≤ B := by
    rw [subIntersection_finrank X P L S q]
    rw [show Module.finrank L (intersectionHomology (TopCat.of X.Realization) L
        (fun i => TopComb.poly X (P i)) S q) =
      Module.finrank F (intersectionHomology (TopCat.of X.Realization) F
        (fun i => TopComb.poly X (P i)) S q) from
      shatter_finrank_baseChange F L (TopCat.of (familyIntersection (TopCat.of X.Realization)
        (fun i => TopComb.poly X (P i)) S)) q]
    exact hB S hs q hq
  obtain ⟨S,hS,h⟩ := top_open_fractionalHelly (X := TopCat.of X.Realization) (subOpen X P) d
      B hd0 hBpos
    (fun T q hq => subSelectedUnion_homology_zero X P hP L hd0 hq hNo T)
    (fun S _ q hq => subIntersection_homology_zero X P L hd0 hq hNo S)
    (fun S _ q => subIntersection_finite X P L S q) hBL a ha α hα hn (by rwa [topFaces_subOpen_eq])
  refine ⟨S,?_,h⟩
  rw [subOpen_intersection,subOpen_nonempty_iff,← poly_intersection] at hS
  exact hS


/-- The reduced singular homology over `ZMod 2` of the intersection of the realizations. -/
abbrev polyReducedHomology (P : J → PreAbstractSimplicialComplex V) (S : Finset J) (q : ℕ) :=
  (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of F F) q).obj
    (TopCat.of (familyIntersection (TopCat.of X.Realization) (fun i => TopComb.poly X (P i)) S))

omit [LinearOrder V] [LinearOrder J] [Fintype J] in
theorem polyReduced_zero_finite (P : J → PreAbstractSimplicialComplex V) (S : Finset J) :
    Module.Finite F (polyReducedHomology X P S 0) := by
  let Y := TopCat.of (familyIntersection (TopCat.of X.Realization)
      (fun i => TopComb.poly X (P i)) S)
  let M := ModuleCat.of F F
  let hf := subIntersection_finite X P F S 0
  let _ : Module.Finite F (fieldHomology Y 0 F) :=
    ((familyOpenPolyEquiv X P S).singularHomologyIso M 0).toLinearEquiv.finiteDimensional
  rcases isEmpty_or_nonempty Y with h | h
  · have : Subsingleton (polyReducedHomology X P S 0) :=
      ModuleCat.subsingleton_of_isZero
          (TauCeti.isZero_reducedSingularHomologyFunctor_of_isEmpty M Y 0)
    infer_instance
  · let e := (TauCeti.singularHomology₀SplitIso M (Classical.arbitrary Y) ≪≫
      ModuleCat.biprodIsoProd _ _).toLinearEquiv
    let _ : Module.Finite F ((polyReducedHomology X P S 0) × M) := e.finiteDimensional
    exact Module.Finite.of_injective (LinearMap.inl F (polyReducedHomology X P S 0) M)
      (fun x y h => congrArg Prod.fst h)

omit [LinearOrder V] [LinearOrder J] [Fintype J] in
theorem polyOrdinary_le_reduced_add_one (P : J → PreAbstractSimplicialComplex V)
    (S : Finset J) (q : ℕ) :
    Module.finrank F (intersectionHomology (TopCat.of X.Realization) F
        (fun i => TopComb.poly X (P i)) S q) ≤
      Module.finrank F (polyReducedHomology X P S q) + 1 := by
  let Y := TopCat.of (familyIntersection (TopCat.of X.Realization)
      (fun i => TopComb.poly X (P i)) S)
  let M := ModuleCat.of F F
  let _ := polyReduced_zero_finite X P S
  rcases isEmpty_or_nonempty Y with h | h
  · cases q with
    | zero =>
      have := ModuleCat.subsingleton_of_isZero
          (TauCeti.isZero_singularHomologyFunctor_zero_of_isEmpty M Y)
      rw [Module.finrank_zero_of_subsingleton]
      exact Nat.zero_le _
    | succ q =>
      have e := ((TauCeti.reducedSingularHomologySuccIso M q).app Y).toLinearEquiv
      rw [show Module.finrank F (intersectionHomology (TopCat.of X.Realization) F
        (fun i => TopComb.poly X (P i)) S (q+1)) =
        Module.finrank F (polyReducedHomology X P S (q+1)) from e.finrank_eq.symm]
      omega
  · rw [show Module.finrank F (intersectionHomology (TopCat.of X.Realization) F
        (fun i => TopComb.poly X (P i)) S q) =
      Module.finrank F (polyReducedHomology X P S q) +
        if q=0 then Module.finrank F M else 0 from
      ModuleCat.finrank_singularHomology_eq_finrank_reducedSingularHomology_add M q,
      Module.finrank_self]
    split <;> omega

/-- A polynomial bound `C |S|^t` for the reduced Betti numbers over `ZMod 2` gives a fractional
Helly theorem. The exponent `t` is arbitrary. The forbidden complex `K₀` may be any subcomplex of
the boundary of the `(d + 1)`-simplex. -/
theorem forbidden_boundary_subcomplex_fractionalHelly_polynomial [Nonempty V]
    (P : J → PreAbstractSimplicialComplex V)
    (hP : ∀ i, P i ≤ X.toPreAbstractSimplicialComplex)
    (d C t : ℕ) (hd0 : 0 < d)
    (K₀ : Set (Finset (Fin (d+2)))) (hK : K₀ ⊆ simplexBoundary (d+2))
    (hNo : ¬HasMinor K₀ (cxFaces X))
    (hB : ∀ S : Finset J, S ≠ ∅ → ∀ q : ℕ, q < d →
      Module.finrank F (polyReducedHomology X P S q) ≤ C * S.card^t)
    (α : ℝ) (hα : 0 ≤ α) (hn : 2*(d+1) ≤ Fintype.card J)
    (hfaces : α * ((Fintype.card J).choose (d+1) : ℝ) ≤
      (topFaces (X := TopCat.of X.Realization) (fun i => TopComb.poly X (P i)) d).card) :
    ∃ S : Finset J, (familyIntersection (TopCat.of X.Realization)
        (fun i => TopComb.poly X (P i)) S).Nonempty ∧
      α * Fintype.card J ≤ ((C*d^t+1:ℕ):ℝ)*d*2^(d+1)*(d+1).factorial*S.card := by
  apply boundary_minor_fractionalHelly X P hP d (C*d^t+1) hd0 (by omega)
    (fun h => hNo (hasMinor_of_subset_source hK h)) _ α hα hn hfaces
  intro S hs q hq
  have hc : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  exact (polyOrdinary_le_reduced_add_one X P S q).trans
    (Nat.add_le_add_right ((hB S hs q (by omega)).trans
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) t))) 1)


/-- **Fractional Helly theorem for a forbidden subcomplex of the boundary.** The same theorem for
every family with `n ≥ d + 1` members and every `0 < α ≤ 1`. -/
theorem forbidden_boundary_subcomplex_fractionalHelly
    (P : J → PreAbstractSimplicialComplex V)
    (hP : ∀ i, P i ≤ X.toPreAbstractSimplicialComplex)
    (d C t : ℕ) (hd0 : 0 < d)
    (K₀ : Set (Finset (Fin (d+2)))) (hK : K₀ ⊆ simplexBoundary (d+2))
    (hNo : ¬HasMinor K₀ (cxFaces X))
    (hB : ∀ S : Finset J, S ≠ ∅ → ∀ q : ℕ, q < d →
      Module.finrank F (polyReducedHomology X P S q) ≤ C * S.card^t)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hn : d+1 ≤ Fintype.card J)
    (hfaces : α * ((Fintype.card J).choose (d+1) : ℝ) ≤
      (topFaces (X := TopCat.of X.Realization) (fun i => TopComb.poly X (P i)) d).card) :
    ∃ S : Finset J, (familyIntersection (TopCat.of X.Realization)
        (fun i => TopComb.poly X (P i)) S).Nonempty ∧
      α * Fintype.card J ≤ ((C*d^t+1:ℕ):ℝ)*d*2^(d+1)*(d+1).factorial*S.card := by
  classical
  have hpos : 0 < (Fintype.card J).choose (d+1) := Nat.choose_pos hn
  have hcnt : 0 < (topFaces (X := TopCat.of X.Realization)
      (fun i => TopComb.poly X (P i)) d).card := by
    exact_mod_cast lt_of_lt_of_le (mul_pos hα (by exact_mod_cast hpos)) hfaces
  obtain ⟨S,hS⟩ := Finset.card_pos.mp hcnt
  have hs : S.card=d+1 ∧ (familyIntersection (TopCat.of X.Realization)
      (fun i => TopComb.poly X (P i)) S).Nonempty := (Finset.mem_filter.mp hS).2
  obtain ⟨x,hx⟩ := hs.2
  obtain ⟨v,_⟩ := X.isRelLowerSet_faces.prop_of_mem (X.support_mem x)
  let _ : Nonempty V := ⟨v⟩
  by_cases hn' : 2*(d+1) ≤ Fintype.card J
  · exact forbidden_boundary_subcomplex_fractionalHelly_polynomial X P hP d C t hd0 K₀ hK hNo hB α
      hα.le hn' hfaces
  · refine ⟨S,⟨x,hx⟩,?_⟩
    have hsml : Fintype.card J ≤ 2*S.card := by omega
    have htwo : 2 ≤ 2^(d+1) := by
      calc
        2 = 2^1 := by simp
        _ ≤ 2^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hcoeff : 2 ≤ (C*d^t+1)*d*2^(d+1)*(d+1).factorial := by
      calc
        2 ≤ 2^(d+1) := htwo
        _ ≤ ((C*d^t+1)*d)*2^(d+1) := by
          exact Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    have hcast : (2:ℝ) ≤ ((C*d^t+1:ℕ):ℝ)*d*2^(d+1)*(d+1).factorial := by
      exact_mod_cast hcoeff
    calc
      α * (Fintype.card J : ℝ) ≤ 1 * (Fintype.card J : ℝ) :=
        mul_le_mul_of_nonneg_right hα1 (by positivity)
      _ ≤ 2*S.card := by simpa only [one_mul] using
          (show (Fintype.card J:ℝ) ≤ 2*S.card by exact_mod_cast hsml)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcast (by positivity)


/-- **Fractional Helly theorem for a forbidden complex on `d + 2` vertices.** Let `K₀` be a complex
on `Fin (d + 2)` whose faces have at most `d + 1` vertices, and let `X` be a complex that does not
have `K₀` as a homological minor. If the intersections of `m ≥ 1` members of a family `P` of
`n ≥ d + 1` subcomplexes of `X` have reduced Betti numbers over `ZMod 2` at most `C m^t` in the
degrees `q < d`, and at least `α n.choose (d + 1)` of the `(d + 1)`-element subfamilies intersect,
where `0 < α ≤ 1`, then some `α n / ((C d^t + 1) d 2^(d+1) (d+1)!)` members intersect. -/
theorem forbidden_source_dplus2_fractionalHelly
    (P : J → PreAbstractSimplicialComplex V)
    (hP : ∀ i, P i ≤ X.toPreAbstractSimplicialComplex)
    (d C t : ℕ) (hd0 : 0 < d)
    (K₀ : Set (Finset (Fin (d+2)))) (hK : ∀ s ∈ K₀, s.card ≤ d+1)
    (hNo : ¬HasMinor K₀ (cxFaces X))
    (hB : ∀ S : Finset J, S ≠ ∅ → ∀ q : ℕ, q < d →
      Module.finrank F (polyReducedHomology X P S q) ≤ C * S.card^t)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hn : d+1 ≤ Fintype.card J)
    (hfaces : α * ((Fintype.card J).choose (d+1) : ℝ) ≤
      (topFaces (X := TopCat.of X.Realization) (fun i => TopComb.poly X (P i)) d).card) :
    ∃ S : Finset J, (familyIntersection (TopCat.of X.Realization)
        (fun i => TopComb.poly X (P i)) S).Nonempty ∧
      α * Fintype.card J ≤ ((C*d^t+1:ℕ):ℝ)*d*2^(d+1)*(d+1).factorial*S.card := by
  apply forbidden_boundary_subcomplex_fractionalHelly X P hP d C t hd0 K₀ _ hNo hB α hα
      hα1 hn hfaces
  intro s hs
  apply Finset.ssubset_univ_iff.mpr
  intro he
  have hh := hK s hs
  rw [he,Finset.card_univ,Fintype.card_fin] at hh
  omega

end TopComb.BoundaryMinor
