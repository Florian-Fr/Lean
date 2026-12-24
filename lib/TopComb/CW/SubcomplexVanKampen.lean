module

public import TopComb.CW.SubcomplexCover
public import TopComb.Index.Conn
public import TopComb.Connectivity.Glue
public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Cover
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Limits.IsLimit
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

@[expose] public section

/-!
# Van Kampen's theorem for covers by subcomplexes

Let `X` be a CW complex that is the union of subcomplexes `A i`, `i ∈ ι`, containing the base point
`x`, such that all intersections of at most three of them are path-connected.

* `TopComb.existsUnique_fundamentalGroup_desc`: homomorphisms `f i : π₁(A i, x) → K` that agree on
  the groups `π₁(A i ∩ A j, x)` extend uniquely to `π₁(X, x) → K`.
* `TopComb.fundamentalGroupDiagram`, `TopComb.fundamentalGroupCocone`: the diagram of the
  fundamental groups of all finite nonempty intersections of a family of sets containing `x`, with
  the maps induced by inclusions, and its cocone with vertex `π₁(X, x)`.
* `TopComb.nonempty_isColimit_fundamentalGroupCocone`: for an open cover, `π₁(X, x)` is the colimit
  of this diagram; `TopComb.nonempty_isColimit_fundamentalGroupCocone_subcomplex` is the statement
  for a cover by subcomplexes.
* `TopComb.isPushout_fundamentalGroup_subcomplex`: the case of two subcomplexes, a pushout square.
* `TopComb.bijective_vanKampenLift_subcomplex`: if `A ∩ B` is simply connected, then the canonical
  map `π₁(A, x) * π₁(B, x) → π₁(X, x)` is an isomorphism.

The statements follow from the theorem for open covers (`TauCeti.existsUnique_vanKampenDesc`),
applied to the open radial neighbourhoods `N(A i)`: these satisfy `N(A ⊓ B) = N(A) ∩ N(B)`, and the
inclusion of a subcomplex in its neighbourhood is a homotopy equivalence. The index set may be
infinite.
-/

noncomputable section

open Set Topology CategoryTheory Limits Monoid TopologicalSpace
open scoped ContinuousMap Monoid.Coprod
open Topology.RelCWComplex Topology.RelCWComplex.Subcomplex

universe v

namespace TopComb

/-! ### The diagram of fundamental groups of a family of sets -/

section Diagram

variable {X : Type v} [TopologicalSpace X] {ι : Type v} (U : ι → Set X) (x : X) (hx : ∀ i, x ∈ U i)

/-- The intersection of finitely many members of a family of sets. -/
def finiteInter (s : Finset ι) : Set X := ⋂ i ∈ s, U i

omit [TopologicalSpace X] in
theorem finiteInter_anti {s t : Finset ι} (h : s ⊆ t) : finiteInter U t ⊆ finiteInter U s :=
  biInter_subset_biInter_left h

omit [TopologicalSpace X] in
variable {U x} in
include hx in
theorem mem_finiteInter (s : Finset ι) : x ∈ finiteInter U s := mem_iInter₂.2 fun i _ => hx i

/-- The homomorphism of fundamental groups induced by the inclusion of two sets containing `x`. -/
abbrev fundamentalGroupIncl {S T : Set X} (h : S ⊆ T) (hS : x ∈ S) :
    FundamentalGroup S ⟨x, hS⟩ →* FundamentalGroup T ⟨x, h hS⟩ :=
  FundamentalGroup.map (ContinuousMap.inclusion h) ⟨x, hS⟩

/-- The homomorphism of fundamental groups induced by the inclusion of a set containing `x`. -/
abbrev fundamentalGroupVal {S : Set X} (hS : x ∈ S) :
    FundamentalGroup S ⟨x, hS⟩ →* FundamentalGroup X x :=
  FundamentalGroup.map (ContinuousMap.subtypeVal S) ⟨x, hS⟩

theorem fundamentalGroupIncl_comp {S T V : Set X} (h : S ⊆ T) (h' : T ⊆ V) (hS : x ∈ S) :
    (fundamentalGroupIncl x h' (h hS)).comp (fundamentalGroupIncl x h hS) =
      fundamentalGroupIncl x (h.trans h') hS :=
  (FundamentalGroup.map_comp (ContinuousMap.inclusion h') (ContinuousMap.inclusion h) _).symm

theorem fundamentalGroupVal_comp_incl {S T : Set X} (h : S ⊆ T) (hS : x ∈ S) :
    (fundamentalGroupVal x (h hS)).comp (fundamentalGroupIncl x h hS) =
      fundamentalGroupVal x hS :=
  (FundamentalGroup.map_comp (ContinuousMap.subtypeVal T) (ContinuousMap.inclusion h) _).symm

/-- The **diagram of fundamental groups** `π₁(⋂ i ∈ s, U i, x)` of all intersections of finitely
many, at least one, members of a family of sets containing `x`, with the homomorphisms induced by
the inclusions. -/
def fundamentalGroupDiagram : {s : Finset ι // s.Nonempty}ᵒᵖ ⥤ GrpCat.{v} where
  obj s := GrpCat.of (FundamentalGroup (finiteInter U s.unop.1) ⟨x, mem_finiteInter hx _⟩)
  map f := GrpCat.ofHom (fundamentalGroupIncl x (finiteInter_anti U (leOfHom f.unop))
    (mem_finiteInter hx _))
  map_id s := by
    rw [← GrpCat.ofHom_id]
    exact congrArg GrpCat.ofHom (FundamentalGroup.map_id _)
  map_comp f g := (congrArg GrpCat.ofHom (fundamentalGroupIncl_comp x _ _ _)).symm

/-- The cocone with vertex `π₁(X, x)` on the diagram of fundamental groups of the intersections,
with the homomorphisms induced by the inclusions in `X`. -/
def fundamentalGroupCocone : Cocone (fundamentalGroupDiagram U x hx) where
  pt := GrpCat.of (FundamentalGroup X x)
  ι :=
    { app := fun s => GrpCat.ofHom (fundamentalGroupVal x (mem_finiteInter hx s.unop.1))
      naturality := fun _ _ _ =>
        (congrArg GrpCat.ofHom (fundamentalGroupVal_comp_incl x _ _)).trans
          (Category.comp_id _).symm }

/-- The homomorphisms of a cocone on the diagram of fundamental groups. -/
private def coconeHom (s : Cocone (fundamentalGroupDiagram U x hx))
    (t : {s : Finset ι // s.Nonempty}) :
    FundamentalGroup (finiteInter U t.1) ⟨x, mem_finiteInter hx _⟩ →* s.pt :=
  (s.ι.app (Opposite.op t)).hom

private theorem coconeHom_comp (s : Cocone (fundamentalGroupDiagram U x hx))
    {t t' : {s : Finset ι // s.Nonempty}} (h : t ≤ t') :
    (coconeHom U x hx s t).comp
      (fundamentalGroupIncl x (finiteInter_anti U h) (mem_finiteInter hx _)) =
      coconeHom U x hx s t' :=
  congrArg GrpCat.Hom.hom (s.w (Quiver.Hom.op (homOfLE h)))

/-- The cocone of the fundamental groups of the intersections is a colimit cocone if homomorphisms
on the groups `π₁(U i, x)` that agree on the groups `π₁(U i ∩ U j, x)` extend uniquely to
`π₁(X, x)`. -/
theorem nonempty_isColimit_of_existsUnique
    (h : ∀ (K : Type v) [Group K] (f : ∀ i, FundamentalGroup (U i) ⟨x, hx i⟩ →* K),
      (∀ i j, (f i).comp (fundamentalGroupIncl x inter_subset_left ⟨hx i, hx j⟩) =
        (f j).comp (fundamentalGroupIncl x inter_subset_right ⟨hx i, hx j⟩)) →
      ∃! d : FundamentalGroup X x →* K, ∀ i, d.comp (fundamentalGroupVal x (hx i)) = f i) :
    Nonempty (IsColimit (fundamentalGroupCocone U x hx)) := by
  classical
  have h₁ : ∀ i, U i ⊆ finiteInter U {i} := fun i => by simp [finiteInter]
  have h₂ : ∀ i j, U i ∩ U j ⊆ finiteInter U {i, j} := fun i j => by simp [finiteInter]
  -- the homomorphism on `π₁(U i, x)` given by a cocone
  obtain ⟨f, hf⟩ : ∃ f : ∀ (s : Cocone (fundamentalGroupDiagram U x hx)) (i : ι),
      FundamentalGroup (U i) ⟨x, hx i⟩ →* s.pt, ∀ s i, f s i =
        (coconeHom U x hx s ⟨{i}, Finset.singleton_nonempty i⟩).comp
          (fundamentalGroupIncl x (h₁ i) (hx i)) := ⟨fun s i => _, fun s i => rfl⟩
  -- its restriction to an intersection contained in `U i`
  have hres : ∀ (s : Cocone (fundamentalGroupDiagram U x hx)) (i : ι)
      (t : {s : Finset ι // s.Nonempty}) (hit : i ∈ t.1) (S : Set X) (hS : x ∈ S)
      (hSt : S ⊆ finiteInter U t.1) (hSi : S ⊆ U i),
      (f s i).comp (fundamentalGroupIncl x hSi hS) =
        (coconeHom U x hx s t).comp (fundamentalGroupIncl x hSt hS) := by
    intro s i t hit S hS hSt hSi
    have hit' : (⟨{i}, Finset.singleton_nonempty i⟩ : {s : Finset ι // s.Nonempty}) ≤ t :=
      Finset.singleton_subset_iff.2 hit
    rw [hf, ← coconeHom_comp U x hx s hit', MonoidHom.comp_assoc, MonoidHom.comp_assoc]
    exact congrArg (coconeHom U x hx s ⟨{i}, Finset.singleton_nonempty i⟩).comp
      ((fundamentalGroupIncl_comp x hSi (h₁ i) hS).trans
        (fundamentalGroupIncl_comp x hSt (finiteInter_anti U hit') hS).symm)
  have hd : ∀ s : Cocone (fundamentalGroupDiagram U x hx), ∃! d : FundamentalGroup X x →* s.pt,
      ∀ i, d.comp (fundamentalGroupVal x (hx i)) = f s i := fun s => h _ (f s) fun i j =>
    (hres s i ⟨{i, j}, ⟨i, by simp⟩⟩ (by simp) (U i ∩ U j) ⟨hx i, hx j⟩ (h₂ i j)
      inter_subset_left).trans
      (hres s j ⟨{i, j}, ⟨i, by simp⟩⟩ (by simp) _ _ (h₂ i j) inter_subset_right).symm
  refine ⟨⟨fun s => GrpCat.ofHom (hd s).choose, fun s t => ?_, fun s m hm => ?_⟩⟩
  · obtain ⟨t⟩ := t
    obtain ⟨i, hi⟩ := t.2
    have hti : finiteInter U t.1 ⊆ U i := biInter_subset_of_mem hi
    ext1
    change (hd s).choose.comp (fundamentalGroupVal x (mem_finiteInter hx t.1)) =
      coconeHom U x hx s t
    rw [← fundamentalGroupVal_comp_incl x hti (mem_finiteInter hx t.1), ← MonoidHom.comp_assoc,
      (hd s).choose_spec.1 i, hres s i t hi _ (mem_finiteInter hx t.1) subset_rfl hti]
    have : fundamentalGroupIncl x (subset_rfl : finiteInter U t.1 ⊆ _) (mem_finiteInter hx t.1) =
        MonoidHom.id _ := FundamentalGroup.map_id _
    rw [this, MonoidHom.comp_id]
  · ext1
    let m' : FundamentalGroup X x →* s.pt := m.hom
    refine (hd s).choose_spec.2 m' fun i => ?_
    rw [← fundamentalGroupVal_comp_incl x (h₁ i) (hx i), ← MonoidHom.comp_assoc, hf]
    exact congrArg (fun φ => MonoidHom.comp φ (fundamentalGroupIncl x (h₁ i) (hx i)))
      (congrArg GrpCat.Hom.hom (hm (Opposite.op ⟨{i}, Finset.singleton_nonempty i⟩)))

/-- **Van Kampen's theorem** for an open cover `U i`, `i ∈ ι`, of `X` by sets containing `x`, all of
whose intersections of at most three members are path-connected: `π₁(X, x)` is the colimit of the
fundamental groups of the finite intersections. -/
theorem nonempty_isColimit_fundamentalGroupCocone (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (hpc : ∀ i j k, IsPathConnected (U i ∩ U j ∩ U k)) :
    Nonempty (IsColimit (fundamentalGroupCocone U x hx)) :=
  nonempty_isColimit_of_existsUnique U x hx fun _ _ f hf =>
    TauCeti.existsUnique_vanKampenDesc U x (fun y => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ y)
      exact ⟨i, (hU i).mem_nhds hi⟩) hx hpc f hf

end Diagram

/-! ### Subcomplexes -/

section Subcomplex

variable {X : Type*} [TopologicalSpace X] [T2Space X] {D : Set X} [RelCWComplex (univ : Set X) D]

private theorem bijective_incl_nhd (x : X) (A : Subcomplex (univ : Set X)) {S N : Set X}
    (hS : (A : Set X) = S) (hN : A.radialNeighborhood = N) (hSN : S ⊆ N) (hx : x ∈ S) :
    Function.Bijective (fundamentalGroupIncl x hSN hx) := by
  subst hS hN
  have h := (radialNeighborhoodEquiv A).fundamentalGroup_map_bijective ⟨x, hx⟩
  have he : (radialNeighborhoodEquiv A).toFun = ContinuousMap.inclusion hSN :=
    ContinuousMap.ext fun a => Subtype.ext (coe_radialNeighborhoodEquiv A a)
  rw [he] at h
  exact h

private theorem isPathConnected_nhd (A : Subcomplex (univ : Set X)) {S N : Set X}
    (hS : (A : Set X) = S) (hN : A.radialNeighborhood = N) (h : IsPathConnected S) :
    IsPathConnected N := by
  subst hS hN
  rw [isPathConnected_iff_pathConnectedSpace] at h ⊢
  exact connGE_zero_iff.1 ((connGE_congr (radialNeighborhoodEquiv A)).1 (connGE_zero_iff.2 h))

private theorem interior_union_nhd {A B : Subcomplex (univ : Set X)}
    (h : (A : Set X) ∪ B = univ) :
    interior A.radialNeighborhood ∪ interior B.radialNeighborhood = univ := by
  rw [(A.isOpen_radialNeighborhood isOpen_univ).interior_eq,
    (B.isOpen_radialNeighborhood isOpen_univ).interior_eq]
  exact univ_subset_iff.1 (h.ge.trans
    (union_subset_union A.subset_radialNeighborhood B.subset_radialNeighborhood))

variable {ι : Type*} (A : ι → Subcomplex (univ : Set X)) (x : X) (hx : ∀ i, x ∈ (A i : Set X))

/-- **Van Kampen's theorem for subcomplexes**, as a universal property. Let the CW complex `X` be
the union of subcomplexes `A i` containing `x`, all of whose intersections of at most three members
are path-connected. Homomorphisms `f i : π₁(A i, x) → K` that agree on the groups `π₁(A i ∩ A j, x)`
extend uniquely to `π₁(X, x)`. -/
theorem existsUnique_fundamentalGroup_desc (hcov : ⋃ i, (A i : Set X) = univ)
    (hpc : ∀ i j k, IsPathConnected ((A i : Set X) ∩ A j ∩ A k)) {K : Type*} [Monoid K]
    (f : ∀ i, FundamentalGroup (A i : Set X) ⟨x, hx i⟩ →* K)
    (hf : ∀ i j, (f i).comp (fundamentalGroupIncl x inter_subset_left ⟨hx i, hx j⟩) =
      (f j).comp (fundamentalGroupIncl x inter_subset_right ⟨hx i, hx j⟩)) :
    ∃! d : FundamentalGroup X x →* K, ∀ i, d.comp (fundamentalGroupVal x (hx i)) = f i := by
  let U : ι → Set X := fun i => (A i).radialNeighborhood
  have hAU : ∀ i, (A i : Set X) ⊆ U i := fun i => (A i).subset_radialNeighborhood
  have hxU : ∀ i, x ∈ U i := fun i => hAU i (hx i)
  have hbij : ∀ i, Function.Bijective (fundamentalGroupIncl x (hAU i) (hx i)) := fun i =>
    bijective_incl_nhd x (A i) rfl rfl _ _
  let e : ∀ i, FundamentalGroup (A i : Set X) ⟨x, hx i⟩ ≃* FundamentalGroup (U i) ⟨x, hxU i⟩ :=
    fun i => MulEquiv.ofBijective _ (hbij i)
  have he : ∀ i, (e i).toMonoidHom = fundamentalGroupIncl x (hAU i) (hx i) := fun _ => rfl
  let g : ∀ i, FundamentalGroup (U i) ⟨x, hxU i⟩ →* K := fun i =>
    (f i).comp (e i).symm.toMonoidHom
  have hg : ∀ i, (g i).comp (fundamentalGroupIncl x (hAU i) (hx i)) = f i := fun i => by
    ext a
    exact congrArg (f i) ((e i).symm_apply_apply a)
  have hiff : ∀ d : FundamentalGroup X x →* K, (∀ i, d.comp (fundamentalGroupVal x (hxU i)) = g i) ↔
      ∀ i, d.comp (fundamentalGroupVal x (hx i)) = f i := fun d => forall_congr' fun i => by
    rw [← fundamentalGroupVal_comp_incl x (hAU i) (hx i), ← MonoidHom.comp_assoc, ← hg i]
    exact ⟨fun h => by rw [h], fun h => (MonoidHom.cancel_right (hbij i).surjective).1 h⟩
  simp only [← hiff]
  refine TauCeti.existsUnique_vanKampenDesc U x (fun y => ?_) hxU (fun i j k => ?_) g fun i j => ?_
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ y)
    exact ⟨i, ((A i).isOpen_radialNeighborhood isOpen_univ).mem_nhds (hAU i hi)⟩
  · exact isPathConnected_nhd (A i ⊓ A j ⊓ A k) (by rw [coe_inf, coe_inf])
      (by rw [radialNeighborhood_inf, radialNeighborhood_inf]) (hpc i j k)
  · have hs : Function.Surjective (fundamentalGroupIncl x (inter_subset_inter (hAU i) (hAU j))
        ⟨hx i, hx j⟩) :=
      (bijective_incl_nhd x (A i ⊓ A j) (coe_inf _ _) (radialNeighborhood_inf _ _) _ _).surjective
    refine (MonoidHom.cancel_right hs).1 ?_
    have h₁ := fundamentalGroupIncl_comp x (inter_subset_inter (hAU i) (hAU j))
      (inter_subset_left (s := U i) (t := U j)) ⟨hx i, hx j⟩
    have h₂ := fundamentalGroupIncl_comp x (inter_subset_inter (hAU i) (hAU j))
      (inter_subset_right (s := U i) (t := U j)) ⟨hx i, hx j⟩
    have h₃ := fundamentalGroupIncl_comp x (inter_subset_left (s := (A i : Set X)) (t := A j))
      (hAU i) ⟨hx i, hx j⟩
    have h₄ := fundamentalGroupIncl_comp x (inter_subset_right (s := (A i : Set X)) (t := A j))
      (hAU j) ⟨hx i, hx j⟩
    calc _ = (g i).comp ((fundamentalGroupIncl x inter_subset_left _).comp
          (fundamentalGroupIncl x (inter_subset_inter (hAU i) (hAU j)) ⟨hx i, hx j⟩)) :=
          MonoidHom.comp_assoc _ _ _
      _ = (f i).comp (fundamentalGroupIncl x inter_subset_left ⟨hx i, hx j⟩) := by
          rw [h₁, ← h₃, ← MonoidHom.comp_assoc, hg]
      _ = (f j).comp (fundamentalGroupIncl x inter_subset_right ⟨hx i, hx j⟩) := hf i j
      _ = (g j).comp ((fundamentalGroupIncl x inter_subset_right _).comp
          (fundamentalGroupIncl x (inter_subset_inter (hAU i) (hAU j)) ⟨hx i, hx j⟩)) := by
          rw [h₂, ← h₄, ← MonoidHom.comp_assoc, hg]
      _ = _ := (MonoidHom.comp_assoc _ _ _).symm

end Subcomplex

section Colimit

variable {X : Type v} [TopologicalSpace X] [T2Space X] {D : Set X} [RelCWComplex (univ : Set X) D]

/-- **Van Kampen's theorem for subcomplexes.** Let the CW complex `X` be the union of subcomplexes
`A i` containing `x`, all of whose intersections of at most three members are path-connected. Then
`π₁(X, x)` is the colimit of the diagram of the fundamental groups of all finite nonempty
intersections of the `A i`, with the homomorphisms induced by the inclusions. -/
theorem nonempty_isColimit_fundamentalGroupCocone_subcomplex {ι : Type v}
    (A : ι → Subcomplex (univ : Set X)) (x : X) (hx : ∀ i, x ∈ (A i : Set X))
    (hcov : ⋃ i, (A i : Set X) = univ)
    (hpc : ∀ i j k, IsPathConnected ((A i : Set X) ∩ A j ∩ A k)) :
    Nonempty (IsColimit (fundamentalGroupCocone (fun i => (A i : Set X)) x hx)) :=
  nonempty_isColimit_of_existsUnique _ x hx fun _ _ f hf =>
    existsUnique_fundamentalGroup_desc A x hx hcov hpc f hf

variable {A B : Subcomplex (univ : Set X)} {x : X}

/-- **Van Kampen's theorem for two subcomplexes.** If the CW complex `X` is the union of
path-connected subcomplexes `A` and `B` with path-connected intersection containing `x`, then the
fundamental groups of `A ∩ B`, `A`, `B` and `X` form a pushout square. -/
theorem isPushout_fundamentalGroup_subcomplex (h : (A : Set X) ∪ B = univ)
    (hA : IsPathConnected (A : Set X)) (hB : IsPathConnected (B : Set X))
    (hAB : IsPathConnected ((A : Set X) ∩ B)) (hxA : x ∈ (A : Set X)) (hxB : x ∈ (B : Set X)) :
    IsPushout (GrpCat.ofHom (fundamentalGroupIncl x inter_subset_left ⟨hxA, hxB⟩))
      (GrpCat.ofHom (fundamentalGroupIncl x inter_subset_right ⟨hxA, hxB⟩))
      (GrpCat.ofHom (fundamentalGroupVal x hxA)) (GrpCat.ofHom (fundamentalGroupVal x hxB)) := by
  have hsA := A.subset_radialNeighborhood
  have hsB := B.subset_radialNeighborhood
  have hbA := bijective_incl_nhd x A rfl rfl hsA hxA
  have hbB := bijective_incl_nhd x B rfl rfl hsB hxB
  have hbI := bijective_incl_nhd x (A ⊓ B) (coe_inf _ _) (radialNeighborhood_inf _ _)
    (inter_subset_inter hsA hsB) ⟨hxA, hxB⟩
  have hP := TauCeti.isPushout_fundamentalGroup (interior_union_nhd h)
    (isPathConnected_nhd A rfl rfl hA) (isPathConnected_nhd B rfl rfl hB)
    (isPathConnected_nhd (A ⊓ B) (coe_inf _ _) (radialNeighborhood_inf _ _) hAB)
    (hsA hxA) (hsB hxB)
  refine hP.of_iso' (MulEquiv.ofBijective _ hbI).toGrpIso (MulEquiv.ofBijective _ hbA).toGrpIso
    (MulEquiv.ofBijective _ hbB).toGrpIso (Iso.refl _) ?_ ?_ ?_ ?_
  · exact congrArg GrpCat.ofHom ((fundamentalGroupIncl_comp x (inter_subset_inter hsA hsB)
      inter_subset_left ⟨hxA, hxB⟩).trans
        (fundamentalGroupIncl_comp x inter_subset_left hsA ⟨hxA, hxB⟩).symm)
  · exact congrArg GrpCat.ofHom ((fundamentalGroupIncl_comp x (inter_subset_inter hsA hsB)
      inter_subset_right ⟨hxA, hxB⟩).trans
        (fundamentalGroupIncl_comp x inter_subset_right hsB ⟨hxA, hxB⟩).symm)
  · exact (congrArg GrpCat.ofHom (fundamentalGroupVal_comp_incl x hsA hxA)).trans
      (Category.comp_id _).symm
  · exact (congrArg GrpCat.ofHom (fundamentalGroupVal_comp_incl x hsB hxB)).trans
      (Category.comp_id _).symm

/-- If the CW complex `X` is the union of path-connected subcomplexes `A` and `B` with simply
connected intersection containing `x`, then the canonical homomorphism
`π₁(A, x) * π₁(B, x) → π₁(X, x)` is bijective. -/
theorem bijective_vanKampenLift_subcomplex (h : (A : Set X) ∪ B = univ)
    (hA : IsPathConnected (A : Set X)) (hB : IsPathConnected (B : Set X))
    (hAB : IsSimplyConnected ((A : Set X) ∩ B)) (hxA : x ∈ (A : Set X)) (hxB : x ∈ (B : Set X)) :
    Function.Bijective (TauCeti.vanKampenLift (A : Set X) (B : Set X) x hxA hxB) := by
  have hsA := A.subset_radialNeighborhood
  have hsB := B.subset_radialNeighborhood
  let eA := MulEquiv.ofBijective _ (bijective_incl_nhd x A rfl rfl hsA hxA)
  let eB := MulEquiv.ofBijective _ (bijective_incl_nhd x B rfl rfl hsB hxB)
  have hsc : IsSimplyConnected (A.radialNeighborhood ∩ B.radialNeighborhood) := by
    have hAB' : SimplyConnectedSpace ((A ⊓ B : Subcomplex (univ : Set X)) : Set X) := by
      rwa [coe_inf]
    rw [← radialNeighborhood_inf]
    exact isConnBelow_two_iff_simplyConnectedSpace.1
      ((IsConnBelow.homotopyEquiv_iff (radialNeighborhoodEquiv (A ⊓ B)) 2).1
        (isConnBelow_two_iff_simplyConnectedSpace.2 hAB'))
  have hb := TauCeti.vanKampenLift_bijective (interior_union_nhd h)
    (isPathConnected_nhd A rfl rfl hA) (isPathConnected_nhd B rfl rfl hB) hsc (hsA hxA) (hsB hxB)
  have hcomp : TauCeti.vanKampenLift (A : Set X) (B : Set X) x hxA hxB =
      (TauCeti.vanKampenLift A.radialNeighborhood B.radialNeighborhood x (hsA hxA) (hsB hxB)).comp
        (eA.coprodCongr eB).toMonoidHom := by
    refine Coprod.hom_ext ?_ ?_
    · refine MonoidHom.ext fun a => ?_
      change _ = TauCeti.vanKampenLift _ _ _ _ _ (Coprod.inl (eA a))
      rw [TauCeti.vanKampenLift_apply_inl]
      exact (TauCeti.vanKampenLift_apply_inl ..).trans
        (DFunLike.congr_fun (fundamentalGroupVal_comp_incl x hsA hxA) a).symm
    · refine MonoidHom.ext fun a => ?_
      change _ = TauCeti.vanKampenLift _ _ _ _ _ (Coprod.inr (eB a))
      rw [TauCeti.vanKampenLift_apply_inr]
      exact (TauCeti.vanKampenLift_apply_inr ..).trans
        (DFunLike.congr_fun (fundamentalGroupVal_comp_incl x hsB hxB) a).symm
  rw [hcomp]
  exact hb.comp (eA.coprodCongr eB).bijective

end Colimit

end TopComb
