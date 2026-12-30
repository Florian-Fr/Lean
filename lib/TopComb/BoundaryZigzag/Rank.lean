module

public import TopComb.PersistenceModules.Basic
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Generalized rank and fully supported bars

Definition 2.5 and the interval-decomposable case of Theorem 2.6 of arXiv:2111.15058.
On a connected index poset, an individual bar contributes the same vector to the
limit-to-colimit map at every index. A bar missing even one index contributes zero.
The remaining generators are independent, as witnessed by their coordinates.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open TopComb.PersistenceModules

universe u

namespace TopComb.BoundaryZigzag

section General

variable {P : Type} [Preorder P] [CategoryTheory.IsConnected P]
  {C : Type*} [Category* C] (M : P ⥤ C) [HasLimit M] [HasColimit M]

/-- The canonical limit-to-colimit map of Definition 2.5 of arXiv:2111.15058. -/
def canonical : limit M ⟶ colimit M :=
  limit.π M (Classical.arbitrary P) ≫ colimit.ι M (Classical.arbitrary P)

/-- The canonical map can be evaluated at any point. -/
theorem canonical_eq (p : P) : canonical M = limit.π M p ≫ colimit.ι M p := by
  refine constant_of_preserves_morphisms (fun q ↦ limit.π M q ≫ colimit.ι M q)
    (fun a b f ↦ ?_) _ p
  rw [← limit.w_assoc M f, colimit.w]

end General

variable {P : Type} [Preorder P] [CategoryTheory.IsConnected P]
  {k : Type u} [Field k] (M : P ⥤ ModuleCat.{u} k)

/-- The generalized rank of a persistence module, Definition 2.5 of arXiv:2111.15058. -/
def generalizedRank : ℕ :=
  Module.finrank k (LinearMap.range (canonical M).hom)

variable {M} {A : Type*} {J : A → Set P} (D : IntervalDecomposition M J)

/-- The multiplicity of the full interval in an indexed family of bars. -/
def fullMultiplicity (J : A → Set P) : ℕ := Nat.card {a // ∀ p, p ∈ J a}

omit [CategoryTheory.IsConnected P] in
theorem proj_natural {p q : P} (h : p ≤ q) (x : ↥(limit M)) :
    structureMap M h ((limit.π M p).hom x) = (limit.π M q).hom x :=
  ConcreteCategory.congr_hom (limit.w M (homOfLE h)) x

omit [CategoryTheory.IsConnected P] in
theorem incl_natural {p q : P} (h : p ≤ q) (x : M.obj p) :
    (colimit.ι M q).hom (structureMap M h x) = (colimit.ι M p).hom x :=
  ConcreteCategory.congr_hom (colimit.w M (homOfLE h)) x

/-- The contribution of one summand at one index. -/
def contribution (a : A) (x : ↥(limit M)) (p : P) : ↥(colimit M) :=
  D.coord p a ((limit.π M p).hom x) • (colimit.ι M p).hom (D.gen p a)

/-- A summand contributes the same vector to the canonical map at every index. -/
theorem contribution_eq (a : A) (x : ↥(limit M)) (p q : P) :
    contribution D a x p = contribution D a x q := by
  refine constant_of_preserves_morphisms (contribution D a x) ?_ p q
  intro s t f
  have h := leOfHom f
  unfold contribution
  by_cases ht : t ∈ J a
  · rw [← proj_natural h x, D.coord_structureMap h ht]
    by_cases hs : s ∈ J a
    · rw [← D.structureMap_gen h hs, incl_natural]
    · rw [D.coord_of_notMem hs, LinearMap.zero_apply, zero_smul, zero_smul]
  · rw [D.gen_of_notMem ht, map_zero, smul_zero]
    by_cases hs : s ∈ J a
    · rw [← incl_natural h, D.structureMap_gen h hs, D.gen_of_notMem ht, map_zero, smul_zero]
    · rw [D.gen_of_notMem hs, map_zero, smul_zero]

/-- Generator in the colimit of a bar present everywhere. -/
def fullGen (p : P) (a : {a // ∀ p, p ∈ J a}) : ↥(colimit M) :=
  (colimit.ι M p).hom (D.gen p a.val)

/-- A full bar determines a compatible family of vectors. -/
def fullCone (a : {a // ∀ p, p ∈ J a}) : Cone M where
  pt := ModuleCat.of k k
  π :=
    { app p := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (D.gen p a.val))
      naturality := by
        intro p q f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change k at x
        change x • D.gen q a.val = structureMap M (leOfHom f) (x • D.gen p a.val)
        rw [map_smul, D.structureMap_gen _ (a.property p)] }

/-- The coordinate of a full bar descends to the colimit. -/
def fullCocone (a : {a // ∀ p, p ∈ J a}) : Cocone M where
  pt := ModuleCat.of k k
  ι :=
    { app p := ModuleCat.ofHom (D.coord p a.val)
      naturality := by
        intro p q f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact D.coord_structureMap (leOfHom f) (a.property q) x }

theorem fullGen_mem_range (p : P) (a : {a // ∀ p, p ∈ J a}) :
    fullGen D p a ∈ LinearMap.range (canonical M).hom := by
  refine ⟨(limit.lift M (fullCone D a)).hom (1 : k), ?_⟩
  have h : limit.lift M (fullCone D a) ≫ canonical M =
      (fullCone D a).π.app p ≫ colimit.ι M p := by
    rw [canonical_eq M p, ← Category.assoc, limit.lift_π]
  refine (ConcreteCategory.congr_hom h (1 : k)).trans ?_
  change (colimit.ι M p).hom ((1 : k) • D.gen p a.val) = _
  rw [one_smul]
  rfl

omit [CategoryTheory.IsConnected P] in
theorem linearIndependent_fullGen (p : P) : LinearIndependent k (fullGen D p) := by
  let f := fun a ↦ (colimit.desc M (fullCocone D a)).hom
  have h (a b : {a // ∀ p, p ∈ J a}) : f a (fullGen D p b) =
      D.coord p a.val (D.gen p b.val) :=
    ConcreteCategory.congr_hom (colimit.ι_desc (fullCocone D a) p) _
  apply LinearIndependent.of_pairwise_dual_eq_zero_one _ f
  · intro a b hab
    exact (h a b).trans (D.coord_gen_of_ne _ (fun e ↦ hab (Subtype.ext e.symm)))
  · intro a
    exact (h a a).trans (D.coord_gen_self (a.property p))

theorem range_canonical_eq_span (p : P) :
    LinearMap.range (canonical M).hom = Submodule.span k (Set.range (fullGen D p)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [canonical_eq M p]
    change (limit.π M p).hom x ∈
      (Submodule.span k (Set.range (fullGen D p))).comap (colimit.ι M p).hom
    apply D.mem_of_gen_mem
    intro a ha
    rw [Submodule.mem_comap]
    by_cases hf : ∀ q, q ∈ J a
    · exact Submodule.subset_span ⟨⟨a, hf⟩, rfl⟩
    · obtain ⟨q, hq⟩ := not_forall.mp hf
      have h := contribution_eq D a x p q
      rw [contribution, contribution, D.gen_of_notMem hq, map_zero, smul_zero,
        smul_eq_zero] at h
      rw [h.resolve_left ha]
      exact Submodule.zero_mem _
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (fullGen_mem_range D p))

include D in
/-- Theorem 2.6 of arXiv:2111.15058 for a sum of interval modules on a connected
poset. Each full bar contributes one dimension to the image of the canonical map. -/
theorem generalizedRank_eq_fullMultiplicity : generalizedRank M = fullMultiplicity J := by
  let p := Classical.arbitrary P
  rw [generalizedRank, range_canonical_eq_span D p]
  exact Module.finrank_eq_nat_card_basis (Module.Basis.span (linearIndependent_fullGen D p))

end TopComb.BoundaryZigzag
