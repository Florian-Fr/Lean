module

public import TopComb.AlgebraicHelly.ShatterHomologyRanks
public import TopComb.Leray.ShatterLinearKoszul

/-!
# Cochains of a compatible chain diagram

The degree-zero support (the empty subfamily) is suppressed. On nonempty
supports the restriction diagram consists of the algebraic duals
of the chain subspaces, with restriction along the contravariant
inclusions. The vertical differential is the dual boundary, and the
maps of nested finite stages give natural cochain maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open TopComb.Leray.ShatterKoszul

namespace TopComb.AlgebraicHelly.SubchainDiagram

universe u v w

variable {ι : Type u} [DecidableEq ι] {K : Type v} [Field K]
variable {C : ℕ → Type w} [∀ q, AddCommGroup (C q)] [∀ q, Module K (C q)]
variable {bd : ∀ q, C (q+1) →ₗ[K] C q}
variable (D : SubchainDiagram (ι := Finset ι) bd)

/-- The empty support is the zero chain space. -/
def effectiveSpace (S : Finset ι) (q : ℕ) : Submodule K (C q) :=
  if S = ∅ then ⊥ else D.V S q

omit [DecidableEq ι] in
private theorem nonempty_target {S T : Finset ι} (h : S ⊆ T) (hS : S ≠ ∅) :
    T ≠ ∅ := fun ht => hS (Finset.subset_empty.mp (ht ▸ h))

theorem effectiveSpace_le (S : Finset ι) (q : ℕ) :
    D.effectiveSpace S q ≤ D.V S q := by
  unfold effectiveSpace
  split <;> simp

theorem effectiveSpace_empty (q : ℕ) : D.effectiveSpace ∅ q = ⊥ := by
  simp [effectiveSpace]

/-- Inclusion from a larger nonempty support into a smaller one, or zero
if the smaller support is empty. -/
def effectiveRestriction {S T : Finset ι} (h : S ⊆ T) (q : ℕ) :
    D.effectiveSpace T q →ₗ[K] D.effectiveSpace S q :=
  if hS : S = ∅ then 0
  else Submodule.inclusion (by
    simp only [effectiveSpace, ite_eq_right hS, ite_eq_right (nonempty_target h hS)]
    exact D.antitone h q)

@[simp]
theorem effectiveRestriction_nonempty {S T : Finset ι} (h : S ⊆ T) (q : ℕ)
    (hS : S ≠ ∅) (z : D.effectiveSpace T q) :
    (D.effectiveRestriction h q z).val = z.val := by
  simp [effectiveRestriction, hS]

theorem effectiveRestriction_refl (S : Finset ι) (q : ℕ) :
    D.effectiveRestriction (S := S) (Finset.Subset.rfl) q = LinearMap.id := by
  apply LinearMap.ext
  intro z
  by_cases hS : S = ∅
  · have hz : z.val = 0 := by
      have h := z.property
      simp [effectiveSpace,hS] at h
      exact congrArg Subtype.val h
    apply Subtype.ext
    simp [effectiveRestriction,hS,hz]
  · apply Subtype.ext
    exact D.effectiveRestriction_nonempty Finset.Subset.rfl q hS z

theorem effectiveRestriction_comp {S T U : Finset ι} (h : S ⊆ T) (h' : T ⊆ U) (q : ℕ) :
    (D.effectiveRestriction h q).comp (D.effectiveRestriction h' q) =
      D.effectiveRestriction (h.trans h') q := by
  apply LinearMap.ext
  intro z
  by_cases hs : S = ∅
  · simp [effectiveRestriction,hs]
  · apply Subtype.ext
    simp only [LinearMap.comp_apply, D.effectiveRestriction_nonempty _ _ hs,
      D.effectiveRestriction_nonempty _ _ (nonempty_target h hs)]

/-- Boundary restricted to the effective chain spaces. -/
def effectiveBoundary (S : Finset ι) (q : ℕ) :
    D.effectiveSpace S (q+1) →ₗ[K] D.effectiveSpace S q :=
  ((bd q).comp (D.effectiveSpace S (q+1)).subtype).codRestrict _ (by
    intro z
    by_cases hs : S = ∅
    · have hz : z.val = 0 := by
        have h := z.property
        simp [effectiveSpace,hs] at h
        exact congrArg Subtype.val h
      change bd q z.val ∈ D.effectiveSpace S q
      rw [effectiveSpace, ite_eq_left hs, hz, map_zero]
      exact Submodule.zero_mem _
    · change bd q z.val ∈ D.effectiveSpace S q
      rw [effectiveSpace, ite_eq_right hs]
      exact D.boundary S q ⟨z.val, by simpa [effectiveSpace,hs] using z.property, rfl⟩)

@[simp]
theorem effectiveBoundary_val (S : Finset ι) (q : ℕ) (z : D.effectiveSpace S (q+1)) :
    (D.effectiveBoundary S q z).val = bd q z.val := rfl

theorem effectiveBoundary_restriction {S T : Finset ι} (h : S ⊆ T) (q : ℕ) :
    (D.effectiveBoundary S q).comp (D.effectiveRestriction h (q+1)) =
      (D.effectiveRestriction h q).comp (D.effectiveBoundary T q) := by
  apply LinearMap.ext
  intro z
  by_cases hs : S = ∅
  · simp [effectiveRestriction,hs]
  · apply Subtype.ext
    simp [D.effectiveRestriction_nonempty _ _ hs]

theorem effectiveBoundary_sq (hdd : ∀ q, (bd q).comp (bd (q+1)) = 0) (S : Finset ι) (q : ℕ) :
    (D.effectiveBoundary S q).comp (D.effectiveBoundary S (q+1)) = 0 := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  exact DFunLike.congr_fun (hdd q) z.val

omit [DecidableEq ι] in
private theorem restrictionHom_ext {V W : RestrictionDiagram.{u,v,max v w} ι K}
    {f g : RestrictionDiagram.Hom V W} (h : ∀ S, f.app S = g.app S) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have he : f = g := funext h
      subst g
      rfl

/-- Dual cochains on each support with the restriction maps. -/
def dualRestrictionDiagram (q : ℕ) : RestrictionDiagram.{u,v,max v w} ι K where
  V S := ModuleCat.of K (Module.Dual K (D.effectiveSpace S q))
  res h := (D.effectiveRestriction h q).dualMap
  res_id S := by rw [D.effectiveRestriction_refl, LinearMap.dualMap_id]
  res_comp h h' := by
    rw [LinearMap.dualMap_comp_dualMap, D.effectiveRestriction_comp]

theorem dualRestrictionDiagram_empty (q : ℕ) :
    Subsingleton ((D.dualRestrictionDiagram q).V ∅) := by
  change Subsingleton (Module.Dual K (D.effectiveSpace ∅ q))
  have h : Subsingleton (D.effectiveSpace ∅ q) := by
    rw [D.effectiveSpace_empty]
    infer_instance
  exact ⟨fun f g => LinearMap.ext fun x => by rw [h.elim x 0, map_zero, map_zero]⟩

/-- Vertical cochain differential is the dual of the boundary. -/
def dualRestrictionDifferential (q : ℕ) :
    RestrictionDiagram.Hom (D.dualRestrictionDiagram q) (D.dualRestrictionDiagram (q+1)) where
  app S := (D.effectiveBoundary S q).dualMap
  naturality h x := by
    change ((D.effectiveBoundary _ q).dualMap.comp (D.effectiveRestriction h q).dualMap) x =
      ((D.effectiveRestriction h (q+1)).dualMap.comp (D.effectiveBoundary _ q).dualMap) x
    rw [LinearMap.dualMap_comp_dualMap, LinearMap.dualMap_comp_dualMap,
      D.effectiveBoundary_restriction h q]

theorem dualRestrictionDifferential_sq (hdd : ∀ q, (bd q).comp (bd (q+1)) = 0) (q : ℕ) :
    (D.dualRestrictionDifferential (q+1)).comp (D.dualRestrictionDifferential q) = 0 := by
  apply restrictionHom_ext
  intro S
  change (D.effectiveBoundary S (q+1)).dualMap.comp (D.effectiveBoundary S q).dualMap =
    (0 : Module.Dual K (D.effectiveSpace S q) →ₗ[K]
      Module.Dual K (D.effectiveSpace S (q+2)))
  rw [LinearMap.dualMap_comp_dualMap, D.effectiveBoundary_sq hdd]
  ext x y
  simp

variable {D E : SubchainDiagram (ι := Finset ι) bd}

/-- Inclusion of effective spaces in a larger chain approximation. -/
def effectiveInclusion (hDE : ∀ S q, D.V S q ≤ E.V S q) (S : Finset ι) (q : ℕ) :
    D.effectiveSpace S q →ₗ[K] E.effectiveSpace S q :=
  Submodule.inclusion (by
    unfold effectiveSpace
    split
    · rfl
    · exact hDE S q)

@[simp]
theorem effectiveInclusion_val (hDE : ∀ S q, D.V S q ≤ E.V S q) (S : Finset ι)
    (q : ℕ) (z : D.effectiveSpace S q) :
    (effectiveInclusion hDE S q z).val = z.val := rfl

theorem effectiveInclusion_restriction (hDE : ∀ S q, D.V S q ≤ E.V S q)
    {S T : Finset ι} (hST : S ⊆ T) (q : ℕ) :
    (effectiveInclusion hDE S q).comp (D.effectiveRestriction hST q) =
      (E.effectiveRestriction hST q).comp (effectiveInclusion hDE T q) := by
  apply LinearMap.ext
  intro z
  by_cases hs : S = ∅
  · simp [effectiveRestriction,hs]
  · apply Subtype.ext
    simp [D.effectiveRestriction_nonempty _ _ hs, E.effectiveRestriction_nonempty _ _ hs]

theorem effectiveInclusion_boundary (hDE : ∀ S q, D.V S q ≤ E.V S q)
    (S : Finset ι) (q : ℕ) :
    (effectiveInclusion hDE S q).comp (D.effectiveBoundary S q) =
      (E.effectiveBoundary S q).comp (effectiveInclusion hDE S (q+1)) := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  rfl

/-- Contravariant map of cochain restriction diagrams induced by a chain
diagram inclusion. -/
def dualRestrictionMap (hDE : ∀ S q, D.V S q ≤ E.V S q) (q : ℕ) :
    RestrictionDiagram.Hom (E.dualRestrictionDiagram q) (D.dualRestrictionDiagram q) where
  app S := (effectiveInclusion hDE S q).dualMap
  naturality h x := by
    change ((effectiveInclusion hDE _ q).dualMap.comp (E.effectiveRestriction h q).dualMap) x =
      ((D.effectiveRestriction h q).dualMap.comp (effectiveInclusion hDE _ q).dualMap) x
    rw [LinearMap.dualMap_comp_dualMap, LinearMap.dualMap_comp_dualMap,
      effectiveInclusion_restriction hDE h q]

theorem dualRestrictionMap_differential (hDE : ∀ S q, D.V S q ≤ E.V S q) (q : ℕ) :
    (dualRestrictionMap hDE (q+1)).comp (E.dualRestrictionDifferential q) =
      (D.dualRestrictionDifferential q).comp (dualRestrictionMap hDE q) := by
  apply restrictionHom_ext
  intro S
  change (effectiveInclusion hDE S (q+1)).dualMap.comp (E.effectiveBoundary S q).dualMap =
    (D.effectiveBoundary S q).dualMap.comp (effectiveInclusion hDE S q).dualMap
  rw [LinearMap.dualMap_comp_dualMap, LinearMap.dualMap_comp_dualMap,
    effectiveInclusion_boundary hDE S q]

end TopComb.AlgebraicHelly.SubchainDiagram
