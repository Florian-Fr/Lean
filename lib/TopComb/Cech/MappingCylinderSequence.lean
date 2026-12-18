module

public import TopComb.Cech.ClosedSubspace
public import TopComb.Cech.MappingCylinder
public import TopComb.Cech.Spheres

/-!
# The exact sequence of a mapping cylinder

Bredon, *Introduction to Compact Transformation Groups*, proof of Corollary III.7.14
(pp. 146–147): for a map `f : X → Y` the mapping cylinder `M_f` deformation retracts onto `Y`
and contains `X` as a closed subspace, so the exact sequence of the pair `(M_f, X)` reads

`⋯ → Ȟⁱ(M_f, X) → Ȟⁱ(Y) --f^*--> Ȟⁱ(X) → Ȟⁱ⁺¹(M_f, X) → ⋯`

and `Ȟⁱ(M_f, X) = 0` for all `i ≤ n` if and only if `f^* : Ȟⁱ(Y) → Ȟⁱ(X)` is an isomorphism for
`i < n` and a monomorphism for `i = n`.

The statement holds for every space `Z` in place of `M_f`: a paracompact Hausdorff space with
maps `j : Y → Z`, `r : Z → Y`, `r ∘ j = id`, `j ∘ r ≃ id`, and a closed embedding `e : X → Z`
with `r ∘ e = f` (`TopComb.Cech.subsingleton_cohomology_iff_of_retraction`). The mapping cylinder
is the case `Z = M_f`, `e` the bottom face, `j` the base and `r` the projection
(`TopComb.Cech.subsingleton_cohomology_mappingCylinder_iff`); fixed sets and orbit spaces of
mapping cylinders of equivariant maps are further cases.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology TauCeti

universe u v

namespace TopComb.Cech

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

private theorem cohomologyMap_congr {g g' : X → Y} (h : g = g') (hg : Continuous g)
    (hg' : Continuous g') (n : ℕ) :
    cohomologyMap (G := PUnit.{1}) .rel M n hg (fun _ _ => rfl) (empty_subset (g ⁻¹' ∅)) =
      cohomologyMap .rel M n hg' (fun _ _ => rfl) (empty_subset (g' ⁻¹' ∅)) := by
  subst h
  rfl

/-- **Retractions up to homotopy induce isomorphisms**: for a paracompact Hausdorff space `Z` and
maps `j : Y → Z`, `r : Z → Y` with `r ∘ j = id` and `j ∘ r ≃ id`, the map
`r^* : Ȟⁿ(Y; M) → Ȟⁿ(Z; M)` is an isomorphism (with inverse `j^*`). -/
theorem isIso_cohomologyMap_of_retraction [T2Space Z] [ParacompactSpace Z] (j : C(Y, Z))
    (r : C(Z, Y)) (hrj : ∀ y, r (j y) = y) (F : (j.comp r).Homotopy (ContinuousMap.id Z))
    (n : ℕ) :
    IsIso (cohomologyMap (G := PUnit.{1}) .rel M n r.continuous (fun _ _ => rfl)
      (empty_subset (⇑r ⁻¹' ∅))) := by
  refine ⟨cohomologyMap .rel M n j.continuous (fun _ _ => rfl) (empty_subset _), ?_, ?_⟩
  · rw [← cohomologyMap_comp j.continuous (fun _ _ => rfl) r.continuous (fun _ _ => rfl)
      (r.comp j).continuous (fun _ _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _)]
    exact cohomologyMap_eq_id .rel M n _ _ (funext hrj) _
  · rw [← cohomologyMap_comp r.continuous (fun _ _ => rfl) j.continuous (fun _ _ => rfl)
      (j.comp r).continuous (fun _ _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _)]
    exact (cohomologyMap_eq_of_homotopy .rel M n F (A := ∅) (B := ∅) (fun _ _ h => h.elim) _
      (empty_subset _)).trans (cohomologyMap_eq_id .rel M n _ _ rfl _)

/-- **The exact sequence of a closed subspace of a space retracting onto `Y`**: let `Z` be a
paracompact Hausdorff space with maps `j : Y → Z`, `r : Z → Y`, `r ∘ j = id`, `j ∘ r ≃ id`, and
`e : X → Z` a closed embedding with `r ∘ e = f`. Then `Ȟⁱ(Z, e(X); M) = 0` for all `i ≤ n` if
and only if `f^* : Ȟⁱ(Y; M) → Ȟⁱ(X; M)` is an isomorphism for `i < n` and a monomorphism for
`i = n`. Bredon, *Introduction to Compact Transformation Groups*, proof of Corollary III.7.14
(p. 147). -/
theorem subsingleton_cohomology_iff_of_retraction [T2Space Z] [ParacompactSpace Z] {e : X → Z}
    (he : IsClosedEmbedding e) (j : C(Y, Z)) (r : C(Z, Y)) (hrj : ∀ y, r (j y) = y)
    (F : (j.comp r).Homotopy (ContinuousMap.id Z)) (f : C(X, Y)) (hf : ∀ x, r (e x) = f x)
    (n : ℕ) :
    (∀ i ≤ n, Subsingleton (cohomology PUnit.{1} Z (range e) M i)) ↔
      (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel M i f.continuous (fun _ _ => rfl)
        (empty_subset (⇑f ⁻¹' ∅)))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (fun _ _ => rfl)
        (empty_subset (⇑f ⁻¹' ∅))) := by
  set S := range e
  have hS : IsClosed S := he.isClosed_range
  let e' : X ≃ₜ S := he.isEmbedding.toHomeomorph
  have hr : ∀ i, Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M i r.continuous
      (fun _ _ => rfl) (empty_subset (⇑r ⁻¹' ∅))).hom := fun i => by
    have := isIso_cohomologyMap_of_retraction M j r hrj F i
    exact (ConcreteCategory.isIso_iff_bijective _).1 this
  have hφ : ∀ i, Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M i e'.continuous
      (fun _ _ => rfl) (empty_subset (⇑e' ⁻¹' ∅))).hom := fun i => by
    have := (cohomologyIsoOfHomeomorph .rel M i e' (preimage_empty (f := e'))).isIso_hom
    exact (ConcreteCategory.isIso_iff_bijective _).1 this
  have hfac : ∀ i, ⇑(cohomologyMap (G := PUnit.{1}) .rel M i f.continuous (fun _ _ => rfl)
      (empty_subset (⇑f ⁻¹' ∅))).hom =
      ⇑(cohomologyMap (G := PUnit.{1}) .rel M i e'.continuous (fun _ _ => rfl)
        (empty_subset (⇑e' ⁻¹' ∅))).hom ∘ ⇑(cohomologyRestriction S M i).hom ∘
      ⇑(cohomologyMap (G := PUnit.{1}) .rel M i r.continuous (fun _ _ => rfl)
        (empty_subset (⇑r ⁻¹' ∅))).hom := by
    intro i
    have h₁ := cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := i)
      (A := ∅) (B := ∅) (C := ∅) e'.continuous
      (fun _ _ => rfl) (continuous_subtype_val (p := (· ∈ S))) (fun _ _ => rfl)
      (continuous_subtype_val.comp e'.continuous) (fun _ _ => rfl) (empty_subset _)
      (empty_subset _) (empty_subset _)
    have h₂ := cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := i)
      (A := ∅) (B := ∅) (C := ∅)
      (continuous_subtype_val.comp e'.continuous) (fun _ _ => rfl) r.continuous
      (fun _ _ => rfl) (r.continuous.comp (continuous_subtype_val.comp e'.continuous))
      (fun _ _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _)
    rw [h₁] at h₂
    have hfe : ⇑f = ⇑r ∘ (Subtype.val ∘ ⇑e') := funext fun x => (hf x).symm
    rw [cohomologyMap_congr M hfe f.continuous
      (r.continuous.comp (continuous_subtype_val.comp e'.continuous)) i, h₂]
    rfl
  have hinj : ∀ i, Function.Injective (cohomologyMap (G := PUnit.{1}) .rel M i f.continuous
      (fun _ _ => rfl) (empty_subset (⇑f ⁻¹' ∅))).hom ↔
      Function.Injective (cohomologyRestriction S M i).hom := fun i => by
    rw [hfac i]
    refine ⟨fun h => ?_, fun h => (hφ i).1.comp (h.comp (hr i).1)⟩
    intro a b hab
    obtain ⟨a, rfl⟩ := (hr i).2 a
    obtain ⟨b, rfl⟩ := (hr i).2 b
    exact congrArg _ (h (by simp only [Function.comp_apply, hab]))
  have hsurj : ∀ i, Function.Surjective (cohomologyMap (G := PUnit.{1}) .rel M i f.continuous
      (fun _ _ => rfl) (empty_subset (⇑f ⁻¹' ∅))).hom ↔
      Function.Surjective (cohomologyRestriction S M i).hom := fun i => by
    rw [hfac i]
    refine ⟨fun h => ?_, fun h => (hφ i).2.comp (h.comp (hr i).2)⟩
    intro b
    obtain ⟨a, ha⟩ := h ((cohomologyMap (G := PUnit.{1}) .rel M i e'.continuous
      (fun _ _ => rfl) (empty_subset (⇑e' ⁻¹' ∅))).hom b)
    exact ⟨_, (hφ i).1 ha⟩
  simp only [ConcreteCategory.isIso_iff_bijective, ModuleCat.mono_iff_injective]
  change _ ↔ (∀ i < n, Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M i f.continuous
      (fun _ _ => rfl) (empty_subset (⇑f ⁻¹' ∅))).hom) ∧
    Function.Injective (cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (fun _ _ => rfl)
      (empty_subset (⇑f ⁻¹' ∅))).hom
  simp only [Function.Bijective, hinj, hsurj]
  -- the exact sequence of the closed pair `(Z, S)`
  have ex₁ := fun i => exact_closedPair₁ S M i hS
  have ex₂ := fun i => exact_closedPair₂ S M i hS
  have ex₃ := fun i => exact_closedPair₃ S M i hS
  have inj₀ := injective_cohomologyMapOfSubset_zero (G := PUnit.{1}) .rel (empty_subset S) M
  constructor
  · intro h
    have hρ : ∀ i ≤ n, Function.Injective (cohomologyRestriction S M i).hom := fun i hi => by
      have := h i hi
      refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
      obtain ⟨x, rfl⟩ := ((ex₁ i) y).1 hy
      rw [Subsingleton.elim x 0, map_zero]
    refine ⟨fun i hi => ⟨hρ i hi.le, fun y => ?_⟩, hρ n le_rfl⟩
    have := h (i + 1) hi
    exact ((ex₂ i) y).1 (Subsingleton.elim _ _)
  · rintro ⟨h, hn⟩ i hi
    have hρ : Function.Injective (cohomologyRestriction S M i).hom := by
      rcases hi.lt_or_eq with hi | rfl
      exacts [(h i hi).1, hn]
    have ha : Function.Injective
        (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset S) M i).hom := by
      cases i with
      | zero => exact inj₀
      | succ i =>
        refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
        obtain ⟨y, rfl⟩ := ((ex₃ i) x).1 hx
        obtain ⟨z, rfl⟩ := (h i (by omega)).2 y
        exact ((ex₂ i) _).2 ⟨z, rfl⟩
    refine ⟨fun x y => ha ?_⟩
    have hz : ∀ x, (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset S) M i).hom x = 0 :=
      fun x => hρ (by rw [map_zero]; exact ((ex₁ i) _).2 ⟨x, rfl⟩)
    rw [hz, hz]

section Cylinder

open MappingCylinder

/-- **The exact sequence of the pair `(M_f, X)`**: for a map `f : X → Y` of paracompact
Hausdorff spaces, `Ȟⁱ(M_f, X; M) = 0` for all `i ≤ n` if and only if
`f^* : Ȟⁱ(Y; M) → Ȟⁱ(X; M)` is an isomorphism for `i < n` and a monomorphism for `i = n`.
Bredon, *Introduction to Compact Transformation Groups*, proof of Corollary III.7.14
(p. 147). -/
theorem subsingleton_cohomology_mappingCylinder_iff [T2Space X] [ParacompactSpace X]
    [T2Space Y] [ParacompactSpace Y] (f : C(X, Y)) (n : ℕ) :
    (∀ i ≤ n, Subsingleton (cohomology PUnit.{1} (MappingCylinder f) (range (incl f)) M i)) ↔
      (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel M i f.continuous (fun _ _ => rfl)
        (empty_subset (⇑f ⁻¹' ∅)))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (fun _ _ => rfl)
        (empty_subset (⇑f ⁻¹' ∅))) :=
  subsingleton_cohomology_iff_of_retraction.{u, v} M isClosedEmbedding_incl (mkBase f) (proj f)
    proj_mkBase (deformation f).toHomotopy.symm f (fun x => by rw [incl_apply, proj_mkCyl]) n

end Cylinder

end TopComb.Cech
