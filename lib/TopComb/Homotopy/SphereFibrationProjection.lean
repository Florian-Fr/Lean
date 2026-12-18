module

public import TauCeti.AlgebraicTopology.Singular.Fibration.Sphere

import TauCeti.AlgebraicTopology.Singular.Reduced

@[expose] public section

/-!
# Projection on relative homology for fibrations over spheres

In the dimension of the base sphere, the relative projection from the total
space modulo a fibre to the sphere modulo the pole is an isomorphism for
path-connected fibres. The proof uses naturality on the top cell and the
augmentation on degree-zero homology of each fibre.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits Metric Set TauCeti Topology Topology.RelCWComplex

namespace TopComb

universe u

section Sphere

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1)

local notation "S" => sphere (0 : EuclideanSpace ℝ ι) 1

@[instance_reducible]
private def sphereCWOnUniv :
    let := sphereCWComplex h
    RelCWComplex (univ : Set S)
      (range (ContinuousMap.inclusion (base_subset_complex (C := S)))) :=
  let := sphereCWComplex h
  (toRelativeCWComplex S).toRelCWComplex

private theorem sphereCW_skeleton (hn : 1 ≤ n) :
    let := sphereCWOnUniv h
    (skeletonLT (univ : Set S) (n : ℕ∞) : Set S) = {spherePolePoint h} := by
  let := sphereCWComplex h
  let := sphereCWOnUniv h
  refine Subtype.val_injective.image_injective ?_
  rw [image_categoricalRoundTrip_skeletonLT, image_singleton,
    skeletonLT_sphereCWComplex h (mod_cast hn) le_rfl, coe_spherePolePoint]

private theorem sphereCW_skeleton_succ :
    let := sphereCWOnUniv h
    (skeletonLT (univ : Set S) ((n + 1 : ℕ) : ℕ∞) : Set S) = univ := by
  let := sphereCWComplex h
  let := sphereCWOnUniv h
  refine skeletonLT_eq_complex_of_isEmpty_cell _ (n + 1) fun m hm => ?_
  have e : cell (univ : Set S) m ≃ cell (sphere (0 : EuclideanSpace ℝ ι) 1) m :=
    (toRelativeCWComplex S).toRelCWComplexCellEquiv m
  let := isEmpty_cell_sphereCWComplex h hm
  exact e.isEmpty

/-- If the fibres of a Serre fibration over a positive-dimensional sphere are
path-connected, the projection induces an isomorphism in relative homology
in the dimension of the sphere, modulo the fibre over the pole. -/
theorem isIso_singularHomologyMap_sphereFibrationProjection {E : TopCat.{u}}
    (p : E ⟶ TopCat.of S) (hp : TauCeti.TopCat.serreFibrations p)
    (hconn : ∀ b : S, PathConnectedSpace (p ⁻¹' {b} : Set E))
    (R : Type u) [Ring R] (hn : 1 ≤ n) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap p (show MapsTo p (p ⁻¹' {spherePolePoint h}) {spherePolePoint h}
        from fun _ hx => hx)) (ModuleCat.of R R) n) := by
  let B := TopCat.of S
  let q : B ⟶ B := 𝟙 B
  let := sphereCWComplex h
  let := sphereCWOnUniv h
  let C : Set B := univ
  have hq : TauCeti.TopCat.serreFibrations q := MorphismProperty.id_mem _ B
  have hpq : p ≫ q = p := Category.comp_id _
  let T : Set B := skeletonLT C ((n + 1 : ℕ) : ℕ∞)
  let U : Set B := skeletonLT C (n : ℕ∞)
  have hT : T = univ := sphereCW_skeleton_succ h
  have hU : U = {spherePolePoint h} := sphereCW_skeleton h hn
  let hUT : U ⊆ T := skeletonLT_subset_skeletonLT_succ C n
  let R₀ := ModuleCat.of R R
  let H := (singularHomologyFunctor (ModuleCat.{u} R) 0).obj R₀
  let g (j : cell C n) :
      TopCat.of (p ⁻¹' {map n j 0} : Set E) ⟶ TopCat.of (q ⁻¹' {map n j 0} : Set B) :=
    TopCat.ofHom (ContinuousMap.const _ ⟨map n j 0, rfl⟩)
  have hg (j : cell C n) (x : (p ⁻¹' {map n j 0} : Set E)) :
      (g j x : B) = p x := (Set.mem_singleton_iff.mp x.property).symm
  have hgiso (j : cell C n) : IsIso (H.map (g j)) := by
    let := hconn (map n j 0)
    let : Unique (q ⁻¹' {map n j 0} : Set B) :=
      ⟨⟨⟨map n j 0, rfl⟩⟩, fun x => Subtype.ext (Set.mem_singleton_iff.mp x.property)⟩
    exact IsIso.of_isIso_fac_right (TauCeti.singularHomologyMap_singularHomology₀ε R₀ (g j))
  let (j : cell C n) : IsIso (H.map (g j)) := hgiso j
  let m := TopCat.Hom.preimagePairMap p hpq hUT
  have hm : IsIso (TopPair.singularHomologyMap m R₀ n) := by
    have hc := TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma_hom_naturality
      (C := C) hp R hq hpq n 0 g hg
    have hIso : IsIso (TopPair.singularHomologyMap m R₀ (0 + n)) :=
      IsIso.of_isIso_fac_right hc
    exact Eq.mp (congrArg (fun d => IsIso (TopPair.singularHomologyMap m R₀ d))
      (Nat.zero_add n)) hIso
  let := hm
  let eE := TopPair.ofInclusionIsoOfSubset (preimage_mono (f := p) hUT)
    (fun x => by rw [mem_preimage, hT]; exact mem_univ _)
    (s₀ := p ⁻¹' {spherePolePoint h}) (fun x => by rw [mem_preimage, hU]; rfl)
  let eB := TopPair.ofInclusionIsoOfSubset (preimage_mono (f := q) hUT)
    (fun x => by rw [mem_preimage, hT]; exact mem_univ _)
    (s₀ := {spherePolePoint h}) (fun x => by rw [mem_preimage, hU]; rfl)
  let f := TopPair.ofSubsetMap p (show MapsTo p (p ⁻¹' {spherePolePoint h}) {spherePolePoint h}
    from fun _ hx => hx)
  have he : m ≫ eB.hom = eE.hom ≫ f := by
    apply TopPair.hom_ext_of_fst
    ext x
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
    change (TopPair.Hom.fst eB.hom) ((TopPair.Hom.fst m) x) =
      (TopPair.Hom.fst f) ((TopPair.Hom.fst eE.hom) x)
    rw [show TopPair.Hom.fst m = p.preimageMap hpq T from
      TopCat.Hom.preimagePairMap_fst p hpq hUT]
    rw [show TopPair.Hom.fst f = p from TopPair.ofSubsetMap_fst p _]
    exact (TopPair.ofInclusionIsoOfSubset_hom_fst_apply _ _
      ((p.preimageMap hpq T) x)).trans <|
      (TopCat.Hom.coe_preimageMap_apply p hpq T x).trans <|
        congrArg (fun z => p z) (TopPair.ofInclusionIsoOfSubset_hom_fst_apply _ _ x).symm
  have hf : f = eE.inv ≫ m ≫ eB.hom := by
    calc
      f = eE.inv ≫ eE.hom ≫ f := (Iso.inv_hom_id_assoc eE f).symm
      _ = eE.inv ≫ m ≫ eB.hom := congrArg (eE.inv ≫ ·) he.symm
  rw [show TopPair.ofSubsetMap p _ = f from rfl, hf, TopPair.singularHomologyMap_comp,
    TopPair.singularHomologyMap_comp]
  infer_instance

end Sphere

end TopComb
