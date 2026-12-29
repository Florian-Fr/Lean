module

public import TopComb.AlgebraicHelly.ShatterActualRankTransfer

/-! # Composite on first-page support homology and witness rank

The composed map on E₁^{0,0} is exactly the coordinatewise product of
the composed support cohomology maps. Squarefree support witnesses
give independent rank contributions.
-/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex Finset
open TopComb.Leray.ShatterKoszul
universe v w
namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains

variable {ι : Type w} [DecidableEq ι] [Fintype ι] {J : Type w} [DecidableEq J] [Fintype J]
    {F : Type v} [Field F] [CharP F 2]

variable (C : ℕ → ShatterRestrictionCochains.{w,v,w} ι F)
    (f : ∀ j, Hom (C (j+1)) (C j)) (source : ShatterRestrictionCochains.{w,v,w} ι F)
    (b : J → ι → F) (N d : ℕ) (pre : Hom source (C d))

/-- The supportwise cohomology stage map in degree zero. -/
def supportStage (S : Finset ι) (j : ℕ) :
    ((C (j+1)).supportComplex S).homology 0 →ₗ[F] ((C j).supportComplex S).homology 0 :=
  (homologyMap ((f j).supportMap S) 0).hom

/-- The source-to-final support cohomology composite. -/
def supportComposite (S : Finset ι) :
    (source.supportComplex S).homology 0 →ₗ[F] ((C 0).supportComplex S).homology 0 :=
  (shatterPersistentComposite
    (V := fun j => ↥(((C j).supportComplex S).homology 0))
    (supportStage C f S) LinearMap.id d).comp (homologyMap (pre.supportMap S) 0).hom

/-- Natural support comparison for every finite tail of the first-page
stage composite. -/
theorem firstPageStageComposite_natural (n : ℕ)
    (x : (((C n).koszulSpectralOne b N).page 1).X (0,0))
    (s : KoszulCoefficientIndex J ι 0 N) :
    (C 0).firstPageSupportEquiv b N 0 N (zero_add N) 0
      (shatterPersistentComposite (V := fun j => ↥((((C j).koszulSpectralOne b N).page 1).X (0,0)))
        (firstPageStage C f b N) LinearMap.id n x) s =
      shatterPersistentComposite (V := fun j => ↥(((C j).supportComplex s.2.1.support).homology 0))
        (supportStage C f s.2.1.support) LinearMap.id n
        ((C n).firstPageSupportEquiv b N 0 N (zero_add N) 0 x s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (C 0).firstPageSupportEquiv b N 0 N (zero_add N) 0
        (shatterPersistentComposite (V := fun j => ↥((((C j).koszulSpectralOne b N).page 1).X (0,0)))
          (firstPageStage C f b N) LinearMap.id n (firstPageStage C f b N n x)) s =
      shatterPersistentComposite (V := fun j => ↥(((C j).supportComplex s.2.1.support).homology 0))
        (supportStage C f s.2.1.support) LinearMap.id n
        (supportStage C f s.2.1.support n ((C (n+1)).firstPageSupportEquiv b N 0 N (zero_add N) 0 x s))
    rw [ih]
    have hh := (C (n+1)).firstPageSupportEquiv_natural (f n) b N 0 N (zero_add N) 0 x s
    exact congrArg (shatterPersistentComposite
      (V := fun j => ↥(((C j).supportComplex s.2.1.support).homology 0))
      (supportStage C f s.2.1.support) LinearMap.id n) hh

/-- The complete source-to-final first-page composite acts
coordinatewise by the support cohomology composites. -/
theorem firstPageComposite_natural
    (x : ((source.koszulSpectralOne b N).page 1).X (0,0))
    (s : KoszulCoefficientIndex J ι 0 N) :
    (C 0).firstPageSupportEquiv b N 0 N (zero_add N) 0
      (firstPageComposite C f source b N d pre x) s =
      supportComposite C f source d pre s.2.1.support
        (source.firstPageSupportEquiv b N 0 N (zero_add N) 0 x s) := by
  change (C 0).firstPageSupportEquiv b N 0 N (zero_add N) 0
      (shatterPersistentComposite (V := fun j => ↥((((C j).koszulSpectralOne b N).page 1).X (0,0)))
        (firstPageStage C f b N) LinearMap.id d (((pre.koszulSpectralOneMap b N).hom 1 le_rfl).f (0,0) x)) s = _
  rw [firstPageStageComposite_natural]
  have hh := source.firstPageSupportEquiv_natural pre b N 0 N (zero_add N) 0 x s
  exact congrArg (shatterPersistentComposite
    (V := fun j => ↥(((C j).supportComplex s.2.1.support).homology 0))
    (supportStage C f s.2.1.support) LinearMap.id d) hh

/-- The rank of the source-to-final map is the sum of the ranks of
the supportwise composites over the degree-N coefficient labels. -/
theorem firstPageComposite_rank_eq
    [Fintype (KoszulCoefficientIndex J ι 0 N)]
    (hsource : ∀ S, Module.Finite F ((source.supportComplex S).homology 0)) :
    finrank F (LinearMap.range (firstPageComposite C f source b N d pre)) =
      ∑ s : KoszulCoefficientIndex J ι 0 N,
        finrank F (LinearMap.range (supportComposite C f source d pre s.2.1.support)) := by
  let : Module.Finite F (((source.linearKoszulBicomplex b N).filtration.spectralSequence.page 1).X
      (-((0 : ℕ) : ℤ),0)) := source.firstPage_finite_of_support b N (-((0 : ℕ) : ℤ)) 0 hsource
  let : ∀ s : KoszulCoefficientIndex J ι 0 N,
      Module.Finite F (LinearMap.range (supportComposite C f source d pre s.2.1.support)) :=
    fun s => by
      let := hsource s.2.1.support
      infer_instance
  apply shatter_rank_of_product_conjugacy
    (source.firstPageSupportEquiv b N 0 N (zero_add N) 0)
    ((C 0).firstPageSupportEquiv b N 0 N (zero_add N) 0) _
    (fun s => supportComposite C f source d pre s.2.1.support)
  apply LinearMap.ext
  intro x
  funext s
  exact firstPageComposite_natural C f source b N d pre x s

/-- A positive rank on each intersecting squarefree support gives at least
one independent rank contribution from each such support. -/
theorem card_faces_le_firstPageComposite_rank (faces : Finset (Finset ι))
    (hcard : ∀ S ∈ faces, S.card=N)
    (hpositive : ∀ S ∈ faces, 1 ≤ finrank F (LinearMap.range (supportComposite C f source d pre S)))
    (hsource : ∀ S, Module.Finite F ((source.supportComplex S).homology 0)) :
    faces.card ≤ finrank F (LinearMap.range (firstPageComposite C f source b N d pre)) := by
  classical
  let : Fintype (RestrictionDiagram.DegreeExponent (ι := ι) N) :=
    inferInstanceAs (Fintype (TopComb.AlgebraicHelly.ShatterDegree ι N))
  let : Fintype (KoszulCoefficientIndex J ι 0 N) := Fintype.ofFinite _
  rw [firstPageComposite_rank_eq C f source b N d pre hsource]
  let emb (S : ↥faces) : KoszulCoefficientIndex J ι 0 N :=
    (⟨∅,rfl⟩,⟨(shatterFaceExponent ι S.1).val,(shatterFaceExponent ι S.1).property.trans
      (hcard S.1 S.2)⟩)
  have hemb : Function.Injective emb := by
    intro S T h
    apply Subtype.ext
    have hh := congrArg (fun s : KoszulCoefficientIndex J ι 0 N => s.2.1.support) h
    change (shatterFaceExponent ι S.1).1.support = (shatterFaceExponent ι T.1).1.support at hh
    simpa only [shatterFaceExponent_support] using hh
  let image := Finset.univ.image emb
  have hi : image.card = faces.card := by
    rw [Finset.card_image_of_injective _ hemb,Finset.card_univ,Fintype.card_coe]
  calc
    faces.card = ∑ _s ∈ image, 1 := by simp [hi]
    _ ≤ ∑ s ∈ image, finrank F (LinearMap.range (supportComposite C f source d pre s.2.1.support)) := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hs
      change 1 ≤ finrank F (LinearMap.range (supportComposite C f source d pre
        (shatterFaceExponent ι S.1).1.support))
      rw [shatterFaceExponent_support]
      exact hpositive S.1 S.2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

omit [DecidableEq ι] [Fintype ι] [CharP F 2] in
/-- A coherent tower of maps to the bottom chain complex computes
the same support cohomology composite. This applies to the direct
inclusion-induced maps in the nested singular-chain diagram. -/
theorem supportComposite_eq_of_tower (S : Finset ι)
    (g : ∀ n, (C n).supportComplex S ⟶ (C 0).supportComplex S)
    (h₀ : g 0 = 𝟙 _) (hcomp : ∀ n, g (n+1) = (f n).supportMap S ≫ g n) :
    supportComposite C f source d pre S =
      (homologyMap (pre.supportMap S ≫ g d) 0).hom := by
  have h (n : ℕ) : shatterPersistentComposite
      (V := fun j => ↥(((C j).supportComplex S).homology 0))
      (supportStage C f S) LinearMap.id n = (homologyMap (g n) 0).hom := by
    induction n with
    | zero =>
      rw [h₀,homologyMap_id]
      rfl
    | succ n ih =>
      change (shatterPersistentComposite (V := fun j => ↥(((C j).supportComplex S).homology 0))
        (supportStage C f S) LinearMap.id n).comp (supportStage C f S n) = _
      rw [ih,hcomp,homologyMap_comp]
      rfl
  unfold supportComposite
  rw [h,homologyMap_comp]
  rfl

/-- The count bound, combining the positive squarefree support ranks
with the rank transfer on Koszul spectral sequences. -/
theorem shatter_actual_faces_bound
    (C : ℕ → ShatterRestrictionCochains.{w,v,w} ι F)
    (f : ∀ j, Hom (C (j+1)) (C j)) (source : ShatterRestrictionCochains.{w,v,w} ι F)
    (b : J → ι → F) (d : ℕ) (pre : Hom source (C d))
    (faces : Finset (Finset ι)) (hcard : ∀ S ∈ faces, S.card=d+1)
    (hpositive : ∀ S ∈ faces, 1 ≤ finrank F (LinearMap.range (supportComposite C f source d pre S)))
    (hfinite : ∀ a S q, Module.Finite F (((C a).supportComplex S).homology q))
    (hsource : ∀ S q, Module.Finite F ((source.supportComplex S).homology q))
    (hzero : Subsingleton (((source.koszulSpectralOne b (d+1)).page (shatterPageNumber 1 d)
      (shatterPageNumber_ge _ _)).X (0,0)))
    (B : ℕ) (hB : ∀ j < d, ∀ S : Finset ι, S.card+j ≤ d →
      finrank F (LinearMap.range (homologyMap ((f j).supportMap S) (j : ℤ)).hom) ≤ B) :
    faces.card ≤ ∑ j ∈ Finset.range d, (Fintype.card J).choose (j+1) * B * (Fintype.card ι)^(d-j) :=
  (card_faces_le_firstPageComposite_rank C f source b (d+1) d pre faces hcard hpositive
    (fun S => hsource S 0)).trans
    (firstPageComposite_rank_count_le C f source b d pre hfinite hzero B hB)

end TopComb.AlgebraicHelly.ShatterRestrictionCochains
