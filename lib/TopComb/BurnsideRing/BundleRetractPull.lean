module

public import TopComb.BurnsideRing.BundleRetractK
public import TopComb.BurnsideRing.CartanContinuousHomotopy

/-!
# Pullback in the local model

The charts on a pullback are obtained by taking inverse images of the chart
domains. The retract pulled back from the target realizes these charts. This
identification gives naturality and compact-source homotopy invariance for
the equivariant K-ring of locally trivial vector bundles.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace TopComb.BurnsideRing

open Averaging

universe u v

variable {G : Type} [Group G]
  {X : Type u} [TopologicalSpace X] [MulAction G X]
  {Y : Type v} [TopologicalSpace Y] [MulAction G Y]
  (f : X →[G] Y) (hf : Continuous f)

namespace BundleAtlas

variable {B : DiscreteBundle ℂ G Y} {ι : Type*} (A : BundleAtlas B ι)

/-- Pull back the open cover and the fibrewise trivializations. -/
def pull : BundleAtlas ((pullBundle ℂ f).obj B) ι where
  rank := A.rank
  domain i := f ⁻¹' A.domain i
  isOpen i := (A.isOpen i).preimage hf
  cover := by
    intro x _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (A.cover (Set.mem_univ (f x)))
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  coord i x := A.coord i (f x)
  frame i x := A.frame i (f x)
  frame_coord i x hx := A.frame_coord i (f x) hx
  coord_frame i x hx := A.coord_frame i (f x) hx
  continuous_action i j g u := by
    refine ((A.continuous_action i j g u).comp hf.continuousOn ?_).congr ?_
    · intro x hx
      refine ⟨hx.1, ?_⟩
      change g • f x ∈ A.domain j
      rw [← map_smul]
      exact hx.2
    · intro x _
      have he := A.coord_map_eq j ((actionMap f).map (step g (ActionCategory.objEquiv G X x)))
        (step g (ActionCategory.objEquiv G Y (f x))) rfl
      exact congrArg (fun t => t.hom.hom (A.frame i (f x) u)) he

theorem realizes_pull {E : ContinuousBundle G Y} {D : BundleAtlas E.family ι}
    (h : D.Realizes E.incl E.proj) :
    (D.pull f hf).Realizes ((ContinuousBundle.pull f hf).obj E).incl
      ((ContinuousBundle.pull f hf).obj E).proj := by
  refine ⟨((ContinuousBundle.pull f hf).obj E).retract, ?_, ?_⟩
  · intro i
    apply MatrixOn.iff_coordinates.mpr
    intro l
    exact (MatrixOn.iff_coordinates.mp (h.incl i) l).comp hf.continuousOn (fun _ hx => hx)
  · intro i
    apply MatrixOn.iff_coordinates.mpr
    intro l
    exact (MatrixOn.iff_coordinates.mp (h.proj i) l).comp hf.continuousOn (fun _ hx => hx)

end BundleAtlas

variable [Fintype G]
  [ContinuousConstSMul G X] [CompactSpace X] [T2Space X]
  [ContinuousConstSMul G Y] [CompactSpace Y] [T2Space Y]

theorem BundleAtlas.kClass_pull {B : DiscreteBundle ℂ G Y} {ι : Type*} (A : BundleAtlas B ι) :
    (A.pull f hf).kClass = pullContinuousK f hf A.kClass := by
  unfold BundleAtlas.kClass
  rw [pullContinuousK_of]
  exact BundleAtlas.kClass_of_realizes (E := (ContinuousBundle.pull f hf).obj A.equivariant)
    (A := A.pull f hf)
    (BundleAtlas.realizes_pull f hf (E := A.equivariant) A.realizes_equivariant)

/-- Pullback of virtual atlas bundles. -/
def pullAtlasK : AtlasK G Y →+* AtlasK G X :=
  (atlasKEquiv G X).symm.toRingHom.comp ((pullContinuousK f hf).comp (atlasKEquiv G Y).toRingHom)

theorem atlasKEquiv_pull (a : AtlasK G Y) :
    atlasKEquiv G X (pullAtlasK f hf a) = pullContinuousK f hf (atlasKEquiv G Y a) :=
  (atlasKEquiv G X).apply_symm_apply _

theorem pullAtlasK_of {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
    [CompactSpace Z] [T2Space Z] (g : X →[G] Z) (hg : Continuous g) (P : AtlasBundle G Z) :
    pullAtlasK g hg (SplitK0.of.{u + 1} P) =
      SplitK0.of.{u + 1} (⟨(pullBundle ℂ g).obj P.family, P.index, P.atlas.pull g hg⟩ :
        AtlasBundle G X) := by
  apply (atlasKEquiv G X).injective
  rw [atlasKEquiv_pull, atlasKEquiv_of, atlasKEquiv_of]
  exact (P.atlas.kClass_pull g hg).symm

theorem pullAtlasK_product (r : repRing ℂ G) :
    pullAtlasK f hf (productAtlasK G Y r) = productAtlasK G X r := by
  apply (atlasKEquiv G X).injective
  rw [atlasKEquiv_pull]
  change pullContinuousK f hf (atlasKEquiv G Y ((atlasKEquiv G Y).symm (productBundleK G Y r))) =
    atlasKEquiv G X ((atlasKEquiv G X).symm (productBundleK G X r))
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, pullContinuousK_productBundleK]

/-- The pullback homomorphism is linear for the Burnside ring action. -/
def pullAtlasKLinear : AtlasK G Y →ₗ[BurnsideRing G] AtlasK G X :=
  { (pullAtlasK f hf).toAddMonoidHom with
    map_smul' := fun r a => by
      rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
      change pullAtlasK f hf (productAtlasK G Y (linearization ℂ G r) * a) =
        productAtlasK G X (linearization ℂ G r) * pullAtlasK f hf a
      rw [map_mul, pullAtlasK_product] }

theorem atlasKCartanEquiv_natural {p : ℕ} [Fact p.Prime]
    (a : LocalizedModule (pSubmonoid G p) (AtlasK G Y)) (i : RegularCartanClass G p) :
    atlasKCartanEquiv G X p (LocalizedModule.map _ (pullAtlasKLinear f hf) a) i =
      LocalizedModule.map _ (pullAtlasKLinear f hf) (atlasKCartanEquiv G Y p a i) :=
  pToCartan_natural _ (pullAtlasKLinear f hf) a i

theorem pullAtlasK_homotopy {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (a : T → X →[G] Y) (ha : Continuous (fun p : T × X => a p.1 p.2)) (s t : T) :
    pullAtlasK (a s) (ContinuousBundle.continuous_slice a ha s) =
      pullAtlasK (a t) (ContinuousBundle.continuous_slice a ha t) := by
  unfold pullAtlasK
  rw [pullContinuousK_homotopy a ha s t]

end TopComb.BurnsideRing
