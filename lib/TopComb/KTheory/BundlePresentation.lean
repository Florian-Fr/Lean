module

public import TopComb.KTheory.Clutching.Class
public import TauCeti.Topology.VectorBundle.FiniteRank.Complement
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Projection presentations of finite-rank complex bundles

A finite-rank bundle core has a fixed rank, even over a disconnected base. A projection
presentation consists of bundle maps into and out of a trivial bundle whose composites are the
identity and the given projection. Thus its fibres identify with the ranges of that projection.
Every complex finite-rank core over a compact Hausdorff space has such a presentation, by the
complement theorem and Kaplansky's orthogonal projection formula (Atiyah, *K-Theory*, §1.4;
Hatcher, *Vector Bundles and K-Theory*, Chapter 1). This provides the bundle interpretation
of the projection model of complex K-theory.

The definitions of bundle maps and their total-space continuity are those of TauCeti's
`FiniteRankBundleCore`. No connectedness assumption is imposed on the base.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix TauCeti
open TauCeti.FiniteRankBundleCore

namespace TopComb.KTheory

variable {X : Type} [TopologicalSpace X]

namespace BundleBridge

/-- The matrix family of a bundle map between trivial complex bundle cores. -/
def homMatrix {N M : ℕ} (f : trivial ℂ X N ⟶ trivial ℂ X M) :
    C(X, Matrix (Fin M) (Fin N) ℂ) where
  toFun x := LinearMap.toMatrix' (f.fiberMap x).toLinearMap
  continuous_toFun := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hs : Continuous fun x : X =>
        (⟨x, Pi.single j 1⟩ : (trivial ℂ X N).core.TotalSpace) :=
      continuous_trivial_iff.2 ⟨continuous_id, continuous_const⟩
    exact (continuous_apply i).comp ((continuous_fiberMap_trivial f).comp hs)

@[simp]
theorem homMatrix_apply {N M : ℕ} (f : trivial ℂ X N ⟶ trivial ℂ X M) (x : X) :
    homMatrix f x = LinearMap.toMatrix' (f.fiberMap x).toLinearMap := rfl

@[simp]
theorem homMatrix_id (N : ℕ) (x : X) : homMatrix (𝟙 (trivial ℂ X N)) x = 1 := by
  rw [homMatrix_apply, fiberMap_id]
  exact LinearMap.toMatrix'_id

@[simp]
theorem homMatrix_comp {N M L : ℕ} (f : trivial ℂ X N ⟶ trivial ℂ X M)
    (g : trivial ℂ X M ⟶ trivial ℂ X L) (x : X) :
    homMatrix (f ≫ g) x = homMatrix g x * homMatrix f x := by
  simp only [homMatrix_apply, fiberMap_comp]
  exact LinearMap.toMatrix'_comp _ _

/-- A continuous matrix family defines a morphism between trivial bundle cores. -/
def matrixHom {N M : ℕ} (a : C(X, Matrix (Fin M) (Fin N) ℂ)) :
    trivial ℂ X N ⟶ trivial ℂ X M :=
  toTrivial (fun x => (Matrix.toLin' (a x)).toContinuousLinearMap) (by
    refine continuous_pi fun i => ?_
    change Continuous fun p : (trivial ℂ X N).core.TotalSpace =>
      ∑ j, a p.proj i j * p.2 j
    exact continuous_finsetSum _ fun j _ =>
      (((continuous_apply j).comp ((continuous_apply i).comp
        (a.continuous.comp (FiberBundle.continuous_proj _ _)))).mul
        ((continuous_apply j).comp continuous_trivial_snd)))

@[simp]
theorem fiberMap_matrixHom {N M : ℕ} (a : C(X, Matrix (Fin M) (Fin N) ℂ)) (x : X) :
    (matrixHom a).fiberMap x = (Matrix.toLin' (a x)).toContinuousLinearMap :=
  fiberMap_toTrivial _ _ x

@[simp]
theorem homMatrix_matrixHom {N M : ℕ} (a : C(X, Matrix (Fin M) (Fin N) ℂ)) :
    homMatrix (matrixHom a) = a := by
  ext x : 1
  rw [homMatrix_apply, fiberMap_matrixHom]
  exact LinearMap.toMatrix'.apply_symm_apply (a x)

/-- Matrix families determine morphisms between trivial bundle cores. -/
theorem homMatrix_injective {N M : ℕ} :
    Function.Injective (homMatrix (X := X) (N := N) (M := M)) := by
  intro f g h
  apply hom_ext
  intro x
  apply ContinuousLinearMap.coe_injective
  exact LinearMap.toMatrix'.injective
    (congrArg (fun a : C(X, Matrix (Fin M) (Fin N) ℂ) => a x) h)

/-- A bundle presented as a direct summand of a finite trivial bundle. -/
structure SplitPresentation (A : FiniteRankBundleCore ℂ X) (N : ℕ) where
  /-- Inclusion into a trivial bundle. -/
  inclusion : A ⟶ trivial ℂ X N
  /-- Retraction onto the bundle. -/
  retraction : trivial ℂ X N ⟶ A
  /-- Retraction after inclusion is the identity. -/
  inclusion_retraction : inclusion ≫ retraction = 𝟙 A

namespace SplitPresentation

variable {A D : FiniteRankBundleCore ℂ X} {N M : ℕ}

/-- The continuous idempotent matrix family of a split presentation. -/
def idempotent (s : SplitPresentation A N) : IdemFamily X (Fin N) :=
  ⟨homMatrix (s.retraction ≫ s.inclusion), fun x => by
    rw [← homMatrix_comp, Category.assoc, ← Category.assoc s.inclusion,
      s.inclusion_retraction, Category.id_comp]⟩

@[simp]
theorem idempotent_apply (s : SplitPresentation A N) (x : X) :
    s.idempotent x = homMatrix (s.retraction ≫ s.inclusion) x := rfl

/-- Transport a split presentation across an isomorphism of bundle cores. -/
def ofIso (s : SplitPresentation A N) (e : D ≅ A) : SplitPresentation D N where
  inclusion := e.hom ≫ s.inclusion
  retraction := s.retraction ≫ e.inv
  inclusion_retraction := by
    rw [Category.assoc, ← Category.assoc s.inclusion, s.inclusion_retraction,
      Category.id_comp, e.hom_inv_id]

/-- Two presentations of the same bundle give algebraically equivalent idempotent families. -/
theorem equivalent (s : SplitPresentation A N) (t : SplitPresentation A M) :
    s.idempotent.Equivalent t.idempotent := by
  refine ⟨homMatrix (s.retraction ≫ t.inclusion),
    homMatrix (t.retraction ≫ s.inclusion), fun x => ⟨?_, ?_⟩⟩
  · rw [← homMatrix_comp, Category.assoc, ← Category.assoc s.inclusion,
      s.inclusion_retraction, Category.id_comp]
    rfl
  · rw [← homMatrix_comp, Category.assoc, ← Category.assoc t.inclusion,
      t.inclusion_retraction, Category.id_comp]
    rfl

/-- The orthogonal projection with the range of the split idempotent. -/
def projection (s : SplitPresentation A N) : Proj X N :=
  ⟨s.idempotent.kaplansky.toFun, s.idempotent.kaplansky.mul_self,
    s.idempotent.kaplansky_conjTranspose⟩

@[simp]
theorem projection_apply (s : SplitPresentation A N) (x : X) :
    s.projection x = IdemFamily.kapProj (s.idempotent x) := rfl

end SplitPresentation

/-- A projection presentation is a splitting by continuous bundle maps. Its two
identities identify the given bundle with the range bundle of the projection. -/
structure ProjectionPresentation (A : FiniteRankBundleCore ℂ X) {N : ℕ} (P : Proj X N)
    extends SplitPresentation A N where
  /-- Inclusion after retraction is the orthogonal projection. -/
  retraction_inclusion : retraction ≫ inclusion = matrixHom P.toFun

namespace SplitPresentation

variable {A : FiniteRankBundleCore ℂ X} {N : ℕ}

/-- Replacing a split idempotent by its orthogonal range projection preserves the presented
bundle (Atiyah, *K-Theory*, §1.4). -/
def orthogonalPresentation (s : SplitPresentation A N) :
    ProjectionPresentation A s.projection := by
  let e := s.retraction ≫ s.inclusion
  let p := matrixHom s.projection.toFun
  have hep : e ≫ p = e := by
    apply homMatrix_injective
    ext x i j
    rw [homMatrix_comp]
    simp only [p, homMatrix_matrixHom]
    change (s.projection x * s.idempotent x) i j = (s.idempotent x) i j
    rw [projection_apply, IdemFamily.kapProj_mul (s.idempotent.mul_self x)]
  have hpe : p ≫ e = p := by
    apply homMatrix_injective
    ext x i j
    rw [homMatrix_comp]
    simp only [p, homMatrix_matrixHom]
    change (s.idempotent x * s.projection x) i j = (s.projection x) i j
    rw [projection_apply, IdemFamily.mul_kapProj (s.idempotent.mul_self x)]
  have hjp : s.inclusion ≫ p = s.inclusion := by
    have hje : s.inclusion ≫ e = s.inclusion := by
      dsimp [e]
      rw [← Category.assoc, s.inclusion_retraction, Category.id_comp]
    calc
      s.inclusion ≫ p = (s.inclusion ≫ e) ≫ p := by rw [hje]
      _ = s.inclusion ≫ (e ≫ p) := Category.assoc _ _ _
      _ = s.inclusion := by rw [hep, hje]
  exact
    { inclusion := s.inclusion
      retraction := p ≫ s.retraction
      inclusion_retraction := by
        rw [← Category.assoc, hjp, s.inclusion_retraction]
      retraction_inclusion := by
        change (p ≫ s.retraction) ≫ s.inclusion = p
        rw [Category.assoc]
        exact hpe }

end SplitPresentation

/-- Every fixed-rank complex bundle core on a compact Hausdorff space admits a projection
presentation (Atiyah, *K-Theory*, §1.4; Hatcher, *Vector Bundles and K-Theory*, Chapter 1). -/
theorem exists_projectionPresentation [CompactSpace X] [T2Space X]
    (A : FiniteRankBundleCore ℂ X) :
    ∃ (N : ℕ) (P : Proj X N), Nonempty (ProjectionPresentation A P) := by
  obtain ⟨N, D, ⟨e⟩⟩ := exists_biprod_iso_trivial A
  let s : SplitPresentation A N :=
    { inclusion := biprod.inl ≫ e.hom
      retraction := e.inv ≫ biprod.fst
      inclusion_retraction := by simp [Category.assoc] }
  exact ⟨N, s.projection, ⟨s.orthogonalPresentation⟩⟩

end BundleBridge

end TopComb.KTheory
