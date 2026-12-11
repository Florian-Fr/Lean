module

public import TopComb.Homotopy.ComplexStiefel
public import TopComb.Cohomology.Grassmann.Defs
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Basic
public import TauCeti.Analysis.Matrix.UnitaryGroup.Connected

public section

/-!
# Frames of the tautological bundle on complex Grassmannians

The orthonormal frame bundle of the tautological bundle on a finite
complex Grassmannian is the complex Stiefel manifold.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GrassmannFrames.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory Bundle TauCeti TauCeti.finiteGrassmannian
open scoped InnerProductSpace

abbrev GrassFrameBundle (r n : ℕ) := OrthonormalFrameBundle ℂ (Fin r → ℂ)
  (Tautological ℂ r n) (EuclideanSpace ℂ (Fin r))

private theorem continuous_ambient_vector (r n : ℕ) :
    Continuous (fun v : TotalSpace (Fin r → ℂ) (Tautological ℂ r n) =>
      (v.2 : EuclideanSpace ℂ (Fin n))) :=
  continuous_snd.comp (isEmbedding_totalSpace_range (Fin r → ℂ)
    (fun V : CGr r n => V.toEuclidean.starProjection)).continuous

instance grassFiberNorm (r n : ℕ) : ContinuousFiberNorm (Fin r → ℂ) (Tautological ℂ r n) :=
  ⟨(continuous_ambient_vector r n).norm⟩

/-- Forget the base plane of a tautological frame and read its columns in the ambient space. -/
def ambientFrame {r n : ℕ} (p : GrassFrameBundle r n) : finiteOrthonormalFrame ℂ r n :=
  ⟨fun i => WithLp.ofLp (p.frame (EuclideanSpace.single i 1)).val, by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℂ (p.frame (EuclideanSpace.single i 1)) (p.frame (EuclideanSpace.single j 1)) = _
    rw [p.frame.inner_map_map]
    exact orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single i j⟩

private theorem ambientFrame_span {r n : ℕ} (p : GrassFrameBundle r n) :
    frameSpan (ambientFrame p).toFullRankFrame = p.proj := by
  apply Subtype.ext
  apply Submodule.eq_of_le_of_finrank_le
  · rw [coe_frameSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe]
    simpa only [finiteOrthonormalFrame.coe_toFullRankFrame, ambientFrame, tautologicalEquiv_apply] using
      ((tautologicalEquiv ℂ r n p.proj) (p.frame (EuclideanSpace.single i 1))).property
  · rw [(frameSpan _).property, p.proj.property]

private theorem continuous_ambientFrame (r n : ℕ) : Continuous (ambientFrame (r := r) (n := n)) :=
  (continuous_pi fun i => (PiLp.continuous_ofLp 2 _).comp ((continuous_ambient_vector r n).comp
    (OrthonormalFrameBundle.continuous_totalSpaceMk_frame (EuclideanSpace.single i 1)))).subtype_mk _

private theorem ambientFrame_bijective (r n : ℕ) : Function.Bijective (ambientFrame (r := r) (n := n)) := by
  constructor
  · rintro ⟨V, u⟩ ⟨W, v⟩ h
    have base := (ambientFrame_span ⟨V, u⟩).symm.trans
      ((congrArg (fun f : finiteOrthonormalFrame ℂ r n => frameSpan f.toFullRankFrame) h).trans
        (ambientFrame_span ⟨W, v⟩))
    change V = W at base
    subst W
    apply OrthonormalFrameBundle.mk_eq_mk_iff.mpr
    apply LinearIsometryEquiv.ext
    have same : u.toLinearEquiv.toLinearMap = v.toLinearEquiv.toLinearMap := by
      apply (EuclideanSpace.basisFun (Fin r) ℂ).toBasis.ext
      intro i
      apply Subtype.ext
      apply (WithLp.equiv 2 _).injective
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact congrFun (congrArg Subtype.val h) i
    exact LinearMap.congr_fun same
  · intro f
    let b := frameBasis f.toFullRankFrame rfl
    have hon : Orthonormal ℂ b := by
      rw [orthonormal_iff_ite]
      intro i j
      change inner ℂ (b i : EuclideanSpace ℂ (Fin n)) (b j : EuclideanSpace ℂ (Fin n)) = _
      simpa only [b, coe_frameBasis_apply, finiteOrthonormalFrame.coe_toFullRankFrame] using
        orthonormal_iff_ite.mp f.property i j
    let s := b.toOrthonormalBasis hon
    refine ⟨⟨_, s.repr.symm⟩, Subtype.ext (funext fun i => ?_)⟩
    change WithLp.ofLp ((s.repr.symm (EuclideanSpace.single i 1)).val) = f.val i
    rw [s.repr_symm_single]
    simp only [s, Module.Basis.coe_toOrthonormalBasis, b, coe_frameBasis_apply, finiteOrthonormalFrame.coe_toFullRankFrame]

/-- The tautological frame bundle is the finite complex Stiefel manifold. -/
def grassmannFrameHomeomorph (r n : ℕ) : GrassFrameBundle r n ≃ₜ finiteOrthonormalFrame ℂ r n := by
  have hp : IsProperMap (OrthonormalFrameBundle.proj : GrassFrameBundle r n → CGr r n) :=
    OrthonormalFrameBundle.isProperMap_proj
  have : CompactSpace (GrassFrameBundle r n) := isCompact_univ_iff.mp
    (by simpa only [Set.preimage_univ] using hp.isCompact_preimage isCompact_univ)
  exact (continuous_ambientFrame r n).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (ambientFrame_bijective r n))

/-- The columns of a tautological frame span its base plane. -/
theorem grassmannFrameHomeomorph_span {r n : ℕ} (p : GrassFrameBundle r n) :
    frameSpan ((grassmannFrameHomeomorph r n) p).toFullRankFrame = p.proj :=
  ambientFrame_span p

/-- Projection of the tautological orthonormal frame bundle is a Serre fibration. -/
theorem grassmann_frame_serre (r n : ℕ) :
    TauCeti.TopCat.serreFibrations (_root_.TopCat.ofHom ⟨OrthonormalFrameBundle.proj, OrthonormalFrameBundle.continuous_proj⟩ :
      _root_.TopCat.of (GrassFrameBundle r n) ⟶ _root_.TopCat.of (CGr r n)) := by
  apply TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization
    (F := unitary (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)))
  intro b
  obtain ⟨t, hb, _⟩ := OrthonormalFrameBundle.exists_trivialization (𝕜 := ℂ) (V := EuclideanSpace ℂ (Fin r))
    (F := Fin r → ℂ) (E := Tautological ℂ r n) (by simp) b
  exact ⟨t, hb⟩

end TopComb.Geometry
