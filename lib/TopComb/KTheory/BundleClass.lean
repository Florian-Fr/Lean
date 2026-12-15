module

public import TopComb.KTheory.BundlePresentation

/-!
# Classes of finite-rank complex bundle cores

The class of a fixed-rank complex bundle core over a compact Hausdorff space is independent of
its projection presentation and invariant under bundle isomorphisms. The class takes values in
`Vect X` and hence in `K X` (Atiyah, *K-Theory*, §§1.4 and 2.1). These classes relate vector
bundles to the projection model of complex K-theory.

`FiniteRankBundleCore` stores one rank on the whole base. The assertions here do not identify
this category with all projection families on a disconnected base, where ranks can vary between
clopen subsets.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix TauCeti
open TauCeti.FiniteRankBundleCore

namespace TopComb.KTheory

variable {X : Type} [TopologicalSpace X]

namespace IdemFamily

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The Murray–von Neumann class of the orthogonal range projection of an idempotent family. -/
def toVect (e : IdemFamily X ι) : Vect X := e.toProj.toVect

theorem toVect_eq_of_mvnEquiv {N : ℕ} (e : IdemFamily X ι) (P : Proj X N)
    (h : MvNEquiv (fun x => e.kaplansky x) P) : e.toVect = P.toVect :=
  Proj.toVect_eq_toVect ((mvnEquiv_toProj e).symm.trans h)

theorem toVect_ofProj {N : ℕ} (P : Proj X N) : (ofProj P).toVect = P.toVect := by
  apply toVect_eq_of_mvnEquiv
  rw [kaplansky_eq_self _ P.conjTranspose_eq]
  exact Proj.mvnEquiv_refl P

theorem toVect_blockDiag (e : IdemFamily X ι) (f : IdemFamily X κ) :
    (e.blockDiag f).toVect = e.toVect + f.toVect := by
  rw [toVect, toVect, toVect, ← Proj.toVect_blockSum]
  apply Proj.toVect_eq_toVect
  refine (mvnEquiv_toProj _).symm.trans ?_
  have h : MvNEquiv (fun x => (e.blockDiag f).kaplansky x)
      (fun x => fromBlocks (e.kaplansky x) 0 0 (f.kaplansky x)) := by
    have h := (mvnEquiv_toProj e).refl.fromBlocks (mvnEquiv_toProj f).refl
    exact h.congr_left fun x => by simp [kapProj_fromBlocks]
  exact h.trans (((mvnEquiv_toProj e).fromBlocks (mvnEquiv_toProj f)).trans
    (Proj.mvnEquiv_fromBlocks _ _))

theorem toVect_zero : (IdemFamily.zero X ι).toVect = 0 := by
  rw [toVect_eq_of_mvnEquiv _ (Proj.zero X (Fintype.card ι)), Proj.toVect_zero]
  have h := Proj.mvnEquiv_ofReindex (X := X) (Fintype.equivFin ι)
    (fun _ => (0 : Matrix ι ι ℂ)) continuous_const (fun _ => by simp) (fun _ => by simp)
  rw [kaplansky_eq_self _ (fun _ => by simp)]
  exact h.congr_right fun x => by simp [Proj.ofReindex_apply]

theorem isAddInvariant_toVect [CompactSpace X] :
    IsAddInvariant (Z := X) (M := Vect X) (fun e => e.toVect) where
  homotopic h := Proj.toVect_eq_toVect (homotopic_toProj h).mvnEquiv
  blockDiag := toVect_blockDiag
  zero := toVect_zero

/-- Algebraically isomorphic continuous idempotent families define the same bundle class
(Atiyah, *K-Theory*, §1.4). -/
theorem Equivalent.toVect_eq [CompactSpace X] {e : IdemFamily X ι} {f : IdemFamily X κ}
    (h : e.Equivalent f) : e.toVect = f.toVect :=
  h.sameClass (Vect X) (fun e => e.toVect) isAddInvariant_toVect

end IdemFamily

namespace BundleBridge

namespace ProjectionPresentation

variable {A D : FiniteRankBundleCore ℂ X} {N M : ℕ} {P : Proj X N} {Q : Proj X M}

theorem idempotent_eq (s : ProjectionPresentation A P) :
    s.toSplitPresentation.idempotent = IdemFamily.ofProj P := by
  apply IdemFamily.ext
  intro x
  simp only [SplitPresentation.idempotent_apply, s.retraction_inclusion]
  exact congrArg (fun a : C(X, Mat N) => a x) (homMatrix_matrixHom P.toFun)

/-- A projection presentation transports across an isomorphism of bundle cores. -/
def ofIso (s : ProjectionPresentation A P) (e : D ≅ A) : ProjectionPresentation D P :=
  { s.toSplitPresentation.ofIso e with
    retraction_inclusion := by
      dsimp [SplitPresentation.ofIso]
      simp only [Category.assoc, e.inv_hom_id_assoc, s.retraction_inclusion] }

/-- The bundle class is independent of the embedding and retraction used to represent it
(Atiyah, *K-Theory*, §1.4). -/
theorem toVect_eq [CompactSpace X] (s : ProjectionPresentation A P)
    (t : ProjectionPresentation A Q) : P.toVect = Q.toVect := by
  have h := s.toSplitPresentation.equivalent t.toSplitPresentation
  rw [s.idempotent_eq, t.idempotent_eq] at h
  simpa only [IdemFamily.toVect_ofProj] using h.toVect_eq

/-- Two projection presentations of the same bundle give the same K-theory class
(Atiyah, *K-Theory*, §2.1). -/
theorem toK_eq [CompactSpace X] (s : ProjectionPresentation A P)
    (t : ProjectionPresentation A Q) : P.toK = Q.toK :=
  congrArg Vect.toK (s.toVect_eq t)

end ProjectionPresentation

variable [CompactSpace X] [T2Space X]

/-- A choice of projection presentation for a fixed-rank complex bundle core. -/
def presentation (A : FiniteRankBundleCore ℂ X) :
    Σ N : ℕ, Σ P : Proj X N, ProjectionPresentation A P :=
  Classical.choice (by
    obtain ⟨N, P, ⟨s⟩⟩ := exists_projectionPresentation A
    exact ⟨⟨N, P, s⟩⟩)

end BundleBridge

/-- The isomorphism class of a fixed-rank complex bundle in the projection semiring.
It is computed by any projection presentation (Atiyah, *K-Theory*, §§1.4 and 2.1). -/
def bundleToVect [CompactSpace X] [T2Space X] (A : FiniteRankBundleCore ℂ X) : Vect X :=
  (BundleBridge.presentation A).2.1.toVect

/-- The K-theory class of a fixed-rank complex bundle core. -/
def bundleToK [CompactSpace X] [T2Space X] (A : FiniteRankBundleCore ℂ X) : K X :=
  Vect.toK (bundleToVect A)

variable [CompactSpace X] [T2Space X]

/-- Any projection presentation computes the bundle's class; thus the class is independent of
the finite trivial bundle and embedding chosen (Atiyah, *K-Theory*, §1.4). -/
theorem bundleToVect_eq {A : FiniteRankBundleCore ℂ X} {N : ℕ} {P : Proj X N}
    (s : BundleBridge.ProjectionPresentation A P) : bundleToVect A = P.toVect :=
  (BundleBridge.presentation A).2.2.toVect_eq s

/-- Any projection presentation computes the bundle's K-theory class
(Atiyah, *K-Theory*, §2.1). -/
theorem bundleToK_eq {A : FiniteRankBundleCore ℂ X} {N : ℕ} {P : Proj X N}
    (s : BundleBridge.ProjectionPresentation A P) : bundleToK A = P.toK :=
  congrArg Vect.toK (bundleToVect_eq s)

/-- Isomorphic complex bundle cores define the same element of `Vect X`
(Atiyah, *K-Theory*, §2.1). -/
theorem bundleToVect_eq_of_iso {A D : FiniteRankBundleCore ℂ X} (e : A ≅ D) :
    bundleToVect A = bundleToVect D :=
  bundleToVect_eq ((BundleBridge.presentation D).2.2.ofIso e)

/-- Isomorphic complex bundle cores define the same K-theory class
(Atiyah, *K-Theory*, §2.1). -/
theorem bundleToK_eq_of_iso {A D : FiniteRankBundleCore ℂ X} (e : A ≅ D) :
    bundleToK A = bundleToK D :=
  congrArg Vect.toK (bundleToVect_eq_of_iso e)

end TopComb.KTheory
