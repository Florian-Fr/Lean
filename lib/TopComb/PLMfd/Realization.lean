module

public import TopComb.PLMfd.PLEquiv
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.PL
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TopComb.PLTop.PolyBasic

@[expose] public section

/-!
# Bridges: abstract complexes, geometric complexes and `Cx N`

* For a finite vertex type `ι`, the coordinate image `realizedCoords A ⊆ ι → ℝ` of TauCeti's
  realization of a precomplex `A` is the set of nonnegative vectors summing to one whose support is
  a face (`TopComb.mem_realizedCoords_iff`). TauCeti's `PLHomeomorphic` between precomplexes on
  finite vertex types gives a `PLEquiv` of these coordinate images
  (`TopComb.PLHomeomorphic.nonempty_plEquiv`).
* A finite geometric complex `K` in `E` is PL homeomorphic, as a subset of `E`, to the coordinate
  image of its abstract complex on its vertex set (`TopComb.Triangulates.plEquivRealizedCoords`).
* 2612.02152's complexes `Cx N` are precomplexes on `Fin (N+1)` (`TopComb.Cx.toPre`), their spaces
  are the coordinate images (`TopComb.Cx.space_eq_realizedCoords`) and compact polyhedra, and the
  project's `IsPLOn K f` is TauCeti's `IsPLOn f K.space` (`TopComb.Cx.isPLOn_iff`).
-/

noncomputable section

open Set Geometry TauCeti PreAbstractSimplicialComplex

namespace TopComb

/-! ### Coordinate images on finite vertex types -/

section Coords

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The support of a coordinate vector, as a finset. -/
theorem support_equivFunOnFinite_symm [DecidableEq ι] (z : ι → ℝ) :
    (Finsupp.equivFunOnFinite.symm z).support = Finset.univ.filter fun i => z i ≠ 0 := by
  ext i
  simp

/-- On a finite vertex type, the coordinate image of a precomplex consists of the nonnegative
vectors summing to one whose support is a face. -/
theorem mem_realizedCoords_iff [DecidableEq ι] {A : PreAbstractSimplicialComplex ι} {z : ι → ℝ} :
    z ∈ realizedCoords A ↔
      (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1 ∧ (Finset.univ.filter fun i => z i ≠ 0) ∈ A := by
  constructor
  · rintro ⟨⟨x, hxA⟩, rfl⟩
    obtain ⟨hnn, hsum, -⟩ := AbstractSimplicialComplex.mem_range_realization_coe_iff.1
      (⟨x, rfl⟩ : (x.1 : ι → ℝ) ∈ range fun y : AbstractSimplicialComplex.Realization
        (⊤ : AbstractSimplicialComplex ι) => (y.1 : ι → ℝ))
    refine ⟨hnn, hsum, ?_⟩
    rw [← support_equivFunOnFinite_symm]
    simpa using hxA
  · rintro ⟨hnn, hsum, hA⟩
    have hz : z ∈ range fun y : AbstractSimplicialComplex.Realization
        (⊤ : AbstractSimplicialComplex ι) => (y.1 : ι → ℝ) := by
      refine AbstractSimplicialComplex.mem_range_realization_coe_iff.2 ⟨hnn, hsum, ?_⟩
      have hne : (Finsupp.equivFunOnFinite.symm z).support.Nonempty := by
        rw [support_equivFunOnFinite_symm]
        exact (A.isRelLowerSet_faces hA).1
      exact hne
    obtain ⟨y, hy⟩ := hz
    refine ⟨⟨y, ?_⟩, hy⟩
    have : y.1 = Finsupp.equivFunOnFinite.symm z := by
      ext i
      simp [← hy]
    rw [this, support_equivFunOnFinite_symm]
    exact hA

/-- TauCeti's PL homeomorphism of precomplexes on finite vertex types gives a `PLEquiv` of their
coordinate images. -/
theorem PLHomeomorphic.nonempty_plEquiv {A : PreAbstractSimplicialComplex ι}
    {B : PreAbstractSimplicialComplex κ} (h : A.PLHomeomorphic B) :
    Nonempty (PLEquiv (realizedCoords A) (realizedCoords B)) := by
  obtain ⟨e, f, g, hf, hg, he, heinv⟩ := plHomeomorphic_iff.1 h
  refine ⟨PLEquiv.ofInverse f g hf hg ?_ ?_ ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨e x, (he x).symm⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨e.symm y, (heinv y).symm⟩
  · rintro _ ⟨x, rfl⟩
    simp only
    rw [he x, heinv (e x), e.symm_apply_apply]
  · rintro _ ⟨y, rfl⟩
    simp only
    rw [heinv y, he (e.symm y), e.apply_symm_apply]

end Coords

/-! ### `Cx N` -/

namespace Cx

open TopComb

variable {N : ℕ}

/-- 2612.02152's complex `K : Cx N` as a precomplex on `Fin (N + 1)`. -/
def toPre (K : Cx N) : PreAbstractSimplicialComplex (Fin (N + 1)) where
  faces := K.faces
  isRelLowerSet_faces := fun σ hσ =>
    ⟨K.nonempty_of_mem σ hσ, fun τ hτσ hτ => K.down_closed σ hσ τ hτσ hτ⟩

@[simp]
theorem mem_toPre {K : Cx N} {σ : Finset (Fin (N + 1))} : σ ∈ toPre K ↔ σ ∈ K.faces :=
  Iff.rfl

/-- The space of `K : Cx N` is the coordinate image of its precomplex. -/
theorem space_eq_realizedCoords (K : Cx N) : K.space = realizedCoords (toPre K) := by
  ext z
  rw [mem_realizedCoords_iff]
  rfl

end Cx

end TopComb
