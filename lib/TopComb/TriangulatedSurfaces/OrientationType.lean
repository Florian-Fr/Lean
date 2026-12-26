module

public import TopComb.TriangulatedSurfaces.Classification
public import TopComb.TriangulatedSurfaces.Orientation
public import TopComb.AlgebraicShifting.BjornerKalai
public import TopComb.ManifoldFaceNumbers.Manifolds
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# Orientability and the normal form

* `TopComb.TriangulatedSurfaces.finrank_cycles_two`: for a connected finite complex of dimension at
  most two, the rank of the group of cycles of degree two is `χ - 1` plus the rank of the first
  homology group.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isOrientable_iff_surfaceType`: a connected
  triangulated closed surface has a coherent orientation if and only if its normal form is
  orientable.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.nonempty_homeomorph_iff`: **the classification
  by invariants**: the polyhedra of two connected triangulated closed surfaces are homeomorphic if
  and only if the surfaces have the same Euler characteristic and are both orientable or both
  nonorientable.

## References

* J. Gallier, D. Xu, *A Guide to the Classification Theorem for Compact Surfaces*, Springer, 2013.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.SetChain TauCeti Module
  CategoryTheory AlgebraicTopology

namespace TopComb.TriangulatedSurfaces

/-! ### Ranks -/

section Rank

variable {ι : Type*}

private theorem finrank_map_add_finrank_inf {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (U : Submodule ℤ V) [Module.Finite ℤ U] (f : V →ₗ[ℤ] W) :
    finrank ℤ (U.map f) + finrank ℤ (U ⊓ LinearMap.ker f : Submodule ℤ V) = finrank ℤ U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h

private theorem finrank_supported_int (T : Set (Finset ι)) :
    finrank ℤ (Finsupp.supported ℤ ℤ T) = T.ncard :=
  (finrank_eq_nat_card_basis ⟨Finsupp.supportedEquivFinsupp T⟩).trans (Nat.card_coe_set_eq T)

variable [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}

/-- The rank of the group of cycles of degree two of a connected complex of dimension two. -/
theorem finrank_cycles_two (hfin : K.faces.Finite) (hc : IsConnectedComplex K)
    (hdim : ∀ σ ∈ K, σ.card ≤ 3) :
    (finrank ℤ (cycles ℤ (augFaces K) 2) : ℤ) =
      K.eulerChar - 1 + finrank ℤ (RedHom ℤ (augFaces K) 1) := by
  have hfaces : ∀ j, (faces (augFaces K) j).Finite := fun j =>
    (hfin.union (Set.finite_singleton ∅)).subset fun σ hσ => hσ.1.symm
  have hfinite : ∀ j, Module.Finite ℤ (Finsupp.supported ℤ ℤ (faces (augFaces K) j)) := fun j => by
    have := (hfaces j).to_subtype
    exact Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  have key : ∀ j, finrank ℤ ((Finsupp.supported ℤ ℤ (faces (augFaces K) j)).map (bd ℤ)) +
      finrank ℤ (Finsupp.supported ℤ ℤ (faces (augFaces K) j) ⊓ LinearMap.ker (bd ℤ) :
        Submodule ℤ (Finset ι →₀ ℤ)) = (faces (augFaces K) j).ncard := fun j => by
    have := hfinite j
    rw [finrank_map_add_finrank_inf, finrank_supported_int]
  obtain ⟨⟨x, hx⟩, hconn⟩ := hc
  have hacyc : IsAcyclicBelow ℤ K 2 :=
    isAcyclicBelow_two_of_reflTransGen hx fun v hv => hconn x v hx hv
  have hac : ∀ j < 2, (Finsupp.supported ℤ ℤ (faces (augFaces K) (j + 1))).map (bd ℤ) =
      Finsupp.supported ℤ ℤ (faces (augFaces K) j) ⊓ LinearMap.ker (bd ℤ) := by
    intro j hj
    apply le_antisymm
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨supp_bd ℤ augFaces_down hc, bd_bd ℤ c⟩
    · rintro z ⟨hz, hbz⟩
      obtain ⟨y, hy, rfl⟩ := isAcyclicBelow_iff.1 hacyc j hj z hz hbz
      exact ⟨y, hy, rfl⟩
  have h0 : (Finsupp.supported ℤ ℤ (faces (augFaces K) 0)).map (bd ℤ) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨c, hc, rfl⟩
    have h1 : c = Finsupp.single ∅ (c ∅) := by
      ext σ
      by_cases h2 : σ = ∅
      · rw [h2, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne h2]
        by_contra h3
        exact h2 (Finset.card_eq_zero.1 ((supp_iff ℤ).1 hc σ h3).2)
    rw [h1, bd_single, bdFace]
    simp
  have hH : finrank ℤ (RedHom ℤ (augFaces K) 1) + finrank ℤ (boundaries ℤ (augFaces K) 1) =
      finrank ℤ (cycles ℤ (augFaces K) 1) := by
    have : Module.Finite ℤ (cycles ℤ (augFaces K) 1) := by
      have := hfinite 2
      exact Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective _)
    rw [← finrank_map_add_finrank_inf (cycles ℤ (augFaces K) 1) (boundaries ℤ (augFaces K) 1).mkQ,
      Submodule.ker_mkQ, inf_eq_right.2]
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨supp_bd ℤ augFaces_down hc, bd_bd ℤ c⟩
  have e0 := key 0
  have e1 := key 1
  have e2 := key 2
  have e3 := key 3
  rw [h0, finrank_bot] at e0
  rw [hac 0 (by omega)] at e1
  rw [hac 1 (by omega)] at e2
  have n0 : (faces (augFaces K) 0).ncard = 1 := by
    rw [Set.ncard_eq_one]
    refine ⟨∅, Set.ext fun σ => ⟨fun h => Finset.card_eq_zero.1 h.2, ?_⟩⟩
    rintro rfl
    exact ⟨empty_mem_augFaces, rfl⟩
  rw [n0] at e0
  rw [← AlgebraicShifting.faceCount_eq_ncard_faces] at e1 e2 e3
  have hchi : K.eulerChar = K.faceCount 0 - K.faceCount 1 + K.faceCount 2 := by
    rw [eulerChar_eq_sum_faceCount hfin (d := 3) hdim]
    simp [Finset.sum_range_succ]
    ring
  replace hH : finrank ℤ (RedHom ℤ (augFaces K) 1) +
      finrank ℤ ((Finsupp.supported ℤ ℤ (faces (augFaces K) 3)).map (bd ℤ)) =
        finrank ℤ (Finsupp.supported ℤ ℤ (faces (augFaces K) 2) ⊓ LinearMap.ker (bd ℤ) :
          Submodule ℤ (Finset ι →₀ ℤ)) := hH
  change ((finrank ℤ (Finsupp.supported ℤ ℤ (faces (augFaces K) 3) ⊓ LinearMap.ker (bd ℤ) :
    Submodule ℤ (Finset ι →₀ ℤ)) : ℕ) : ℤ) = _
  rw [hchi]
  simp only [zero_add] at e0 e1 e2 e3
  omega

end Rank

/-! ### The first homology group -/

section FirstHomology

variable {ι : Type} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}

/-- The rank of the first homology group of a complex in terms of the fundamental group of its
polyhedron. -/
theorem finrank_redHom_one {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (e : Nerve.Poly K ≃ₜ X) (x : X) {G H : Type} [Group G] [AddCommGroup H]
    (f : FundamentalGroup X x ≃* G) (f' : Group.Abelianization G ≃* Multiplicative H) :
    finrank ℤ (RedHom ℤ (augFaces K) 1) = finrank ℤ H := by
  obtain ⟨f₁⟩ := GraphComplexes.nonempty_redHom_equiv_of_image ℤ (S := cxFaces (PreCx.toCx K))
    (T := augFaces K) (f := Subtype.val) Subtype.val_injective 
    (PolyhedralProducts.mem_augFaces_iff_exists_toCx K) 1
  let e₂ : (PreCx.toCx K).Realization ≃ₜ X :=
    (PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K)).trans e
  let f₂ := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of (PreCx.toCx K).Realization)
      (Y := TopCat.of X) e₂)).toLinearEquiv
  let f₃ := (redHomSingularLinearEquiv (PreCx.toCx K) ℤ 0).trans f₂
  let f₄ : Additive (Group.Abelianization (FundamentalGroup X x)) ≃+ H :=
    AddEquiv.toMultiplicativeRight.symm (f.abelianizationCongr.trans f')
  let f₅ := (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of X) x).symm.trans f₄
  exact f₁.symm.finrank_eq.trans (f₃.finrank_eq.trans f₅.toIntLinearEquiv.finrank_eq)

end FirstHomology

namespace IsTriangulatedSurface

variable {ι : Type}

section Linear

variable [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} (h : IsTriangulatedSurface K)

include h

private theorem isOrientable_iff_finrank (hc : IsConnectedComplex K) :
    IsOrientable K ↔ finrank ℤ (cycles ℤ (augFaces K) 2) ≠ 0 := by
  rw [h.isOrientable_iff_exists_cycle hc]
  have : Module.Finite ℤ (cycles ℤ (augFaces K) 2) := by
    have hf : (faces (augFaces K) 3).Finite :=
      (h.finite.union (Set.finite_singleton ∅)).subset fun σ hσ => hσ.1.symm
    have := hf.to_subtype
    have : Module.Finite ℤ (Finsupp.supported ℤ ℤ (faces (augFaces K) 3)) :=
      Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
    exact Module.Finite.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective _)
  rw [Ne, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  push Not
  rfl

private theorem isOrientable_iff_linear (hc : IsConnectedComplex K) {t : SurfaceType}
    (e : Nerve.Poly K ≃ₜ WordSpace t.word) : IsOrientable K ↔ t.IsOrientable := by
  rw [h.isOrientable_iff_finrank hc]
  have h1 := finrank_cycles_two h.finite hc fun σ hσ => h.card_le hσ
  rw [← h.eulerChar_surfaceType e] at h1
  obtain ⟨p⟩ : Nonempty (WordSpace t.word) := inferInstance
  cases t with
  | orientable g =>
    obtain ⟨f⟩ := nonempty_fundamentalGroup_orientable g p
    rw [finrank_redHom_one e p f (SurfaceGroup.Orientable.closedAbelianizationEquiv g),
      finrank_pi, Fintype.card_sum, Fintype.card_fin, SurfaceType.eulerChar] at h1
    refine iff_of_true (fun h2 => ?_) trivial
    rw [h2] at h1
    omega
  | nonorientable k =>
    obtain ⟨f⟩ := nonempty_fundamentalGroup_nonorientable k p
    have h3 : finrank ℤ ((Fin k → ℤ) × ZMod 2) = k := by
      have h4 := (LinearMap.fst ℤ (Fin k → ℤ) (ZMod 2)).finrank_range_add_finrank_ker
      have h5 : finrank ℤ (LinearMap.ker (LinearMap.fst ℤ (Fin k → ℤ) (ZMod 2))) = 0 := by
        rw [Module.finrank_eq_zero_iff_isTorsion]
        intro x
        refine ⟨⟨2, by simp⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
        · have : x.1.1 = 0 := x.2
          simp [Submonoid.smul_def, this]
        · change (2 : ℤ) • x.1.2 = 0
          rw [two_zsmul]
          exact CharTwo.add_self_eq_zero _
      rw [LinearMap.range_eq_top.2 LinearMap.fst_surjective, finrank_top, h5, finrank_pi,
        Fintype.card_fin] at h4
      omega
    rw [finrank_redHom_one e p f (SurfaceGroup.Nonorientable.closedAbelianizationEquiv k),
      h3, SurfaceType.eulerChar] at h1
    refine iff_of_false (fun h2 => h2 ?_) id
    omega

end Linear

variable [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} (h : IsTriangulatedSurface K)

include h

/-- **Orientability of a triangulated surface and of its normal form.** A connected triangulated
closed surface has a coherent orientation if and only if its normal form is orientable. -/
theorem isOrientable_iff_surfaceType (hc : IsConnectedComplex K) {t : SurfaceType}
    (e : Nerve.Poly K ≃ₜ WordSpace t.word) : IsOrientable K ↔ t.IsOrientable := by
  let o : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› o.toDecidableEq
  exact h.isOrientable_iff_linear hc e

/-- **The classification of triangulated closed surfaces by invariants.** The polyhedra of two
connected triangulated closed surfaces are homeomorphic if and only if the surfaces have the same
Euler characteristic and are both orientable or both nonorientable. -/
theorem nonempty_homeomorph_iff (hc : IsConnectedComplex K) {κ : Type} [DecidableEq κ]
    {L : PreAbstractSimplicialComplex κ} (hL : IsTriangulatedSurface L)
    (hcL : IsConnectedComplex L) : Nonempty (Nerve.Poly K ≃ₜ Nerve.Poly L) ↔
      K.eulerChar = L.eulerChar ∧ (IsOrientable K ↔ IsOrientable L) := by
  obtain ⟨s, ⟨e⟩, -⟩ := h.existsUnique_surfaceType hc
  obtain ⟨t, ⟨e'⟩, -⟩ := hL.existsUnique_surfaceType hcL
  rw [← h.eulerChar_surfaceType e, ← hL.eulerChar_surfaceType e',
    h.isOrientable_iff_surfaceType hc e, hL.isOrientable_iff_surfaceType hcL e']
  constructor
  · rintro ⟨f⟩
    obtain rfl := SurfaceType.eq_of_homeomorph ((e.symm.trans f).trans e')
    exact ⟨rfl, Iff.rfl⟩
  · rintro ⟨h1, h2⟩
    obtain rfl := SurfaceType.ext_of_eulerChar h2 h1
    exact ⟨e.trans e'.symm⟩

/-- The Euler characteristic of a connected orientable triangulated closed surface is even. -/
theorem even_eulerChar (hc : IsConnectedComplex K) (ho : IsOrientable K) : Even K.eulerChar := by
  obtain ⟨t, ⟨e⟩, -⟩ := h.existsUnique_surfaceType hc
  rw [h.isOrientable_iff_surfaceType hc e] at ho
  rw [← h.eulerChar_surfaceType e]
  cases t with
  | orientable g => exact ⟨1 - g, by rw [SurfaceType.eulerChar]; ring⟩
  | nonorientable k => exact ho.elim

end IsTriangulatedSurface

end TopComb.TriangulatedSurfaces
