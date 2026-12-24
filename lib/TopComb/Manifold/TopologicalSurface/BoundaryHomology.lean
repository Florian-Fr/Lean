module

public import TopComb.Algebra.ExteriorIntegral
public import TopComb.Cech.TorsorHomology
public import TopComb.Manifold.OpenSubset
public import TopComb.Manifold.TopologicalSurface.HalfPlane
public import TopComb.TransformationGroups.ComplementaryDimensionSectionAcyclic
public import TopComb.TransformationGroups.KnotSpaceBoundary
public import TopComb.TransformationGroups.KnotSpaceSimplyConnected
public import Mathlib.LinearAlgebra.FreeModule.ModN

@[expose] public section

/-!
# The first homology of a compact surface with nonempty boundary

* `TopComb.Surface.free_HOneInt_of_manifoldBoundary_nonempty`: the first homology group `H₁(X; ℤ)`
  of a compact connected surface `X` with nonempty boundary, orientable or not, is a free abelian
  group of finite rank, and its rank is the dimension of `H₁(X; ℤ₂)`.

The surface is a retract of the complement of a point in its double, so that its second homology
vanishes for all coefficients.
-/

noncomputable section

open Set Topology CategoryTheory CategoryTheory.Limits TauCeti AlgebraicTopology

namespace TopComb

/-- The quotient of a free abelian group `H` of rank `r` by `2H` has `2 ^ r` elements. -/
theorem natCard_quotient_two {H : Type*} [AddCommGroup H] [inst : Module ℤ H] [Module.Finite ℤ H]
    [Module.Free ℤ H] : Nat.card (H ⧸ LinearMap.range (LinearMap.lsmul ℤ H 2)) =
      2 ^ Module.finrank ℤ H := by
  obtain rfl : inst = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  exact ModN.natCard_eq (G := H) (n := 2)

/-- **The Bockstein sequence**: if `H_{n+1}(X; ℤ_p) = 0`, then `H_n(X; ℤ)` has no `p`-torsion. -/
theorem eq_zero_of_smul_eq_zero_of_isZero (X : TopCat.{0}) {n p : ℕ} [Fact p.Prime]
    (hz : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} (ZMod p)))).obj X))
    {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X}
    (hx : p • x = 0) : x = 0 := by
  let e := (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app X).toLinearEquiv
  have hS := zmodCoefficientSequence_shortExact.{0} p
  have hex := X.singularHomology_exact_coefficient₁ hS (n + 1) n
  have hmono := hex.mono_g (hz.eq_of_src _ _)
  refine e.symm.injective ((ModuleCat.mono_iff_injective _).1 hmono ?_)
  rw [map_zero, map_zero]
  have := X.singularHomologyFunctor_map_zmodCoefficientSequence_f_app p n
  change (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
    (zmodCoefficientSequence.{0} p).f).app X).hom (e.symm x) = 0
  rw [this, LinearMap.lsmul_apply]
  refine (int_smul_eq_zsmul _ _ _).trans ((natCast_zsmul _ p).trans ?_)
  rw [← map_nsmul, hx, map_zero]

/-- If `H₁(X; ℤ)` is free, then its rank is the dimension of `H₁(X; ℤ₂)`. -/
theorem finrank_HOneInt_eq (X : Type) [TopologicalSpace X] [Module.Free ℤ (Cech.HOneInt X)]
    [Module.Finite ℤ (Cech.HOneInt X)] :
    Module.finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of X)) =
        Module.finrank ℤ (Cech.HOneInt X) := by
  let e := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app (TopCat.of X)).toLinearEquiv
  have : Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) := Module.Free.of_equiv e.symm
  have : Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) := Module.Finite.equiv e.symm
  have e2 := (TopCat.of X).singularHomologyOneModTwoAddEquiv
  have e3 := (TopCat.singularHomologyModTwoIso (TopCat.of X) 1).toLinearEquiv
  have e4 := (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).mapIso
    (ULift.moduleEquiv : ULift.{0} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).toModuleIso).app
      (TopCat.of X)).toLinearEquiv
  let e5 := (e2.toEquiv.trans e3.toEquiv).trans e4.toEquiv
  have h1 := natCard_quotient_two (H := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))
  have h2 := Nat.finite_of_card_ne_zero (h1.trans_ne (pow_ne_zero _ two_ne_zero))
  have h3 := Finite.of_equiv _ e5
  rw [Nat.card_congr e5, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    e.finrank_eq] at h1
  exact Nat.pow_right_injective le_rfl h1

namespace Surface

/-- **The first homology of a compact connected surface with nonempty boundary** is free of finite
rank, and its rank is the dimension of `H₁(X; ℤ₂)`. The surface may be nonorientable. -/
theorem free_HOneInt_of_manifoldBoundary_nonempty {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X] (h : IsManifoldWithBoundaryOfDim X 1)
    (hb : (manifoldBoundary X 1).Nonempty) :
    Module.Free ℤ (Cech.HOneInt X) ∧ Module.Finite ℤ (Cech.HOneInt X) ∧
      Module.finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of X)) =
          Module.finrank ℤ (Cech.HOneInt X) := by
  have hBc := isClosed_manifoldBoundary h
  set B : Set X := manifoldBoundary X 1 with hBdef
  obtain ⟨x, hx⟩ := hb
  -- the double
  have : T2Space (DoubleAlong B) := DoubleAlong.t2Space B hBc
  have : ConnectedSpace (DoubleAlong B) := by
    refine connectedSpace_iff_univ.2 ?_
    have h1 := (isConnected_range (DoubleAlong.inl B).continuous).union
      (⟨DoubleAlong.inl B x, ⟨x, rfl⟩, x, (DoubleAlong.inl_coe_eq_inr B ⟨x, hx⟩).symm⟩ :
        (range (DoubleAlong.inl B) ∩ range (DoubleAlong.inr B)).Nonempty)
      (isConnected_range (DoubleAlong.inr B).continuous)
    rwa [eq_univ_of_forall (s := range (DoubleAlong.inl B) ∪ range (DoubleAlong.inr B)) fun z => by
      obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := DoubleAlong.exists_inl_or_inr B z
      exacts [.inl ⟨x, rfl⟩, .inr ⟨x, rfl⟩]] at h1
  obtain ⟨w1, w2⟩ := isManifoldWithBoundaryOfDim_double h
  have hD := isLocallyEuclidean_of_manifoldBoundary_eq_empty w1 w2
  have hD' := Cech.isLocallyEuclidean_iff.1 hD
  obtain ⟨_⟩ := nonempty_chartedSpace_of_isLocallyEuclidean hD
  have := hD.locallyPathConnectedSpace
  have := semilocallySimplyConnectedSpace_of_isLocallyEuclideanAt fun z => ⟨2, hD' z⟩
  have hfold : ∀ x, DoubleAlong.fold B (DoubleAlong.inl B x) = x := DoubleAlong.fold_inl B
  -- the retract
  have : LocallyPathConnectedSpace X :=
    (IsQuotientMap.of_inverse (DoubleAlong.inl B).continuous (DoubleAlong.fold B).continuous
      hfold).locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SemilocallySimplyConnectedSpace X := ⟨fun x => by
    obtain ⟨U, hU, hUl⟩ := semilocallySimplyConnectedAt_def.1
      (SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt (DoubleAlong.inl B x))
    refine semilocallySimplyConnectedAt_def.2 ⟨DoubleAlong.inl B ⁻¹' U,
      (DoubleAlong.inl B).continuous.continuousAt.preimage_mem_nhds hU, fun γ hγ => ?_⟩
    have h1 := (hUl (γ.map (DoubleAlong.inl B).continuous) ?_).map (DoubleAlong.fold B)
    · have h2 : ∀ {f : X → X} (hf : Continuous f), f = id →
          (γ.map hf).Homotopic ((Path.refl x).map hf) → γ.Homotopic (Path.refl x) := by
        intro f hf hf' h3
        subst hf'
        exact h3
      exact h2 ((DoubleAlong.fold B).comp (DoubleAlong.inl B)).continuous (funext hfold) h1
    · rintro _ ⟨s, rfl⟩
      exact hγ ⟨s, rfl⟩⟩
  have hfin := Cech.fg_HOneInt (X := X)
  -- the second homology vanishes
  obtain ⟨p, hp⟩ : ∃ p, p ∉ B := by
    obtain ⟨k, -, -, k3⟩ := exists_boundaryChart h hx
    exact ⟨k ⟨-Complex.I, by simp⟩, fun h => by simpa using (k3 _).1 h⟩
  let U : TopologicalSpace.Opens (DoubleAlong B) := ⟨{DoubleAlong.inr B p}ᶜ, isOpen_compl_singleton⟩
  let i : C(X, U) := ⟨fun x => ⟨DoubleAlong.inl B x, fun hx =>
    hp (((DoubleAlong.inl_eq_inr_iff B).1 hx).1 ▸ ((DoubleAlong.inl_eq_inr_iff B).1 hx).2)⟩,
    by fun_prop⟩
  let r : C(U, X) := (DoubleAlong.fold B).comp ⟨Subtype.val, continuous_subtype_val⟩
  have hz : ∀ N : ModuleCat.{0} ℤ, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      N).obj (TopCat.of X)) := fun N => by
    have h1 := isZero_singularHomology_opens_of_ne_univ (E := EuclideanSpace ℝ (Fin 2)) N
      (n := 2) (by simp) U (fun hU => by
        have : DoubleAlong.inr B p ∈ (U : Set (DoubleAlong B)) := hU ▸ mem_univ _
        exact this rfl) le_rfl
    have : IsSplitMono (TopCat.ofHom i) := ⟨⟨TopCat.ofHom r, by ext x; exact hfold x⟩⟩
    exact IsZero.of_mono (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj N).map
      (TopCat.ofHom i)) h1
  have hfree : Module.Free ℤ (Cech.HOneInt X) := free_of_forall_prime _ fun p hp x hx =>
    have := Fact.mk hp
    eq_zero_of_smul_eq_zero_of_isZero (TopCat.of X) (hz _) hx
  exact ⟨hfree, hfin, finrank_HOneInt_eq X⟩

end Surface

end TopComb
