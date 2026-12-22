module

public import TopComb.GCW.RealizationNaturality
public import TopComb.GCW.RealizationClassification

/-!
# Restriction to the top skeleton for the classification theorem

In degree n, equivariant cellular cohomology injects into the cohomology of the
n-skeleton. Indeed the inclusion of the skeleton is an isomorphism on chains in
degrees through n. Thus two classes in degree n can be compared on that skeleton
even when the complex has higher cells.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology

namespace TopComb.RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D) {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {n : ℕ}

/-- The n-skeleton as a relative complex. -/
abbrev truncated (n : ℕ) := (K.isSubcomplex_skeletonLT (n + 1)).toRelGCWComplex

/-- Inclusion of the n-skeleton. -/
def truncationMap (n : ℕ) : CellularGMap (K.truncated n) K where
  toFun := ⟨inclusion (K.skeletonLT_subset _), continuous_inclusion _⟩
  map_smul _ _ := rfl
  mapsTo_skeletonLT _ _ h := h.2

omit [DiscreteTopology G] [T2Space X] in
theorem truncated_full (n : ℕ) : K.skeletonLT (n + 1) ⊆ (K.truncated n).skeletonLT (n + 1) :=
  fun _ hx ↦ ⟨hx, hx⟩

omit [DiscreteTopology G] [T2Space X] [ContinuousSMul G X] in
theorem truncated_free (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥) (n : ℕ) :
    ∀ x ∈ K.skeletonLT (n + 1), x ∉ D → MulAction.stabilizer G x = ⊥ :=
  fun x hx ↦ hfree x (K.skeletonLT_subset _ hx)

private def invTruncation {j : ℕ} (h : j ≤ n + 1) :
    letI := K.toRelCWComplex
    letI := (K.truncated n).toRelCWComplex
    TauCeti.skeletonObj C j ⟶ TauCeti.skeletonObj (K.skeletonLT (n + 1)) j :=
  letI := K.toRelCWComplex
  letI := (K.truncated n).toRelCWComplex
  TopCat.ofHom ⟨fun x ↦ ⟨x.1, ((K.truncated n).mem_skeletonLT_toRelCWComplex).2
    ⟨K.skeletonLT_mono h ((K.mem_skeletonLT_toRelCWComplex).1 x.2),
      (K.mem_skeletonLT_toRelCWComplex).1 x.2⟩⟩, by fun_prop⟩

/-- Including the top skeleton induces an isomorphism on cellular chains up to
its dimension. -/
theorem isIso_truncationMap {j : ℕ} (h : j ≤ n) :
    IsIso ((cellularChainsMap ℤ (K.truncationMap n)).f j) := by
  let := K.toRelCWComplex
  let := (K.truncated n).toRelCWComplex
  let f := TauCeti.skeletonPairMap (K.skeletonLT (n + 1)) C (K.truncationMap n).isCellular j
  let g : TauCeti.skeletonPair C j ⟶ TauCeti.skeletonPair (K.skeletonLT (n + 1)) j :=
    TopPair.ofHom (K.invTruncation (n := n) (j := j + 1) (by omega))
      (K.invTruncation (n := n) (j := j) (by omega)) rfl
  have e₀ : f ≫ g = 𝟙 _ := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, TauCeti.skeletonPairMap_fst]
    ext x : 1
    change TopPair.Hom.fst g ((TauCeti.skeletonMap _ _ (K.truncationMap n).isCellular (j + 1)).hom.toFun x) = _
    erw [TauCeti.skeletonMap_apply]
    rfl
  have e₁ : g ≫ f = 𝟙 _ := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, TauCeti.skeletonPairMap_fst]
    ext x : 1
    change (TauCeti.skeletonMap _ _ (K.truncationMap n).isCellular (j + 1)).hom.toFun (TopPair.Hom.fst g x) = _
    erw [TauCeti.skeletonMap_apply]
    rfl
  have hi := TopPair.isIso_singularHomologyMap f g
    (by rw [e₀]; exact TopPair.Homotopy.refl _) (by rw [e₁]; exact TopPair.Homotopy.refl _)
    (ModuleCat.of ℤ ℤ) j
  apply (ConcreteCategory.isIso_iff_bijective _).2
  change Function.Bijective (TauCeti.cellularChainGroupMap _ _ (K.truncationMap n).isCellular
    (ModuleCat.of ℤ ℤ) j)
  rw [TauCeti.cellularChainGroupMap_def]
  exact ConcreteCategory.bijective_of_isIso (TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) j)

/-- Restriction to the (n+1)-skeleton is injective in degree n+1. -/
theorem injective_truncationMap (M : Rep ℤ G) (n : ℕ) :
    Function.Injective (cellularCohomologyMap ℤ (K.truncationMap (n + 1)) M (n + 1)) := by
  let L := K.cellularCochains ℤ M
  let L' := (K.truncated (n + 1)).cellularCochains ℤ M
  let f := cellularCochainsMap ℤ (K.truncationMap (n + 1)) M
  let g := cellularChainsMap ℤ (K.truncationMap (n + 1))
  have h₀ : IsIso (g.f n) := K.isIso_truncationMap (Nat.le_succ n)
  have h₁ : IsIso (g.f (n + 1)) := K.isIso_truncationMap (le_refl _)
  intro u v
  obtain ⟨z, rfl⟩ := L.moduleCat_homologyπ_surjective (n + 1) u
  obtain ⟨w, rfl⟩ := L.moduleCat_homologyπ_surjective (n + 1) v
  change HomologicalComplex.homologyMap f (n + 1) _ =
    HomologicalComplex.homologyMap f (n + 1) _ → _
  intro h
  have hn (x : L.cycles (n + 1)) : HomologicalComplex.homologyMap f (n + 1)
      (L.homologyπ (n + 1) x) = L'.homologyπ (n + 1) (HomologicalComplex.cyclesMap f _ x) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f (n + 1)) x
  erw [hn z, hn w, L'.moduleCat_homologyπ_eq_iff
      (CochainComplex.prev_nat_succ n), HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply] at h
  obtain ⟨b, hb⟩ := h
  change ((K.truncated (n + 1)).cellularChains ℤ).X n ⟶ M at b
  change ((K.truncated (n + 1)).cellularChains ℤ).d (n + 1) n ≫ b =
    g.f (n + 1) ≫ L.iCycles (n + 1) z - g.f (n + 1) ≫ L.iCycles (n + 1) w at hb
  refine (L.moduleCat_homologyπ_eq_iff (CochainComplex.prev_nat_succ n) z w).2
    ⟨inv (g.f n) ≫ b, ?_⟩
  change (K.cellularChains ℤ).d (n + 1) n ≫ inv (g.f n) ≫ b =
    (L.iCycles (n + 1) z : (K.cellularChains ℤ).X (n + 1) ⟶ M) - L.iCycles (n + 1) w
  erw [← cancel_epi (g.f (n + 1)), ← Category.assoc, g.comm, Category.assoc,
    IsIso.hom_inv_id_assoc, Preadditive.comp_sub]
  exact hb

end TopComb.RelGCWComplex
