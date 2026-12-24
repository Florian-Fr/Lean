module

public import TopComb.SerreSecondPage.UniversalCells
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Resolution
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# Equivariant cochains on the simplices of Milnor's `EG`

Let `M` be a representation of a discrete group `G` over a commutative ring `k`. The equivariant
functions from the simplices of Milnor's space `EG` to `M` form the cochain complex
`TopComb.equivariantCochainComplex M` with the alternating sum over the faces as coboundary. It is
the complex of the homomorphisms from the projective resolution `TauCeti.universalGSpaceResolution`
to `M`, so that its cohomology is the cohomology of `G` with coefficients in `M`
(`TopComb.equivariantCohomologyIso`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti AbstractSimplicialComplex

namespace TopComb

attribute [local instance] universalGSpaceVertexOrder

variable {k G : Type} [CommRing k] [Group G] (M : Rep.{0} k G)

/-- **The equivariant cochains**: the functions `f` from the `n`-simplices of `EG` to `M` with
`f (g c) = g f(c)`. -/
def equivariantCochains (n : ℕ) : Submodule k (UniversalCell G n → M) where
  carrier := {f | ∀ (g : G) c, f (g • c) = M.ρ g (f c)}
  add_mem' hf hf' g c := by rw [Pi.add_apply, Pi.add_apply, hf, hf', map_add]
  zero_mem' g c := (map_zero _).symm
  smul_mem' r f hf g c := by rw [Pi.smul_apply, Pi.smul_apply, hf, map_smul]

theorem mem_equivariantCochains_iff {n : ℕ} {f : UniversalCell G n → M} :
    f ∈ equivariantCochains M n ↔ ∀ (g : G) c, f (g • c) = M.ρ g (f c) := Iff.rfl

/-- The alternating sum `c ↦ ∑ (-1)^j f(∂_j c)` for all functions on the simplices. -/
def cellCoboundary (n : ℕ) : (UniversalCell G n → M) →ₗ[k] (UniversalCell G (n + 1) → M) :=
  ∑ j : Fin (n + 2), (-1 : k) ^ (j : ℕ) •
    LinearMap.funLeft k M fun c : UniversalCell G (n + 1) ↦ RealizationCell.face c j

theorem cellCoboundary_apply {n : ℕ} (f : UniversalCell G n → M) (c : UniversalCell G (n + 1)) :
    cellCoboundary M n f c =
      ∑ j : Fin (n + 2), (-1 : k) ^ (j : ℕ) • f (RealizationCell.face c j) := by
  rw [cellCoboundary, LinearMap.sum_apply, Finset.sum_apply]
  rfl

theorem cellCoboundary_mem {n : ℕ} {f : UniversalCell G n → M} (hf : f ∈ equivariantCochains M n) :
    cellCoboundary M n f ∈ equivariantCochains M (n + 1) := fun g c ↦ by
  rw [cellCoboundary_apply, cellCoboundary_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [face_smul_universalGSpace, hf, map_smul]

/-- **The coboundary** `(δ f)(c) = ∑ (-1)^j f(∂_j c)` of the equivariant cochains. -/
def equivariantCoboundary (n : ℕ) : equivariantCochains M n →ₗ[k] equivariantCochains M (n + 1) :=
  (cellCoboundary M n).restrict fun _ ↦ cellCoboundary_mem M

theorem equivariantCoboundary_apply {n : ℕ} (f : equivariantCochains M n)
    (c : UniversalCell G (n + 1)) : (equivariantCoboundary M n f).1 c =
      ∑ j : Fin (n + 2), (-1 : k) ^ (j : ℕ) • f.1 (RealizationCell.face c j) :=
  cellCoboundary_apply M f.1 c

/-- The complex `Hom_G(S_*, M)` for the projective resolution `S_*` by the simplices of `EG`. -/
abbrev resolutionCochains : CochainComplex (ModuleCat k) ℕ :=
  (universalGSpaceResolution k G).complex.linearYonedaObj k M

/-- An equivariant function on the simplices as a homomorphism from the free module on the
simplices. -/
def cochainHom {n : ℕ} (f : equivariantCochains M n) :
    Rep.ofMulAction k G (UniversalCell G n) ⟶ M :=
  Rep.ofHom
    { toLinearMap := (Finsupp.lsum k fun c ↦ LinearMap.toSpanSingleton k M (f.1 c)) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
      isIntertwining' g := by
        ext c
        simp [f.2 g c] }

theorem cochainHom_single {n : ℕ} (f : equivariantCochains M n) (c : UniversalCell G n) (a : k) :
    (cochainHom M f).hom (MonoidAlgebra.single c a) = a • f.1 c := by
  simp [cochainHom]

/-- **Equivariant functions on the simplices** are the homomorphisms from the free module on the
simplices. -/
def homCellEquiv (n : ℕ) : (Rep.ofMulAction k G (UniversalCell G n) ⟶ M) ≃ₗ[k]
    equivariantCochains M n where
  toFun φ := ⟨fun c ↦ φ.hom (MonoidAlgebra.single c 1), fun g c ↦ by
    rw [← Rep.hom_comm_apply]
    exact congrArg φ.hom (Representation.ofMulAction_single g c (1 : k)).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := cochainHom M
  left_inv φ := Rep.hom_ext (Representation.IntertwiningMap.ext (by
    ext c
    exact (cochainHom_single M _ c 1).trans (one_smul k _)))
  right_inv f := Subtype.ext (funext fun c ↦ (cochainHom_single M f c 1).trans (one_smul k _))

theorem homCellEquiv_apply {n : ℕ} (φ : Rep.ofMulAction k G (UniversalCell G n) ⟶ M)
    (c : UniversalCell G n) :
    (homCellEquiv M n φ).1 c = φ.hom (MonoidAlgebra.single c 1) := rfl

theorem homCellEquiv_d {n : ℕ} (φ : Rep.ofMulAction k G (UniversalCell G n) ⟶ M) :
    homCellEquiv M (n + 1) (universalGSpaceBoundary k G n ≫ φ) =
      equivariantCoboundary M n (homCellEquiv M n φ) := by
  refine Subtype.ext (funext fun c ↦ ?_)
  rw [equivariantCoboundary_apply]
  refine (congrArg φ.hom (universalGSpaceBoundary_hom_single k G c 1)).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _

theorem equivariantCoboundary_comp (n : ℕ) :
    equivariantCoboundary M (n + 1) ∘ₗ equivariantCoboundary M n = 0 := by
  refine LinearMap.ext fun f ↦ ?_
  obtain ⟨φ, rfl⟩ := (homCellEquiv M n).surjective f
  have h := (universalGSpaceChainComplex k G).d_comp_d (n + 1 + 1) (n + 1) n
  rw [universalGSpaceChainComplex_d, universalGSpaceChainComplex_d] at h
  change equivariantCoboundary M (n + 1) (equivariantCoboundary M n _) = 0
  rw [← homCellEquiv_d, ← homCellEquiv_d]
  refine (congrArg _ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) h).trans
    zero_comp))).trans (map_zero _)

/-- **The complex of the equivariant cochains** on the simplices of `EG`. -/
def equivariantCochainComplex : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of k (equivariantCochains M n))
    (fun n ↦ ModuleCat.ofHom (equivariantCoboundary M n))
    fun n ↦ ModuleCat.hom_ext (equivariantCoboundary_comp M n)

theorem equivariantCochainComplex_d (n : ℕ) : (equivariantCochainComplex M).d n (n + 1) =
    ModuleCat.ofHom (equivariantCoboundary M n) :=
  CochainComplex.of_d (fun n ↦ ModuleCat.of k (equivariantCochains M n))
    (fun n ↦ ModuleCat.ofHom (equivariantCoboundary M n)) n

/-- The complex of the equivariant cochains is the complex of the homomorphisms from the
resolution by the simplices of `EG`. -/
def resolutionCochainsIso : resolutionCochains M ≅ equivariantCochainComplex M :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (homCellEquiv M n).toModuleIso) fun i j h ↦ by
    obtain rfl : i + 1 = j := h
    rw [equivariantCochainComplex_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
    refine (homCellEquiv_d M φ).symm.trans ?_
    refine congrArg (homCellEquiv M (i + 1)) ?_
    rw [← universalGSpaceChainComplex_d]
    rfl

/-- **The cohomology of the equivariant cochains** on the simplices of `EG` is the cohomology of
the group. -/
def equivariantCohomologyIso (n : ℕ) :
    (equivariantCochainComplex M).homology n ≅ groupCohomology M n :=
  (HomologicalComplex.homologyMapIso (resolutionCochainsIso M) n).symm ≪≫
    (groupCohomologyIso M n (universalGSpaceResolution k G)).symm

end TopComb
