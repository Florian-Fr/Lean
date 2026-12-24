module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import TauCeti.Algebra.Homology.Kronecker
public import TauCeti.Algebra.Homology.LinearYoneda
public import TopComb.SpectralSequence.Cells

/-!
# Cellular cochains and the homology of a simplicial set

Let `k` be a commutative ring, `M` a `k`-module and `X` a simplicial set.

* `TopComb.cellCochainsIso`: the complex `C*(X; M)` of the functions on the nondegenerate simplices
  is `Hom(N(X), M)` for the normalized chain complex `N(X)` with coefficients in `k`.
* `TopComb.cellCochainsHomologyEquiv`: its cohomology is the cohomology of `X` with coefficients in
  `M`, defined by all simplices.
* `TopComb.cellCochainsHomologyDualEquiv`: over a field, `Hⁿ(C*(X; k))` is the dual space of
  `H_n(X; k)`. Hence they vanish together (`TopComb.subsingleton_cellCochains_homology_iff`) and
  have the same dimension (`TopComb.finrank_cellCochains_homology`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module Opposite Simplicial SSet

universe u

namespace TopComb

section Ring

variable (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] (X : SSet.{u})

/-- The values of a homomorphism from the normalized chains to `M` on the simplices. -/
def cellValues (n : ℕ) :
    ((X.normalizedChainComplex (ModuleCat.of k k)).linearYonedaObj k (ModuleCat.of k M)).X n →ₗ[k]
      cellFunctions k M X ⊥ n where
  toFun φ := ⟨fun σ ↦ (X.ιNormalizedChainComplex (R := ModuleCat.of k k) σ ≫
      (show (X.normalizedChainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k M from φ)) (1 : k),
    fun σ hσ ↦ congrArg (fun u : ModuleCat.of k k ⟶ ModuleCat.of k M ↦ u (1 : k))
      ((congrArg (· ≫ (show (X.normalizedChainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k M
        from φ)) (X.ιNormalizedChainComplex_eq_zero σ hσ)).trans zero_comp),
    fun σ hσ ↦ absurd hσ (Set.notMem_empty σ)⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦
    congrArg (fun u : ModuleCat.of k k ⟶ ModuleCat.of k M ↦ u (1 : k)) (Preadditive.comp_add ..))
  map_smul' _ _ := Subtype.ext (funext fun _ ↦
    congrArg (fun u : ModuleCat.of k k ⟶ ModuleCat.of k M ↦ u (1 : k)) (Linear.comp_smul ..))

variable {k M X} in
theorem cellValues_apply {n : ℕ}
    (φ : (X.normalizedChainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k M) (σ : X _⦋n⦌) :
    (cellValues k M X n φ).1 σ = (X.ιNormalizedChainComplex σ ≫ φ) (1 : k) := rfl

theorem bijective_cellValues (n : ℕ) : Function.Bijective (cellValues k M X n) := by
  constructor
  · intro φ ψ h
    refine X.normalizedChainComplex_hom_ext fun σ _ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact congrFun (congrArg Subtype.val h) σ
  · intro ψ
    let φ : (X.normalizedChainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k M :=
      (X.isColimitCofanNormalizedChainComplex (ModuleCat.of k k) n).desc
        (Cofan.mk _ fun σ ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton k M (ψ.1 σ.1)))
    refine ⟨φ, Subtype.ext (funext fun σ ↦ ?_)⟩
    by_cases hσ : σ ∈ X.degenerate n
    · exact ((cellValues k M X n φ).2.1 σ hσ).trans (ψ.2.1 σ hσ).symm
    · have h : X.ιNormalizedChainComplex σ ≫ φ =
          ModuleCat.ofHom (LinearMap.toSpanSingleton k M (ψ.1 σ)) :=
        (X.isColimitCofanNormalizedChainComplex (ModuleCat.of k k) n).fac _ ⟨⟨σ, hσ⟩⟩
      exact (congrArg (fun u : ModuleCat.of k k ⟶ ModuleCat.of k M ↦ u (1 : k)) h).trans
        (one_smul k (ψ.1 σ))

theorem cellValues_d (n : ℕ)
    (φ : (X.normalizedChainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k M) :
    (cellCochains k M X ⊥).d n (n + 1) (cellValues k M X n φ) =
      cellValues k M X (n + 1) ((X.normalizedChainComplex (ModuleCat.of k k)).d (n + 1) n ≫ φ) := by
  refine Subtype.ext (funext fun σ ↦ ?_)
  refine (cellCochains_d_apply k n (cellValues k M X n φ) σ).trans ?_
  have h : X.ιNormalizedChainComplex σ ≫
      (X.normalizedChainComplex (ModuleCat.of k k)).d (n + 1) n ≫ φ =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (X.ιNormalizedChainComplex (X.δ i σ) ≫ φ) := by
    rw [ιNormalizedChainComplex_d_assoc, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ Preadditive.zsmul_comp ..
  refine Eq.trans ?_
    (congrArg (fun u : ModuleCat.of k k ⟶ ModuleCat.of k M ↦ u (1 : k)) h).symm
  change _ = (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    (X.ιNormalizedChainComplex (X.δ i σ) ≫ φ)).hom (1 : k)
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl

/-- **Cellular cochains as homomorphisms of chains**: the functions on the nondegenerate simplices
with values in `M` form the complex `Hom(N(X), M)`, where `N(X)` is the normalized chain complex
with coefficients in `k`. -/
def cellCochainsIso :
    (X.normalizedChainComplex (ModuleCat.of k k)).linearYonedaObj k (ModuleCat.of k M) ≅
      cellCochains k M X ⊥ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (LinearEquiv.ofBijective _ (bijective_cellValues k M X n)).toModuleIso)
    fun n m h ↦ by
      obtain rfl : n + 1 = m := h
      exact ModuleCat.hom_ext (LinearMap.ext fun φ ↦ cellValues_d k M X n φ)

/-- **Cellular cohomology**: the cohomology of the complex of functions on the nondegenerate
simplices is the cohomology of the complex `Hom(C(X), M)`, where `C(X)` is the chain complex of all
simplices with coefficients in `k`. -/
def cellCochainsHomologyEquiv (n : ℕ) : (cellCochains k M X ⊥).homology n ≃ₗ[k]
    ((X.chainComplex (ModuleCat.of k k)).linearYonedaObj k (ModuleCat.of k M)).homology n :=
  ((homologyFunctor _ _ n).mapIso (cellCochainsIso k M X).symm).toLinearEquiv ≪≫ₗ
    (((X.homotopyEquivNormalizedChainComplex (ModuleCat.of k k)).linearYonedaFunctorMap k
      (ModuleCat.of k M)).toHomologyIso n).toLinearEquiv

end Ring

section Field

variable (k : Type u) [Field k] (X : SSet.{u}) (n : ℕ)

/-- **Cellular cohomology over a field**: `Hⁿ(C*(X; k))` is the dual space of `H_n(X; k)`. -/
def cellCochainsHomologyDualEquiv : (cellCochains k k X ⊥).homology n ≃ₗ[k]
    Module.Dual k (X.homology (ModuleCat.of k k) n : ModuleCat.{u} k) :=
  have : Module.Injective k k := Module.Baer.injective fun I g ↦ by
    rcases Ideal.eq_bot_or_top I with rfl | rfl
    · refine ⟨0, fun x hx ↦ ?_⟩
      obtain rfl := (Submodule.mem_bot k).1 hx
      exact (map_zero _).trans (map_zero g).symm
    · exact ⟨g ∘ₗ (LinearEquiv.ofTop (⊤ : Ideal k) rfl).symm.toLinearMap, fun _ _ ↦ rfl⟩
  have : Injective (ModuleCat.of k k) := Module.injective_object_of_injective_module k k
  cellCochainsHomologyEquiv k k X n ≪≫ₗ
    TauCeti.ChainComplex.kroneckerEquiv k (X.chainComplex (ModuleCat.of k k)) (ModuleCat.of k k) n
      ≪≫ₗ ModuleCat.homLinearEquiv

/-- Over a field, `Hⁿ(C*(X; k)) = 0` if and only if `H_n(X; k) = 0`. -/
theorem subsingleton_cellCochains_homology_iff : Subsingleton ((cellCochains k k X ⊥).homology n) ↔
    Subsingleton (X.homology (ModuleCat.of k k) n : ModuleCat.{u} k) :=
  (cellCochainsHomologyDualEquiv k X n).toEquiv.subsingleton_congr.trans
    ⟨fun h ↦ subsingleton_of_forall_eq 0 fun x ↦
      (Module.forall_dual_apply_eq_zero_iff k x).1 fun φ ↦ by
        rw [Subsingleton.elim φ 0, LinearMap.zero_apply], fun _ ↦ inferInstance⟩

/-- Over a field, `dim Hⁿ(C*(X; k)) = dim H_n(X; k)` (and both are `0` in infinite dimension). -/
theorem finrank_cellCochains_homology : finrank k ((cellCochains k k X ⊥).homology n) =
    finrank k (X.homology (ModuleCat.of k k) n : ModuleCat.{u} k) := by
  rw [(cellCochainsHomologyDualEquiv k X n).finrank_eq, Subspace.dual_finrank_eq]

end Field

end TopComb
