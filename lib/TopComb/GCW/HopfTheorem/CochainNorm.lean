module

public import TopComb.GCW.HopfTheorem.SkeletalClass
public import TopComb.EquivariantHomotopy.NormMap

/-!
# The norm of a cellular cochain

Let a finite group `G` act on a relative `G`-complex `(X, A)` and on an abelian group `M`. The norm
`N a = Σ_g g a g⁻¹` turns an ordinary cellular cochain `a : Cₙ(X, A) → M` into an equivariant one
(T. tom Dieck, *Transformation Groups*, p. 123). It commutes with the coboundaries, as in
Lemma II(4.5)(i), and is onto if the `n`-cells are free, by Lemma II(4.5)(ii).

* `TopComb.repAction`: the action of `G` on the underlying group of a representation.
* `TopComb.RelGCWComplex.cochainNorm`: the norm on cochains.
* `TopComb.RelGCWComplex.cochainNorm_boundary`: `N (b ∂) = N(b) ∂`.
* `TopComb.RelGCWComplex.cochainNorm_surjective`: surjectivity for free cells.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace TopComb

/-- The action of `G` on the underlying abelian group of a representation. -/
@[reducible]
def repAction {G : Type} [Group G] (M : Rep.{0} ℤ G) : DistribMulAction G M where
  smul g x := M.ρ g x
  one_smul x := by
    change M.ρ 1 x = x
    rw [map_one]
    rfl
  mul_smul g h x := by
    change M.ρ (g * h) x = M.ρ g (M.ρ h x)
    rw [map_mul]
    rfl
  smul_zero g := map_zero (M.ρ g)
  smul_add g := map_add (M.ρ g)

/-- An additive map between modules over `ℤ`, for any two `ℤ`-module structures, as a linear
map. -/
def intLinear {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℤ A] [Module ℤ B]
    (f : A →+ B) : A →ₗ[ℤ] B where
  toFun := f
  map_add' := f.map_add
  map_smul' c x := map_intCast_smul f ℤ ℤ c x

/-- A basis for any `ℤ`-module structure is a basis for the canonical one. -/
theorem exists_int_basis {A ι : Type} [AddCommGroup A] (m : Module ℤ A)
    (e : letI := m
      Module.Basis ι ℤ A) :
    ∃ e' : @Module.Basis ι ℤ A _ _ (AddCommGroup.toIntModule A), ∀ i, e' i = e i := by
  obtain rfl : m = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  exact ⟨e, fun _ ↦ rfl⟩

section RepNorm

variable {G : Type} [Group G] [Fintype G] {M N : Rep.{0} ℤ G}

/-- The norm of an additive map between representations over `ℤ`. -/
def repNorm (f : M →+ N) : M ⟶ N :=
  letI := repAction M
  letI := repAction N
  Rep.ofHom
    { toLinearMap := intLinear (normMap G f : M →+ N)
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ (normMap G f).map_smul' g x }

theorem repNorm_apply (f : M →+ N) (x : M) :
    (repNorm f).hom x = ∑ g : G, N.ρ g (f (M.ρ g⁻¹ x)) :=
  rfl

/-- If `G` permutes freely a basis of `M`, every morphism `M ⟶ N` is a norm. -/
theorem repNorm_surjective {ι : Type} (e : Module.Basis (G × ι) ℤ M)
    (he : ∀ (g g' : G) (i : ι), M.ρ g (e (g', i)) = e (g * g', i)) (φ : M ⟶ N) :
    ∃ f : M →+ N, repNorm f = φ := by
  let := repAction M
  let := repAction N
  let φ' : M →+[G] N :=
    { toFun := φ.hom
      map_smul' := fun g x ↦ LinearMap.congr_fun (φ.hom.isIntertwining' g) x
      map_zero' := map_zero φ.hom
      map_add' := map_add φ.hom }
  obtain ⟨e', h'⟩ := exists_int_basis M.hV2 e
  obtain ⟨f, hf⟩ := normMap_surjective (M₂ := N) e' (fun g g' i ↦ by
    rw [h', h']
    exact he g g' i) φ'
  refine ⟨f, Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)⟩
  exact LinearMap.ext fun x ↦ DFunLike.congr_fun hf x

end RepNorm

namespace RelGCWComplex

open Fundamental

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {C D : Set X} (K : RelGCWComplex.{0, 0} G C D) {M : Rep.{0} ℤ G}

/-- The conjugate `g a g⁻¹` of an ordinary cellular cochain. -/
def conjCochain {n : ℕ} (g : G)
    (a : letI := K.toRelCWComplex
      cellularChainGroup C Z n ⟶ ModuleCat.of ℤ M) :
    letI := K.toRelCWComplex
    cellularChainGroup C Z n ⟶ ModuleCat.of ℤ M :=
  letI := K.toRelCWComplex
  cellularChainGroupMap C C (K.isCellular_smulHom g⁻¹) Z n ≫ a ≫ ModuleCat.ofHom (M.ρ g)

variable [Fintype G]

/-- The norm `N a = Σ_g g a g⁻¹` of an ordinary cellular cochain. -/
def cochainNorm {n : ℕ}
    (a : letI := K.toRelCWComplex
      cellularChainGroup C Z n ⟶ ModuleCat.of ℤ M) :
    (K.cellularChains ℤ).X n ⟶ M :=
  repNorm a.hom.toAddMonoidHom

theorem cochainNorm_apply {n : ℕ}
    (a : letI := K.toRelCWComplex
      cellularChainGroup C Z n ⟶ ModuleCat.of ℤ M) (x : (K.cellularChains ℤ).X n) :
    (K.cochainNorm a).hom x =
      ∑ g : G, M.ρ g (a.hom (((K.cellularChains ℤ).X n).ρ g⁻¹ x)) :=
  rfl

/-- After forgetting equivariance the norm is the sum of the conjugates. -/
theorem forgetCochain_cochainNorm {n : ℕ}
    (a : letI := K.toRelCWComplex
      cellularChainGroup C Z n ⟶ ModuleCat.of ℤ M) :
    K.forgetCochain (K.cochainNorm a) = ∑ g : G, K.conjCochain g a := by
  let := K.toRelCWComplex
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_sum]
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.sum_apply]
  exact K.cochainNorm_apply a x

/-- The norm is additive. -/
theorem cochainNorm_add {n : ℕ}
    (a b : letI := K.toRelCWComplex
      cellularChainGroup C Z n ⟶ ModuleCat.of ℤ M) :
    letI := K.toRelCWComplex
    K.cochainNorm (a + b) = K.cochainNorm a + K.cochainNorm b := by
  let := K.toRelCWComplex
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  refine LinearMap.ext fun x ↦ (K.cochainNorm_apply (a + b) x).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·) (K.cochainNorm_apply a x) (K.cochainNorm_apply b x)).symm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ ↦ map_add (M.ρ g) _ _

/-- The norm of an equivariant cochain `φ` is `|G| φ`. -/
theorem cochainNorm_forgetCochain {n : ℕ} (φ : (K.cellularChains ℤ).X n ⟶ M) :
    letI := K.toRelCWComplex
    K.cochainNorm (K.forgetCochain φ) = Fintype.card G • φ := by
  let := K.toRelCWComplex
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  refine LinearMap.ext fun x ↦ (K.cochainNorm_apply _ x).trans ?_
  have h (g : G) : M.ρ g (φ.hom (((K.cellularChains ℤ).X n).ρ g⁻¹ x)) = φ.hom x := by
    have h1 := LinearMap.congr_fun (φ.hom.isIntertwining' g⁻¹) x
    have h2 : φ.hom (((K.cellularChains ℤ).X n).ρ g⁻¹ x) = M.ρ g⁻¹ (φ.hom x) := h1
    rw [h2, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl
  refine (Finset.sum_congr rfl fun g _ ↦ h g).trans ?_
  rw [Finset.sum_const, Finset.card_univ]
  rfl

/-- **Lemma II(4.5)(i) for cochains.** The norm commutes with the coboundary. -/
theorem cochainNorm_boundary {n : ℕ}
    (b : letI := K.toRelCWComplex
      cellularChainGroup C Z n ⟶ ModuleCat.of ℤ M) :
    letI := K.toRelCWComplex
    K.cochainNorm (cellularDifferential C Z n ≫ b) =
      (K.cellularChains ℤ).d (n + 1) n ≫ K.cochainNorm b := by
  let := K.toRelCWComplex
  apply K.forgetCochain_injective
  rw [K.forgetCochain_d, forgetCochain_cochainNorm, forgetCochain_cochainNorm,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  unfold conjCochain
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    cellularChainGroupMap_comp_cellularDifferential, Category.assoc, Category.assoc]

/-- **Lemma II(4.5)(ii) for cochains.** If the `n`-cells are free, every equivariant cochain is
the norm of an ordinary cochain. -/
theorem cochainNorm_surjective {n : ℕ} (hfree : ∀ j, K.isotropy n j = ⊥)
    (φ : (K.cellularChains ℤ).X n ⟶ M) :
    ∃ a, K.cochainNorm (M := M) a = φ := by
  let := K.toRelCWComplex
  let r : G × K.cell n ≃ K.OrdCell n :=
    (Equiv.prodComm _ _).trans ((Equiv.sigmaEquivProd _ _).symm.trans
      (K.ordCellEquivOfFree n hfree))
  obtain ⟨f, hf⟩ := repNorm_surjective ((K.cellularBasis ℤ n).reindex r.symm) (fun w w' i ↦ by
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
    exact K.cellularChains_basis ℤ n w _) φ
  exact ⟨ModuleCat.ofHom (intLinear f), hf⟩

end RelGCWComplex

end TopComb
