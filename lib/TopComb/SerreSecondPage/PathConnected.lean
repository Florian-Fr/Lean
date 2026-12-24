module

public import TopComb.SerreSecondPage.Coefficients
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

/-!
# The second page for a path connected space

For a path connected `G`-space `X` and the empty subset, `H⁰(X; k) ≅ k` with trivial action of `G`
(`TopComb.exists_pairCohomology_zero_equiv`, `TopComb.pairRepresentation_zero_apply`). Hence the
second page of the spectral sequence of `X_G → BG` satisfies `E₂^{p,q} ≅ E₂^{p,0} ⊗ E₂^{0,q}`, if
`G` acts trivially on the finitely generated free module `H^q(X; k)`
(`TopComb.exists_secondPageEquiv_tensor_page_of_pathConnected`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti TopCat TensorProduct

namespace TopComb

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {A : SubMulAction G X} {k : Type} [CommRing k]

omit [ContinuousConstSMul G X] in
theorem bijective_singularCohomologyπ_of_empty (hA : (A : Set X) = ∅) (n : ℕ) :
    Function.Bijective ((TopPair.ofSubset (X := of X) (A : Set X)).singularCohomologyπ
      (ModuleCat.of k k) k (ModuleCat.of k k) n) := by
  have : IsEmpty (TopPair.ofSubset (X := of X) (A : Set X)).snd :=
    Set.isEmpty_coe_sort.2 hA
  exact ConcreteCategory.bijective_of_isIso _

variable (A k) in
/-- The value of a class of `H⁰(X, A; k)` at a point of `X`. -/
def pairZeroEval (x : X) : pairCohomology A k 0 →ₗ[k] k :=
  (singularCohomologyZeroEval (k := k) (X := of X) x).comp
    ((TopPair.ofSubset (X := of X) (A : Set X)).singularCohomologyπ
      (ModuleCat.of k k) k (ModuleCat.of k k) 0).hom

omit [ContinuousConstSMul G X] in
theorem pairZeroEval_eq [PathConnectedSpace X] (x y : X) (u : pairCohomology A k 0) :
    pairZeroEval A k x u = pairZeroEval A k y u :=
  singularCohomologyZeroEval_eq_of_joined (X := of X) (PathConnectedSpace.joined x y) _

omit [ContinuousConstSMul G X] in
theorem pairZeroEval_injective [PathConnectedSpace X] (hA : (A : Set X) = ∅) (x : X) :
    Function.Injective (pairZeroEval A k x) := by
  intro u v h
  refine (bijective_singularCohomologyπ_of_empty hA 0).1 ?_
  refine singularCohomologyZero_ext (X := of X) fun y ↦ ?_
  have h' : pairZeroEval A k y u = pairZeroEval A k y v := by
    rw [pairZeroEval_eq y x, h, pairZeroEval_eq x y]
  exact h'

omit [ContinuousConstSMul G X] in
/-- `H⁰(X, ∅; k) ≅ k` for a path connected space `X`. -/
theorem exists_pairCohomology_zero_equiv [PathConnectedSpace X] (hA : (A : Set X) = ∅) :
    Nonempty (pairCohomology A k 0 ≃ₗ[k] k) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  refine ⟨LinearEquiv.ofBijective (pairZeroEval A k x) ⟨pairZeroEval_injective hA x, fun a ↦ ?_⟩⟩
  obtain ⟨v, hv⟩ := exists_singularCohomologyZeroEval_eq (X := of X) (fun _ ↦ a)
    fun _ _ _ ↦ rfl
  obtain ⟨u, hu⟩ := (bijective_singularCohomologyπ_of_empty (k := k) hA 0).2 v
  exact ⟨u, (congrArg (singularCohomologyZeroEval (X := of X) x) hu).trans (hv x)⟩

/-- `G` acts trivially on `H⁰(X, ∅; k)` for a path connected space `X`. -/
theorem pairRepresentation_zero_apply [PathConnectedSpace X] (hA : (A : Set X) = ∅) (g : G)
    (u : pairCohomology A k 0) : pairRepresentation A k 0 g u = u := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  refine pairZeroEval_injective hA x ?_
  have h₁ := congrArg (singularCohomologyZeroEval (X := of X) x)
    (TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (ofHom ⟨fun f : X ↦ g⁻¹ • f, continuous_const_smul g⁻¹⟩)
      (fun _ h ↦ A.smul_mem g⁻¹ h) 0 u)
  have h₂ := singularCohomologyZeroEval_naturality (k := k) (X := of X) (Y := of X)
    (ofHom ⟨fun f : X ↦ g⁻¹ • f, continuous_const_smul g⁻¹⟩) x
    ((TopPair.ofSubset (X := of X) (A : Set X)).singularCohomologyπ
      (ModuleCat.of k k) k (ModuleCat.of k k) 0 u)
  have h₃ : pairZeroEval A k x (pairRepresentation A k 0 g u) = pairZeroEval A k (g⁻¹ • x) u :=
    h₁.trans h₂
  rw [h₃, pairZeroEval_eq (g⁻¹ • x) x]

/-- **The tensor product form** `E₂^{p,q} ≅ E₂^{p,0} ⊗ E₂^{0,q}` for a path connected `G`-space `X`
and the empty subset, if `G` acts trivially on the finitely generated free module `H^q(X; k)`. -/
theorem exists_secondPageEquiv_tensor_page_of_pathConnected [PathConnectedSpace X]
    (hA : (A : Set X) = ∅) (p : ℕ) {q : ℕ} (h : ∀ g u, pairRepresentation A k q g u = u)
    [Module.Free k (pairCohomology A k q)] [Module.Finite k (pairCohomology A k q)] :
    Nonempty (((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      ((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), ((0 : ℕ) : ℤ)) ⊗[k]
        ((SerrePages.borelTower A k).spectralSequence.page 2).X (((0 : ℕ) : ℤ), (q : ℤ))) :=
  exists_secondPageEquiv_tensor_page p (pairRepresentation_zero_apply hA)
    (exists_pairCohomology_zero_equiv hA) h

end TopComb
