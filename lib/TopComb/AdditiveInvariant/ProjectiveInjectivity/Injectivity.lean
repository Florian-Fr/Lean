module

public import TopComb.AdditiveInvariant.ProjectiveInjectivity.WedgeClasses
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Rank

/-!
# The universal additive invariant of free complexes and projective modules

Let `G` be a finite group and `𝔄_G(1)` the class of the pointed `G`-complexes of finite type which
are free away from the base point. The homomorphism `K(𝔄_G(1)) → K₀(ℤ[G])` which sends `k(X)` to the
class of the reduced singular chains of `X` is an isomorphism (`ConeGroup.projectiveClassEquiv`;
T. tom Dieck, *Transformation Groups*, p. 240).

The surjectivity is `ConeGroup.surjective_toProjectiveClassGroup`. For the injectivity, every
element of `K(𝔄_G(1))` is the class of one object `X`. Attaching cones over wedges of free spheres
to double suspensions of `X` one obtains an object `Z` whose reduced homology is concentrated in one
degree and projective, such that `k(X) - k(Z)` is a multiple of the class of `G⁺ ∧ S²`
(`exists_freeClass_concentrated`). If the image of `k(X)` is zero, then the homology of `Z` is
stably free. Hence `k(X)` is a multiple of the class of `G⁺ ∧ S²`, and the class of `ℤ[G]` has
infinite order
(`TauCeti.FiniteProjectiveModules.zsmul_of_finiteProjectiveModulesRegular_injective`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidAlgebra TauCeti Function Topology Set TopComb.PointedGSpace
  TopComb.GTopPair TopComb.GHomologyTheory
  TauCeti.FiniteProjectiveModules

universe u

namespace TopComb

/-! ### Classes of projective modules -/

section Modules

variable (R : Type u) [Ring R]

/-- The free module `Rⁿ` as an object of the category of finitely generated projective modules. -/
def freeProjective (n : ℕ) : (finiteProjectiveModules R).FullSubcategory :=
  ⟨ModuleCat.of R (Fin n → R), finiteProjectiveModules_iff.2 ⟨inferInstance, inferInstance⟩⟩

theorem of_freeProjective (n : ℕ) : (SplitK0.of.{u} (freeProjective R n) : ProjectiveClassGroup R) =
    n • SplitK0.of.{u} (finiteProjectiveModulesRegular R) :=
  SplitK0.of_eq_nsmul_of_linearEquiv_fin (X := freeProjective R n)
    (R' := finiteProjectiveModulesRegular R)
    (.refl _ _) (.refl _ _)

variable {R}

/-- If the class of `P` in `K₀(R)` is an integral multiple of the class of `R`, then `P` is stably
free. -/
theorem exists_stablyFree_of_eq_zsmul {P : (finiteProjectiveModules R).FullSubcategory} {c : ℤ}
    (h : (SplitK0.of.{u} P : ProjectiveClassGroup R) =
      c • SplitK0.of.{u} (finiteProjectiveModulesRegular R)) :
    ∃ a b : ℕ, Nonempty ((P.obj × (Fin a → R)) ≃ₗ[R] (Fin b → R)) := by
  obtain ⟨m, n, rfl⟩ : ∃ m n : ℕ, c = m - n := ⟨c.toNat, (-c).toNat, by lia⟩
  have hP : Module.Finite R P.obj ∧ Module.Projective R P.obj := finiteProjectiveModules_iff.1 P.2
  have := hP.1
  have := hP.2
  let Q : (finiteProjectiveModules R).FullSubcategory :=
    ⟨ModuleCat.of R (P.obj × (Fin n → R)),
      finiteProjectiveModules_iff.2 ⟨inferInstance, inferInstance⟩⟩
  have hQ : (SplitK0.of.{u} Q : ProjectiveClassGroup R) = SplitK0.of.{u} (freeProjective R m) := by
    rw [SplitK0.of_eq_add_of_linearEquiv_prod (X := Q) (P := P) (Q := freeProjective R n)
      (.refl _ _), of_freeProjective, of_freeProjective, h, sub_smul, natCast_zsmul, natCast_zsmul,
      sub_add_cancel]
  obtain ⟨k, ⟨e⟩⟩ := (SplitK0.of_eq_of_iff_exists_prod_linearEquiv_fin
    (Q := freeProjective R m) (.refl _ _)).1 hQ
  exact ⟨n + k, m + k, ⟨(LinearEquiv.prodCongr (.refl R P.obj)
    ((LinearEquiv.funCongrLeft R R finSumFinEquiv).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin k) R R))).trans
        ((LinearEquiv.prodAssoc R P.obj (Fin n → R) (Fin k → R)).symm.trans e)⟩⟩

end Modules

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  {X : PointedGSpace.{0} G}

/-! ### Reduction to homology in one degree -/

/-- The reduced homology of an object of `𝔄_G(1)` is finitely generated over `ℤ[G]`. -/
theorem IsFreeFiniteTypeGComplex.finite_reducedHomology [ContinuousSMul G X]
    (hX : IsFreeFiniteTypeGComplex X) (q : ℕ) : Module.Finite ℤ[G] (reducedHomology X q) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} ℤ[G])
  have := finite_homology_of_isPerfect hX.isPerfect_chains (-(q : ℤ))
  exact Module.Finite.equiv (homologyChainsIso X q).toLinearEquiv

/-- **Attaching free cells**: let `X` be simply connected with `H̃_q(X) = 0` for `q < n + 2`. Then
there is an object `C` of `𝔄_G(1)` with `H̃_q(C) = 0` for `q < n + 3` such that `k(X) - k(C)` is the
class of a wedge of copies of `G⁺ ∧ S^{n+2}`. If `dim X ≤ N` with `n + 3 ≤ N`, then `dim C ≤ N`. -/
theorem exists_freeClass_attach [ContinuousSMul G X] [SimplyConnectedSpace X]
    (hX : IsFreeFiniteTypeGComplex X) {n N : ℕ} (hN : n + 3 ≤ N)
    (KX : RelGCWComplex G (univ : Set X) {X.pt}) (hKX : KX.skeletonLT (N + 1) = univ)
    (h : ∀ q < n + 2, Subsingleton (reducedHomology X q)) :
    ∃ (C : PointedGSpace.{0} G) (hC : IsFreeFiniteTypeGComplex C) (_ : ContinuousSMul G C),
      freeClass hX - freeClass hC ∈ wedgeSubgroup G ∧
        (∀ q < n + 3, Subsingleton (reducedHomology C q)) ∧
          ∃ K : RelGCWComplex G (univ : Set C) {C.pt}, K.skeletonLT (N + 1) = univ := by
  have := hX.finite_reducedHomology (n + 2)
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' ℤ[G] (reducedHomology X (n + 2))
  obtain ⟨f, hf⟩ := exists_freeWedge_hom (X := X) (m := n) (J := Fin r)
    (fun k hk ↦ subsingleton_homotopyGroup_of_reducedHomology h k hk _) fun j ↦ p (Pi.single j 1)
  have hfp : reducedHomologyMap f (n + 2) =
      p ∘ₗ (freeWedgeBasis G (Fin r) n).equivFun.toLinearMap :=
    (freeWedgeBasis G (Fin r) n).ext fun j ↦ by
      rw [freeWedgeBasis_apply, hf j, ← freeWedgeBasis_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, Module.Basis.equivFun_apply, Module.Basis.repr_self,
        Finsupp.single_eq_pi_single]
  have hs : Surjective (reducedHomologyMap f (n + 2)) := by
    rw [hfp]
    exact hp.comp (LinearEquiv.surjective _)
  have hW := isFreeFiniteTypeGComplex_freeWedge (G := G) r n
  obtain ⟨K, hK⟩ := exists_freeWedgeComplex G (Fin r) n
  obtain ⟨C, hC, he, hk, hKC⟩ := exists_freeClass_cone hW hX K KX (n := N)
    (univ_subset_iff.1 (hK.symm.subset.trans (K.skeletonLT_mono hN))) hKX f
  have : ContinuousSMul G (cone f) := continuousSMul_cone f
  have hcof := isGCofibration_ends hW.1.isGComplex
  refine ⟨C, hC, hC.1.continuousSMul, ?_, fun q hq ↦ ?_, hKC⟩
  · rw [hk, sub_sub_cancel]
    exact wedgeClass_mem r n
  · have := hC.1.continuousSMul
    obtain ⟨e⟩ := he.nonempty_reducedHomology q
    refine @Equiv.subsingleton _ _ e.symm.toEquiv ?_
    rcases q with _ | q
    · have := h 0 (by lia)
      exact (surjective_reducedHomologyMap_coneIncl_zero f hcof).subsingleton
    · refine subsingleton_reducedHomology_cone f hcof q ?_ ?_
      · by_cases hq' : q = n + 1
        · subst hq'
          exact hs
        · have := h (q + 1) (by lia)
          exact surjective_to_subsingleton _
      · have := subsingleton_reducedHomology_freeWedge (G := G) (J := Fin r) (m := n) (q := q)
          (by lia)
        exact injective_of_subsingleton _

/-- **Reduction to homology in one degree**: for every object `X` of `𝔄_G(1)` there is an object `Z`
whose reduced homology is concentrated in one degree, where it is projective, such that
`k(X) - k(Z)` is a multiple of the class of `G⁺ ∧ S²`. -/
theorem exists_freeClass_concentrated (d : ℕ) : ∀ {X : PointedGSpace.{0} G} [ContinuousSMul G X]
    (hX : IsFreeFiniteTypeGComplex X) {n : ℕ} (K : RelGCWComplex G (univ : Set X) {X.pt}),
    K.skeletonLT (n + d + 1) = univ → (∀ q < n, Subsingleton (reducedHomology X q)) →
    ∃ (m : ℕ) (Z : PointedGSpace.{0} G) (hZ : IsFreeFiniteTypeGComplex Z) (_ : ContinuousSMul G Z),
      freeClass hX - freeClass hZ ∈ wedgeSubgroup G ∧
        (∀ q ≠ m, Subsingleton (reducedHomology Z q)) ∧
          Module.Projective ℤ[G] (reducedHomology Z m) := by
  induction d with
  | zero =>
    intro X _ hX n K hK h
    refine ⟨n, X, hX, inferInstance, by rw [sub_self]; exact zero_mem _, fun q hq ↦ ?_,
      projective_reducedHomology K hK hX.stabilizer h⟩
    rcases hq.lt_or_gt with hq | hq
    · exact h q hq
    · exact subsingleton_reducedHomology_of_dim K hK hX.stabilizer hq
  | succ d ih =>
    intro X _ hX n K hK h
    obtain ⟨K₁, hK₁⟩ := exists_complex_susp K hK
    obtain ⟨K₂, hK₂⟩ := exists_complex_susp K₁ hK₁
    have := hX.simplyConnected
    obtain ⟨C, hC, _, hk, hz, KC, hKC⟩ := exists_freeClass_attach hX.susp.susp (n := n)
      (N := n + 3 + d) (by lia) K₂ (by
        rw [show n + 3 + d + 1 = n + (d + 1) + 1 + 1 + 1 by lia]; exact hK₂) fun q hq ↦
        subsingleton_reducedHomology_susp_susp hX fun p hp ↦ h p (by lia)
    obtain ⟨m, Z, hZ, _, hk', hz', hP⟩ := ih hC (n := n + 3) KC hKC hz
    refine ⟨m, Z, hZ, inferInstance, ?_, hz', hP⟩
    rw [freeClass_susp_susp hX] at hk
    simpa using add_mem hk hk'

/-! ### Injectivity -/

theorem toProjectiveClassGroup_wedgeClass :
    ConeGroup.toProjectiveClassGroup (wedgeClass G 1 0) =
      SplitK0.of.{0} (finiteProjectiveModulesRegular ℤ[G]) :=
  (ConeGroup.toProjectiveClassGroup_univ _).trans
    ((projectiveClass_eq_of_concentrated ⟨_, isFreeFiniteTypeGComplex_freeWedge 1 0⟩ 2
      (fun _ hq ↦ subsingleton_reducedHomology_freeWedge hq) (finiteProjectiveModulesRegular ℤ[G])
        ((freeWedgeBasis G (Fin 1) 0).equivFun ≪≫ₗ
          LinearEquiv.funUnique (Fin 1) ℤ[G] ℤ[G])).trans (by simp))

/-- **The homomorphism `K(𝔄_G(1)) → K₀(ℤ[G])` is injective** for a finite group `G`. -/
theorem ConeGroup.injective_toProjectiveClassGroup :
    Injective (ConeGroup.toProjectiveClassGroup (G := G)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨X, hX, rfl⟩ := exists_freeClass_eq x
  have := hX.1.continuousSMul
  obtain ⟨K, N, hK⟩ := hX.1.exists_complex
  obtain ⟨m, Z, hZ, _, hk, hz, hP⟩ := exists_freeClass_concentrated N hX (n := 0) K
    (univ_subset_iff.1 (hK.symm.subset.trans (K.skeletonLT_mono (by lia)))) fun q hq ↦ by lia
  have hF := hZ.finite_reducedHomology m
  let P : (finiteProjectiveModules ℤ[G]).FullSubcategory :=
    ⟨reducedHomology Z m, finiteProjectiveModules_iff.2 ⟨hF, hP⟩⟩
  have hφZ : ConeGroup.toProjectiveClassGroup (freeClass hZ) =
      (-1) ^ m • (SplitK0.of.{0} P : ProjectiveClassGroup ℤ[G]) :=
    (ConeGroup.toProjectiveClassGroup_univ _).trans
      (projectiveClass_eq_of_concentrated ⟨Z, hZ⟩ m hz P (.refl _ _))
  obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.1 hk
  have hφ := congrArg ConeGroup.toProjectiveClassGroup hc
  rw [map_zsmul, map_sub, hx, zero_sub, hφZ, toProjectiveClassGroup_wedgeClass] at hφ
  have hP' : ∃ c' : ℤ, (SplitK0.of.{0} P : ProjectiveClassGroup ℤ[G]) =
      c' • SplitK0.of.{0} (finiteProjectiveModulesRegular ℤ[G]) := by
    refine ⟨-((-1) ^ m * c), ?_⟩
    rw [neg_smul, mul_smul, hφ, smul_neg, neg_neg, smul_smul, ← mul_pow]
    simp
  obtain ⟨c', hc'⟩ := hP'
  obtain ⟨a, b, ⟨e⟩⟩ := exists_stablyFree_of_eq_zsmul hc'
  have hXU : freeClass hX ∈ wedgeSubgroup G := by
    simpa using add_mem hk (freeClass_mem_of_stablyFree hZ hz e)
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hXU
  have h0 : n • (SplitK0.of.{0} (finiteProjectiveModulesRegular ℤ[G]) :
      ProjectiveClassGroup ℤ[G]) = 0 := by
    rw [← toProjectiveClassGroup_wedgeClass, ← map_zsmul, hn, hx]
  have hn0 : n = 0 := zsmul_of_finiteProjectiveModulesRegular_injective ℤ[G]
    (h0.trans (zero_smul ℤ _).symm)
  rw [← hn, hn0, zero_smul]

variable (G) in
/-- **The isomorphism `K(𝔄_G(1)) ≅ K₀(ℤ[G])`** for a finite group `G` (T. tom Dieck, *Transformation
Groups*, p. 240). It sends `k(X)` to the class of the reduced singular chains of `X`. -/
def ConeGroup.projectiveClassEquiv :
    ConeGroup (IsFreeFiniteTypeGComplex (G := G)) ≃+ ProjectiveClassGroup ℤ[G] :=
  AddEquiv.ofBijective ConeGroup.toProjectiveClassGroup
    ⟨ConeGroup.injective_toProjectiveClassGroup, ConeGroup.surjective_toProjectiveClassGroup⟩

@[simp]
theorem ConeGroup.projectiveClassEquiv_univ
    (X : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory) :
    ConeGroup.projectiveClassEquiv G ((ConeGroup.univ _).k X) = projectiveClass X :=
  ConeGroup.toProjectiveClassGroup_univ X

/-- The inverse isomorphism: if the reduced homology of `X` is concentrated in degree `n`, where it
is isomorphic to the finitely generated projective module `P`, then `[P]` corresponds to
`(-1)ⁿ k(X)`. -/
theorem ConeGroup.projectiveClassEquiv_symm_of
    (X : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory) [ContinuousSMul G X.obj] (n : ℕ)
    (h : ∀ q ≠ n, Subsingleton (reducedHomology X.obj q))
    (P : (finiteProjectiveModules ℤ[G]).FullSubcategory)
    (e : reducedHomology X.obj n ≃ₗ[ℤ[G]] P.obj) :
    (ConeGroup.projectiveClassEquiv G).symm (SplitK0.of.{0} P) =
      (-1) ^ n • (ConeGroup.univ _).k X := by
  rw [AddEquiv.symm_apply_eq, map_zsmul, ConeGroup.projectiveClassEquiv_univ,
    projectiveClass_eq_of_concentrated X n h P e, smul_smul, ← mul_pow]
  simp

/-- **The invariant detects classes**: two objects of `𝔄_G(1)` have the same class in `K(𝔄_G(1))` if
and only if their reduced singular chains have the same class in `K₀(ℤ[G])`. -/
theorem ConeGroup.univ_eq_iff_projectiveClass_eq
    {X Y : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory} :
    (ConeGroup.univ _).k X = (ConeGroup.univ _).k Y ↔ projectiveClass X = projectiveClass Y := by
  rw [← (ConeGroup.projectiveClassEquiv G).injective.eq_iff, ConeGroup.projectiveClassEquiv_univ,
    ConeGroup.projectiveClassEquiv_univ]

end TopComb
