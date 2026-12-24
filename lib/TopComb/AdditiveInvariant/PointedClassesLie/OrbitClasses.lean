module

public import TopComb.AdditiveInvariant.PointedClassesLie.OrbitComparison
public import TopComb.AdditiveInvariant.ProjectiveInjectivity.Injectivity

/-!
# The class of the orbit space

Let `G` be a topological group with finitely generated homology groups, for example a compact Lie
group, and `N` an open normal subgroup of finite index. The assignment `X ↦ X/N` induces a
homomorphism `K(𝔄_G(1)) → K(𝔄_{G/N}(1))` (`ConeGroup.toOrbit`). If `N` is path connected, then the
composition with the isomorphism `K(𝔄_{G/N}(1)) ≅ K₀(ℤ[G/N])` is an isomorphism
(`ConeGroup.bijective_orbitClass`).

* `freeClass_eq_freeSphereClass`: if the homology of `X/N` is concentrated in the degree `m`, where
  it is free of rank `r`, then `k(X)` is the class of `Σᵐ F_r`;
* `exists_freeClass_concentrated_lie`: the reduction to complexes `Z` for which the homology of
  `Z/N` is concentrated in one degree;
* `ConeGroup.injective_orbitClass`, `ConeGroup.surjective_orbitClass`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidAlgebra TauCeti Function Topology Set TopComb.PointedGSpace
  TopComb.GTopPair TopComb.GHomologyTheory unitInterval MulAction
open scoped Topology.Homotopy

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [IsTopologicalGroup G]
  [T1Space G] (hG : ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of G)))
  {X Y : PointedGSpace.{0} G}

/-! ### The classes of the suspensions of free orbits -/

/-- **The class of `Σⁿ F_r`**, where `F_r` consists of `r` copies of `G` and a base point. -/
def freeSphereClass (r n : ℕ) : ConeGroup (IsFreeFiniteTypeGComplex (G := G)) :=
  freeClass (isFreeFiniteTypeGComplex_iterSusp hG (Fin r) n)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T1Space G] in
/-- The class of an object of `𝔄_G(1)` depends only on the pointed `G`-homotopy type. -/
theorem PointedGSpace.HomotopyEquivalent.freeClass_eq (hX : IsFreeFiniteTypeGComplex X)
    (hY : IsFreeFiniteTypeGComplex Y) (h : HomotopyEquivalent X Y) : freeClass hX = freeClass hY :=
  freeClass_congr hX hY h

/-- The class of `Σⁿ⁺¹ F_r` is the negative of the class of `Σⁿ F_r`. -/
theorem freeSphereClass_succ (r n : ℕ) : freeSphereClass hG r (n + 1) = -freeSphereClass hG r n :=
  freeClass_susp_lie (isFreeFiniteTypeGComplex_iterSusp hG (Fin r) n)

/-- The class of `Σⁿ⁺² F_r` is the class of `Σⁿ F_r`. -/
theorem freeSphereClass_add_two (r n : ℕ) :
    freeSphereClass hG r (n + 2) = freeSphereClass hG r n := by
  rw [freeSphereClass_succ, freeSphereClass_succ, neg_neg]

variable (N : Subgroup G) [N.Normal] [DiscreteTopology (G ⧸ N)] [Finite (G ⧸ N)]

/-! ### The homomorphism of the orbit spaces -/

/-- The class of the orbit space is an additive invariant for `𝔄_G(1)`. -/
def MappingConeInvariant.orbitSpace : MappingConeInvariant (IsFreeFiniteTypeGComplex (G := G))
    (ConeGroup (IsFreeFiniteTypeGComplex (G := G ⧸ N))) where
  k X := freeClass (X.property.orbit (N := N) hG)
  k_congr {X Y} h := by
    have := X.property.1.continuousSMul
    have := Y.property.1.continuousSMul
    exact freeClass_congr _ _ (h.orbit (N := N))
  k_sequence {X Y Z} f p h := by
    have := X.property.1.continuousSMul
    have := Y.property.1.continuousSMul
    have := Z.property.1.continuousSMul
    exact (ConeGroup.univ (IsFreeFiniteTypeGComplex (G := G ⧸ N))).k_sequence
      (X := ⟨_, X.property.orbit (N := N) hG⟩) (Y := ⟨_, Y.property.orbit (N := N) hG⟩)
        (Z := ⟨_, Z.property.orbit (N := N) hG⟩) (orbitMap N f) (orbitMap N p) (h.orbit (N := N))

/-- **The homomorphism `K(𝔄_G(1)) → K(𝔄_{G/N}(1))`**, `k(X) ↦ k(X/N)`. -/
def ConeGroup.toOrbit : ConeGroup (IsFreeFiniteTypeGComplex (G := G)) →+
    ConeGroup (IsFreeFiniteTypeGComplex (G := G ⧸ N)) :=
  ConeGroup.lift (.orbitSpace hG N)

/-- The homomorphism of the orbit spaces maps `k(X)` to `k(X/N)`. -/
theorem ConeGroup.toOrbit_freeClass (hX : IsFreeFiniteTypeGComplex X) :
    ConeGroup.toOrbit hG N (freeClass hX) = freeClass (hX.orbit (N := N) hG) :=
  ConeGroup.lift_univ _ ⟨X, hX⟩

/-- **The homomorphism `K(𝔄_G(1)) → K₀(ℤ[G/N])`** which maps `k(X)` to the class of the reduced
singular chains of `X/N`. -/
def ConeGroup.orbitClass : ConeGroup (IsFreeFiniteTypeGComplex (G := G)) →+
    ProjectiveClassGroup ℤ[G ⧸ N] :=
  (ConeGroup.toProjectiveClassGroup (G := G ⧸ N)).comp (ConeGroup.toOrbit hG N)

/-- The value of the homomorphism at `k(X)` is the class of the reduced singular chains of `X/N`. -/
theorem ConeGroup.orbitClass_freeClass (hX : IsFreeFiniteTypeGComplex X) :
    ConeGroup.orbitClass hG N (freeClass hX) = projectiveClass ⟨_, hX.orbit (N := N) hG⟩ :=
  (congrArg _ (ConeGroup.toOrbit_freeClass hG N hX)).trans (ConeGroup.toProjectiveClassGroup_univ _)

variable {N} [PathConnectedSpace N]

/-! ### Complexes with homology in one degree -/

omit [Finite (G ⧸ N)] in
include hG in
/-- **Free homology in one degree**: if the homology of `X/N` is concentrated in the degree `m`,
where it is free of rank `r` over the group ring of `G/N`, then `k(X)` is the class of `Σᵐ F_r`. -/
theorem freeClass_eq_freeSphereClass [ContinuousSMul G X] (hX : IsFreeFiniteTypeGComplex X)
    {m r : ℕ}
    (h : ∀ q ≠ m, Subsingleton (reducedHomology (orbit N X) q))
    (b : Module.Basis (Fin r) ℤ[G ⧸ N] (reducedHomology (orbit N X) m)) :
    freeClass hX = freeSphereClass hG r m := by
  let Y := coneSusp.obj (coneSusp.obj X)
  have hY : IsFreeFiniteTypeGComplex Y := hX.susp_lie.susp_lie
  have : SimplyConnectedSpace Y := hX.simplyConnected_lie
  have hX' := hX.isFreeComplex
  have hz (q : ℕ) (hq : q ≠ m + 2) : Subsingleton (reducedHomology (orbit N Y) q) :=
    hX'.subsingleton_orbit_susp_susp fun p hp ↦ h p (by lia)
  obtain ⟨e⟩ := hX'.nonempty_orbit_susp_susp (N := N) m
  let b' : Module.Basis (Fin r) ℤ[G ⧸ N] (reducedHomology (orbit N Y) (m + 2)) := b.map e.symm
  obtain ⟨f, hf⟩ := hY.isFreeComplex.exists_attach
    (hX'.subsingleton_susp_susp (hX'.subsingleton_of_orbit (N := N) fun q hq ↦ h q hq.ne)) b'
  obtain ⟨w, hw⟩ := exists_orbitSphereBasis (G := G) N (Fin r) m
  have hb : reducedHomologyMap (orbitMap N f) (m + 2) =
      (w.equiv b' (Equiv.refl _)).toLinearMap :=
    w.ext fun j ↦ by
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, hw]
      exact hf j
  have hbij (q : ℕ) : Bijective (reducedHomologyMap (orbitMap N f) q) := by
    by_cases hq : q = m + 2
    · subst hq
      rw [hb]
      exact LinearEquiv.bijective _
    · have := hz q hq
      have := subsingleton_reducedHomology_orbitSphere (G := G) N (Fin r) m hq
      exact ⟨injective_of_subsingleton _, surjective_to_subsingleton _⟩
  have hW := isFreeFiniteTypeGComplex_iterSusp hG (Fin r) (m + 2)
  obtain ⟨K, a, hK⟩ := hW.1.exists_complex
  obtain ⟨KY, c, hKY⟩ := hY.1.exists_complex
  obtain ⟨C, hC, he, hk, -⟩ := exists_freeClass_cone_lie hW hY K KY (n := max a c)
    (univ_subset_iff.1 (hK.symm.subset.trans (K.skeletonLT_mono (le_max_left a c))))
    (univ_subset_iff.1 (hKY.symm.subset.trans (KY.skeletonLT_mono (by lia)))) f
  have := hC.1.continuousSMul
  have h0 := freeClass_eq_zero_of_acyclic_lie hC fun q ↦
    hC.isFreeComplex.subsingleton_of_orbit (N := N) (m := q + 1) (fun p _ ↦
      hW.isFreeComplex.subsingleton_orbit_cone f he p (hbij p).2 fun p' _ ↦ (hbij p').1) q (by lia)
  rw [h0] at hk
  have h₁ : freeClass hY = freeClass hX := freeClass_susp_susp_lie hX
  rw [← h₁, sub_eq_zero.1 hk.symm]
  exact freeSphereClass_add_two hG r m

omit [T1Space G] [Finite (G ⧸ N)] [PathConnectedSpace N] in
/-- **Extensions**: let the homology of `X/N` be concentrated in the degree `n` and projective, and
that of `Y/N` in the degree `n + 1`. Then there is an object `C` of `𝔄_G(1)` with
`k(C) = k(Y) - k(X)` such that the homology of `C/N` is concentrated in the degree `n + 1`, where it
is `H̃_{n+1}(Y/N) × H̃_n(X/N)`. -/
theorem exists_freeClass_extension_lie [ContinuousSMul G X] [ContinuousSMul G Y]
    (hX : IsFreeFiniteTypeGComplex X) (hY : IsFreeFiniteTypeGComplex Y) {n : ℕ}
    (hx : ∀ q ≠ n, Subsingleton (reducedHomology (orbit N X) q))
    (hy : ∀ q ≠ n + 1, Subsingleton (reducedHomology (orbit N Y) q))
    [Module.Projective ℤ[G ⧸ N] (reducedHomology (orbit N X) n)] :
    ∃ (C : PointedGSpace.{0} G) (hC : IsFreeFiniteTypeGComplex C) (_ : ContinuousSMul G C),
      freeClass hC = freeClass hY - freeClass hX ∧
        (∀ q ≠ n + 1, Subsingleton (reducedHomology (orbit N C) q)) ∧
          Nonempty (reducedHomology (orbit N C) (n + 1) ≃ₗ[ℤ[G ⧸ N]]
            reducedHomology (orbit N Y) (n + 1) × reducedHomology (orbit N X) n) := by
  obtain ⟨K, a, hK⟩ := hX.1.exists_complex
  obtain ⟨KY, b, hKY⟩ := hY.1.exists_complex
  let f := constHom X Y
  obtain ⟨C, hC, he, hk, -⟩ := exists_freeClass_cone_lie hX hY K KY (n := max a b)
    (univ_subset_iff.1 (hK.symm.subset.trans (K.skeletonLT_mono (le_max_left a b))))
    (univ_subset_iff.1 (hKY.symm.subset.trans (KY.skeletonLT_mono (by lia)))) f
  have : ContinuousSMul G (cone f) := continuousSMul_cone f
  have : ContinuousSMul (G ⧸ N) (cone (orbitMap N f)) := continuousSMul_cone _
  have := hC.1.continuousSMul
  have hcof := isGCofibration_ends (isGComplex_orbit (N := N) hX.1.isGComplex)
  have he' := (HomotopyEquivalent.of_iso (orbitConeIso (N := N) f)).symm.trans (he.orbit (N := N))
  refine ⟨C, hC, inferInstance, hk, fun q hq ↦ ?_, ?_⟩
  · obtain ⟨e⟩ := he'.nonempty_reducedHomology q
    refine @Equiv.subsingleton _ _ e.symm.toEquiv ?_
    rcases q with _ | q
    · have := hy 0 (by lia)
      exact (surjective_reducedHomologyMap_coneIncl_zero (orbitMap N f) hcof).subsingleton
    · obtain ⟨u, v, huv, -, -⟩ := exists_reducedHomology_cone_exact (orbitMap N f) hcof q
      have := hy (q + 1) hq
      have := hx q (by lia)
      refine subsingleton_of_forall_eq 0 fun z ↦ ?_
      obtain ⟨y, rfl⟩ := (huv z).1 (Subsingleton.elim _ _)
      rw [Subsingleton.elim y 0, map_zero]
  · obtain ⟨e⟩ := he'.nonempty_reducedHomology (n + 1)
    obtain ⟨u, v, huv, hu, hv⟩ := exists_reducedHomology_cone_exact (orbitMap N f) hcof n
    obtain ⟨l, hl⟩ := Module.projective_lifting_property v .id (hv (hy n (by lia)))
    exact ⟨e.symm ≪≫ₗ (huv.splitSurjectiveEquiv (hu (hx _ (by lia))) ⟨l, hl⟩).1⟩

variable (N)

omit [Finite (G ⧸ N)] in
include N in
/-- The classes of the suspensions of free orbits are additive in the number of orbits. -/
theorem freeSphereClass_add (r s : ℕ) :
    freeSphereClass hG (r + s) 2 = freeSphereClass hG r 2 + freeSphereClass hG s 2 := by
  obtain ⟨v, -⟩ := exists_orbitSphereBasis (G := G) N (Fin r) 1
  obtain ⟨w, -⟩ := exists_orbitSphereBasis (G := G) N (Fin s) 0
  have := Module.Projective.of_basis w
  obtain ⟨C, hC, _, hk, hz, ⟨e⟩⟩ := exists_freeClass_extension_lie (N := N)
    (isFreeFiniteTypeGComplex_iterSusp hG (Fin s) 2)
    (isFreeFiniteTypeGComplex_iterSusp hG (Fin r) 3) (n := 2)
    (fun _ hq ↦ subsingleton_reducedHomology_orbitSphere N (Fin s) 0 hq)
    fun _ hq ↦ subsingleton_reducedHomology_orbitSphere N (Fin r) 1 hq
  have h := freeClass_eq_freeSphereClass hG hC hz (((v.prod w).map e.symm).reindex finSumFinEquiv)
  change freeClass hC = freeSphereClass hG r (2 + 1) - freeSphereClass hG s 2 at hk
  rw [h, freeSphereClass_succ hG (r + s) 2, freeSphereClass_succ hG r 2] at hk
  rw [← neg_inj, hk]
  abel

/-- The subgroup of `K(𝔄_G(1))` generated by the class of `Σ² F_1`. -/
def freeSphereSubgroup : AddSubgroup (ConeGroup (IsFreeFiniteTypeGComplex (G := G))) :=
  AddSubgroup.zmultiples (freeSphereClass hG 1 2)

omit [Finite (G ⧸ N)] in
include N in
/-- The classes of `Σⁿ F_r` are multiples of the class of `Σ² F_1`. -/
theorem freeSphereClass_mem (r n : ℕ) : freeSphereClass hG r n ∈ freeSphereSubgroup hG := by
  have h₂ : freeSphereClass hG r 2 ∈ freeSphereSubgroup hG := by
    induction r with
    | zero =>
      have h := freeSphereClass_add hG N 0 0
      rw [left_eq_add.1 h]
      exact zero_mem _
    | succ r ih =>
      rw [freeSphereClass_add hG N]
      exact add_mem ih (AddSubgroup.mem_zmultiples _)
  induction n with
  | zero => rwa [← freeSphereClass_add_two]
  | succ n ih =>
    rw [freeSphereClass_succ]
    exact neg_mem ih

variable {N}

omit [Finite (G ⧸ N)] in
/-- **Stably free homology in one degree**: if the homology of `X/N` is concentrated in the degree
`n` and `H̃_n(X/N) × ℤ[G/N]^a ≅ ℤ[G/N]^b`, then `k(X)` is a multiple of the class of `Σ² F_1`. -/
theorem freeClass_mem_of_stablyFree_lie [ContinuousSMul G X] (hX : IsFreeFiniteTypeGComplex X)
    {n a b : ℕ} (h : ∀ q ≠ n, Subsingleton (reducedHomology (orbit N X) q))
    (e : (reducedHomology (orbit N X) n × (Fin a → ℤ[G ⧸ N])) ≃ₗ[ℤ[G ⧸ N]] (Fin b → ℤ[G ⧸ N])) :
    freeClass hX ∈ freeSphereSubgroup hG := by
  have hX₃ := hX.susp_lie.susp_lie.susp_lie
  have hX' := hX.isFreeComplex
  have hz (q : ℕ) (hq : q ≠ n + 2 + 1) : Subsingleton
      (reducedHomology (orbit N (coneSusp.obj (coneSusp.obj (coneSusp.obj X)))) q) := by
    refine hX'.susp.subsingleton_orbit_susp_susp fun p hp ↦ ?_
    rcases p with _ | p
    · exact subsingleton_reducedHomology_orbit_susp_zero hX.1.isGComplex
    · obtain ⟨e⟩ := nonempty_reducedHomology_orbit_susp (N := N) hX.1.isGComplex p
      have := h p (by lia)
      exact e.injective.subsingleton
  obtain ⟨e₁⟩ := nonempty_reducedHomology_orbit_susp (N := N) hX.1.isGComplex n
  obtain ⟨e₂⟩ := hX'.susp.nonempty_orbit_susp_susp (N := N) (n + 1)
  obtain ⟨w, -⟩ := exists_orbitSphereBasis (G := G) N (Fin a) n
  have := Module.Projective.of_basis w
  obtain ⟨C, hC, _, hk, hz', ⟨e₃⟩⟩ := exists_freeClass_extension_lie (N := N)
    (isFreeFiniteTypeGComplex_iterSusp hG (Fin a) (n + 2)) hX₃ (n := n + 2)
    (fun _ hq ↦ subsingleton_reducedHomology_orbitSphere N (Fin a) n hq) hz
  let e₄ := e₃ ≪≫ₗ LinearEquiv.prodCongr (e₂ ≪≫ₗ e₁) w.equivFun ≪≫ₗ e
  rw [freeClass_eq_freeSphereClass hG hC hz' (.ofEquivFun e₄),
    freeClass_susp_lie hX.susp_lie.susp_lie,
    freeClass_susp_susp_lie hX] at hk
  have h₁ := freeSphereClass_mem hG N b (n + 2 + 1)
  have h₂ : freeClass (isFreeFiniteTypeGComplex_iterSusp hG (Fin a) (n + 2)) ∈
      freeSphereSubgroup hG :=
    freeSphereClass_mem hG N a (n + 2)
  rw [hk] at h₁
  have h₃ := neg_mem (add_mem h₁ h₂)
  simpa using h₃

/-! ### Reduction to homology in one degree -/

omit [Finite (G ⧸ N)] in
/-- **Reduction to homology in one degree**: for every object `X` of `𝔄_G(1)` there is an object `Z`
such that the homology of `Z/N` is concentrated in one degree, where it is projective, and
`k(X) - k(Z)` is a multiple of the class of `Σ² F_1`. -/
theorem exists_freeClass_concentrated_lie (d : ℕ) : ∀ {X : PointedGSpace.{0} G}
    [ContinuousSMul G X] (hX : IsFreeFiniteTypeGComplex X) {n : ℕ}
    (K : RelGCWComplex G (univ : Set X) {X.pt}),
    K.skeletonLT (n + d + 1) = univ → (∀ q < n, Subsingleton (reducedHomology X q)) →
    ∃ (m : ℕ) (Z : PointedGSpace.{0} G) (hZ : IsFreeFiniteTypeGComplex Z) (_ : ContinuousSMul G Z),
      freeClass hX - freeClass hZ ∈ freeSphereSubgroup hG ∧
        (∀ q ≠ m, Subsingleton (reducedHomology (orbit N Z) q)) ∧
          Module.Projective ℤ[G ⧸ N] (reducedHomology (orbit N Z) m) := by
  induction d with
  | zero =>
    intro X _ hX n K hK h
    obtain ⟨K', hK'⟩ := exists_orbitComplex N K
    have hK'n : K'.skeletonLT (n + 1) = univ := by
      rw [hK', hK]
      exact image_univ_of_surjective orbitMk_surjective
    have h' := hX.isFreeComplex.subsingleton_orbit (N := N) h
    refine ⟨n, X, hX, inferInstance, by rw [sub_self]; exact zero_mem _, fun q hq ↦ ?_,
      projective_reducedHomology K' hK'n (stabilizer_orbit hX.stabilizer) h'⟩
    rcases hq.lt_or_gt with hq | hq
    · exact h' q hq
    · exact subsingleton_reducedHomology_of_dim K' hK'n (stabilizer_orbit hX.stabilizer) hq
  | succ d ih =>
    intro X _ hX n K hK h
    obtain ⟨K₁, hK₁⟩ := exists_complex_susp K hK
    obtain ⟨K₂, hK₂⟩ := exists_complex_susp K₁ hK₁
    have := hX.simplyConnected_lie
    obtain ⟨r, f, C, hC, _, -, -, hk, hz, KC, hKC⟩ := exists_freeClass_attach_lie hG
      hX.susp_lie.susp_lie (n := n) (N := n + 3 + d) (by lia) K₂ (by
        rw [show n + 3 + d + 1 = n + (d + 1) + 1 + 1 + 1 by lia]; exact hK₂) fun q hq ↦
        subsingleton_reducedHomology_susp_susp_lie hX fun p hp ↦ h p (by lia)
    obtain ⟨m, Z, hZ, _, hk', hz', hP⟩ := ih hC (n := n + 3) KC hKC hz
    refine ⟨m, Z, hZ, inferInstance, ?_, hz', hP⟩
    rw [freeClass_susp_susp_lie hX] at hk
    have h₁ : freeClass hX - freeClass hC ∈ freeSphereSubgroup hG := by
      rw [hk, sub_sub_cancel]
      exact freeSphereClass_mem hG N r (n + 2)
    simpa using add_mem h₁ hk'

/-! ### Injectivity -/

variable (N)

omit [PathConnectedSpace N] in
/-- The class of `Σ² F_1` is mapped to the class of `ℤ[G/N]`. -/
theorem ConeGroup.orbitClass_freeSphereClass :
    ConeGroup.orbitClass hG N (freeSphereClass hG 1 2) =
      SplitK0.of.{0} (finiteProjectiveModulesRegular ℤ[G ⧸ N]) := by
  obtain ⟨b, -⟩ := exists_orbitSphereBasis (G := G) N (Fin 1) 0
  refine (ConeGroup.orbitClass_freeClass hG N _).trans ?_
  refine (projectiveClass_eq_of_concentrated
    ⟨orbit N (iterSusp 2 (freeOrbits G (Fin 1))),
      (isFreeFiniteTypeGComplex_iterSusp hG (Fin 1) 2).orbit (N := N) hG⟩ 2
    (fun _ hq ↦ subsingleton_reducedHomology_orbitSphere N (Fin 1) 0 hq)
      (finiteProjectiveModulesRegular ℤ[G ⧸ N])
        (b.equivFun ≪≫ₗ LinearEquiv.funUnique (Fin 1) ℤ[G ⧸ N] ℤ[G ⧸ N])).trans (by simp)

/-- **The homomorphism `K(𝔄_G(1)) → K₀(ℤ[G/N])` is injective** if `N` is path connected. -/
theorem ConeGroup.injective_orbitClass : Injective (ConeGroup.orbitClass hG N) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨X, hX, rfl⟩ := exists_freeClass_eq_lie x
  have := hX.1.continuousSMul
  obtain ⟨K, M, hK⟩ := hX.1.exists_complex
  obtain ⟨m, Z, hZ, _, hk, hz, hP⟩ := exists_freeClass_concentrated_lie (N := N) hG M hX (n := 0) K
    (univ_subset_iff.1 (hK.symm.subset.trans (K.skeletonLT_mono (by lia)))) fun q hq ↦ by lia
  have hF := (hZ.orbit (N := N) hG).finite_reducedHomology m
  let P : (finiteProjectiveModules ℤ[G ⧸ N]).FullSubcategory :=
    ⟨reducedHomology (orbit N Z) m, finiteProjectiveModules_iff.2 ⟨hF, hP⟩⟩
  have hφZ : ConeGroup.orbitClass hG N (freeClass hZ) =
      (-1) ^ m • (SplitK0.of.{0} P : ProjectiveClassGroup ℤ[G ⧸ N]) :=
    (ConeGroup.orbitClass_freeClass hG N hZ).trans
      (projectiveClass_eq_of_concentrated ⟨_, hZ.orbit (N := N) hG⟩ m hz P (.refl _ _))
  obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.1 hk
  have hφ := congrArg (ConeGroup.orbitClass hG N) hc
  rw [map_zsmul, map_sub, hx, zero_sub, hφZ, orbitClass_freeSphereClass] at hφ
  have hP' : ∃ c' : ℤ, (SplitK0.of.{0} P : ProjectiveClassGroup ℤ[G ⧸ N]) =
      c' • SplitK0.of.{0} (finiteProjectiveModulesRegular ℤ[G ⧸ N]) := by
    refine ⟨-((-1) ^ m * c), ?_⟩
    rw [neg_smul, mul_smul, hφ, smul_neg, neg_neg, smul_smul, ← mul_pow]
    simp
  obtain ⟨c', hc'⟩ := hP'
  obtain ⟨a, b, ⟨e⟩⟩ := exists_stablyFree_of_eq_zsmul hc'
  have hXU : freeClass hX ∈ freeSphereSubgroup hG := by
    simpa using add_mem hk (freeClass_mem_of_stablyFree_lie hG hZ hz e)
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hXU
  have h0 : n • (SplitK0.of.{0} (finiteProjectiveModulesRegular ℤ[G ⧸ N]) :
      ProjectiveClassGroup ℤ[G ⧸ N]) = 0 := by
    rw [← orbitClass_freeSphereClass hG N, ← map_zsmul, hn, hx]
  have hn0 : n = 0 :=
    FiniteProjectiveModules.zsmul_of_finiteProjectiveModulesRegular_injective ℤ[G ⧸ N]
      (h0.trans (zero_smul ℤ _).symm)
  rw [← hn, hn0, zero_smul]

/-! ### Surjectivity -/

include hG in
/-- **Realization of projective modules**: every finitely generated projective module over the group
ring of `G/N` is the homology in degree `2` of `X/N` for an object `X` of `𝔄_G(1)` such that the
other homology groups of `X/N` vanish. -/
theorem exists_isFreeFiniteTypeGComplex_of_projective_lie (P : Type) [AddCommGroup P]
    [Module ℤ[G ⧸ N] P] [Module.Finite ℤ[G ⧸ N] P] [Module.Projective ℤ[G ⧸ N] P] :
    ∃ (X : PointedGSpace.{0} G) (_ : ContinuousSMul G X), IsFreeFiniteTypeGComplex X ∧
      (∀ q ≠ 2, Subsingleton (reducedHomology (orbit N X) q)) ∧
        Nonempty (reducedHomology (orbit N X) 2 ≃ₗ[ℤ[G ⧸ N]] P) := by
  obtain ⟨n, h⟩ := exists_injective_exact_of_projective (R := ℤ[G ⧸ N]) P
  let J := ℕ × Fin n
  let W := iterSusp 2 (freeOrbits G J)
  have hW : IsFreeComplex W := .iterSusp J 2
  have hF : IsFreeComplex (iterSusp 0 (freeOrbits G J)) := .iterSusp J 0
  have : SimplyConnectedSpace W := hF.simplyConnectedSpace_susp_susp
  obtain ⟨b, hb⟩ := exists_orbitSphereBasis (G := G) N J 0
  obtain ⟨ψ, π, h₁, h₂, h₃⟩ := h (reducedHomology (orbit N W) 2) b
  obtain ⟨f, hf⟩ := hW.exists_attach (N := N) (n := 0)
    (subsingleton_reducedHomology_iterSusp (G := G) J 2) fun j ↦ ψ (b j)
  have hψ : reducedHomologyMap (orbitMap N f) 2 = ψ := b.ext fun j ↦ by
    rw [hb]
    exact (hf j).trans (congrArg ψ (hb j))
  obtain ⟨C, hC, he⟩ := hW.exists_cone hW f
  have := hC.continuousSMul
  have : ContinuousSMul G (cone f) := continuousSMul_cone f
  have : ContinuousSMul (G ⧸ N) (cone (orbitMap N f)) := continuousSMul_cone _
  have hWz (q : ℕ) (hq : q ≠ 2) : Subsingleton (reducedHomology (orbit N W) q) :=
    subsingleton_reducedHomology_orbitSphere N J 0 hq
  have hz (q : ℕ) (hq : q ≠ 2) : Subsingleton (reducedHomology (orbit N C) q) := by
    refine hW.subsingleton_orbit_cone f he q ?_ ?_
    · have := hWz q hq
      exact surjective_to_subsingleton _
    · intro p hp
      by_cases hp2 : p = 2
      · subst hp2
        exact hψ ▸ h₁
      · have := hWz p hp2
        exact injective_of_subsingleton _
  have hcof := isGCofibration_ends (isGComplex_orbit (N := N) hW.isGComplex)
  have hs : Surjective (reducedHomologyMap (coneIncl (orbitMap N f)) 2) :=
    have := hWz 1 (by lia)
    surjective_reducedHomologyMap_coneIncl (orbitMap N f) hcof 1 (injective_of_subsingleton _)
  have hex := exact_reducedHomologyMap_coneIncl (orbitMap N f) hcof 2
  rw [hψ] at hex
  obtain ⟨e⟩ := ((HomotopyEquivalent.of_iso (orbitConeIso (N := N) f)).symm.trans
    (he.orbit (N := N))).nonempty_reducedHomology 2
  let e' : reducedHomology (orbit N C) 2 ≃ₗ[ℤ[G ⧸ N]] P :=
    e.symm ≪≫ₗ (hex.linearEquivOfSurjective hs).symm ≪≫ₗ h₂.linearEquivOfSurjective h₃
  refine ⟨C, inferInstance, hC.isFreeFiniteTypeGComplex (N := N) hG fun q ↦ ?_, hz, ⟨e'⟩⟩
  by_cases hq : q = 2
  · subst hq
    have : Module.Finite ℤ P := Module.Finite.trans ℤ[G ⧸ N] P
    exact (Module.Finite.congr_int e'.toAddEquiv).2 this
  · have := hz q hq
    infer_instance

/-- **The homomorphism `K(𝔄_G(1)) → K₀(ℤ[G/N])` is surjective** if `N` is path connected. -/
theorem ConeGroup.surjective_orbitClass : Surjective (ConeGroup.orbitClass hG N) :=
  SplitK0.surjective_of_forall_of_mem_range fun P ↦ by
    obtain ⟨h₁, h₂⟩ := finiteProjectiveModules_iff.1 P.property
    obtain ⟨X, _, hX, hz, ⟨e⟩⟩ := exists_isFreeFiniteTypeGComplex_of_projective_lie hG N P.obj
    exact ⟨freeClass hX, (ConeGroup.orbitClass_freeClass hG N hX).trans
      ((projectiveClass_eq_of_concentrated ⟨_, hX.orbit (N := N) hG⟩ 2 hz P e).trans (by simp))⟩

/-- **The class of the orbit space**: for a path connected open normal subgroup `N` of finite index
the homomorphism `K(𝔄_G(1)) → K₀(ℤ[G/N])` is bijective. -/
theorem ConeGroup.bijective_orbitClass : Bijective (ConeGroup.orbitClass hG N) :=
  ⟨ConeGroup.injective_orbitClass hG N, ConeGroup.surjective_orbitClass hG N⟩

/-- **The isomorphism `K(𝔄_G(1)) ≅ K₀(ℤ[G/N])`** for a path connected open normal subgroup `N` of
finite index: `k(X)` is mapped to the class of the reduced singular chains of `X/N`. -/
def ConeGroup.orbitClassEquiv : ConeGroup (IsFreeFiniteTypeGComplex (G := G)) ≃+
    ProjectiveClassGroup ℤ[G ⧸ N] :=
  AddEquiv.ofBijective _ (ConeGroup.bijective_orbitClass hG N)

/-- The value of the isomorphism at `k(X)` is the class of the reduced singular chains of `X/N`. -/
theorem ConeGroup.orbitClassEquiv_freeClass (hX : IsFreeFiniteTypeGComplex X) :
    ConeGroup.orbitClassEquiv hG N (freeClass hX) =
      projectiveClass ⟨orbit N X, hX.orbit (N := N) hG⟩ :=
  ConeGroup.orbitClass_freeClass hG N hX

end TopComb
