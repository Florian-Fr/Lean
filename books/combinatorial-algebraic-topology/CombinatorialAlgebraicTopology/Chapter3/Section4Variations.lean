module

public import CombinatorialAlgebraicTopology.Chapter3.Section2Examples
public import CombinatorialAlgebraicTopology.Chapter3.Section4Cohomology
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
public import TopComb.Cohomology.Projective.RealPlaneIntegral
public import TopComb.Simplicial.SingularFreeChains
public import TopComb.Trisp.CyclesBoundaries
public import TopComb.Trisp.EulerCharacteristic
public import TopComb.Trisp.ReducedCohomology

/-!
# Chapter 3, Section 4: Reduced homology, coefficients and singular homology

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 3.4, pp. 46–50: Definitions 3.20 and
3.21 with the table for the real projective plane, Example 3.23, Remark 3.24 and Definition 3.25.
Definition 3.22 and Theorem 3.26 are in `Chapter3.Section4Cohomology`.

The trisp without simplices is the empty complex, whose only simplex is the empty one. The void
complex, which does not even contain the empty simplex, is not a trisp here.
-/

@[expose] public section

open CategoryTheory Limits TopComb TopComb.GluingData Module AbstractSimplicialComplex TauCeti

open scoped Simplicial

universe u

namespace CombinatorialAlgebraicTopology

/-! ### Reduced homology -/

section Reduced

variable (S : GluingData.{u}) (k : Type u) [CommRing k]

/-- **Definition 3.20** (p. 46): the reduced homology of a trisp in degrees `n ≥ 0` is the quotient
of the reduced cycles by the boundaries. The reduced cycles in degree `0` are the chains whose sum
of coefficients is zero, and in positive degrees they are the cycles. -/
theorem definition_3_20 (n : ℕ) :
    Function.Surjective (S.reducedChainClass k n) ∧
    (∀ z, S.reducedChainClass k n z = 0 ↔ (z : S.Simplex n →₀ k) ∈ S.chainBoundaries k n) ∧
    S.reducedChainCycles k 0 =
      LinearMap.ker (Finsupp.linearCombination k fun _ : S.Simplex 0 => (1 : k)) ∧
    S.reducedChainCycles k (n + 1) = LinearMap.ker (S.boundary k n) :=
  ⟨S.reducedChainClass_surjective k n, S.reducedChainClass_eq_zero_iff k, rfl, rfl⟩

/-- **Definition 3.20** (p. 46), degree `-1`: the reduced homology in degree `-1` is the quotient of
the ring, which is the module of `(-1)`-chains, by the image of the augmentation, which sends every
vertex to `1`. -/
theorem definition_3_20_neg_one :
    Function.Surjective (S.reducedClassNegOne k) ∧
    ∀ r : k, S.reducedClassNegOne k r = 0 ↔
      r ∈ LinearMap.range (Finsupp.linearCombination k fun _ : S.Simplex 0 => (1 : k)) :=
  ⟨S.reducedClassNegOne_surjective k, S.reducedClassNegOne_eq_zero_iff k⟩

/-- **The comparison of reduced and nonreduced homology** (p. 46): in positive degrees they are
isomorphic. If the trisp has a vertex, then `H₀` is the product of the reduced homology and of the
ring, and the reduced homology in degree `-1` is zero. For the trisp without simplices all homology
groups and all reduced homology groups in degrees `n ≥ 0` vanish, and the reduced homology in degree
`-1` is the ring. -/
theorem section_3_4_reduced :
    (∀ n, Nonempty ((S.reducedHomology (ModuleCat.of k k) (n + 1) : ModuleCat.{u} k) ≅
      S.homologyModule k (n + 1))) ∧
    (Nonempty (S.Simplex 0) →
      Nonempty (S.homologyModule k 0 ≃ₗ[k]
        (S.reducedHomology (ModuleCat.of k k) 0 : ModuleCat.{u} k) × k) ∧
      Subsingleton (S.reducedHomologyNegOne k)) ∧
    ((∀ n, IsEmpty (S.Simplex n)) →
      (∀ n, Subsingleton (S.homologyModule k n)) ∧
      (∀ n, Subsingleton (S.reducedHomology (ModuleCat.of k k) n : ModuleCat.{u} k)) ∧
      Nonempty (S.reducedHomologyNegOne k ≃ₗ[k] k)) :=
  ⟨fun n => ⟨S.reducedHomologySuccIso (ModuleCat.of k k) n⟩,
    fun _ => ⟨S.nonempty_homologyModule_zero_equiv k, S.subsingleton_reducedHomologyNegOne k⟩,
    fun h => ⟨fun n => have := h n; S.subsingleton_homologyModule_of_isEmpty k,
      fun n => have := h n; (S.reducedChainClass_surjective k n).subsingleton,
      have := h 0; ⟨(S.reducedHomologyNegOneEquivOfIsEmpty k).symm⟩⟩⟩

/-- **Reduced Betti numbers and the reduced Euler characteristic** (p. 46): for a trisp with a
vertex and with finitely many vertices, the rank of `H₀` is larger by one than the rank of the
reduced homology in degree `0`. The reduced Euler characteristic is the Euler characteristic
minus `1`. -/
theorem section_3_4_reduced_betti [IsDomain k] [IsNoetherianRing k] [Finite (S.Simplex 0)]
    [Nonempty (S.Simplex 0)] :
    finrank k (S.homologyModule k 0) =
      finrank k (S.reducedHomology (ModuleCat.of k k) 0 : ModuleCat.{u} k) + 1 ∧
    reducedTrispEulerChar S.toSSet = trispEulerChar S.toSSet - 1 := by
  refine ⟨?_, rfl⟩
  obtain ⟨e⟩ := S.nonempty_homologyModule_zero_equiv k
  have : Module.Finite k (S.homologyModule k 0) :=
    Module.Finite.of_surjective _ (S.chainClass_surjective k 0)
  have : Module.Finite k (S.reducedHomology (ModuleCat.of k k) 0 : ModuleCat.{u} k) :=
    Module.Finite.of_surjective _ (S.reducedChainClass_surjective k 0)
  have h := (LinearMap.snd k (S.reducedHomology (ModuleCat.of k k) 0 :
    ModuleCat.{u} k) k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 LinearMap.snd_surjective,
    finrank_top, finrank_self, LinearMap.ker_snd,
    LinearMap.finrank_range_of_inj LinearMap.inl_injective] at h
  rw [e.finrank_eq, ← h, add_comm]

end Reduced

/-! ### Other coefficients -/

section Coefficients

/-- **Definition 3.21** (p. 47): the homology of a trisp with coefficients in a commutative ring is
the quotient of the module of the cycles by the module of the boundaries. -/
theorem definition_3_21 (S : GluingData.{u}) (R : Type u) [CommRing R] (n : ℕ) :
    S.chainBoundaries R n ≤ S.chainCycles R n ∧
    Function.Surjective (S.chainClass R n) ∧
    ∀ z, S.chainClass R n z = 0 ↔ (z : S.Simplex n →₀ R) ∈ S.chainBoundaries R n :=
  ⟨S.chainBoundaries_le_chainCycles R n, S.chainClass_surjective R n, S.chainClass_eq_zero_iff R⟩

/-- The singular homology of a space with coefficients in a commutative ring. -/
private noncomputable abbrev sing (k : Type) [CommRing k] (X : Type) [TopologicalSpace X] (n : ℕ) :
    ModuleCat.{0} k :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
    (TopCat.of X)

private noncomputable def singEquiv {S : GluingData.{0}} (k : Type) [CommRing k] {X : Type}
    [TopologicalSpace X] (e : S.Space ≃ₜ X) (n : ℕ) : S.homologyModule k n ≃ₗ[k] sing k X n :=
  (S.homologyIso (ModuleCat.of k k) n ≪≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).mapIso (TopCat.isoOfHomeo (Y := TopCat.of X) e)).toLinearEquiv

private theorem nonempty_sing_projectivePlane {k : Type} [CommRing k] (h2 : (2 : k) = 0) (n : ℕ)
    (hn : n ≤ 2) : Nonempty (sing k (RealProjectiveSpace 2) n ≃ₗ[k] k) := by
  interval_cases n
  · exact ⟨RealProjectiveSpace.singularHomologyZeroLinearEquiv k⟩
  · exact ⟨(RealProjectiveSpace.singularHomologyLinearEquivOfOdd k odd_one one_lt_two).trans
      (Submodule.quotEquivOfEqBot _ (Submodule.span_singleton_eq_bot.2 h2))⟩
  · refine ⟨(RealProjectiveSpace.singularHomologyLinearEquivOfEven k even_two two_ne_zero
      le_rfl).trans (LinearEquiv.ofTop _ (LinearMap.ker_eq_top.2 ?_))⟩
    rw [h2, LinearMap.toSpanSingleton_zero]

/-- **The table on p. 47**: if the space of a trisp is homeomorphic to the real projective plane,
then the integral homology groups are `ℤ`, `ℤ₂`, `0` in the degrees `0`, `1`, `2`, and the homology
groups with coefficients in the field with two elements are one-dimensional in these degrees. In
higher degrees the homology vanishes. -/
theorem section_3_4_projective_plane {S : GluingData.{0}} (e : S.Space ≃ₜ RealProjectiveSpace 2) :
    Nonempty (S.homologyModule ℤ 0 ≃ₗ[ℤ] ℤ) ∧
    Nonempty (S.homologyModule ℤ 1 ≃ₗ[ℤ] ZMod 2) ∧
    (∀ n, 2 ≤ n → Subsingleton (S.homologyModule ℤ n)) ∧
    (∀ n, n ≤ 2 → Nonempty (S.homologyModule (ZMod 2) n ≃ₗ[ZMod 2] ZMod 2)) ∧
    ∀ n, 2 < n → Subsingleton (S.homologyModule (ZMod 2) n) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  refine ⟨⟨(singEquiv ℤ e 0).trans (RealProjectiveSpace.singularHomologyZeroLinearEquiv ℤ)⟩,
    ⟨(singEquiv ℤ e 1).trans
      (RealProjectiveSpace.singularHomologyIntLinearEquivOfOdd odd_one one_lt_two)⟩,
    fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · refine (singEquiv ℤ e n).toEquiv.subsingleton_congr.2 (ModuleCat.subsingleton_of_isZero ?_)
    rcases hn.eq_or_lt with rfl | hn
    · exact RealProjectiveSpace.isZero_singularHomology_int_of_even even_two two_ne_zero
    · exact RealProjectiveSpace.isZero_singularHomology_of_lt ℤ hn
  · obtain ⟨f⟩ := nonempty_sing_projectivePlane h2 n hn
    exact ⟨(singEquiv (ZMod 2) e n).trans f⟩
  · exact (singEquiv (ZMod 2) e n).toEquiv.subsingleton_congr.2
      (ModuleCat.subsingleton_of_isZero (RealProjectiveSpace.isZero_singularHomology_of_lt _ hn))

end Coefficients

/-! ### Cohomology -/

section Cohomology

open scoped Classical in
/-- The dual cochain `σ*` of a simplex: it has the value `1` on `σ` and `0` on the other
simplices. -/
noncomputable def dualCochain {S : GluingData.{u}} {n : ℕ} (σ : S.Simplex n) : S.Simplex n → ℤ :=
  Pi.single σ 1

open scoped Classical in
private theorem dualCochain_comp {S : GluingData.{u}} {n m : ℕ} (v : Fin m ≃ S.Simplex n)
    (i j : Fin m) : dualCochain (v i) (v j) = if i = j then 1 else 0 := by
  rw [dualCochain, Pi.single_apply]
  exact if_congr (v.injective.eq_iff.trans eq_comm) rfl rfl

/-- **Example 3.23** (pp. 48–49), the hollow triangle. The vertices are `v 0`, `v 1`, `v 2`, and the
edges are `e 0 = [v 0, v 1]`, `e 1 = [v 1, v 2]` and `e 2 = [v 0, v 2]`. The formulas describe the
coboundaries of the dual cochains of the vertices; the `0`-cocycles are generated by the sum of the
dual cochains of the vertices, that is, by the constant function `1`; and the first cohomology group
is `ℤ`, generated by the class of `[v 0, v 1]*`. -/
theorem example_3_23 : ∃ (v : Fin 3 ≃ (simplexBoundaryGluing 1).Simplex 0)
    (e : Fin 3 ≃ (simplexBoundaryGluing 1).Simplex 1),
    (∀ i, (simplexBoundaryGluing 1).boundary ℤ 0 (Finsupp.single (e i) 1) =
      -Finsupp.single (v (![0, 1, 0] i)) 1 + Finsupp.single (v (![1, 2, 2] i)) 1) ∧
    (∀ f : (simplexBoundaryGluing 1).Simplex 0 → ℤ, f = f (v 0) • dualCochain (v 0) +
      f (v 1) • dualCochain (v 1) + f (v 2) • dualCochain (v 2)) ∧
    (simplexBoundaryGluing 1).coboundary ℤ ℤ 0 (dualCochain (v 0)) =
      -dualCochain (e 0) - dualCochain (e 2) ∧
    (simplexBoundaryGluing 1).coboundary ℤ ℤ 0 (dualCochain (v 1)) =
      dualCochain (e 0) - dualCochain (e 1) ∧
    (simplexBoundaryGluing 1).coboundary ℤ ℤ 0 (dualCochain (v 2)) =
      dualCochain (e 2) + dualCochain (e 1) ∧
    (simplexBoundaryGluing 1).cocycles ℤ ℤ 0 = Submodule.span ℤ
      {dualCochain (v 0) + dualCochain (v 1) + dualCochain (v 2)} ∧
    Nonempty ((simplexBoundaryGluing 1).cohomology ℤ ℤ 0 ≃ₗ[ℤ] ℤ) ∧
    (∃ (φ : (simplexBoundaryGluing 1).cohomology ℤ ℤ 1 ≃ₗ[ℤ] ℤ)
      (z : (simplexBoundaryGluing 1).cocycles ℤ ℤ 1),
        (z : (simplexBoundaryGluing 1).Simplex 1 → ℤ) = dualCochain (e 0) ∧
          φ (Submodule.Quotient.mk z) = 1) ∧
    ∀ n, 2 ≤ n → Subsingleton ((simplexBoundaryGluing 1).cohomology ℤ ℤ n) := by
  obtain ⟨v, e, h2, hb, -⟩ := example_3_15_1_chains
  have hd : ∀ (f : (simplexBoundaryGluing 1).Simplex 0 → ℤ) i,
      (simplexBoundaryGluing 1).coboundary ℤ ℤ 0 f (e i) =
        -f (v (![0, 1, 0] i)) + f (v (![1, 2, 2] i)) := fun f i => by
    have h := linearCombination_coboundary ℤ f (Finsupp.single (e i) 1)
    rw [hb] at h
    simpa using h
  have hv := dualCochain_comp v
  have he := dualCochain_comp e
  have hf : ∀ f : (simplexBoundaryGluing 1).Simplex 0 → ℤ, f = f (v 0) • dualCochain (v 0) +
      f (v 1) • dualCochain (v 1) + f (v 2) • dualCochain (v 2) := fun f => by
    funext x
    obtain ⟨j, rfl⟩ := v.surjective x
    fin_cases j <;> simp [hv]
  have hempty : ∀ n, 2 ≤ n → IsEmpty ((simplexBoundaryGluing 1).Simplex n) := fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h2 m
  have hker : (simplexBoundaryGluing 1).cocycles ℤ ℤ 0 = Submodule.span ℤ
      {dualCochain (v 0) + dualCochain (v 1) + dualCochain (v 2)} := by
    ext f
    rw [Submodule.mem_span_singleton]
    constructor
    · intro h
      have h0 := (hd f 0).symm.trans (congrFun h (e 0))
      have h1 := (hd f 1).symm.trans (congrFun h (e 1))
      have h01 : f (v 1) = f (v 0) := by
        simp at h0
        omega
      have h12 : f (v 2) = f (v 1) := by
        simp at h1
        omega
      refine ⟨f (v 0), ?_⟩
      conv_rhs => rw [hf f, h12, h01]
      rw [smul_add, smul_add]
    · rintro ⟨a, rfl⟩
      refine Submodule.smul_mem _ _ (funext fun x => ?_)
      obtain ⟨j, rfl⟩ := e.surjective x
      rw [hd]
      fin_cases j <;> simp [hv]
  refine ⟨v, e, hb, hf, ?_, ?_, ?_, hker, ?_, ?_, fun n hn => ?_⟩
  · funext x
    obtain ⟨j, rfl⟩ := e.surjective x
    rw [hd]
    fin_cases j <;> simp [hv, he]
  · funext x
    obtain ⟨j, rfl⟩ := e.surjective x
    rw [hd]
    fin_cases j <;> simp [hv, he]
  · funext x
    obtain ⟨j, rfl⟩ := e.surjective x
    rw [hd]
    fin_cases j <;> simp [hv, he]
  · obtain ⟨-, ⟨ψ⟩, -⟩ := definition_3_22 (simplexBoundaryGluing 1) ℤ ℤ 0
    have hc : dualCochain (v 0) + dualCochain (v 1) + dualCochain (v 2) ≠ 0 := fun h => by
      have := congrFun h (v 0)
      simp [hv] at this
    exact ⟨ψ.trans ((LinearEquiv.ofEq _ _ hker).trans
      (LinearEquiv.toSpanNonzeroSingleton ℤ _ _ hc).symm)⟩
  · have h2' := hempty 2 le_rfl
    have hz : ∀ f, f ∈ (simplexBoundaryGluing 1).cocycles ℤ ℤ 1 := fun f =>
      funext fun x => (h2'.false x).elim
    let φ : (simplexBoundaryGluing 1).cocycles ℤ ℤ 1 →ₗ[ℤ] ℤ :=
      (LinearMap.proj (R := ℤ) (φ := fun _ : (simplexBoundaryGluing 1).Simplex 1 => ℤ) (e 0) +
        LinearMap.proj (e 1) - LinearMap.proj (e 2)) ∘ₗ
        ((simplexBoundaryGluing 1).cocycles ℤ ℤ 1).subtype
    have hφ : ∀ z, φ z = z.1 (e 0) + z.1 (e 1) - z.1 (e 2) := fun _ => rfl
    have hz1 : φ ⟨dualCochain (e 0), hz _⟩ = 1 := by
      rw [hφ]
      simp [he]
    have hs : Function.Surjective φ := fun a =>
      ⟨a • ⟨dualCochain (e 0), hz _⟩, by rw [map_smul, hz1, smul_eq_mul, mul_one]⟩
    have hk : ((simplexBoundaryGluing 1).coboundaries ℤ ℤ 1).submoduleOf
        ((simplexBoundaryGluing 1).cocycles ℤ ℤ 1) = LinearMap.ker φ := by
      ext z
      rw [LinearMap.mem_ker, hφ]
      constructor
      · rintro ⟨f, hf⟩
        have hf' : ∀ x, (simplexBoundaryGluing 1).coboundary ℤ ℤ 0 f x = z.1 x := congrFun hf
        rw [← hf', ← hf', ← hf', hd, hd, hd]
        simp
      · intro h
        refine ⟨fun x => ![0, z.1 (e 0), z.1 (e 2)] (v.symm x), funext fun x => ?_⟩
        obtain ⟨j, rfl⟩ := e.surjective x
        rw [hd]
        fin_cases j
        · simp
        · simp
          omega
        · simp
    exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (φ.quotKerEquivOfSurjective hs),
      ⟨dualCochain (e 0), hz _⟩, rfl, hz1⟩
  · have := hempty n hn
    exact (Submodule.mkQ_surjective _).subsingleton

private noncomputable def singCohomologyEquiv {S : GluingData.{0}} {X : Type} [TopologicalSpace X]
    (e : S.Space ≃ₜ X) (n : ℕ) : S.cohomology ℤ ℤ n ≃+
      (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n :=
  (S.cohomologyIsoSingular ℤ ℤ n ≪≫
    (singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n).mapIso
      (TopCat.isoOfHomeo (Y := TopCat.of X) e).symm.op).toLinearEquiv.toAddEquiv

/-- **The table on p. 49**: if the space of a trisp is homeomorphic to the real projective plane,
then the integral cohomology groups are `ℤ`, `0`, `ℤ₂` in the degrees `0`, `1`, `2`, and they vanish
in higher degrees. The integral homology groups are in `section_3_4_projective_plane`. -/
theorem section_3_4_projective_plane_cohomology {S : GluingData.{0}}
    (e : S.Space ≃ₜ RealProjectiveSpace 2) :
    Nonempty (S.cohomology ℤ ℤ 0 ≃+ ℤ) ∧
    Subsingleton (S.cohomology ℤ ℤ 1) ∧
    Nonempty (S.cohomology ℤ ℤ 2 ≃+ ZMod 2) ∧
    ∀ n, 2 < n → Subsingleton (S.cohomology ℤ ℤ n) := by
  obtain ⟨e₀⟩ := nonempty_realProjectivePlaneCohomology_zero
  obtain ⟨e₂⟩ := nonempty_realProjectivePlaneCohomology_two
  exact ⟨⟨(singCohomologyEquiv e 0).trans e₀⟩,
    (singCohomologyEquiv e 1).toEquiv.subsingleton_congr.2
      subsingleton_realProjectivePlaneCohomology_one,
    ⟨(singCohomologyEquiv e 2).trans e₂⟩, fun n hn =>
      (singCohomologyEquiv e n).toEquiv.subsingleton_congr.2
        (subsingleton_realProjectivePlaneCohomology hn)⟩

/-- **Remark 3.24** (p. 49): the reduced cohomology of a trisp with coefficients in a module over a
commutative ring. In degree `0` it is the quotient of the cocycles by the constant functions, and in
positive degrees it is the cohomology. It is the cohomology of the complex of homomorphisms from the
augmented chain complex to the module; the degrees of the augmented complex are shifted by one. If
the trisp has a vertex, then the cohomology in degree `0` is the product of the reduced cohomology
and of the module, and the coboundary map from degree `-1` to degree `0` is injective. The
unreduced cohomology with coefficients in a module over a commutative ring is in
`definition_3_22`. -/
theorem remark_3_24 (S : GluingData.{u}) (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M]
    [Module k M] :
    S.reducedCohomology k M 0 = (S.cocycles k M 0 ⧸
      (LinearMap.range (S.constantCochain k M)).submoduleOf (S.cocycles k M 0)) ∧
    (∀ n, S.reducedCohomology k M (n + 1) = S.cohomology k M (n + 1)) ∧
    (∀ n, Nonempty (((S.augmentedChainComplex (ModuleCat.of k k)).linearYonedaObj k
      (ModuleCat.of k M)).homology (n + 1) ≅ ModuleCat.of k (S.reducedCohomology k M n))) ∧
    (Nonempty (S.Simplex 0) → Nonempty (S.cohomology k M 0 ≃ₗ[k] S.reducedCohomology k M 0 × M) ∧
      Function.Injective (S.constantCochain k M)) :=
  ⟨rfl, S.reducedCohomology_succ k M, fun n => ⟨S.reducedCohomologyIso k M n⟩,
    fun h => ⟨S.nonempty_cohomology_zero_equiv k M, fun _ _ hm => congrFun hm h.some⟩⟩

end Cohomology

/-! ### Singular homology -/

section Singular

variable (X : TopCat.{u}) (R : Type u) [CommRing R]

/-- **Definition 3.25** (p. 50): the singular homology of a space with coefficients in a commutative
ring is the quotient of the singular cycles by the singular boundaries. The singular `n`-chains are
the finite linear combinations of the continuous maps from the standard `n`-simplex to the space.
The boundary of a singular simplex `σ` is the alternating sum of the composites of `σ` with the
inclusions `d i` of the faces of the standard simplex, where `d i` misses the vertex `i`. All
`0`-chains are cycles, and in positive degrees the cycles are the kernel of the boundary map. -/
theorem definition_3_25 (n : ℕ) :
    (∀ σ : C(Convexity.StdSimplex ℝ (Fin (n + 2)), X),
      singularBoundary X R n (Finsupp.single σ 1) = ∑ i : Fin (n + 2),
        (-1 : ℤ) ^ i.val • Finsupp.single (σ.comp (simplexFaceMap i)) 1) ∧
    singularCycles X R 0 = ⊤ ∧
    singularCycles X R (n + 1) = LinearMap.ker (singularBoundary X R n) ∧
    Function.Surjective (singularCycleClass X R n) ∧
    ∀ z, singularCycleClass X R n z = 0 ↔
      (z : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) →₀ R) ∈
        LinearMap.range (singularBoundary X R n) :=
  ⟨singularBoundary_single X R, rfl, rfl, singularCycleClass_surjective X R n,
    singularCycleClass_eq_zero_iff X R⟩

/-- **The first properties of singular homology** (p. 50). Homeomorphic spaces have isomorphic
singular homology groups. A continuous map `f` induces homomorphisms of the singular homology
groups; they send the class of a cycle to the class of its image under the composition of the
singular simplices with `f`, which commutes with the boundary maps. -/
theorem section_3_4_singular {X Y : TopCat.{u}} (n : ℕ) :
    ((X ≃ₜ Y) → Nonempty
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).obj X ≅
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
            (ModuleCat.of R R)).obj Y)) ∧
    ∀ f : X ⟶ Y,
      (∀ σ : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X),
        singularPushforward R f n (Finsupp.single σ 1) = Finsupp.single (f.hom.comp σ) 1) ∧
      singularBoundary Y R n ∘ₗ singularPushforward R f (n + 1) =
        singularPushforward R f n ∘ₗ singularBoundary X R n ∧
      ∀ z : singularCycles X R n, ∃ hz : singularPushforward R f n z.1 ∈ singularCycles Y R n,
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).map f (singularCycleClass X R n z) =
            singularCycleClass Y R n ⟨_, hz⟩ :=
  ⟨fun e => ⟨((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).mapIso (TopCat.isoOfHomeo e)⟩,
    fun f => ⟨fun σ => singularPushforward_single R f σ, singularBoundary_comp_pushforward R f n,
      singularHomologyMap_singularCycleClass R f⟩⟩

end Singular

end CombinatorialAlgebraicTopology
