module

public import TopComb.GCW.CellularComparison.Cohomology
public import TopComb.GCW.FreeExtension
public import TopComb.Mackey.BredonHomology.Projective
public import TopComb.Mackey.OrdinaryTheory.CoefficientChains
public import TopComb.Mackey.OrdinaryTheory.Uniqueness

/-!
# Singular chains of a relatively free `G`-complex

Let `(X, A)` be a relative `G`-complex of a discrete group `G`. The relative singular chains
`S(X, A)` form a complex of `ℤ[G]`-modules with generators the singular simplices of `X`, those of
`A` being zero. If `G` acts freely on `X ∖ A`, then these modules are projective
(`RelGCWComplex.projective_singularRep`), and the equivariant quasi-isomorphism from the cellular
chains induces an isomorphism from the cohomology of the complex `Hom_G(S(X, A), M)` to the
equivariant cellular cohomology (`RelGCWComplex.singularCellularCohomologyIso`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite Simplicial TopPair

namespace TopComb

open GSpacePair

namespace RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D)

/-- The action of `G` on the pair `(C, D)`. -/
def pairAction : letI := K.toRelCWComplex; PairAction G (TauCeti.complexBasePair C) :=
  letI := K.toRelCWComplex
  complexPairAction C K.smulHom K.isCellular_smulHom K.smulHom_one K.smulHom_mul

/-- The relative singular chains `S(C, D)` as a complex of `ℤ[G]`-modules. -/
def singularRep : ChainComplex (Rep ℤ G) ℕ :=
  letI := K.toRelCWComplex
  pairActionComplex K.pairAction ℤ

/-- The simplex of the singular set given by a continuous map from the standard simplex. -/
def toAmbient (n : ℕ) : letI := K.toRelCWComplex
    K.spacePair.Simplex n ≃ (TauCeti.complexBasePair C).AmbientSimplex n :=
  ((TopCat.of C).toSSetObjEquiv (op ⦋n⦌)).symm

/-- The generator of the relative singular chains given by a singular simplex. -/
def singularGen (n : ℕ) (s : K.spacePair.Simplex n) : K.singularRep.X n :=
  letI := K.toRelCWComplex
  (TauCeti.complexBasePair C).coeffClass ℤ n (K.toAmbient n s) 1

theorem toAmbient_mem (n : ℕ) (s : K.spacePair.Simplex n) :
    letI := K.toRelCWComplex
    K.toAmbient n s ∈ (TauCeti.complexBasePair C).subSimplices n ↔
      s ∈ K.spacePair.simplexSub n := by
  let := K.toRelCWComplex
  rw [subSimplices,
    (TauCeti.complexBasePair C).isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff,
    TopPair.range_ofInclusion_map]
  have hD : (Topology.RelCWComplex.skeletonLT C ((0 : ℕ) : ℕ∞) : Set X) = D := by
    rw [Nat.cast_zero, Topology.RelCWComplex.skeletonLT_zero_eq_base]
  constructor
  · intro h z
    have := h ⟨z, rfl⟩
    exact hD.subset this
  · rintro h _ ⟨z, rfl⟩
    exact hD.symm.subset (h z)

theorem singularGen_eq_zero {n : ℕ} {s : K.spacePair.Simplex n}
    (h : s ∈ K.spacePair.simplexSub n) : K.singularGen n s = 0 := by
  let := K.toRelCWComplex
  exact DFunLike.congr_fun (coeffClass_eq_zero ((K.toAmbient_mem n s).2 h)) 1

theorem singularGen_smul (n : ℕ) (g : G) (s : K.spacePair.Simplex n) :
    (K.singularRep.X n).ρ g (K.singularGen n s) = K.singularGen n (g • s) := by
  let := K.toRelCWComplex
  refine (coeffClass_map (K.pairAction.toHom g) (K.toAmbient n s) (1 : ℤ)).trans ?_
  have h : Hom.fst (K.pairAction.toHom g) = K.smulHom g :=
    TauCeti.complexBasePairMap_fst C C (K.isCellular_smulHom g)
  rw [h]
  rfl

theorem singularGen_d (n : ℕ) (s : K.spacePair.Simplex (n + 1)) :
    (K.singularRep.d (n + 1) n).hom (K.singularGen (n + 1) s) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • K.singularGen n (K.spacePair.face n i s) := by
  let := K.toRelCWComplex
  refine (pairActionComplex_d_apply K.pairAction ℤ n _).trans ?_
  exact coeffClass_d (K.toAmbient (n + 1) s) (1 : ℤ)

section Lift

variable {K} {n : ℕ} {B : Type} [AddCommGroup B]

theorem singularRep_addHom_ext {φ ψ : K.singularRep.X n →+ B}
    (h : ∀ s, φ (K.singularGen n s) = ψ (K.singularGen n s)) : φ = ψ := by
  let := K.toRelCWComplex
  refine coeff_hom_ext (K := ℤ) (P := TauCeti.complexBasePair C) (φ := φ) (ψ := ψ) fun σ k => ?_
  obtain ⟨s, rfl⟩ := (K.toAmbient n).surjective σ
  refine DFunLike.congr_fun (AddMonoidHom.ext_int
    (f := φ.comp ((TauCeti.complexBasePair C).coeffClass ℤ n (K.toAmbient n s)))
    (g := ψ.comp ((TauCeti.complexBasePair C).coeffClass ℤ n (K.toAmbient n s))) (h s)) k

theorem exists_singularRep_lift (b : K.spacePair.Simplex n → B)
    (hb : ∀ s ∈ K.spacePair.simplexSub n, b s = 0) :
    ∃ φ : K.singularRep.X n →+ B, ∀ s, φ (K.singularGen n s) = b s := by
  let := K.toRelCWComplex
  have h0 : ∀ σ ∈ (TauCeti.complexBasePair C).subSimplices n,
      zmultiplesHom B (b ((K.toAmbient n).symm σ)) = 0 := fun σ hσ => by
    rw [hb _ ((K.toAmbient_mem n _).1 (by rwa [Equiv.apply_symm_apply]))]
    exact AddMonoidHom.ext_int (one_zsmul _)
  refine ⟨coeffLift (K := ℤ) (P := TauCeti.complexBasePair C)
    (fun σ => zmultiplesHom B (b ((K.toAmbient n).symm σ))) h0, fun s => ?_⟩
  refine (coeffLift_class _ h0 (K.toAmbient n s) 1).trans ?_
  rw [Equiv.symm_apply_apply]
  exact one_zsmul _

variable {M : Rep ℤ G}

theorem singularRep_hom_ext {φ ψ : K.singularRep.X n ⟶ M}
    (h : ∀ s, φ.hom (K.singularGen n s) = ψ.hom (K.singularGen n s)) : φ = ψ := by
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  exact LinearMap.toAddMonoidHom_injective (singularRep_addHom_ext (K := K) h)

/-- Equivariant homomorphisms from the singular chains correspond to the equivariant functions on
the singular simplices which vanish on the simplices of `A`. -/
theorem exists_singularRep_hom (b : K.spacePair.Simplex n → M)
    (hb : ∀ s ∈ K.spacePair.simplexSub n, b s = 0) (hg : ∀ (g : G) s, b (g • s) = M.ρ g (b s)) :
    ∃ φ : K.singularRep.X n ⟶ M, ∀ s, φ.hom (K.singularGen n s) = b s := by
  obtain ⟨φ, hφ⟩ := exists_singularRep_lift b hb
  refine ⟨Rep.ofHom ⟨functorIntLinear φ, fun g => LinearMap.toAddMonoidHom_injective
    (singularRep_addHom_ext (K := K) fun s => ?_)⟩, hφ⟩
  change φ ((K.singularRep.X n).ρ g (K.singularGen n s)) = M.ρ g (φ (K.singularGen n s))
  rw [singularGen_smul, hφ, hφ, hg]

end Lift

section Free

variable (hfree : ∀ x ∈ C, x ∉ D → stabilizer G x = ⊥)

include hfree

omit [DiscreteTopology G] [T2Space X] in
/-- If `G` acts freely on `X ∖ A`, then it acts freely on the singular simplices which are not
contained in `A`. -/
theorem smul_simplex_injective {n : ℕ} {s : K.spacePair.Simplex n}
    (hs : s ∉ K.spacePair.simplexSub n) {g h : G} (hgh : g • s = h • s) : g = h := by
  obtain ⟨z, hz⟩ := not_forall.1 hs
  let c : C := s z
  have h1 : (h⁻¹ * g) • (c : X) = c := by
    have h2 : g • (c : X) = h • (c : X) :=
      congrArg (fun t : K.spacePair.Simplex n => ((show C from t z) : X)) hgh
    rw [mul_smul, h2, inv_smul_smul]
  have h3 : h⁻¹ * g ∈ stabilizer G (c : X) := h1
  rw [hfree _ c.2 hz, Subgroup.mem_bot] at h3
  exact (inv_mul_eq_one.1 h3).symm

/-- **The relative singular chains of a relatively free `G`-complex are projective.** -/
theorem projective_singularRep (n : ℕ) : Projective (K.singularRep.X n) := by
  classical
  refine ⟨fun {E N} f e _ => ?_⟩
  have he := (Rep.epi_iff_surjective e).1 inferInstance
  let r : orbitRel.Quotient G (K.spacePair.Simplex n) → K.spacePair.Simplex n := Quotient.out
  have hr : ∀ s : K.spacePair.Simplex n, ∃ g : G, g • r (Quotient.mk _ s) = s := fun s =>
    Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G _) s)).symm
  choose γ hγ using hr
  choose x hx using fun o => he (f.hom (K.singularGen n (r o)))
  let b : K.spacePair.Simplex n → E := fun s =>
    if s ∈ K.spacePair.simplexSub n then 0 else E.ρ (γ s) (x (Quotient.mk _ s))
  obtain ⟨φ, hφ⟩ := exists_singularRep_hom (K := K) (M := E) b
    (fun s hs => ite_eq_left hs) fun g s => by
      by_cases hs : s ∈ K.spacePair.simplexSub n
      · have hgs := smul_mem_simplexSub g hs
        change ite _ _ _ = E.ρ g (ite _ _ _)
        rw [ite_eq_left hs, ite_eq_left hgs, map_zero]
      · have hgs : g • s ∉ K.spacePair.simplexSub n := fun h => hs (by
          simpa using smul_mem_simplexSub g⁻¹ h)
        change ite _ _ _ = E.ρ g (ite _ _ _)
        rw [ite_eq_right hs, ite_eq_right hgs]
        have ho : Quotient.mk (orbitRel G (K.spacePair.Simplex n)) (g • s) = Quotient.mk _ s :=
          Quotient.sound ⟨g, rfl⟩
        have hr' : r (Quotient.mk _ s) ∉ K.spacePair.simplexSub n := fun h => hs (by
          rw [← hγ s]
          exact smul_mem_simplexSub _ h)
        have hγ' : γ (g • s) = g * γ s := by
          refine K.smul_simplex_injective hfree hr' ?_
          have h1 := hγ (g • s)
          rw [ho] at h1
          rw [h1, mul_smul, hγ]
        rw [hγ', ho, map_mul]
        rfl
  refine ⟨φ, singularRep_hom_ext fun s => ?_⟩
  refine (congrArg e.hom (hφ s)).trans ?_
  by_cases hs : s ∈ K.spacePair.simplexSub n
  · rw [K.singularGen_eq_zero hs]
    change e.hom (ite _ _ _) = _
    rw [ite_eq_left hs, map_zero, map_zero]
  · change e.hom (ite _ _ _) = _
    rw [ite_eq_right hs]
    refine (LinearMap.congr_fun (e.hom.isIntertwining' (γ s)) _).trans ?_
    refine (congrArg (N.ρ (γ s)) (hx _)).trans ?_
    refine (LinearMap.congr_fun (f.hom.isIntertwining' (γ s)) _).symm.trans ?_
    refine congrArg f.hom ((K.singularGen_smul n _ _).trans ?_)
    rw [hγ]

/-- An equivariant chain map from the cellular chains to the singular chains which induces the
comparison isomorphism on homology. -/
theorem exists_cellularSingularRep : ∃ φ : K.cellularChains ℤ ⟶ K.singularRep, QuasiIso φ ∧
    letI := K.toRelCWComplex
    ∀ n, HomologicalComplex.homologyMap (underlyingComparison C K.smulHom K.isCellular_smulHom
      K.smulHom_one K.smulHom_mul ℤ φ) n =
        (TauCeti.cellularSingularHomologyIso C (ModuleCat.of ℤ ℤ) n).hom := by
  let := K.toRelCWComplex
  refine exists_quasiIso_cellularToSingular C K.smulHom K.isCellular_smulHom K.smulHom_one
    K.smulHom_mul ℤ fun n => ?_
  exact Projective.of_iso (K.cellularChainsIsoFree ℤ n (K.isotropy_eq_bot_of_free hfree n))
    inferInstance

/-- An equivariant chain map from the cellular chains to the singular chains which induces the
comparison isomorphism on homology. -/
def cellularSingularRep : K.cellularChains ℤ ⟶ K.singularRep :=
  (K.exists_cellularSingularRep hfree).choose

theorem quasiIso_cellularSingularRep : QuasiIso (K.cellularSingularRep hfree) :=
  (K.exists_cellularSingularRep hfree).choose_spec.1

/-- **The equivariant cellular cohomology of a relatively free `G`-complex** is the cohomology of
the complex `Hom_G(S(X, A), M)` of equivariant singular cochains, for every `ℤ[G]`-module `M`. The
isomorphism is induced by an equivariant chain map from the cellular to the singular chains. -/
def singularCellularCohomologyIso (M : Rep ℤ G) (n : ℕ) :
    (repHomComplex K.singularRep M).homology n ≅ K.cellularCohomology ℤ M n :=
  repHomComplexIso (K.cellularSingularRep hfree) (K.quasiIso_cellularSingularRep hfree)
    (fun n => Projective.of_iso
      (K.cellularChainsIsoFree ℤ n (K.isotropy_eq_bot_of_free hfree n)) inferInstance)
    (K.projective_singularRep hfree) M n

end Free

end RelGCWComplex

end TopComb
