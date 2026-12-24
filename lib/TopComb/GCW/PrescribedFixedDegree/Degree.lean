module

public import TopComb.GCW.PrescribedFixedDegree.Algebra
public import TopComb.GCW.PrescribedFixedDegree.RelationComplex

@[expose] public section

/-!
# Fixed point sets of prescribed degree

Let `G` be a nontrivial finite group, `n ≥ 2`, and `k` an integer prime to the order of `G`. We
construct a `G`-complex `X` of dimension at most `n + 1`, homotopy equivalent to `S^n`, whose fixed
point set is homeomorphic to `S^n` and included in `X` with degree `k`, such that `G` acts freely
outside the fixed point set (`TopComb.exists_gcwComplex_fixedPoints_degree`).

The complex is obtained from the wedge of `S^n` with trivial action and of free `G`-orbits of
spheres by attaching free `G`-cells of dimension `n + 1`. This is possible for each isomorphism
`ℤ ⊕ F₂ ≅ ℤ ⊕ F₁` with free `ℤG`-modules `F₁`, `F₂` for which the composition
`ℤ → ℤ ⊕ F₁ ≅ ℤ ⊕ F₂ → ℤ` is multiplication by `k`
(`TopComb.exists_gcwComplex_of_free_equiv`); `TopComb.exists_trivialInt_prod_free_equiv` provides
such an isomorphism.
-/

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex Set Metric TauCeti AlgebraicTopology
open scoped Pointwise Topology.Homotopy ContinuousMap

namespace TopComb

section Degree

variable {G : Type} [Group G] {ι : Type} [MulAction G ι] {U : Type} {m : ℕ}

variable (m) in
/-- The generator of the homology of the sphere of dimension `m + 2`. -/
def sphereGenerator :
    (intHomology (m + 2)).obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1)) :=
  (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (m + 2))).hom 1

variable {e : U → (ι →₀ ℤ)} {π : (ι →₀ ℤ) →ₗ[ℤ] ℤ}

/-- A map of the sphere to the wedge with class `w`, followed by the inclusion into the space of
the relations, sends the generator to the class of `w`. -/
theorem map_sphereGenerator (p : Ω^ (Fin (m + 2)) (WedgeSpace G ι (m + 2)) (wedgeBase G ι (m + 2)))
    {w : ι →₀ ℤ} (hp : (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom 1 =
      (wedgeHomologyBasis G ι m).repr.symm w) :
    ((intHomology (m + 2)).map (TopCat.ofHom
      ((relationCells G m e).incl.comp (GenLoop.toSphere p)))).hom (sphereGenerator m) =
    ((intHomology (m + 2)).map (TopCat.ofHom (relationCells G m e).incl)).hom
      ((wedgeHomologyBasis G ι m).repr.symm w) := by
  rw [← hp, GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp]
  exact ConcreteCategory.congr_hom ((intHomology (m + 2)).map_comp
    (TopCat.ofHom (GenLoop.toSphere p)) (TopCat.ofHom (relationCells G m e).incl)) _

/-- **The homotopy type and the degree.** Let the translates of the elements `e u` be a basis over
`ℤ` of the kernel of a surjection `π : ℤ[ι] → ℤ`. Then the space of these relations is homotopy
equivalent to the sphere `S^{m+2}`, by a homotopy equivalence for which the sphere with index `i`
of the wedge is included with degree `π(i)`, for all `i`. -/
theorem exists_homotopyEquiv_relationSpace (hπ : Function.Surjective π)
    (hli : LinearIndependent ℤ fun p : G × U ↦ Finsupp.mapDomain (p.1 • ·) (e p.2))
    (hspan : Submodule.span ℤ (range fun p : G × U ↦ Finsupp.mapDomain (p.1 • ·) (e p.2)) =
      LinearMap.ker π) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 ≃ₕ RelationSpace G m e, ∀ i,
      (f.invFun.comp ((relationCells G m e).incl.comp
        (wedgeSphere (G := G) (m + 2) i))).sphereDegree = π (Finsupp.single i 1) := by
  obtain ⟨q, hq⟩ := exists_relationHomologyEquiv (G := G) (m := m) hπ hspan
  obtain ⟨w, hw⟩ := hπ 1
  obtain ⟨p, hp⟩ := exists_wedgeLoop_class (G := G) (m := m) w
  let f : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1, RelationSpace G m e) :=
    (relationCells G m e).incl.comp (GenLoop.toSphere p)
  have hfz (z : ℤ) : q (f.singularHomologyMap ℤ (m + 2) (z • sphereGenerator m)) = z := by
    have h1 : q (f.singularHomologyMap ℤ (m + 2) (sphereGenerator m)) = 1 :=
      (congrArg q (map_sphereGenerator p hp)).trans ((hq w).trans hw)
    refine (congrArg q (map_zsmul (f.singularHomologyMap ℤ (m + 2)) z _)).trans ?_
    refine (map_zsmul q z _).trans ?_
    rw [h1, smul_eq_mul, mul_one]
  have hgen := exists_zsmul_hurewicz_sphereGenLoop (m + 1)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := m + 2) (by omega)
  have : CWType (RelationSpace G m e) := CWType.of_cwComplex_univ _
  have hbij : ∀ k ≥ 2, Function.Bijective (f.singularHomologyMap ℤ k) := by
    intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    by_cases h : k = m
    · subst h
      constructor
      · rw [injective_iff_map_eq_zero]
        intro b hb
        obtain ⟨z, rfl⟩ := hgen b
        have := (hfz z).symm.trans ((congrArg q hb).trans (map_zero q))
        rw [this]
        exact zero_zsmul _
      · intro x
        refine ⟨q x • sphereGenerator k, q.injective (hfz (q x))⟩
    · have h1 : IsZero ((intHomology (k + 1 + 1)).obj
          (TopCat.of (RelationSpace G m e))) := by
        by_cases h' : k = m + 1
        · subst h'
          exact isZero_intHomology_relationSpace_top hli
        · exact isZero_intHomology_relationSpace e (by omega) (by omega)
      have h2 : IsZero ((intHomology (k + 1 + 1)).obj
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1))) := by
        refine (isZero_singularHomologyFunctor_topCatSphere_of_ne.{0} (ModuleCat.of ℤ ℤ)
          (n := m + 2) (q := k + 1) (by omega)).of_iso ?_
        exact (intHomology (k + 1 + 1)).mapIso (TopCat.isoOfHomeo Homeomorph.ulift).symm
      have h3 := ModuleCat.subsingleton_of_isZero h1
      have h4 := ModuleCat.subsingleton_of_isZero h2
      exact ⟨fun x y _ ↦ h4.elim x y, fun x ↦ ⟨0, h3.elim _ _⟩⟩
  obtain ⟨E, hE⟩ := (ContinuousMap.exists_homotopyEquiv_iff_singularHomologyMap_int f).2 hbij
  refine ⟨E, fun i ↦ ?_⟩
  rw [ContinuousMap.sphereDegree_eq_iff_singularHomologyMap _ (m := m + 1) (by simp)]
  let j := (relationCells G m e).incl.comp (wedgeSphere (G := G) (m + 2) i)
  let k := π (Finsupp.single i 1)
  have hj : j.singularHomologyMap ℤ (m + 2) (sphereGenerator m) =
      f.singularHomologyMap ℤ (m + 2) (k • sphereGenerator m) := by
    refine q.injective (Eq.trans ?_ (hfz k).symm)
    have hb : (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (wedgeLoop G (m + 2) i)).hom 1 =
        (wedgeHomologyBasis G ι m).repr.symm (Finsupp.single i 1) := by
      rw [← wedgeHomologyBasis_apply, Module.Basis.repr_symm_single_one]
    exact (congrArg q (map_sphereGenerator (wedgeLoop G (m + 2) i) hb)).trans (hq _)
  have hinv (x) : E.invFun.singularHomologyMap ℤ (m + 2)
      (f.singularHomologyMap ℤ (m + 2) x) = x := by
    rw [← hE, ← ContinuousMap.singularHomologyMap_comp,
      ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ (m + 2) E.left_inv,
      ContinuousMap.singularHomologyMap_id]
  have hc : (E.invFun.comp j).singularHomologyMap ℤ (m + 2) (sphereGenerator m) =
      k • sphereGenerator m := by
    refine (ContinuousMap.singularHomologyMap_comp E.invFun j (sphereGenerator m)).trans ?_
    exact (congrArg (E.invFun.singularHomologyMap ℤ (m + 2)) hj).trans (hinv _)
  refine LinearMap.ext fun b ↦ ?_
  obtain ⟨z, rfl⟩ := hgen b
  refine (map_zsmul ((E.invFun.comp j).singularHomologyMap ℤ (m + 2)) z _).trans ?_
  refine (congrArg (z • ·) hc).trans ?_
  exact smul_comm z k (sphereGenerator m)

end Degree

section Existence

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- **From modules to spaces.** Let `ℤ ⊕ F₂ ≅ ℤ ⊕ F₁` be an isomorphism of modules over the group
ring of a nontrivial discrete group `G`, with `F₁`, `F₂` free on the sets `J`, `U`, such that the
composition `ℤ → ℤ ⊕ F₁ ≅ ℤ ⊕ F₂ → ℤ` is multiplication by `k`. Then, for each `n = m + 2 ≥ 2`,
there is a `G`-complex `X` of dimension at most `n + 1` with a homotopy equivalence `f : S^n → X`
and a homeomorphism `h` of `S^n` with the fixed point set of `X`, such that `G` acts freely outside
the fixed point set and `f⁻¹ ∘ h : S^n → S^n` has degree `k`. -/
theorem exists_gcwComplex_of_free_equiv [Nontrivial G] {J U : Type} {k : ℤ}
    (φ : (TrivialInt G × (U →₀ MonoidAlgebra ℤ G)) ≃ₗ[MonoidAlgebra ℤ G]
      (TrivialInt G × (J →₀ MonoidAlgebra ℤ G))) (hφ : ∀ z, (φ.symm (z, 0)).1 = k • z) (m : ℕ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : MulAction G X)
      (_ : ContinuousSMul G X) (K : GCWComplex G (univ : Set X))
      (f : sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 ≃ₕ X)
      (h : sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 ≃ₜ MulAction.fixedPoints G X),
      K.skeletonLT (m + 4 : ℕ) = univ ∧
      (∀ x ∉ MulAction.fixedPoints G X, MulAction.stabilizer G x = ⊥) ∧
      (f.invFun.comp ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp
        (h : C(_, MulAction.fixedPoints G X)))).sphereDegree = k := by
  obtain ⟨a, e, hπ, hli, hspan⟩ := exists_equivariant_relations φ hφ
  have hi : MulAction.fixedPoints G (Option (Σ _ : J, G)) = {none} := by
    ext i
    constructor
    · intro hi
      rcases i with _ | ⟨j, g⟩
      · rfl
      · obtain ⟨g', hg'⟩ := exists_ne (1 : G)
        have h1 : g' * g = g := congrArg Sigma.snd (Option.some.inj (hi g'))
        exact absurd (by simpa using h1) hg'
    · rintro rfl g
      rfl
  have hfree : ∀ j ≠ (none : Option (Σ _ : J, G)), ∀ g : G, g • j = j → g = 1 := by
    rintro (_ | ⟨j, g'⟩) hj g hg
    · exact absurd rfl hj
    · have h1 : g * g' = g' := congrArg Sigma.snd (Option.some.inj hg)
      simpa using h1
  obtain ⟨f, hf⟩ := exists_homotopyEquiv_relationSpace (m := m) hπ hli hspan
  let j := (relationCells G m e).incl.comp (wedgeSphere (G := G) (m + 2) none)
  have hj : IsClosedEmbedding j := j.continuous.isClosedEmbedding
    ((relationCells G m e).isClosedEmbedding_incl.injective.comp (injective_wedgeSphere none))
  have hfix := fixedPoints_relationSpace (m := m) e hi
  let h := hj.toHomeomorph.trans (Homeomorph.setCongr hfix.symm)
  have : ContinuousSMul G (RelationSpace G m e) :=
    ⟨continuous_prod_of_discrete_left.2 fun g ↦ continuous_const_smul g⟩
  refine ⟨RelationSpace G m e, inferInstance, inferInstance, inferInstance, this,
    (isCellularAction_relationSpace e).toGCWComplex, f, h, ?_, ?_, ?_⟩
  · refine skeletonLT_eq_complex_of_isEmpty_cell _ _ fun d hd ↦ ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
    exact isEmpty_cell_relationSpace e (by omega) (by omega)
  · intro x hx
    rw [hfix] at hx
    exact (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ stabilizer_relationSpace e hi hfree hx hg
  · refine Eq.trans ?_ ((hf none).trans (by simp))
    rfl

/-- **Fixed point sets of prescribed degree.** Let `G` be a nontrivial finite group, `k` an integer
prime to the order of `G` and `n = m + 2 ≥ 2`. There is a `G`-complex `X` of dimension at most
`n + 1` with a homotopy equivalence `f : S^n → X` and a homeomorphism `h` of `S^n` with the fixed
point set of `X`, such that `G` acts freely outside the fixed point set and
`f⁻¹ ∘ h : S^n → S^n` has degree `k`. -/
theorem exists_gcwComplex_fixedPoints_degree [Finite G] [Nontrivial G] {k : ℤ}
    (hk : IsCoprime k (Nat.card G : ℤ)) (m : ℕ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : MulAction G X)
      (_ : ContinuousSMul G X) (K : GCWComplex G (univ : Set X))
      (f : sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 ≃ₕ X)
      (h : sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 ≃ₜ MulAction.fixedPoints G X),
      K.skeletonLT (m + 4 : ℕ) = univ ∧
      (∀ x ∉ MulAction.fixedPoints G X, MulAction.stabilizer G x = ⊥) ∧
      (f.invFun.comp ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp
        (h : C(_, MulAction.fixedPoints G X)))).sphereDegree = k := by
  have := Fintype.ofFinite G
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [isCoprime_zero_left, Int.isUnit_iff] at hk
    have h1 := Finite.one_lt_card (α := G)
    omega
  rw [Nat.card_eq_fintype_card] at hk
  obtain ⟨J, U, φ, hφ⟩ := exists_trivialInt_prod_free_equiv hk hk0
  exact exists_gcwComplex_of_free_equiv φ hφ m

end Existence

end TopComb
