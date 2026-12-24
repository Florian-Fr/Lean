module

public import TopComb.AdditiveInvariant.PointedClassesLie.FreeClassLie

/-!
# Orbit spaces of free complexes of finite type

Let `G` be a compact Lie group and `N` an open normal subgroup, for example the component `G₀` of
the unit element. If `X` is a pointed `G`-complex of finite type which is free outside the base
point, then `X/N` is a pointed `G/N`-complex of finite type which is free outside the base point
(`IsFreeFiniteTypeGComplex.orbit`). The assertion on the homology groups is not formal, since the
homology of `N` enters. Here it is derived by attaching cones over suspensions of free orbits
(`exists_freeClass_attach_lie`), which removes the lowest homology group of `X`, and from the fact
that the orbit space of an `(n - 1)`-connected complex has no homology in the degrees less than `n`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidAlgebra TauCeti Function Topology Set TopComb.PointedGSpace
  TopComb.GTopPair TopComb.GHomologyTheory unitInterval
open scoped Topology.Homotopy

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G] {X Y : PointedGSpace.{0} G}

/-! ### Orbit spaces and suspensions -/

section Susp

variable {N : Subgroup G} [N.Normal]

instance : Subsingleton (orbit N (point.{0} G)) := ⟨fun a b ↦ by
  obtain ⟨a, rfl⟩ := orbitMk_surjective a
  obtain ⟨b, rfl⟩ := orbitMk_surjective b
  exact congrArg (orbitMk N) (Subsingleton.elim (α := point.{0} G) a b)⟩

/-- `(ΣX)/N ≃ Σ(X/N)`. -/
theorem PointedGSpace.homotopyEquivalent_orbit_susp [ContinuousSMul G X] :
    HomotopyEquivalent (orbit N (coneSusp.obj X)) (coneSusp.obj (orbit N X)) := by
  obtain ⟨b, hb⟩ := HomotopyEquivalent.of_subsingleton (orbit N (point.{0} G)) (point (G ⧸ N))
  have hid : IsHomotopyEquivalence (𝟙 (orbit N X)) := isHomotopyEquivalence_of_iso (Iso.refl _)
  exact (HomotopyEquivalent.of_iso (orbitConeIso (constHom X (point G)))).trans
    (HomotopyEquivalent.cone hid hb (.of_eq (hom_ext_apply fun _ ↦
      Subsingleton.elim (α := point (G ⧸ N)) _ _)))

variable [DiscreteTopology (G ⧸ N)]

/-- The orbit space of a pointed `G`-complex is a pointed `G/N`-complex. -/
theorem PointedGSpace.isGComplex_orbit (h : isGComplex G X) : isGComplex (G ⧸ N) (orbit N X) :=
  ⟨(exists_orbitComplex N h.some).choose⟩

variable [IsTopologicalGroup G]

/-- `H̃_{q+1}((ΣX)/N) ≅ H̃_q(X/N)`. -/
theorem PointedGSpace.nonempty_reducedHomology_orbit_susp [LocallyCompactSpace G]
    [ContinuousSMul G X] (h : isGComplex G X) (q : ℕ) :
    Nonempty (reducedHomology (orbit N (coneSusp.obj X)) (q + 1) ≃ₗ[ℤ[G ⧸ N]]
      reducedHomology (orbit N X) q) := by
  obtain ⟨e₁⟩ := (homotopyEquivalent_orbit_susp (N := N) (X := X)).nonempty_reducedHomology (q + 1)
  obtain ⟨e₂⟩ := nonempty_reducedHomology_susp (isGComplex_orbit (N := N) h) q
  exact ⟨e₁ ≪≫ₗ e₂⟩

/-- The group `H̃_0(ΣX/N)` vanishes. -/
theorem PointedGSpace.subsingleton_reducedHomology_orbit_susp_zero [LocallyCompactSpace G]
    [ContinuousSMul G X] (h : isGComplex G X) :
    Subsingleton (reducedHomology (orbit N (coneSusp.obj X)) 0) := by
  obtain ⟨e₁⟩ := (homotopyEquivalent_orbit_susp (N := N) (X := X)).nonempty_reducedHomology 0
  have := subsingleton_reducedHomology_susp_zero (isGComplex_orbit (N := N) h)
  exact e₁.injective.subsingleton

/-- **Orbit spaces of free complexes with vanishing homology in low degrees**: if `H̃_q(X) = 0` for
`q < n`, then `H̃_q(X/N) = 0` for `q < n`. -/
theorem IsFreeFiniteTypeGComplex.subsingleton_orbit [LocallyCompactSpace G] [T1Space G]
    [ContinuousSMul G X] (hX : IsFreeFiniteTypeGComplex X) {n : ℕ}
    (h : ∀ q < n, Subsingleton (reducedHomology X q)) (q : ℕ) (hq : q < n) :
    Subsingleton (reducedHomology (orbit N X) q) := by
  have := hX.simplyConnected_lie
  obtain ⟨K, -⟩ := hX.susp_lie.susp_lie.1.exists_complex
  have h₂ : ∀ q < n + 2, Subsingleton (reducedHomology (coneSusp.obj (coneSusp.obj X)) q) :=
    fun q hq ↦ subsingleton_reducedHomology_susp_susp_lie hX fun p hp ↦ h p (by lia)
  have h₃ := subsingleton_reducedHomology_orbit (N := N) K hX.susp_lie.susp_lie.stabilizer
    (fun k hk x ↦ subsingleton_homotopyGroup_of_reducedHomology h₂ k hk x) (q := q + 2) (by lia)
  obtain ⟨e₁⟩ := nonempty_reducedHomology_orbit_susp (N := N) hX.susp_lie.1.isGComplex (q + 1)
  obtain ⟨e₂⟩ := nonempty_reducedHomology_orbit_susp (N := N) hX.1.isGComplex q
  exact (e₁ ≪≫ₗ e₂).symm.injective.subsingleton

end Susp

/-! ### Attaching cones over suspensions of free orbits -/

section Attach

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T1Space G]
  (hG : ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of G)))

include hG in
/-- For a finite set `J` the suspensions `Σⁿ F_J` are objects of `𝔄_G(1)`. -/
theorem isFreeFiniteTypeGComplex_iterSusp (J : Type) [Finite J] :
    ∀ n, IsFreeFiniteTypeGComplex (iterSusp n (freeOrbits G J))
  | 0 => ⟨isFiniteTypeGComplex_freeOrbits hG, fun x hx ↦
      orbitTypeOf_eq_iff.2 (stabilizer_freeOrbits x hx)⟩
  | n + 1 => (isFreeFiniteTypeGComplex_iterSusp J n).susp_lie

/-- The pointed `G`-space `Σⁿ F_J` is a pointed `G`-complex of dimension at most `n`. -/
theorem exists_complex_iterSusp (J : Type) : ∀ n,
    ∃ K : RelGCWComplex G (univ : Set (iterSusp n (freeOrbits G J)))
      {(iterSusp n (freeOrbits G J)).pt}, K.skeletonLT (n + 1) = univ
  | 0 => exists_complex_freeOrbits G J
  | n + 1 => by
    obtain ⟨K, hK⟩ := exists_complex_iterSusp J n
    exact exists_complex_susp K hK

/-- The homology of `Σⁿ F_J` vanishes in the degrees less than `n`. -/
theorem subsingleton_reducedHomology_iterSusp (J : Type) : ∀ n, ∀ q < n,
    Subsingleton (reducedHomology (iterSusp n (freeOrbits G J)) q)
  | n + 1, 0, _ => by
    obtain ⟨K, -⟩ := exists_complex_iterSusp (G := G) J n
    exact subsingleton_reducedHomology_susp_zero (X := iterSusp n (freeOrbits G J)) ⟨K⟩
  | n + 1, q + 1, hq => by
    obtain ⟨K, -⟩ := exists_complex_iterSusp (G := G) J n
    obtain ⟨e⟩ := nonempty_reducedHomology_susp (X := iterSusp n (freeOrbits G J)) ⟨K⟩ q
    have := subsingleton_reducedHomology_iterSusp J n q (by lia)
    exact e.injective.subsingleton

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
/-- The homology groups of an object of `𝔄_G(1)` are finitely generated abelian groups. -/
theorem IsFreeFiniteTypeGComplex.finite_int_reducedHomology [ContinuousSMul G X]
    (hX : IsFreeFiniteTypeGComplex X) (q : ℕ) : Module.Finite ℤ (reducedHomology X q) :=
  (Module.Finite.congr_int (theoryEquiv (⟨X, ptSub X⟩ : GTopPair G) q)).2
    (isFinitelyGenerated_ptSub (hX.1.isFinitelyGeneratedOn isClosed_singleton) q)

include hG in
/-- **Attaching cones**: let `X` be a simply connected object of `𝔄_G(1)` with `H̃_q(X) = 0` for
`q < n + 2`. Then there are a finite set `Fin r` and a map `f : Σⁿ⁺² F_r → X` such that the mapping
cone of `f` has the homotopy type of an object `C` of `𝔄_G(1)` with `H̃_q(C) = 0` for `q < n + 3`.
If `dim X ≤ N` with `n + 3 ≤ N`, then `dim C ≤ N`. -/
theorem exists_freeClass_attach_lie [ContinuousSMul G X] [SimplyConnectedSpace X]
    (hX : IsFreeFiniteTypeGComplex X) {n N : ℕ} (hN : n + 3 ≤ N)
    (KX : RelGCWComplex G (univ : Set X) {X.pt}) (hKX : KX.skeletonLT (N + 1) = univ)
    (h : ∀ q < n + 2, Subsingleton (reducedHomology X q)) :
    ∃ (r : ℕ) (f : iterSusp (n + 2) (freeOrbits G (Fin r)) ⟶ X) (C : PointedGSpace.{0} G)
      (hC : IsFreeFiniteTypeGComplex C) (_ : ContinuousSMul G C),
      Surjective (reducedHomologyMap f (n + 2)) ∧ HomotopyEquivalent (cone f) C ∧
      freeClass hC = freeClass hX -
        freeClass (isFreeFiniteTypeGComplex_iterSusp hG (Fin r) (n + 2)) ∧
        (∀ q < n + 3, Subsingleton (reducedHomology C q)) ∧
          ∃ K : RelGCWComplex G (univ : Set C) {C.pt}, K.skeletonLT (N + 1) = univ := by
  have := hX.finite_int_reducedHomology (n + 2)
  obtain ⟨r, x, hx⟩ := Module.Finite.exists_fin (R := ℤ) (M := reducedHomology X (n + 2))
  obtain ⟨f, hf⟩ := exists_iterSusp_hom (X := X)
    (fun k hk ↦ subsingleton_homotopyGroup_of_reducedHomology h k hk _) x
  have hs : Surjective (reducedHomologyMap f (n + 2)) := by
    let φ := (reducedHomologyMap f (n + 2)).toAddMonoidHom.toIntLinearMap
    have hφ : LinearMap.range φ = ⊤ := top_unique (hx.symm.le.trans (Submodule.span_le.2 (by
      rintro _ ⟨j, rfl⟩
      exact ⟨_, hf j⟩)))
    intro y
    obtain ⟨z, hz⟩ := (LinearMap.range_eq_top.1 hφ : Surjective φ) y
    exact ⟨z, hz⟩
  have hW := isFreeFiniteTypeGComplex_iterSusp hG (Fin r) (n + 2)
  obtain ⟨K, hK⟩ := exists_complex_iterSusp (G := G) (Fin r) (n + 2)
  obtain ⟨C, hC, he, hk, hKC⟩ := exists_freeClass_cone_lie hW hX K KX (n := N)
    (univ_subset_iff.1 (hK.symm.subset.trans (K.skeletonLT_mono hN))) hKX f
  have : ContinuousSMul G (cone f) := continuousSMul_cone f
  have := hC.1.continuousSMul
  have hcof := isGCofibration_ends hW.1.isGComplex
  refine ⟨r, f, C, hC, inferInstance, hs, he, hk, fun q hq ↦ ?_, hKC⟩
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
    · have := subsingleton_reducedHomology_iterSusp (G := G) (Fin r) (n + 2) q (by lia)
      exact injective_of_subsingleton _

end Attach

/-! ### The orbit space of a complex of finite type -/

section Finite

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T1Space G]
  (hG : ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of G))) {N : Subgroup G} [N.Normal]
  [DiscreteTopology (G ⧸ N)]

omit [LocallyCompactSpace G] in
/-- The orbit space of finitely many copies of `G` with a base point is an object of `𝔄_{G/N}(1)`,
if `G/N` is finite. -/
theorem isFreeFiniteTypeGComplex_orbit_freeOrbits [LocallyCompactSpace G] [Finite (G ⧸ N)]
    (J : Type) [Finite J] : IsFreeFiniteTypeGComplex (orbit N (freeOrbits G J)) := by
  have hfin : Finite (orbit N (freeOrbits G J)) := by
    refine Finite.of_surjective (fun p : Option (J × (G ⧸ N)) ↦
      p.elim (orbit N (freeOrbits G J)).pt fun p ↦ orbitMk N (orbitPt p.1 p.2.out)) fun z ↦ ?_
    obtain ⟨x, rfl⟩ := orbitMk_surjective z
    rcases Collapse.mk_or_pt x with ⟨⟨j, a⟩, rfl⟩ | rfl
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
      refine ⟨some (j, (g : G ⧸ N)), orbitMk_eq_iff.2 ?_⟩
      have h : (g : G ⧸ N).out * g⁻¹ ∈ N := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          QuotientGroup.out_eq', mul_inv_cancel]
      refine ⟨⟨_, h⟩, congrArg (fun a : G ↦ orbitPt (G := G) j a) ?_⟩
      exact inv_mul_cancel_right _ g
    · exact ⟨none, rfl⟩
  obtain ⟨K, hK⟩ := exists_complex_freeOrbits G J
  obtain ⟨K', hK'⟩ := exists_orbitComplex N K
  have : T2Space (orbit N (freeOrbits G J)) := t2Space_of_complex K'
  refine ⟨⟨inferInstance, ⟨K', 1, ?_⟩, Set.toFinite _, fun H _ n ↦
    finite_singH_of_finite _ n⟩, fun z hz ↦
      orbitTypeOf_eq_iff.2 (stabilizer_orbit stabilizer_freeOrbits z hz)⟩
  rw [hK', hK]
  exact image_univ_of_surjective orbitMk_surjective

/-- For a finite set `J` the homology groups of `Σⁿ F_J/N` are finitely generated. -/
theorem finite_reducedHomology_orbit_iterSusp [Finite (G ⧸ N)] (J : Type) [Finite J] :
    ∀ n q, Module.Finite ℤ (reducedHomology (orbit N (iterSusp n (freeOrbits G J))) q)
  | 0, q => (isFreeFiniteTypeGComplex_orbit_freeOrbits J).finite_int_reducedHomology q
  | n + 1, 0 => by
    obtain ⟨K, -⟩ := exists_complex_iterSusp (G := G) J n
    have := subsingleton_reducedHomology_orbit_susp_zero (N := N)
      (X := iterSusp n (freeOrbits G J)) ⟨K⟩
    exact inferInstanceAs (Module.Finite ℤ
      (reducedHomology (orbit N (coneSusp.obj (iterSusp n (freeOrbits G J)))) 0))
  | n + 1, q + 1 => by
    obtain ⟨K, -⟩ := exists_complex_iterSusp (G := G) J n
    obtain ⟨e⟩ := nonempty_reducedHomology_orbit_susp (N := N)
      (X := iterSusp n (freeOrbits G J)) ⟨K⟩ q
    exact (Module.Finite.congr_int e.toAddEquiv).2
      (finite_reducedHomology_orbit_iterSusp J n q)

omit [T1Space G] in
/-- **The exact sequence of the orbit spaces**: if `C ≃ C(f)` for `f : X → Y`, then the sequence
`H̃_q(X/N) → H̃_q(Y/N) → H̃_q(C/N)` is exact. -/
theorem PointedGSpace.exists_exact_orbit [ContinuousSMul G X] [ContinuousSMul G Y]
    (hX : isGComplex G X) (f : X ⟶ Y) {C : PointedGSpace.{0} G} [ContinuousSMul G C]
    (he : HomotopyEquivalent (cone f) C) (q : ℕ) :
    ∃ b : reducedHomology (orbit N Y) q →ₗ[ℤ[G ⧸ N]] reducedHomology (orbit N C) q,
      Exact (reducedHomologyMap (orbitMap N f) q) b := by
  have : ContinuousSMul G (cone f) := continuousSMul_cone f
  have : ContinuousSMul (G ⧸ N) (cone (orbitMap N f)) := continuousSMul_cone _
  obtain ⟨e⟩ := ((HomotopyEquivalent.of_iso (orbitConeIso (N := N) f)).symm.trans
    (he.orbit (N := N))).nonempty_reducedHomology q
  have h := exact_reducedHomologyMap_coneIncl (orbitMap N f)
    (isGCofibration_ends (isGComplex_orbit (N := N) hX)) q
  refine ⟨e.toLinearMap ∘ₗ reducedHomologyMap (coneIncl (orbitMap N f)) q, fun y ↦ ?_⟩
  exact (LinearEquiv.map_eq_zero_iff e).trans (h y)

include hG in
/-- **The homology of the orbit space**: the groups `H̃_q(X/N)` are finitely generated for the
objects `X` of `𝔄_G(1)`. -/
theorem IsFreeFiniteTypeGComplex.finite_reducedHomology_orbit [Finite (G ⧸ N)] (d : ℕ) :
    ∀ {X : PointedGSpace.{0} G} [ContinuousSMul G X] (_ : IsFreeFiniteTypeGComplex X) {n : ℕ}
      (K : RelGCWComplex G (univ : Set X) {X.pt}), K.skeletonLT (n + d + 1) = univ →
      (∀ q < n, Subsingleton (reducedHomology X q)) →
      ∀ q, Module.Finite ℤ (reducedHomology (orbit N X) q) := by
  induction d with
  | zero =>
    intro X _ hX n K hK h q
    obtain ⟨K', hK'⟩ := exists_orbitComplex N K
    have hK'n : K'.skeletonLT (n + 1) = univ := by
      rw [hK', hK]
      exact image_univ_of_surjective orbitMk_surjective
    rcases lt_trichotomy q n with hq | rfl | hq
    · have := hX.subsingleton_orbit (N := N) h q hq
      infer_instance
    · obtain ⟨K₁, hK₁⟩ := exists_complex_susp K hK
      obtain ⟨K₂, hK₂⟩ := exists_complex_susp K₁ hK₁
      have := hX.simplyConnected_lie
      obtain ⟨r, f, C, hC, _, -, he, -, hz, -⟩ := exists_freeClass_attach_lie hG
        hX.susp_lie.susp_lie (n := q) (N := q + 3) le_rfl K₂
        (univ_subset_iff.1 (hK₂.symm.subset.trans (K₂.skeletonLT_mono (by lia)))) fun p hp ↦
        subsingleton_reducedHomology_susp_susp_lie hX fun p' hp' ↦ h p' (by lia)
      have := hC.subsingleton_orbit (N := N) hz (q + 2) (by lia)
      obtain ⟨b, hb⟩ := PointedGSpace.exists_exact_orbit (N := N)
        (isFreeFiniteTypeGComplex_iterSusp hG (Fin r) (q + 2)).1.isGComplex f he (q + 2)
      have := finite_reducedHomology_orbit_iterSusp (G := G) (N := N) (Fin r) (q + 2) (q + 2)
      have h₁ : Module.Finite ℤ
          (reducedHomology (orbit N (coneSusp.obj (coneSusp.obj X))) (q + 2)) :=
        .of_exact_int (f := (reducedHomologyMap (orbitMap N f) (q + 2)).toAddMonoidHom)
          (g := b.toAddMonoidHom) hb
      obtain ⟨e₁⟩ := nonempty_reducedHomology_orbit_susp (N := N) hX.susp_lie.1.isGComplex (q + 1)
      obtain ⟨e₂⟩ := nonempty_reducedHomology_orbit_susp (N := N) hX.1.isGComplex q
      exact (Module.Finite.congr_int (e₁ ≪≫ₗ e₂).toAddEquiv).1 h₁
    · have := subsingleton_reducedHomology_of_dim K' hK'n (stabilizer_orbit hX.stabilizer) hq
      infer_instance
  | succ d ih =>
    intro X _ hX n K hK h q
    obtain ⟨K₁, hK₁⟩ := exists_complex_susp K hK
    obtain ⟨K₂, hK₂⟩ := exists_complex_susp K₁ hK₁
    have := hX.simplyConnected_lie
    obtain ⟨r, f, C, hC, _, -, he, -, hz, KC, hKC⟩ := exists_freeClass_attach_lie hG
      hX.susp_lie.susp_lie (n := n) (N := n + 3 + d) (by lia) K₂ (by
        rw [show n + 3 + d + 1 = n + (d + 1) + 1 + 1 + 1 by lia]; exact hK₂) fun p hp ↦
        subsingleton_reducedHomology_susp_susp_lie hX fun p' hp' ↦ h p' (by lia)
    have := ih hC (n := n + 3) KC hKC hz (q + 2)
    obtain ⟨b, hb⟩ := PointedGSpace.exists_exact_orbit (N := N)
      (isFreeFiniteTypeGComplex_iterSusp hG (Fin r) (n + 2)).1.isGComplex f he (q + 2)
    have := finite_reducedHomology_orbit_iterSusp (G := G) (N := N) (Fin r) (n + 2) (q + 2)
    have h₁ : Module.Finite ℤ (reducedHomology (orbit N (coneSusp.obj (coneSusp.obj X))) (q + 2)) :=
      .of_exact_int (f := (reducedHomologyMap (orbitMap N f) (q + 2)).toAddMonoidHom)
        (g := b.toAddMonoidHom) hb
    obtain ⟨e₁⟩ := nonempty_reducedHomology_orbit_susp (N := N) hX.susp_lie.1.isGComplex (q + 1)
    obtain ⟨e₂⟩ := nonempty_reducedHomology_orbit_susp (N := N) hX.1.isGComplex q
    exact (Module.Finite.congr_int (e₁ ≪≫ₗ e₂).toAddEquiv).1 h₁

include hG in
/-- **Orbit spaces of complexes of finite type**: `X ↦ X/N` maps `𝔄_G(1)` to `𝔄_{G/N}(1)`, for an
open normal subgroup `N` of finite index. -/
theorem IsFreeFiniteTypeGComplex.orbit [Finite (G ⧸ N)] (hX : IsFreeFiniteTypeGComplex X) :
    IsFreeFiniteTypeGComplex (orbit N X) := by
  have := hX.1.continuousSMul
  obtain ⟨K, m, hK⟩ := hX.1.exists_complex
  obtain ⟨K', hK'⟩ := exists_orbitComplex N K
  have hK'n : K'.skeletonLT m = univ := by
    rw [hK', hK]
    exact image_univ_of_surjective orbitMk_surjective
  refine isFreeFiniteTypeGComplex_of_finite K' hK'n (stabilizer_orbit hX.stabilizer) fun q ↦ ?_
  have := hX.finite_reducedHomology_orbit (N := N) hG m (n := 0) K
    (univ_subset_iff.1 (hK.symm.subset.trans (K.skeletonLT_mono (by lia)))) (by lia) q
  exact Module.Finite.of_restrictScalars_finite ℤ _ _

end Finite

end TopComb
