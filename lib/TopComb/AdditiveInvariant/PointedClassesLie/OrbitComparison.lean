module

public import TopComb.AdditiveInvariant.PointedClassesLie.OrbitHomology

/-!
# Free complexes and their orbit spaces

Let `G` be a locally compact group and `N` a path connected open normal subgroup, for example the
component of the unit element of a compact Lie group. Let `X` be a finite-dimensional pointed
`G`-complex which is free outside the base point (`PointedGSpace.IsFreeComplex`).

* `IsFreeComplex.subsingleton_iff`: the groups `H̃_q(X)` vanish for `q < m` if and only if the
  groups `H̃_q(X/N)` vanish for `q < m`;
* `IsFreeComplex.surjective_orbitHom`: if `H̃_q(X) = 0` for `q < m`, then `H̃_m(X) → H̃_m(X/N)` is
  surjective;
* `IsFreeComplex.isFreeFiniteTypeGComplex`: if the homology groups of `X/N` are finitely generated,
  then so are those of `X`;
* `IsFreeComplex.exists_attach`: homomorphisms of free modules into the lowest homology group of
  `X/N` are realized by pointed `G`-maps of suspensions of free orbits into `X`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidAlgebra TauCeti Function Topology Set TopComb.PointedGSpace
  TopComb.GTopPair TopComb.GHomologyTheory unitInterval MulAction
open scoped Topology.Homotopy

namespace TopComb.PointedGSpace

variable {G : Type} [Group G] [TopologicalSpace G]

/-- **Finite-dimensional free pointed `G`-complexes**: the action is free outside the base point.
The homology groups are arbitrary. -/
structure IsFreeComplex (X : PointedGSpace.{0} G) : Prop where
  continuousSMul : ContinuousSMul G X
  exists_complex : ∃ (K : RelGCWComplex G (univ : Set X) {X.pt}) (n : ℕ), K.skeletonLT n = univ
  stabilizer : ∀ x : X, x ≠ X.pt → MulAction.stabilizer G x = ⊥

variable {X Y : PointedGSpace.{0} G}

/-- The objects of `𝔄_G(1)` are finite-dimensional free pointed `G`-complexes. -/
theorem _root_.TopComb.IsFreeFiniteTypeGComplex.isFreeComplex (hX : IsFreeFiniteTypeGComplex X) :
    IsFreeComplex X :=
  ⟨hX.1.continuousSMul, hX.1.exists_complex, hX.stabilizer⟩

namespace IsFreeComplex

/-- A finite-dimensional free pointed `G`-complex is a pointed `G`-complex. -/
theorem isGComplex (hX : IsFreeComplex X) : isGComplex G X := ⟨hX.exists_complex.choose⟩

variable [LocallyCompactSpace G]

/-- The suspension of a finite-dimensional free pointed `G`-complex is such a complex. -/
theorem susp (hX : IsFreeComplex X) : IsFreeComplex (coneSusp.obj X) := by
  have := hX.continuousSMul
  obtain ⟨K, n, hK⟩ := hX.exists_complex
  obtain ⟨K', hK'⟩ := exists_complex_susp K hK
  exact ⟨inferInstance, ⟨K', _, hK'⟩, stabilizer_cone _ hX.stabilizer
    fun _ hy ↦ absurd (Subsingleton.elim (α := point.{0} G) _ _) hy⟩

/-- The double suspension of a free pointed `G`-complex is simply connected. -/
theorem simplyConnectedSpace_susp_susp (hX : IsFreeComplex X) :
    SimplyConnectedSpace (coneSusp.obj (coneSusp.obj X)) := by
  have := hX.susp.continuousSMul
  have := pathConnected_susp X ⊥
  have := simplyConnected_susp (isWellPointed_of_isGComplex (coneSusp.obj X) hX.susp.isGComplex) ⊥
  exact (Cech.fixedPointsBotHomeomorph G _).symm.toHomotopyEquiv.simplyConnectedSpace

/-- If `H̃_q(X) = 0` for `q < n`, then `H̃_q(Σ²X) = 0` for `q < n + 2`. -/
theorem subsingleton_susp_susp [ContinuousSMul G X] (hX : IsFreeComplex X) {n : ℕ}
    (h : ∀ q < n, Subsingleton (reducedHomology X q)) (q : ℕ) (hq : q < n + 2) :
    Subsingleton (reducedHomology (coneSusp.obj (coneSusp.obj X)) q) := by
  rcases q with _ | _ | q
  · exact subsingleton_reducedHomology_susp_zero hX.susp.isGComplex
  · obtain ⟨e⟩ := nonempty_reducedHomology_susp hX.susp.isGComplex 0
    have := subsingleton_reducedHomology_susp_zero hX.isGComplex
    exact e.injective.subsingleton
  · obtain ⟨e⟩ := nonempty_reducedHomology_susp hX.susp.isGComplex (q + 1)
    obtain ⟨e'⟩ := nonempty_reducedHomology_susp hX.isGComplex q
    have := h q (by lia)
    exact (e ≪≫ₗ e').injective.subsingleton

/-- The suspension isomorphism `H̃_{q+2}(Σ²X) ≅ H̃_q(X)`. -/
theorem nonempty_susp_susp [ContinuousSMul G X] (hX : IsFreeComplex X) (q : ℕ) :
    Nonempty (reducedHomology (coneSusp.obj (coneSusp.obj X)) (q + 2) ≃ₗ[ℤ[G]]
      reducedHomology X q) := by
  obtain ⟨e⟩ := nonempty_reducedHomology_susp hX.susp.isGComplex (q + 1)
  obtain ⟨e'⟩ := nonempty_reducedHomology_susp hX.isGComplex q
  exact ⟨e ≪≫ₗ e'⟩

variable [IsTopologicalGroup G]

/-- The mapping cone of a map of free complexes has the homotopy type of a free complex. -/
theorem exists_cone (hX : IsFreeComplex X) (hY : IsFreeComplex Y) (f : X ⟶ Y) :
    ∃ C : PointedGSpace.{0} G, IsFreeComplex C ∧ HomotopyEquivalent (cone f) C := by
  have := hX.continuousSMul
  have := hY.continuousSMul
  obtain ⟨K, a, hK⟩ := hX.exists_complex
  obtain ⟨KY, b, hKY⟩ := hY.exists_complex
  obtain ⟨f', hf, hc⟩ := exists_cellular K KY f
  exact ⟨cone f', ⟨continuousSMul_cone f', ⟨PointedGSpace.coneComplex K KY hc, max a b + 1,
    coneComplex_skeletonLT_succ_eq_univ hc
      (univ_subset_iff.1 (hK.symm.subset.trans (K.skeletonLT_mono (le_max_left a b))))
      (univ_subset_iff.1 (hKY.symm.subset.trans (KY.skeletonLT_mono (by lia))))⟩,
    stabilizer_cone f' hX.stabilizer hY.stabilizer⟩, homotopyEquivalent_cone_of_homotopic hf⟩

variable [T1Space G]

/-- The suspensions of free orbits are finite-dimensional free pointed `G`-complexes. -/
theorem iterSusp (J : Type) (n : ℕ) : IsFreeComplex (iterSusp n (freeOrbits G J)) := by
  refine ⟨inferInstance, (exists_complex_iterSusp (G := G) J n).imp fun K hK ↦ ⟨_, hK⟩, ?_⟩
  induction n with
  | zero => exact stabilizer_freeOrbits
  | succ n ih =>
    exact stabilizer_cone (constHom (PointedGSpace.iterSusp n (freeOrbits G J)) (point G)) ih
      fun _ hy ↦ absurd (Subsingleton.elim (α := point.{0} G) _ _) hy

variable {N : Subgroup G} [N.Normal] [DiscreteTopology (G ⧸ N)]

omit [T1Space G] in
/-- If `H̃_q(X) = 0` for `q < n`, then `H̃_q(X/N) = 0` for `q < n`. -/
theorem subsingleton_orbit [ContinuousSMul G X] (hX : IsFreeComplex X) {n : ℕ}
    (h : ∀ q < n, Subsingleton (reducedHomology X q)) (q : ℕ) (hq : q < n) :
    Subsingleton (reducedHomology (orbit N X) q) := by
  have := hX.simplyConnectedSpace_susp_susp
  obtain ⟨K, -⟩ := hX.susp.susp.exists_complex
  have h₃ := subsingleton_reducedHomology_orbit (N := N) K hX.susp.susp.stabilizer
    (fun k hk x ↦ subsingleton_homotopyGroup_of_reducedHomology
      (hX.subsingleton_susp_susp h) k hk x) (q := q + 2) (by lia)
  obtain ⟨e₁⟩ := nonempty_reducedHomology_orbit_susp (N := N) hX.susp.isGComplex (q + 1)
  obtain ⟨e₂⟩ := nonempty_reducedHomology_orbit_susp (N := N) hX.isGComplex q
  exact (e₁ ≪≫ₗ e₂).symm.injective.subsingleton

omit [T1Space G] in
/-- The suspension isomorphism `H̃_{q+2}(Σ²X/N) ≅ H̃_q(X/N)` of the orbit spaces. -/
theorem nonempty_orbit_susp_susp [ContinuousSMul G X] (hX : IsFreeComplex X) (q : ℕ) :
    Nonempty (reducedHomology (orbit N (coneSusp.obj (coneSusp.obj X))) (q + 2) ≃ₗ[ℤ[G ⧸ N]]
      reducedHomology (orbit N X) q) := by
  obtain ⟨e₁⟩ := nonempty_reducedHomology_orbit_susp (N := N) hX.susp.isGComplex (q + 1)
  obtain ⟨e₂⟩ := nonempty_reducedHomology_orbit_susp (N := N) hX.isGComplex q
  exact ⟨e₁ ≪≫ₗ e₂⟩

omit [T1Space G] in
/-- The group `H̃_q(Σ²X/N)` vanishes if `H̃_p(X/N) = 0` for `p + 2 = q`. -/
theorem subsingleton_orbit_susp_susp [ContinuousSMul G X] (hX : IsFreeComplex X) {q : ℕ}
    (h : ∀ p, p + 2 = q → Subsingleton (reducedHomology (orbit N X) p)) :
    Subsingleton (reducedHomology (orbit N (coneSusp.obj (coneSusp.obj X))) q) := by
  rcases q with _ | _ | q
  · exact subsingleton_reducedHomology_orbit_susp_zero hX.susp.isGComplex
  · obtain ⟨e⟩ := nonempty_reducedHomology_orbit_susp (N := N) hX.susp.isGComplex 0
    have := subsingleton_reducedHomology_orbit_susp_zero (N := N) hX.isGComplex
    exact e.injective.subsingleton
  · obtain ⟨e⟩ := hX.nonempty_orbit_susp_susp (N := N) q
    have := h q rfl
    exact e.injective.subsingleton

/-! ### Attaching cones -/

section Cone

variable [ContinuousSMul G X] [ContinuousSMul G Y] {C : PointedGSpace.{0} G} [ContinuousSMul G C]

omit [T1Space G] in
/-- The homology of the orbit space of a mapping cone vanishes in degree `q` if the map of the orbit
spaces is surjective in degree `q` and injective in degree `q - 1`. -/
theorem subsingleton_orbit_cone (hX : IsFreeComplex X) (f : X ⟶ Y)
    (he : HomotopyEquivalent (cone f) C) (q : ℕ)
    (hs : Surjective (reducedHomologyMap (orbitMap N f) q))
    (hi : ∀ p, p + 1 = q → Injective (reducedHomologyMap (orbitMap N f) p)) :
    Subsingleton (reducedHomology (orbit N C) q) := by
  have : ContinuousSMul G (cone f) := continuousSMul_cone f
  have : ContinuousSMul (G ⧸ N) (cone (orbitMap N f)) := continuousSMul_cone _
  obtain ⟨e⟩ := ((HomotopyEquivalent.of_iso (orbitConeIso (N := N) f)).symm.trans
    (he.orbit (N := N))).nonempty_reducedHomology q
  have hc := isGCofibration_ends (isGComplex_orbit (N := N) hX.isGComplex)
  refine @Equiv.subsingleton _ _ e.symm.toEquiv ?_
  rcases q with _ | q
  · refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    obtain ⟨y, rfl⟩ := surjective_reducedHomologyMap_coneIncl_zero (orbitMap N f) hc z
    exact (exact_reducedHomologyMap_coneIncl (orbitMap N f) hc 0 y).2 (hs y)
  · exact subsingleton_reducedHomology_cone _ hc q hs (hi q rfl)

omit [T1Space G] in
/-- If the homology groups of `X/N` and `Y/N` are finitely generated, then so are those of the orbit
space of the mapping cone of a map `X → Y`. -/
theorem finite_orbit_cone (hX : IsFreeComplex X) (f : X ⟶ Y)
    (he : HomotopyEquivalent (cone f) C)
    (h₁ : ∀ q, Module.Finite ℤ (reducedHomology (orbit N X) q))
    (h₂ : ∀ q, Module.Finite ℤ (reducedHomology (orbit N Y) q)) (q : ℕ) :
    Module.Finite ℤ (reducedHomology (orbit N C) q) := by
  have : ContinuousSMul G (cone f) := continuousSMul_cone f
  have : ContinuousSMul (G ⧸ N) (cone (orbitMap N f)) := continuousSMul_cone _
  obtain ⟨e⟩ := ((HomotopyEquivalent.of_iso (orbitConeIso (N := N) f)).symm.trans
    (he.orbit (N := N))).nonempty_reducedHomology q
  have hc := isGCofibration_ends (isGComplex_orbit (N := N) hX.isGComplex)
  refine (Module.Finite.congr_int e.toAddEquiv).1 ?_
  have h := h₂ q
  rcases q with _ | q
  · exact Module.Finite.of_surjective
      (reducedHomologyMap (coneIncl (orbitMap N f)) 0).toAddMonoidHom.toIntLinearMap
      (surjective_reducedHomologyMap_coneIncl_zero (orbitMap N f) hc)
  · obtain ⟨d, hd, -⟩ := exists_cone_boundary (orbitMap N f) hc q
    have := h₁ q
    exact .of_exact_int (f := (reducedHomologyMap (coneIncl (orbitMap N f)) (q + 1)).toAddMonoidHom)
      (g := d) hd

omit [T1Space G] [IsTopologicalGroup G] in
/-- Finite generation for the middle term of the exact sequence of a mapping cone. -/
theorem finite_of_cone (hX : IsFreeComplex X) (f : X ⟶ Y)
    (he : HomotopyEquivalent (cone f) C) (q : ℕ) [Module.Finite ℤ (reducedHomology X q)]
    [Module.Finite ℤ (reducedHomology C q)] : Module.Finite ℤ (reducedHomology Y q) := by
  have : ContinuousSMul G (cone f) := continuousSMul_cone f
  obtain ⟨e⟩ := he.nonempty_reducedHomology q
  have : Module.Finite ℤ (reducedHomology (cone f) q) :=
    (Module.Finite.congr_int e.toAddEquiv).2 inferInstance
  exact .of_exact_int (f := (reducedHomologyMap f q).toAddMonoidHom)
    (g := (reducedHomologyMap (coneIncl f) q).toAddMonoidHom)
      (exact_reducedHomologyMap_coneIncl f (isGCofibration_ends hX.isGComplex) q)

end Cone

/-! ### The projection in the lowest degree -/

/-- The case of a simply connected complex of `surjective_orbitHom`. -/
theorem surjective_orbitHom_aux [ContinuousSMul G X] [SimplyConnectedSpace X]
    (hX : IsFreeComplex X) {n : ℕ} (h : ∀ q < n + 2, Subsingleton (reducedHomology X q)) :
    Surjective (orbitHom N X (n + 2)) := by
  let J : Type := reducedHomology X (n + 2)
  obtain ⟨f, hf⟩ := exists_iterSusp_hom (X := X) (J := J)
    (fun k hk ↦ subsingleton_homotopyGroup_of_reducedHomology h k hk _) id
  have hW := iterSusp (G := G) J (n + 2)
  obtain ⟨C, hC, he⟩ := hW.exists_cone hX f
  have := hC.continuousSMul
  have : ContinuousSMul G (cone f) := continuousSMul_cone f
  have hz (q : ℕ) (hq : q < n + 3) : Subsingleton (reducedHomology C q) := by
    obtain ⟨e⟩ := he.nonempty_reducedHomology q
    have hcof := isGCofibration_ends hW.isGComplex
    refine @Equiv.subsingleton _ _ e.symm.toEquiv ?_
    rcases q with _ | q
    · have := h 0 (by lia)
      exact (surjective_reducedHomologyMap_coneIncl_zero f hcof).subsingleton
    · refine subsingleton_reducedHomology_cone f hcof q ?_ ?_
      · by_cases hq' : q = n + 1
        · subst hq'
          exact fun x ↦ ⟨_, hf x⟩
        · have := h (q + 1) (by lia)
          exact surjective_to_subsingleton _
      · have := subsingleton_reducedHomology_iterSusp (G := G) J (n + 2) q (by lia)
        exact injective_of_subsingleton _
  have := hC.subsingleton_orbit (N := N) hz (n + 2) (by lia)
  obtain ⟨b, hb⟩ := exists_exact_orbit (N := N) hW.isGComplex f he (n + 2)
  intro y
  obtain ⟨w, rfl⟩ := (hb y).1 (Subsingleton.elim _ _)
  obtain ⟨w, rfl⟩ := surjective_orbitHom_sphere (N := N) (G := G) (J := J) n w
  exact ⟨_, orbitHom_map f (n + 2) w⟩

/-- **The projection in the lowest degree**: if `H̃_q(X) = 0` for `q < m`, then
`H̃_m(X) → H̃_m(X/N)` is surjective. -/
theorem surjective_orbitHom [ContinuousSMul G X] (hX : IsFreeComplex X) {m : ℕ}
    (h : ∀ q < m, Subsingleton (reducedHomology X q)) : Surjective (orbitHom N X m) := by
  have := hX.simplyConnectedSpace_susp_susp
  exact surjective_orbitHom_of_susp hX.isGComplex m (surjective_orbitHom_of_susp hX.susp.isGComplex
    (m + 1) (hX.susp.susp.surjective_orbitHom_aux (hX.subsingleton_susp_susp h)))

omit [T1Space G] [LocallyCompactSpace G] [DiscreteTopology (G ⧸ N)] in
/-- The surjectivity of `H̃_q(X) → H̃_q(X/N)` depends only on the homotopy type of `X`. -/
theorem surjective_orbitHom_congr [ContinuousSMul G X] [ContinuousSMul G Y]
    (he : HomotopyEquivalent X Y) (q : ℕ) (h : Surjective (orbitHom N Y q)) :
    Surjective (orbitHom N X q) := by
  obtain ⟨f, hf⟩ := he
  intro y
  obtain ⟨z, hz⟩ := h (reducedHomologyMap (orbitMap N f) q y)
  obtain ⟨x, rfl⟩ := (bijective_reducedHomologyMap hf q).2 z
  rw [orbitHom_map] at hz
  exact ⟨x, (bijective_reducedHomologyMap (hf.orbit (N := N)) q).1 hz⟩

variable [PathConnectedSpace N]

/-- The step of the induction for `subsingleton_of_orbit`, for a simply connected complex. -/
theorem subsingleton_of_orbit_aux [ContinuousSMul G X] [SimplyConnectedSpace X]
    (hX : IsFreeComplex X) {n : ℕ} (h : ∀ q < n + 2, Subsingleton (reducedHomology X q))
    (h0 : Subsingleton (reducedHomology (orbit N X) (n + 2))) :
    Subsingleton (reducedHomology X (n + 2)) := by
  let J : Type := reducedHomology X (n + 2)
  obtain ⟨f, hf⟩ := exists_iterSusp_hom (X := X) (J := J)
    (fun k hk ↦ subsingleton_homotopyGroup_of_reducedHomology h k hk _) id
  have hW := iterSusp (G := G) J (n + 2)
  obtain ⟨C, hC, he⟩ := hW.exists_cone hX f
  have := hC.continuousSMul
  have : ContinuousSMul G (cone f) := continuousSMul_cone f
  have hs : Surjective (reducedHomologyMap f (n + 2)) := fun x ↦ ⟨_, hf x⟩
  have hz (q : ℕ) (hq : q < n + 3) : Subsingleton (reducedHomology C q) := by
    obtain ⟨e⟩ := he.nonempty_reducedHomology q
    have hcof := isGCofibration_ends hW.isGComplex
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
      · have := subsingleton_reducedHomology_iterSusp (G := G) J (n + 2) q (by lia)
        exact injective_of_subsingleton _
  exact subsingleton_reducedHomology_of_orbit (N := N) hW.isGComplex f (n + 2) hs
    (injective_orbitHom_sphere (n + 2))
      (surjective_orbitHom_congr he (n + 3) (hC.surjective_orbitHom hz)) h0

/-- If `H̃_q(X/N) = 0` for `q < m`, then `H̃_q(X) = 0` for `q < m`. -/
theorem subsingleton_of_orbit [ContinuousSMul G X] (hX : IsFreeComplex X) {m : ℕ}
    (h : ∀ q < m, Subsingleton (reducedHomology (orbit N X) q)) (q : ℕ) (hq : q < m) :
    Subsingleton (reducedHomology X q) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    have := hX.simplyConnectedSpace_susp_susp
    obtain ⟨e⟩ := hX.nonempty_susp_susp q
    have := hX.susp.susp.subsingleton_of_orbit_aux (N := N) (n := q)
      (hX.subsingleton_susp_susp fun p hp ↦ ih p hp (by lia))
      (hX.subsingleton_orbit_susp_susp fun p hp ↦ h p (by lia))
    exact e.symm.injective.subsingleton

/-- **Free complexes and their orbit spaces**: the groups `H̃_q(X)` vanish for `q < m` if and only
if the groups `H̃_q(X/N)` vanish for `q < m`. -/
theorem subsingleton_iff [ContinuousSMul G X] (hX : IsFreeComplex X) (m : ℕ) :
    (∀ q < m, Subsingleton (reducedHomology X q)) ↔
      ∀ q < m, Subsingleton (reducedHomology (orbit N X) q) :=
  ⟨hX.subsingleton_orbit, hX.subsingleton_of_orbit⟩

/-! ### Realization and finite generation -/

omit [PathConnectedSpace N] in
/-- **Realization**: let `X` be simply connected with `H̃_q(X) = 0` for `q < n + 2`. Every family
`y_j` of elements of `H̃_{n+2}(X/N)` is the family of the images of the classes of the elements of
`J` under a pointed `G`-map `Σⁿ⁺² F_J → X`. -/
theorem exists_attach [ContinuousSMul G X] [SimplyConnectedSpace X] (hX : IsFreeComplex X) {n : ℕ}
    (h : ∀ q < n + 2, Subsingleton (reducedHomology X q)) {J : Type}
    (y : J → reducedHomology (orbit N X) (n + 2)) :
    ∃ f : PointedGSpace.iterSusp (n + 2) (freeOrbits G J) ⟶ X, ∀ j,
      reducedHomologyMap (orbitMap N f) (n + 2) (orbitHom N _ (n + 2) (iterClass (n + 1) j)) =
        y j := by
  choose x hx using fun j ↦ hX.surjective_orbitHom (N := N) h (y j)
  obtain ⟨f, hf⟩ := exists_iterSusp_hom (X := X)
    (fun k hk ↦ subsingleton_homotopyGroup_of_reducedHomology h k hk _) x
  exact ⟨f, fun j ↦ by rw [← orbitHom_map, hf, hx]⟩

/-- The induction for the finite generation of the homology groups. -/
theorem finite_of_orbit_aux [Finite (G ⧸ N)]
    (hG : ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of G))) (k : ℕ) :
    ∀ {X : PointedGSpace.{0} G} [ContinuousSMul G X] (_ : IsFreeComplex X) (m : ℕ),
      (∀ q < m, Subsingleton (reducedHomology X q)) →
      (∀ q, Module.Finite ℤ (reducedHomology (orbit N X) q)) →
      ∀ q < m + k, Module.Finite ℤ (reducedHomology X q) := by
  induction k with
  | zero =>
    intro X _ _ m h _ q hq
    have := h q hq
    infer_instance
  | succ k ih =>
    intro X _ hX m h hfin q hq
    let Y := coneSusp.obj (coneSusp.obj X)
    have hY : IsFreeComplex Y := hX.susp.susp
    have : SimplyConnectedSpace Y := hX.simplyConnectedSpace_susp_susp
    have h' : ∀ q < m + 2, Subsingleton (reducedHomology Y q) := hX.subsingleton_susp_susp h
    have hfin' (q : ℕ) : Module.Finite ℤ (reducedHomology (orbit N Y) q) := by
      by_cases hq : 2 ≤ q
      · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hq
        obtain ⟨e⟩ := hX.nonempty_orbit_susp_susp (N := N) p
        exact (Module.Finite.congr_int e.toAddEquiv).2 (hfin p)
      · have := hX.subsingleton_orbit_susp_susp (N := N) (q := q) fun p hp ↦ by lia
        exact inferInstanceAs (Module.Finite ℤ
          (reducedHomology (orbit N (coneSusp.obj (coneSusp.obj X))) q))
    have := hfin' (m + 2)
    obtain ⟨r, y, hy⟩ := Module.Finite.exists_fin (R := ℤ)
      (M := reducedHomology (orbit N Y) (m + 2))
    obtain ⟨f, hf⟩ := hY.exists_attach h' y
    have hs : Surjective (reducedHomologyMap (orbitMap N f) (m + 2)) := by
      let φ := (reducedHomologyMap (orbitMap N f) (m + 2)).toAddMonoidHom.toIntLinearMap
      have hφ : LinearMap.range φ = ⊤ := top_unique (hy.symm.le.trans (Submodule.span_le.2 (by
        rintro _ ⟨j, rfl⟩
        exact ⟨_, hf j⟩)))
      intro y
      obtain ⟨z, hz⟩ := (LinearMap.range_eq_top.1 hφ : Surjective φ) y
      exact ⟨z, hz⟩
    have hW := iterSusp (G := G) (Fin r) (m + 2)
    obtain ⟨C, hC, he⟩ := hW.exists_cone hY f
    have := hC.continuousSMul
    have hz : ∀ q < m + 3, Subsingleton (reducedHomology C q) := by
      refine hC.subsingleton_of_orbit (N := N) fun q hq ↦ hW.subsingleton_orbit_cone f he q ?_ ?_
      · by_cases hq' : q = m + 2
        · subst hq'
          exact hs
        · have := hY.subsingleton_orbit (N := N) h' q (by lia)
          exact surjective_to_subsingleton _
      · rintro p rfl
        have := subsingleton_reducedHomology_orbitSphere (G := G) N (Fin r) m (q := p) (by lia)
        exact injective_of_subsingleton _
    have hf₂ := ih hC (m + 3) hz (hW.finite_orbit_cone f he
      (finite_reducedHomology_orbit_iterSusp (Fin r) (m + 2)) hfin') (q + 2) (by lia)
    have hf₁ := (isFreeFiniteTypeGComplex_iterSusp hG (Fin r) (m + 2)).finite_int_reducedHomology
      (q + 2)
    have := hW.finite_of_cone f he (q + 2)
    obtain ⟨e⟩ := hX.nonempty_susp_susp q
    exact (Module.Finite.congr_int e.toAddEquiv).1 this

/-- **Finite generation**: if the homology groups of `X/N` are finitely generated, then `X` is an
object of `𝔄_G(1)`. -/
theorem isFreeFiniteTypeGComplex [Finite (G ⧸ N)]
    (hG : ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of G))) [ContinuousSMul G X]
    (hX : IsFreeComplex X) (h : ∀ q, Module.Finite ℤ (reducedHomology (orbit N X) q)) :
    IsFreeFiniteTypeGComplex X := by
  have hfin (q : ℕ) : Module.Finite ℤ (reducedHomology X q) :=
    hX.finite_of_orbit_aux (N := N) hG (q + 1) 0 (fun q hq ↦ by lia) h q (by lia)
  refine ⟨⟨inferInstance, hX.exists_complex, ?_, fun H _ ↦ ?_⟩, fun x hx ↦
    orbitTypeOf_eq_iff.2 (hX.stabilizer x hx)⟩
  · exact (finite_singleton (OrbitType.mk (⊥ : Subgroup G))).subset fun _ ⟨x, hx, h⟩ ↦
      h ▸ orbitTypeOf_eq_iff.2 (hX.stabilizer x hx)
  · by_cases hH : H = ⊥
    · subst hH
      refine (isFinitelyGeneratedOn_integralFixedPointHomology_iff ⊥ X).1 ?_
      refine IsFinitelyGenerated.space (P := (⟨X, ptSub X⟩ : GTopPair G)) ?_ ?_
      · have : Subsingleton (ptSub X) := ⟨fun x y ↦ Subtype.ext (x.2.trans y.2.symm)⟩
        exact (isFinitelyGenerated_integralFixedPointHomology_iff ⊥ (ptSub X)).2
          fun n ↦ finite_singH_of_finite _ n
      · rintro (q | q)
        · exact (Module.Finite.congr_int (theoryEquiv (⟨X, ptSub X⟩ : GTopPair G) q)).1 (hfin q)
        · have : Subsingleton (((integralFixedPointHomology (⊥ : Subgroup G)).h (Int.negSucc q)).obj
              (⟨X, ptSub X⟩ : GTopPair G)) := inferInstanceAs (Subsingleton PUnit)
          infer_instance
    · have hs : Subsingleton (MulAction.fixedPoints H X) := by
        have key (x : MulAction.fixedPoints H X) : x.1 = X.pt := by
          by_contra hx
          refine hH (eq_bot_iff.2 fun g hg ↦ ?_)
          rw [← hX.stabilizer x.1 hx]
          exact x.2 ⟨g, hg⟩
        exact ⟨fun x y ↦ Subtype.ext ((key x).trans (key y).symm)⟩
      exact fun n ↦ finite_singH_of_finite _ n

end IsFreeComplex

end TopComb.PointedGSpace
