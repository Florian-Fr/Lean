module

public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TopComb.DavisComplex.SphereNerve

/-!
# The cohomology with coefficients in the group ring in the degrees zero and one

* `TopComb.DavisComplex.finrank_relHomology_one_add_one`: for a contractible complex `K` and a
  nonempty subcomplex `L` the dimension of `H_1(K, L)` over a field is one less than the dimension
  of `H_0(L)`.
* `TopComb.DavisComplex.subsingleton_groupCohomology_zero`: for an infinite Coxeter group `W` the
  group `H^0(Γ; k Γ)` vanishes.
* `TopComb.DavisComplex.subsingleton_groupCohomology_one_iff`: **for an infinite Coxeter group `W`
  the group `H^1(Γ; k Γ)` vanishes if and only if for all spherical sets `T` the full subcomplex of
  the nerve on the complement of `T` is connected.**
* `TopComb.DavisComplex.finrank_groupCohomology_eq_ite`: **if the nerve is a combinatorial sphere of
  dimension `d`, then `H^n(Γ; k Γ)` is one-dimensional for `n = d + 1` and zero otherwise.** The
  vanishing is also stated as `TopComb.DavisComplex.subsingleton_groupCohomology_of_ne`.

## References

* M. W. Davis, *The cohomology of a Coxeter group with group ring coefficients*, 1998.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti AbstractSimplicialComplex TopComb.Smith
open TopComb.Nerve DirectSum MulAction TopComb.Coxeter

universe u

namespace TopComb.DavisComplex

section Pair

variable {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V}
  {L : PreAbstractSimplicialComplex V} {k : Type u}

/-- The homology of a chain complex in degree zero vanishes if the boundary is surjective. -/
theorem subsingleton_homology_zero [Ring k] (C : ChainComplex (ModuleCat.{u} k) ℕ)
    (h : Function.Surjective (C.d 1 0).hom) : Subsingleton (C.homology 0) := by
  have : Epi (C.d 1 0) := (ModuleCat.epi_iff_surjective _).mpr h
  have h₁ : C.pOpcycles 0 = 0 := by
    rw [← cancel_epi (C.d 1 0), C.d_pOpcycles, comp_zero]
  have h₂ : IsZero (C.opcycles 0) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (C.pOpcycles 0), h₁, zero_comp, zero_comp]
  exact ModuleCat.subsingleton_of_isZero (h₂.of_iso C.isoHomologyι₀)

/-- The homology of an acyclic complex relative to a nonempty subcomplex vanishes in degree
zero. -/
theorem subsingleton_relHomology_zero [CommRing k] (h : IsAcyclic K k)
    {v : V} (hv : ({v} : Finset V) ∈ L) :
    Subsingleton ((relChainComplex K L k).homology 0) := by
  refine subsingleton_homology_zero _ ?_
  rw [relChainComplex_d]
  change Function.Surjective (RelChain.boundary k 0)
  have key : ∀ c : RelCell K L 0, ∃ y, RelChain.boundary k 0 y = Finsupp.single c (1 : k) := by
    intro c
    let c' : RelCell K ⊥ 0 := ⟨c.cell, fun h => h⟩
    let v' : RelCell K ⊥ 0 := ⟨⟨⟨{v}, K.singleton_mem v⟩, Finset.card_singleton v⟩, fun h => h⟩
    obtain ⟨y, hy⟩ := h.2.1 (Finsupp.single c' 1 - Finsupp.single v' 1) (by simp)
    refine ⟨RelChain.map k _ (image_id_mem (bot_le : ⊥ ≤ L)) 1 y, ?_⟩
    have h₁ := LinearMap.congr_fun (RelChain.boundary_comp_map (R := k)
      (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
      (image_id_mem (bot_le : ⊥ ≤ L)) 0) y
    refine h₁.trans ?_
    rw [LinearMap.comp_apply, hy, RelChain.map_id_eq k (bot_le : ⊥ ≤ L),
      LinearMap.comp_apply, map_sub, map_sub,
      RelChain.incl_single, RelChain.incl_single, RelChain.proj_single_of_notMem c.notMem,
      RelChain.proj_single_of_mem hv, sub_zero]
  obtain ⟨t, ht⟩ := exists_linearMap_of_forall_single (RelChain.boundary (K := K) (L := L) k 0)
    LinearMap.id key
  exact fun x => ⟨t x, LinearMap.congr_fun ht x⟩

/-- The homology of a complex of path-connected realization in degree zero. -/
theorem finrank_homology_zero [Field k] [PathConnectedSpace K.Realization] :
    Module.finrank k ((relChainComplex K ⊥ k).homology 0) = 1 := by
  refine ((HomologicalComplex.homologyFunctor _ _ 0).mapIso (relChainComplexBotIso K k) ≪≫
    orderedSimplicialHomologyIsoSingularHomology K k 0).toLinearEquiv.finrank_eq.trans ?_
  have h := bettiNumber_zero k K.Realization
  rw [bettiNumber_def] at h
  exact h.trans (Nat.card_eq_one_iff_unique.mpr
    ((pathConnectedSpace_iff_zerothHomotopy.mp inferInstance).symm))

variable (K L k) in
/-- The connecting map `H_1(K, L) → H_0(L)`. -/
def connectingHom [Ring k] : (relChainComplex K L k).homology 1 →ₗ[k]
    (preComplexChainComplex K k L).homology 0 :=
  ((tripleShortComplex_shortExact (K := K) (L := ⊥) (L' := L) k bot_le).δ 1 0 rfl).hom

variable (K L k) in
/-- The map `H_0(L) → H_0(K)`. -/
def inclusionHom [Ring k] : (preComplexChainComplex K k L).homology 0 →ₗ[k]
    (relChainComplex K ⊥ k).homology 0 :=
  (HomologicalComplex.homologyMap (tripleInclusion (K := K) (L := ⊥) (L' := L) k bot_le) 0).hom

theorem exact_connectingHom [Ring k] :
    Function.Exact (connectingHom K L k) (inclusionHom K L k) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((tripleShortComplex_shortExact (K := K) (L := ⊥) (L' := L) k bot_le).homology_exact₁ 1 0 rfl)

theorem injective_connectingHom [CommRing k] (h : IsAcyclic K k) :
    Function.Injective (connectingHom K L k) := by
  have h₁ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((tripleShortComplex_shortExact (K := K) (L := ⊥) (L' := L) k bot_le).homology_exact₃ 1 0 rfl)
  have := h.1 0
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (h₁ x).mp hx
  have hy : y = 0 := Subsingleton.elim (α := (relChainComplex K ⊥ k).homology 1) _ _
  rw [hy]
  exact map_zero _

theorem surjective_inclusionHom [CommRing k] (h : IsAcyclic K k)
    {v : V} (hv : ({v} : Finset V) ∈ L) : Function.Surjective (inclusionHom K L k) := by
  have h₁ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((tripleShortComplex_shortExact (K := K) (L := ⊥) (L' := L) k bot_le).homology_exact₂ 0)
  have := subsingleton_relHomology_zero h hv
  exact fun x => (h₁ x).mp (Subsingleton.elim (α := (relChainComplex K L k).homology 0) _ _)

variable [Field k] [ContractibleSpace K.Realization]

/-- For a contractible complex `K` and a nonempty subcomplex `L` the dimension of `H_1(K, L)` is one
less than the dimension of `H_0(L)`. -/
theorem finrank_relHomology_one_add_one {v : V} (hv : ({v} : Finset V) ∈ L)
    [FiniteDimensional k ((preComplexChainComplex K k L).homology 0)] :
    Module.finrank k ((relChainComplex K L k).homology 1) + 1 =
      Module.finrank k ((preComplexChainComplex K k L).homology 0) := by
  have h := isAcyclic_of_contractibleSpace K k
  have h₁ := (inclusionHom K L k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (surjective_inclusionHom h hv), finrank_top,
    finrank_homology_zero, (exact_connectingHom (K := K) (L := L) (k := k)).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (injective_connectingHom h)] at h₁
  rw [← h₁, add_comm]

/-- For a contractible complex `K` and a nonempty subcomplex `L` the group `H_1(K, L)` vanishes if
and only if `H_0(L)` is one-dimensional. -/
theorem subsingleton_relHomology_one_iff {v : V} (hv : ({v} : Finset V) ∈ L) :
    Subsingleton ((relChainComplex K L k).homology 1) ↔
      Module.finrank k ((preComplexChainComplex K k L).homology 0) = 1 := by
  have h := isAcyclic_of_contractibleSpace K k
  constructor
  · intro h₁
    have hinj : Function.Injective (inclusionHom K L k) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, rfl⟩ := (exact_connectingHom x).mp hx
      rw [Subsingleton.elim y 0, map_zero]
    rw [(LinearEquiv.ofBijective _ ⟨hinj, surjective_inclusionHom h hv⟩).finrank_eq,
      finrank_homology_zero]
  · intro h₁
    have : FiniteDimensional k ((preComplexChainComplex K k L).homology 0) :=
      Module.finite_of_finrank_pos (by omega)
    have h₂ := finrank_relHomology_one_add_one (K := K) (k := k) hv
    have : FiniteDimensional k ((relChainComplex K L k).homology 1) :=
      Module.Finite.of_injective _ (injective_connectingHom h)
    exact (Module.finrank_zero_iff (R := k)).mp (by omega)

end Pair

section Coxeter

variable {B W : Type u} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Davis's formula over a field, with the duals of the homology groups of the pairs. -/
theorem nonempty_groupCohomologyIso_dual [Finite B] [LinearOrder {T : Set B // IsSpherical cs T}]
    (Γ : Subgroup W) [Γ.FiniteIndex] (k : Type u) [Field k]
    (hst : ∀ C : SphericalCoset cs, Finite (stabilizer Γ C) ∧
      (Nat.card (stabilizer Γ C) : k) ≠ 0) (n : ℕ) :
    Nonempty (groupCohomology (Rep.leftRegular k Γ) n ≃ₗ[k] ⨁ w : W,
      Module.Dual k ((relChainComplex (sphericalComplex cs) (outComplex cs w) k).homology n)) := by
  classical
  obtain ⟨e⟩ := nonempty_groupCohomologyIso (cs := cs) Γ k
    (fun C => ⟨(hst C).1, (hst C).2.isUnit⟩) n
  have : Injective (ModuleCat.of k k) :=
    (Module.injective_iff_injective_object k k).mp (module_injective_of_field k k)
  exact ⟨e.toLinearEquiv.trans (DFinsupp.mapRange.linearEquiv fun w =>
    (ChainComplex.kroneckerEquiv k _ (ModuleCat.of k k) n).trans ModuleCat.homLinearEquiv)⟩

/-- The union of the mirrors that belongs to an element of an infinite Coxeter group is not
empty. -/
theorem exists_singleton_mem_outComplex [Finite B] [Infinite W] (w : W) :
    ∃ v : {T : Set B // IsSpherical cs T}, {v} ∈ outComplex cs w := by
  obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem _).mp (descentSet_ne_univ cs w)
  refine ⟨⟨{i}, isSpherical_singleton cs i⟩, mem_fullSub.mpr
    ⟨(sphericalComplex cs).singleton_mem _, ?_⟩⟩
  simpa using hi

/-- The cohomology of an infinite Coxeter group with coefficients in the group ring vanishes in
degree zero. -/
theorem subsingleton_groupCohomology_zero [Finite B] [Infinite W] (Γ : Subgroup W) [Γ.FiniteIndex]
    (k : Type u) [Field k] (hst : ∀ C : SphericalCoset cs, Finite (stabilizer Γ C) ∧
      (Nat.card (stabilizer Γ C) : k) ≠ 0) :
    Subsingleton (groupCohomology (Rep.leftRegular k Γ) 0) := by
  classical
  let _ : LinearOrder {T : Set B // IsSpherical cs T} := linearOrderOfSTO WellOrderingRel
  obtain ⟨e⟩ := nonempty_groupCohomologyIso_dual (cs := cs) Γ k hst 0
  have := contractibleSpace_sphericalComplex cs
  refine e.toEquiv.subsingleton_congr.mpr ⟨fun x y => DFinsupp.ext fun w => ?_⟩
  obtain ⟨v, hv⟩ := exists_singleton_mem_outComplex (cs := cs) w
  have := (Module.subsingleton_dual_iff k).mpr (subsingleton_relHomology_zero
    (isAcyclic_of_contractibleSpace (sphericalComplex cs) k) hv)
  exact Subsingleton.elim _ _

/-- The group `H_1(K, K^w)` vanishes if and only if the full subcomplex of the nerve on the simple
reflections that are not descents of `w` is connected. -/
theorem subsingleton_relHomology_one_outComplex_iff [Finite B] [Infinite W]
    [LinearOrder {T : Set B // IsSpherical cs T}] (k : Type u) [Field k] (w : W) :
    Subsingleton ((relChainComplex (sphericalComplex cs) (outComplex cs w) k).homology 1) ↔
      PathConnectedSpace ((nerve cs).restrict (descentSet cs w)ᶜ).Realization := by
  have := contractibleSpace_sphericalComplex cs
  obtain ⟨v, hv⟩ := exists_singleton_mem_outComplex (cs := cs) w
  obtain ⟨e⟩ := nonempty_mirrorHomologyIso (cs := cs) k w 0
  rw [subsingleton_relHomology_one_iff hv, e.toLinearEquiv.finrank_eq, ← bettiNumber_def,
    bettiNumber_zero, Nat.card_eq_one_iff_unique, pathConnectedSpace_iff_zerothHomotopy, and_comm]

/-- **The first cohomology with coefficients in the group ring** (M. W. Davis). Let `W` be infinite
and let `Γ` be a subgroup of finite index such that the orders of the stabilizers in `Γ` of the
spherical cosets are not zero in the field `k`. Then `H^1(Γ; k Γ)` vanishes if and only if for all
spherical sets `T` the full subcomplex of the nerve on the complement of `T` is connected. (For
a finitely generated infinite group the vanishing of this cohomology group is equivalent to the
property that the group has one end. This is not part of the statement.) -/
theorem subsingleton_groupCohomology_one_iff [Finite B] [Infinite W] (Γ : Subgroup W)
    [Γ.FiniteIndex] (k : Type u) [Field k] (hst : ∀ C : SphericalCoset cs,
      Finite (stabilizer Γ C) ∧ (Nat.card (stabilizer Γ C) : k) ≠ 0) :
    Subsingleton (groupCohomology (Rep.leftRegular k Γ) 1) ↔ ∀ T, IsSpherical cs T →
      PathConnectedSpace ((nerve cs).restrict Tᶜ).Realization := by
  classical
  let _ : LinearOrder {T : Set B // IsSpherical cs T} := linearOrderOfSTO WellOrderingRel
  obtain ⟨e⟩ := nonempty_groupCohomologyIso_dual (cs := cs) Γ k hst 1
  rw [e.toEquiv.subsingleton_congr]
  constructor
  · intro h T hT
    obtain ⟨w, rfl⟩ := exists_descentSet_eq hT
    refine (subsingleton_relHomology_one_outComplex_iff k w).mp
      ((Module.subsingleton_dual_iff k).mp ?_)
    exact (DirectSum.of_injective (β := fun w : W => Module.Dual k
      ((relChainComplex (sphericalComplex cs) (outComplex cs w) k).homology 1)) w).subsingleton
  · refine fun h => ⟨fun x y => DFinsupp.ext fun w => ?_⟩
    have := (Module.subsingleton_dual_iff k).mpr ((subsingleton_relHomology_one_outComplex_iff
      (cs := cs) k w).mpr (h _ (isSpherical_descentSet cs w)))
    exact Subsingleton.elim _ _

end Coxeter

section Sphere

variable {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {d : ℕ}

open TauCeti.PreAbstractSimplicialComplex

/-- A Coxeter group whose nerve is a combinatorial sphere is infinite. -/
theorem infinite_of_isCombinatorialSphere [Finite B] [DecidableEq B]
    (h : (nerve cs).toPreAbstractSimplicialComplex.IsCombinatorialSphere d) : Infinite W := by
  refine not_finite_iff_infinite.mp fun hfin => ?_
  obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot h.ne_bot
  obtain ⟨i, -⟩ := ((nerve cs).toPreAbstractSimplicialComplex.isRelLowerSet_faces hσ).1
  have hu : IsSpherical cs Set.univ := (isSpherical_univ_iff cs).mpr hfin
  have := contractibleSpace_restrict_nerve h hu ⟨i, trivial⟩
  obtain ⟨x⟩ : Nonempty ((nerve cs).restrict (Set.univ : Set B)ᶜ).Realization := inferInstance
  obtain ⟨j, -⟩ := (((nerve cs).restrict (Set.univ : Set B)ᶜ).isRelLowerSet_faces
    (AbstractSimplicialComplex.support_mem _ x)).1
  exact j.2 trivial

/-- **Coxeter groups whose nerve is a combinatorial sphere have the cohomology with group ring
coefficients of a Poincaré duality group**, over fields (M. W. Davis): let the nerve of `W` be a
combinatorial sphere of dimension `d`, and let `Γ` be a subgroup of finite index such that the
orders of the stabilizers in `Γ` of the spherical cosets are not zero in the field `k`, for example
a torsion-free one. Then the vector space `H^n(Γ; k Γ)` is one-dimensional for `n = d + 1`, and its
dimension is zero in all other degrees. By `subsingleton_groupCohomology_of_ne` it vanishes there.
-/
theorem finrank_groupCohomology_eq_ite [Finite B] [DecidableEq B]
    (h : (nerve cs).toPreAbstractSimplicialComplex.IsCombinatorialSphere d)
    (Γ : Subgroup W) [Γ.FiniteIndex] (k : Type) [Field k]
    (hst : ∀ C : SphericalCoset cs, Finite (stabilizer Γ C) ∧
      (Nat.card (stabilizer Γ C) : k) ≠ 0) (n : ℕ) :
    Module.finrank k (groupCohomology (Rep.leftRegular k Γ) n) = if n = d + 1 then 1 else 0 := by
  have := infinite_of_isCombinatorialSphere h
  match n with
  | 0 =>
    have := subsingleton_groupCohomology_zero (cs := cs) Γ k hst
    rw [Module.finrank_zero_of_subsingleton, ite_eq_right (by omega)]
  | n + 2 =>
    rw [finrank_groupCohomology_of_isCombinatorialSphere h Γ k hst n]
    exact if_congr (by omega) rfl rfl
  | 1 =>
    classical
    let _ : LinearOrder {T : Set B // IsSpherical cs T} := linearOrderOfSTO WellOrderingRel
    obtain ⟨e⟩ := nonempty_groupCohomologyIso_dual (cs := cs) Γ k hst 1
    have hN : ∀ w, w ≠ 1 → Subsingleton (Module.Dual k
        ((relChainComplex (sphericalComplex cs) (outComplex cs w) k).homology 1)) := fun w hw => by
      have := contractibleSpace_restrict_nerve h (isSpherical_descentSet cs w)
        (Set.nonempty_iff_ne_empty.mpr fun h => hw ((descentSet_eq_empty_iff cs).mp h))
      exact (Module.subsingleton_dual_iff k).mpr
        ((subsingleton_relHomology_one_outComplex_iff k w).mpr inferInstance)
    rw [(e.trans (componentEquiv k _ 1 hN)).finrank_eq, Subspace.dual_finrank_eq]
    have := contractibleSpace_sphericalComplex cs
    obtain ⟨v, hv⟩ := exists_singleton_mem_outComplex (cs := cs) (1 : W)
    obtain ⟨g⟩ := nonempty_mirrorHomologyIso (cs := cs) k 1 0
    obtain ⟨f⟩ :=
      AbstractSimplicialComplex.IsCombinatorialSphere.nonempty_homeomorph_sphere_realization h
    have h₁ : Module.finrank k ((preComplexChainComplex (sphericalComplex cs) k
        (outComplex cs 1)).homology 0) = (if 0 = d then 1 else 0) + 1 := by
      refine (g ≪≫ ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) 0).obj
        (ModuleCat.of k k)).mapIso (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          ((restrictHomeomorphOfEqUniv (nerve cs) (S := (descentSet cs 1)ᶜ)
            (by rw [descentSet_one, Set.compl_empty])).trans f))).toLinearEquiv.finrank_eq.trans ?_
      rw [ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ (ModuleCat.of k k)
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d + 1))]
      simp
    have : FiniteDimensional k ((preComplexChainComplex (sphericalComplex cs) k
      (outComplex cs 1)).homology 0) := Module.finite_of_finrank_pos (by omega)
    have h₂ := finrank_relHomology_one_add_one (K := sphericalComplex cs) (k := k) hv
    rw [h₁, Nat.add_right_cancel_iff] at h₂
    rw [h₂]
    exact if_congr (by omega) rfl rfl

/-- If the nerve of `W` is a combinatorial sphere of dimension `d`, then the group `H^n(Γ; k Γ)`
vanishes in all degrees `n ≠ d + 1`. -/
theorem subsingleton_groupCohomology_of_ne [Finite B] [DecidableEq B]
    (h : (nerve cs).toPreAbstractSimplicialComplex.IsCombinatorialSphere d)
    (Γ : Subgroup W) [Γ.FiniteIndex] (k : Type) [Field k]
    (hst : ∀ C : SphericalCoset cs, Finite (stabilizer Γ C) ∧
      (Nat.card (stabilizer Γ C) : k) ≠ 0) {n : ℕ} (hn : n ≠ d + 1) :
    Subsingleton (groupCohomology (Rep.leftRegular k Γ) n) := by
  have := infinite_of_isCombinatorialSphere h
  match n with
  | 0 => exact subsingleton_groupCohomology_zero (cs := cs) Γ k hst
  | n + 2 =>
    exact ModuleCat.subsingleton_of_isZero
      (isZero_groupCohomology_of_isCombinatorialSphere h Γ k hst (by omega))
  | 1 =>
    refine (subsingleton_groupCohomology_one_iff (cs := cs) Γ k hst).mpr fun T hT => ?_
    rcases T.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨f⟩ :=
        AbstractSimplicialComplex.IsCombinatorialSphere.nonempty_homeomorph_sphere_realization h
      have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
        isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere (by
          rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
          exact_mod_cast (by omega : 1 < d + 1)) 0 zero_le_one)
      exact ((restrictHomeomorphOfEqUniv (nerve cs) Set.compl_empty).trans
        f).symm.surjective.pathConnectedSpace (Homeomorph.continuous _)
    · have := contractibleSpace_restrict_nerve h hT hne
      infer_instance

end Sphere

end TopComb.DavisComplex
