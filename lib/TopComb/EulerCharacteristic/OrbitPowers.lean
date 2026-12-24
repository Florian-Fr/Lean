module

public import TopComb.EulerCharacteristic.FreeTorusOrbits
public import TopComb.LieGroups.Finiteness.QuotientLieGroup
import TauCeti.Geometry.Lie.Subgroup.Torus.Conjugacy
import TauCeti.Geometry.Lie.Exponential.Generation

@[expose] public section

/-!
# Powers of orbits with infinite automorphism group

Let `H` be a closed subgroup of a compact Lie group `G` such that `NH/H` is infinite. Then
`χ(((G/H)ᵏ)^K/NK) = 0` for all closed subgroups `K` and all large `k`
(`exists_forall_fixedOrbitEulerChar_quotient_pow_eq_zero`), so that the class of `(G/H)ᵏ` in
`U'(G)` is zero. The group `NH/H` contains a circle, which acts freely on `G/H` by `G`-maps, so the
torus `Tᵏ` acts freely on `(G/H)ᵏ` by `G`-maps.
-/

noncomputable section

open Set Topology MulAction TauCeti TauCeti.Lie
open scoped ContDiff Manifold

universe u

namespace TopComb

/-- **Circles in compact Lie groups**: an infinite compact Lie group contains a circle subgroup. -/
theorem exists_circle_hom_injective {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [Infinite G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ c : Circle →* G, Continuous c ∧ Function.Injective c := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨_, d, cs, hL⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hL
  obtain ⟨T, hT⟩ := exists_isMaximalTorus (𝓡 d) (G := G)
  have hnt : ∃ c : T, c ≠ 1 := by
    -- otherwise the image of the exponential map would be trivial and `G` would be discrete
    by_contra! h
    have hopen : IsOpen ({1} : Set G) := by
      refine isOpen_iff_mem_nhds.mpr ?_
      rintro _ rfl
      refine Filter.mem_of_superset (TauCeti.range_lieExp_mem_nhds_one (I := 𝓡 d) (G := G)) ?_
      rw [← hT.iUnion_map_conj_eq_range_lieExp]
      intro x hx
      obtain ⟨g, t, ht, rfl⟩ := mem_iUnion.mp hx
      have ht1 : t = 1 := congrArg Subtype.val (h ⟨t, ht⟩)
      simp [ht1]
    have := discreteTopology_of_isOpen_singleton_one hopen
    exact Infinite.not_finite (finite_of_compact_of_discrete (X := G))
  obtain ⟨c, hc⟩ := hnt
  obtain ⟨e⟩ := hT.isTorus.nonempty_continuousMulEquiv_pi_circle (I := 𝓡 d)
  obtain ⟨i, -⟩ := Function.ne_iff.mp (e.injective.ne hc)
  refine ⟨T.subtype.comp (e.symm.toMulEquiv.toMonoidHom.comp
    (MonoidHom.mulSingle (fun _ => Circle) i)), ?_, ?_⟩
  · exact continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_mulSingle (A := fun _ => Circle) i))
  · exact Subtype.val_injective.comp (e.symm.injective.comp
      (Pi.mulSingle_injective (M := fun _ => Circle) i))

variable {G : Type u} [Group G] {H : Subgroup G}

/-- The action of `NH/H` by right translations on `G/H` is free. -/
theorem eq_one_of_normalizerQuotient_smul_eq {n : NormalizerQuotient H} {q : G ⧸ H}
    (h : n • q = q) : n = 1 := by
  induction n using QuotientGroup.induction_on with | H n => ?_
  induction q using QuotientGroup.induction_on with | H g => ?_
  rw [normalizerQuotient_smul_mk, eq_comm, QuotientGroup.eq] at h
  refine (QuotientGroup.eq_one_iff n).2 (Subgroup.mem_subgroupOf.2 ?_)
  simpa using h

/-- For a homomorphism `c : S → NH/H`, the group `G × S` acts on `G/H` by left translations of `G`
and right translations through `c`. -/
@[implicit_reducible]
def orbitRightAction {S : Type*} [Group S] (c : S →* NormalizerQuotient H) :
    MulAction (G × S) (G ⧸ H) where
  smul p q := c p.2 • p.1 • q
  one_smul q := by
    change c 1 • (1 : G) • q = q
    rw [map_one, one_smul, one_smul]
  mul_smul p p' q := by
    change c (p.2 * p'.2) • (p.1 * p'.1) • q = c p.2 • p.1 • c p'.2 • p'.1 • q
    rw [map_mul, mul_smul, mul_smul, smul_comm p.1 (c p'.2)]

/-- The group `G × Sᵏ` acts on `(G/H)ᵏ` by the diagonal action of `G` and right translations in each
coordinate. -/
@[implicit_reducible]
def orbitPowerRightAction {S : Type*} [Group S] (c : S →* NormalizerQuotient H) (k : ℕ) :
    MulAction (G × (Fin k → S)) (Fin k → G ⧸ H) where
  smul p x i := c (p.2 i) • p.1 • x i
  one_smul x := funext fun i => (orbitRightAction c).one_smul (x i)
  mul_smul p p' x := funext fun i =>
    (orbitRightAction c).mul_smul (p.1, p.2 i) (p'.1, p'.2 i) (x i)

variable [TopologicalSpace G] [CompactSpace G]

/-- The power `(G/H)ᵏ` is a `(G × Sᵏ)`-ENR for compact Lie groups `G`, `S`. -/
theorem isGENR_orbitPower (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {S : Type*} [Group S] [TopologicalSpace S] [CompactSpace S]
    (hS : TopologicalGroup.IsFiniteDimRealLieGroup S) {c : S →* NormalizerQuotient H}
    (hc : Continuous c) (k : ℕ) :
    letI := orbitPowerRightAction c k
    IsGENR (G × (Fin k → S)) (Fin k → G ⧸ H) := by
  have := hG.isTopologicalGroup
  have : IsClosed (H : Set G) := hH
  -- the group `(G × S)ᵏ` acts transitively
  let _ : MulAction (Fin k → G × S) (Fin k → G ⧸ H) :=
    { smul := fun p x i => c (p i).2 • (p i).1 • x i
      one_smul := fun x => funext fun i => (orbitRightAction c).one_smul (x i)
      mul_smul := fun p p' x => funext fun i => (orbitRightAction c).mul_smul (p i) (p' i) (x i) }
  have hcont : ContinuousSMul (Fin k → G × S) (Fin k → G ⧸ H) := by
    refine ⟨continuous_pi fun i => ?_⟩
    have h₁ : Continuous fun p : (Fin k → G × S) × (Fin k → G ⧸ H) => (p.1 i).2 :=
      continuous_snd.comp ((continuous_apply i).comp continuous_fst)
    have h₂ : Continuous fun p : (Fin k → G × S) × (Fin k → G ⧸ H) => (p.1 i).1 :=
      continuous_fst.comp ((continuous_apply i).comp continuous_fst)
    exact (hc.comp h₁).smul (h₂.smul ((continuous_apply i).comp continuous_snd))
  have htrans : IsPretransitive (Fin k → G × S) (Fin k → G ⧸ H) := by
    refine ⟨fun x y => ?_⟩
    choose g hg using fun i => exists_smul_eq G (x i) (y i)
    refine ⟨fun i => (g i, 1), funext fun i => ?_⟩
    change c 1 • g i • x i = y i
    rw [map_one, one_smul, hg]
  have h := isGENR_of_isPretransitive (X := Fin k → G ⧸ H)
    (isFiniteDimRealLieGroup_pi (isFiniteDimRealLieGroup_prod hG hS) k)
  let _ := orbitPowerRightAction c k
  refine h.of_monoidHom (L := G × (Fin k → S))
    { toFun := fun p i => (p.1, p.2 i), map_one' := rfl, map_mul' := fun _ _ => rfl } ?_
    fun _ _ => rfl
  exact continuous_pi fun i => continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)

/-- The power `(G/H)ᵏ` with the diagonal action, as a compact `G`-ENR. -/
def CompactGENR.orbitPow (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (k : ℕ) : CompactGENR G :=
  have := hG.isTopologicalGroup
  let _ := orbitPowerRightAction (1 : G →* NormalizerQuotient H) k
  ⟨Fin k → G ⧸ H, (isGENR_orbitPower hG hH hG (c := 1) continuous_const k).of_monoidHom
    (MonoidHom.inl G (Fin k → G)) (continuous_id.prodMk continuous_const) fun g x =>
      funext fun i => one_smul (NormalizerQuotient H) (g • x i)⟩

/-- **Powers of orbits with infinite automorphism group** (cf. tom Dieck IV(1.14)): if `NH/H` is
infinite, then `χ(((G/H)ᵏ)^K/NK) = 0` for all closed subgroups `K` and all large `k`. -/
theorem exists_forall_fixedOrbitEulerChar_orbitPow_eq_zero
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ N : ℕ, ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)), Infinite (NormalizerQuotient H) →
      ∀ k, N < k → ∀ K : Subgroup G, IsClosed (K : Set G) →
        fixedOrbitEulerChar K (CompactGENR.orbitPow hG H hH k) = 0 := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨N, hN⟩ := exists_forall_fixedOrbitEulerChar_eq_zero hG
  refine ⟨N, fun H hH hinf k hk K hK => ?_⟩
  have hNc := Subgroup.isClosed_normalizer hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 hNc.isCompact
  have hL : TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient H) :=
    isFiniteDimRealLieGroup_quotient (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc)
      (hH.preimage continuous_subtype_val)
  obtain ⟨c, hc, hcinj⟩ := exists_circle_hom_injective hL
  let _ := orbitPowerRightAction c k
  refine hN k hk (Fin k → G ⧸ H) (fun g z => funext fun i => ?_)
    (isGENR_orbitPower hG hH TopologicalGroup.isFiniteDimRealLieGroup_circle hc k)
    (fun t z ht => funext fun i => hcinj ?_) K hK
  · change c 1 • g • z i = g • z i
    rw [map_one, one_smul]
  · have h₁ : c (t i) • (1 : G) • z i = z i := congrFun ht i
    rw [one_smul] at h₁
    rw [Pi.one_apply, map_one]
    exact eq_one_of_normalizerQuotient_smul_eq h₁

/-- **The class of `(G/H)ᵏ` in `U'(G)` is zero** for large `k`, if `NH/H` is infinite. -/
theorem EulerClassGroup.exists_forall_of_orbitPow_eq_zero
    [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] :
    ∃ N : ℕ, ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)), Infinite (NormalizerQuotient H) →
      ∀ k, N < k → of (CompactGENR.orbitPow hG.out H hH k) = 0 := by
  obtain ⟨N, hN⟩ := exists_forall_fixedOrbitEulerChar_orbitPow_eq_zero hG.out
  refine ⟨N, fun H hH hinf k hk => ext_eulerHom fun K hK => ?_⟩
  rw [map_zero, eulerHom_of, hN H hH hinf k hk K hK]

end TopComb
