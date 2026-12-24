module

public import TauCeti.Geometry.Lie.Subgroup.Torus
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
import TauCeti.Geometry.Lie.Subgroup.Torus.Conjugacy
import TauCeti.Geometry.Lie.Subgroup.Weyl.AdjointOrbit
import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite
import TauCeti.Geometry.Lie.Subgroup.Weyl.Group
import TopComb.TransformationGroups.TorusNormalizers.BorelSerre

/-!
# Vectors fixed by the Weyl group, and the order of central elements

Let `T` be a maximal torus of a compact Lie group `G`, with Lie algebras `𝔱 ⊆ 𝔤`.

* `Ad_eq_self_of_forall_mem_normalizer`: if `X ∈ 𝔱` is fixed by `Ad n` for all `n ∈ N(T)`, then `X`
  is fixed by `Ad g` for all `g ∈ G`.
* `pow_relIndex_normalizer_eq_one`: if the centre of `G` is finite, then every central element
  `a ∈ T` satisfies `a ^ |N(T)/T| = 1`.

For the first statement let `⟨ , ⟩` be an invariant inner product on `𝔤`, and let
`g ↦ ⟨Ad(g) X, X⟩` have its minimum at `g₀`. The derivative at `g₀` vanishes, which means that
`Y = Ad(g₀) X` commutes with `X`. So `X` and `Y` lie in the Lie algebra of one torus, and some
`c ∈ G` carries both into `𝔱`. Two elements of `𝔱` in one orbit of `G` lie in one orbit of `N(T)`;
hence `Ad(c) X = X` and `Ad(c) Y = X`, and `Y = X`. The minimum is therefore `⟨X, X⟩`, which is also
the maximum, and `|Ad(g) X - X|² = 2 ⟨X, X⟩ - 2 ⟨Ad(g) X, X⟩ = 0`.

For the second statement write `a = exp v` with `v ∈ 𝔱`. The sum `u` of the vectors `w v`, for `w`
in the Weyl group, is fixed by `N(T)`, so `exp (ℝ u)` is central, hence trivial. But
`exp u = ∏ w a w⁻¹ = a ^ |N(T)/T|`. No root systems are used.
-/

@[expose] public section

open Set TauCeti TauCeti.Lie Topology
open scoped ContDiff Manifold

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- If two elements of the Lie algebra of a compact Lie group commute, then some torus of the group
contains both of their one-parameter subgroups. -/
theorem exists_isTorus_mem_mem_of_lie_eq_zero [CompactSpace G]
    {X Y : LeftInvariantDerivation I G} (h : ⁅X, Y⁆ = 0) :
    ∃ S : Subgroup G, IsTorus S ∧ X ∈ lieSubalgebraOfSubgroup (I := I) S ∧
      Y ∈ lieSubalgebraOfSubgroup (I := I) S := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hcomm : ∀ s t : ℝ, Commute (lieExp (I := I) (s • X)) (lieExp (I := I) (t • Y)) :=
    fun s t => commute_lieExp_of_lie_eq_zero (by rw [smul_lie, lie_smul, h, smul_zero, smul_zero])
  let D : Subgroup G := Subgroup.centralizer (range fun t : ℝ => lieExp (I := I) (t • Y))
  have hD : IsClosed (D : Set G) := Set.isClosed_centralizer _
  obtain ⟨S, hS, hSD, -, hXS⟩ := (isTorus_bot (G := G)).exists_isTorus_le_of_centralizer
    (I := I) (D := D) hD bot_le (X := X) (mem_lieSubalgebraOfSubgroup_of_forall fun s => by
      refine ⟨Subgroup.mem_centralizer_iff.2 ?_, Subgroup.mem_centralizer_iff.2 ?_⟩
      · rintro _ ⟨t, rfl⟩
        exact (hcomm s t).symm.eq
      · intro x hx
        rw [Subgroup.coe_bot, mem_singleton_iff] at hx
        rw [hx, one_mul, mul_one])
  obtain ⟨S', hS', -, hSS', hYS'⟩ := hS.exists_isTorus_le_of_centralizer (I := I) (D := ⊤)
    isClosed_univ le_top (X := Y) (mem_lieSubalgebraOfSubgroup_of_forall fun t => by
      refine ⟨trivial, Subgroup.mem_centralizer_iff.2 fun x hx => ?_⟩
      exact (Subgroup.mem_centralizer_iff.1 (hSD hx) _ ⟨t, rfl⟩).symm)
  exact ⟨S', hS', lieSubalgebraOfSubgroup_mono hSS' hXS, hYS'⟩

/-- **Vectors fixed by the Weyl group are central.** Let `T` be a maximal torus of the compact Lie
group `G`, and let `X` be an element of its Lie algebra with `Ad n X = X` for all `n` in the
normalizer of `T`. Then `Ad g X = X` for all `g` in `G`. -/
theorem Ad_eq_self_of_forall_mem_normalizer [CompactSpace G] {T : Subgroup G}
    (hT : IsMaximalTorus T) {X : LeftInvariantDerivation I G}
    (hX : X ∈ lieSubalgebraOfSubgroup (I := I) T)
    (hfix : ∀ n ∈ Subgroup.normalizer (T : Set G), Ad (I := I) n X = X) (g : G) :
    Ad (I := I) g X = X := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨B, hsymm, hpos, hAd⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I) (G := G)
  have hinv := lieInvariant_of_isInvariantForm hAd
  have hBAd : ∀ (g : G) (Y Z : LeftInvariantDerivation I G),
      B (Ad (I := I) g Y) (Ad (I := I) g Z) = B Y Z := fun g Y Z => by
    rw [← continuousAdjointRepresentation_apply, ← continuousAdjointRepresentation_apply]
    exact hAd.apply g Y Z
  -- An element of the orbit of `X` in the Lie algebra of `T` is `X`.
  have horb : ∀ g : G, Ad (I := I) g X ∈ lieSubalgebraOfSubgroup (I := I) T →
      Ad (I := I) g X = X := fun g hg => by
    obtain ⟨n, hn, h⟩ := hT.exists_mem_normalizer_Ad_eq hX hg rfl
    rw [← h, hfix n hn]
  -- The minimum of the height function is attained at `X`.
  let φ := LinearMap.toContinuousLinearMap (B.flip X)
  have hφ : ∀ Y, φ Y = B Y X := fun Y => rfl
  have hcont : Continuous fun g : G ↦ φ (Ad (I := I) g X) :=
    φ.continuous.comp ((contMDiff_Ad_apply (I := I) (G := G)).continuous.comp
      (continuous_id.prodMk continuous_const))
  obtain ⟨g₀, -, hg₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  set Y := Ad (I := I) g₀ X with hY
  have hcomm : ⁅Y, X⁆ = 0 := by
    set Z := ⁅Y, X⁆ with hZ
    have hmin : IsLocalMin (fun s : ℝ ↦ φ (Ad (I := I) (lieExp (I := I) (s • Z)) Y)) 0 := by
      refine Filter.Eventually.of_forall fun s ↦ ?_
      have := hg₀ (Set.mem_univ (lieExp (I := I) (s • Z) * g₀))
      simpa [hY, Ad_mul] using this
    have hderiv := φ.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_Ad_lieExp_smul_apply_zero (I := I) Z Y)
    have hzero : B ⁅Z, Y⁆ X = 0 := by
      simpa [hφ] using hmin.hasDerivAt_eq_zero hderiv
    have hnorm : B Z Z = 0 := by
      have h := hinv Y Z X
      rw [← lie_skew, map_neg, LinearMap.neg_apply, hzero, neg_zero] at h
      exact neg_eq_zero.mp h.symm
    by_contra hne
    exact (hpos Z hne).ne' hnorm
  have hYX : Y = X := by
    obtain ⟨S, hS, hYS, hXS⟩ := exists_isTorus_mem_mem_of_lie_eq_zero hcomm
    obtain ⟨c, hc⟩ := hT.exists_map_conj_le I hS
    have hmem : ∀ Z ∈ lieSubalgebraOfSubgroup (I := I) S,
        Ad (I := I) c Z ∈ lieSubalgebraOfSubgroup (I := I) T := fun Z hZ => by
      refine mem_lieSubalgebraOfSubgroup_of_forall fun t => hc
        ⟨_, lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hS.isClosed hZ t, ?_⟩
      rw [← map_smul, ← conj_lieExp (I := I) c (t • Z)]
      rfl
    have h1 := horb c (hmem X hXS)
    have h2 : Ad (I := I) c Y = X := by
      have := hmem Y hYS
      rw [hY, ← LieEquiv.trans_apply, ← Ad_mul] at this ⊢
      exact horb _ this
    exact (Ad (I := I) c).injective (h2.trans h1.symm)
  -- So the height function is at least `B X X`, and Cauchy–Schwarz gives the claim.
  have hge : B X X ≤ B (Ad (I := I) g X) X := by
    have := hg₀ (Set.mem_univ g)
    simp only [mem_ofPred_eq, hφ] at this
    rwa [← hY, hYX] at this
  by_contra hne
  have hp := hpos (Ad (I := I) g X - X) (sub_ne_zero.2 hne)
  have hs : B X (Ad (I := I) g X) = B (Ad (I := I) g X) X := hsymm.eq _ _
  simp only [map_sub, LinearMap.sub_apply, hBAd, hs] at hp
  linarith

/-- If `Ad g X = X` for all `g`, then the one-parameter subgroup of `X` is central. -/
theorem lieExp_smul_mem_center {X : LeftInvariantDerivation I G}
    (h : ∀ g : G, Ad (I := I) g X = X) (t : ℝ) :
    lieExp (I := I) (t • X) ∈ Subgroup.center G := by
  refine Subgroup.mem_center_iff.2 fun g => ?_
  have := conj_lieExp (I := I) g (t • X)
  rw [map_smul, h g, mul_inv_eq_iff_eq_mul] at this
  exact this

/-- **The order of central elements.** Let `G` be a compact Lie group with finite centre and `T` a
maximal torus of `G`. Then `a ^ |N(T)/T| = 1` for every central element `a` of `G` in `T`. -/
theorem pow_relIndex_normalizer_eq_one [CompactSpace G] (I : ModelWithCorners ℝ E H)
    [LieGroup I ∞ G] [Finite (Subgroup.center G)] {T : Subgroup G} (hT : IsMaximalTorus T) {a : G}
    (haT : a ∈ T) (ha : a ∈ Subgroup.center G) :
    a ^ T.relIndex (Subgroup.normalizer (T : Set G)) = 1 := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hcT := hT.isTorus.isMulCommutative
  have hfin : Finite T.normalizerQuotient := hT.finite_normalizerQuotient I
  let _ := Fintype.ofFinite T.normalizerQuotient
  obtain ⟨v, hv, hva⟩ : ∃ v ∈ lieSubalgebraOfSubgroup (I := I) T, lieExp (I := I) v = a := by
    have := haT
    rw [← SetLike.mem_coe, ← hT.isTorus.image_lieExp_lieSubalgebraOfSubgroup (I := I)] at this
    exact this
  let ρ := T.weylAdjointRepresentation (I := I)
  let v' : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule := ⟨v, hv⟩
  have hρ : ∀ w, lieExp (I := I) (ρ w v' : LeftInvariantDerivation I G) = a := by
    intro w
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    have h1 := Subgroup.coe_weylAdjointRepresentation_mk_apply (I := I) T n v'
    refine (congrArg _ h1).trans ?_
    rw [← conj_lieExp (I := I) (n : G) v, hva, Subgroup.mem_center_iff.1 ha n,
      mul_inv_cancel_right]
  have hsum : ∀ s : Finset T.normalizerQuotient,
      lieExp (I := I) ((∑ w ∈ s, ρ w v' :
        (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) : LeftInvariantDerivation I G) =
        a ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert w s hw ih =>
      rw [Finset.sum_insert hw, Finset.card_insert_of_notMem hw, Submodule.coe_add,
        lieExp_add_of_lie_eq_zero (lie_eq_zero_of_mem_lieSubalgebraOfSubgroup (K := T)
          (ρ w v').2 (∑ w ∈ s, ρ w v').2), hρ, ih, pow_succ']
  let u := ∑ w, ρ w v'
  have hu : ∀ w, ρ w u = u := fun w => by
    simp only [u, map_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft w) fun w' => ρ w' v']
    simp [map_mul]
  have hfix : ∀ g : G, Ad (I := I) g (u : LeftInvariantDerivation I G) = u := by
    refine Ad_eq_self_of_forall_mem_normalizer hT u.2 fun n hn => ?_
    have h1 := Subgroup.coe_weylAdjointRepresentation_mk_apply (I := I) T ⟨n, hn⟩ u
    rw [← h1]
    exact congrArg Subtype.val (hu _)
  -- The one-parameter subgroup of `u` lies in the finite centre, so it is trivial.
  let f : ℝ → Subgroup.center G := fun t => ⟨_, lieExp_smul_mem_center (I := I) hfix t⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact (contMDiff_lieExp (I := I) (G := G)).continuous.comp (continuous_id.smul continuous_const)
  have h01 : f 1 = f 0 := hf.isConst_of_preconnectedSpace 1 0
  have h1 : lieExp (I := I) (u : LeftInvariantDerivation I G) = 1 := by
    have := congrArg Subtype.val h01
    simpa [f] using this
  have h2 := hsum Finset.univ
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h2
  exact h2.symm.trans h1

end TopComb
