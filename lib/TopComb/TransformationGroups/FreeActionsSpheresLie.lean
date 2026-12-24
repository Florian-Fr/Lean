module

public import TopComb.Cech.FreeActions
public import TopComb.CompactLie.RankOneClassify

/-!
# Compact Lie groups acting freely on spheres

Let a group `G` act freely on a finitistic paracompact Hausdorff space `X` that is a mod `p` Čech
cohomology `n`-sphere for every prime `p`.

* `TopComb.RankOne.noRankTwo_of_free`: by Theorem III.8.1, `G` contains no `ℤ_p ⊕ ℤ_p`.
* `TopComb.RankOne.nonempty_continuousMulEquiv_of_free`: **Theorem III.8.5** (Bredon,
  *Introduction to Compact Transformation Groups*, Theorem III.8.5, p. 153). If `G` is a compact
  Lie group of positive dimension, then `G` is isomorphic to `S¹`, to `N(S¹)` or to `S³`, so to a
  subgroup of the unit quaternions `S³`.
* `TopComb.RankOne.finite_and_card_le_two_of_free_of_even`: the remark on p. 148 for compact Lie
  groups. If `n` is even, then a compact Lie group acting freely is finite of order at most `2`:
  in positive dimension the circle in `G` contains `ℤ₃`, which cannot act freely.
-/

@[expose] public section

noncomputable section

namespace TopComb.RankOne

open Set TauCeti TauCeti.Lie Function TopComb.Cech Quaternion
open scoped ContDiff Manifold Real Topology

universe u

/-- **No `ℤ_p ⊕ ℤ_p` from injectivity**: if no homomorphism `ℤ_p ⊕ ℤ_p → G` is injective for a
prime `p`, then `G` contains no `ℤ_p ⊕ ℤ_p`. -/
theorem NoRankTwo.of_not_injective {G : Type*} [Group G]
    (h : ∀ p : ℕ, p.Prime → ∀ φ : Multiplicative (ZMod p × ZMod p) →* G, ¬ Injective φ) :
    NoRankTwo G := by
  intro p hp a b ha hb hab
  have : Fact p.Prime := ⟨hp⟩
  have hpow : ∀ c : G, c ^ p = 1 → ∀ n, c ^ n = c ^ (n % p) := fun c hc n => by
    conv_lhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, hc, one_pow, mul_one]
  let φ : Multiplicative (ZMod p × ZMod p) →* G :=
    { toFun := fun x => a ^ (x.toAdd.1.val) * b ^ (x.toAdd.2.val)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ZMod.val_add]
        rw [← hpow a ha, ← hpow b hb, pow_add, pow_add]
        simp only [mul_assoc]
        rw [← mul_assoc (b ^ (x.toAdd.2.val)) (a ^ (y.toAdd.1.val)),
          (hab.symm.pow_pow _ _).eq, mul_assoc] }
  have hφ : ∀ x, φ x = a ^ (x.toAdd.1.val) * b ^ (x.toAdd.2.val) := fun _ => rfl
  have hni := h p hp φ
  rw [injective_iff_map_eq_one] at hni
  push Not at hni
  obtain ⟨x, hx1, hx⟩ := hni
  rw [hφ] at hx1
  set u := x.toAdd.1
  set v := x.toAdd.2
  by_cases hv : v = 0
  · left
    rw [hv, ZMod.val_zero, pow_zero, mul_one] at hx1
    have hu : u ≠ 0 := by
      intro hu
      apply hx
      apply Multiplicative.toAdd.injective
      exact Prod.ext hu hv
    have hdvd : orderOf a ∣ p := orderOf_dvd_of_pow_eq_one ha
    rcases (Nat.Prime.eq_one_or_self_of_dvd hp _ hdvd) with h1 | h1
    · exact orderOf_eq_one_iff.mp h1
    · exfalso
      have := orderOf_dvd_of_pow_eq_one hx1
      rw [h1] at this
      have hlt := ZMod.val_lt u
      have hpos : 0 < u.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero u).mpr hu)
      exact absurd (Nat.le_of_dvd hpos this) (by omega)
  · right
    have hbv : b ^ v.val = (a ^ u.val)⁻¹ := eq_inv_of_mul_eq_one_right hx1
    have hb1 : b = (b ^ v.val) ^ (v⁻¹).val := by
      rw [← pow_mul, hpow b hb, ← ZMod.val_mul, mul_inv_cancel₀ hv, ZMod.val_one, pow_one]
    rw [hb1, hbv]
    exact Subgroup.pow_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _
      (Subgroup.mem_zpowers a) _)) _

variable {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X]

/-- **Free actions on spheres have no `ℤ_p ⊕ ℤ_p`**: a group acting freely on a finitistic
paracompact Hausdorff space that is a mod `p` Čech cohomology `n`-sphere for every prime `p`
contains no `ℤ_p ⊕ ℤ_p` (Theorem III.8.1). -/
theorem noRankTwo_of_free {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    (hX : Finitistic X) {n : ℕ} (hS : ∀ p : ℕ, p.Prime → IsModCohomologySphere p X n)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) : NoRankTwo G := by
  refine NoRankTwo.of_not_injective fun p hp φ hφ => ?_
  have : Fact p.Prime := ⟨hp⟩
  let _ : MulAction (Multiplicative (ZMod p × ZMod p)) X := MulAction.compHom X φ
  have : ContinuousConstSMul (Multiplicative (ZMod p × ZMod p)) X :=
    ⟨fun c => continuous_const_smul (φ c)⟩
  refine not_free_zmod_prod hX (hS p hp) fun c x hx => hφ ?_
  rw [map_one]
  exact hfree (φ c) x hx

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] finiteDimensional_lieAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Hm : Type*} [TopologicalSpace Hm] {I : ModelWithCorners ℝ E Hm}
  {G : Type*} [TopologicalSpace G] [ChartedSpace Hm G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [MulAction G X] [ContinuousConstSMul G X]

include I in
/-- **Theorem III.8.5** (Bredon, *Introduction to Compact Transformation Groups*, Theorem III.8.5,
p. 153), for finitistic mod `p` Čech cohomology spheres. A compact Lie group `G` of positive
dimension acting freely on a finitistic paracompact Hausdorff space that is a mod `p` Čech
cohomology `n`-sphere for every prime `p` is isomorphic to a subgroup of the unit quaternions
`S³`; precisely, to the circle `S¹`, to its normalizer `N(S¹)` (generated by `S¹` and `j`) or to
`S³`. -/
theorem nonempty_continuousMulEquiv_of_free (hpos : 0 < Module.finrank ℝ E) (hX : Finitistic X)
    {n : ℕ} (hS : ∀ p : ℕ, p.Prime → IsModCohomologySphere p X n)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    (∃ K : Subgroup (unitary ℍ[ℝ]), Nonempty (G ≃ₜ* K)) ∧
      (Nonempty (G ≃ₜ* circleSubgroup) ∨ Nonempty (G ≃ₜ* normalizerCircle) ∨
        Nonempty (G ≃ₜ* unitary ℍ[ℝ])) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have h := nonempty_continuousMulEquiv_of_noRankTwo (I := I) (noRankTwo_of_free hX hS hfree) hpos
  refine ⟨?_, h⟩
  rcases h with h | h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · obtain ⟨f⟩ := h
    refine ⟨⊤, ⟨f.trans ?_⟩⟩
    exact { (Subgroup.topEquiv (G := unitary ℍ[ℝ])).symm with
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }

include I in
/-- **The remark on p. 148 for compact Lie groups** (Bredon, *Introduction to Compact
Transformation Groups*, p. 148). A compact Lie group `G` acting freely on a finitistic paracompact
Hausdorff space that is a mod `p` Čech cohomology `n`-sphere for every prime `p`, with `n` even,
is finite of order at most `2`. -/
theorem finite_and_card_le_two_of_free_of_even (hX : Finitistic X) {n : ℕ} (hn : Even n)
    (hS : ∀ p : ℕ, p.Prime → IsModCohomologySphere p X n)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) : Finite G ∧ Nat.card G ≤ 2 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hfr : Module.finrank ℝ (LeftInvariantDerivation I G) = Module.finrank ℝ E :=
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I)
      (G := G)).toLinearEquiv.finrank_eq
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | hpos
  · -- In dimension zero `G` is discrete, hence finite.
    have hX0 : ∀ X : LeftInvariantDerivation I G, X = 0 := fun X =>
      (Module.finrank_zero_iff.mp (hfr.trans h0)).elim X 0
    have hone : ({1} : Set G) ∈ 𝓝 (1 : G) := by
      refine Filter.mem_of_superset (range_lieExp_mem_nhds_one (I := I)) ?_
      rintro _ ⟨X, rfl⟩
      rw [hX0 X, lieExp_zero]
      rfl
    have : DiscreteTopology G := discreteTopology_of_isOpen_singleton_one
      (isOpen_singleton_iff_nhds_eq_pure _ |>.mpr (le_antisymm (by
        rw [Filter.le_pure_iff]; exact hone) (pure_le_nhds _)))
    have : Finite G := finite_of_compact_of_discrete
    exact ⟨this, card_le_two_of_free_of_even hX hn (fun q hq _ => hS q hq) hfree⟩
  · -- In positive dimension the circle of `G` contains an element of order `3`.
    exfalso
    have hR := noRankTwo_of_free hX hS hfree
    obtain ⟨T, hT⟩ := exists_isMaximalTorus I (G := G)
    have hne : ∃ X : LeftInvariantDerivation I G, X ≠ 0 :=
      Module.finrank_pos_iff_exists_ne_zero.mp (hfr ▸ hpos)
    obtain ⟨e, he⟩ := exists_generator hR.noKleinFour hT hne
    set z := lieExp (I := I) ((2 * π / 3) • e)
    have hz3 : z ^ 3 = 1 := by
      rw [lieExp_smul_pow, he.exp_eq_one_iff]
      exact ⟨1, by push_cast; ring⟩
    have hz1 : z ≠ 1 := by
      rw [Ne, he.exp_eq_one_iff]
      rintro ⟨m, hm⟩
      have h1 : (1 : ℝ) = 3 * m := by
        have := Real.pi_pos
        field_simp at hm
        nlinarith
      have h2 : (1 : ℤ) = 3 * m := by exact_mod_cast h1
      omega
    have hord : orderOf z = 3 := orderOf_eq_prime hz3 hz1
    have hcard : Nat.card (Subgroup.zpowers z) = 3 := by rw [Nat.card_zpowers, hord]
    have : Finite (Subgroup.zpowers z) := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
    have := card_le_two_of_free_of_even (G := Subgroup.zpowers z) hX hn (fun q hq _ => hS q hq)
      (Smith.free_subgroup hfree _)
    omega

end TopComb.RankOne
