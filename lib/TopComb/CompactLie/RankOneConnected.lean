module

public import TopComb.CompactLie.RankOneClassify
public import TopComb.TransformationGroups.FixedTorusSphere

/-!
# Compact connected Lie groups of rank at most one

A compact connected Lie group `G` of rank at most one is trivial, isomorphic to the circle, or the
image of the unit quaternions `S³` under a continuous homomorphism with kernel in `{±1}`; so it is
trivial, `S¹`, `S³` or `SO(3)`. (With the hypothesis that `G` contains no `ℤ₂ ⊕ ℤ₂`, which
excludes `SO(3)`, this is part of Theorem III.8.5 of Bredon, *Introduction to Compact
Transformation Groups*, and is proved in `TopComb.CompactLie.RankOneClassify`.)

Let `e` be a generator of the Lie algebra of the maximal torus and let `k` be the smallest positive
weight of `ad e`, with weight vectors `Y` and `Z = ⁅e, Y⁆`. The span of `e, Y, Z` is a copy of the
imaginary quaternions. If its orthogonal complement `S` is not zero, let `k' ≥ k` be the smallest
weight of `ad e` on `S`, with weight vectors `Y'`, `Z'`. The combinations
`⁅Y, Y'⁆ + ⁅Z, Z'⁆ / (k k')` and `⁅Z, Y'⁆ / k - ⁅Y, Z'⁆ / k'` have weight `k' - k` and do not both
vanish, which contradicts the minimality of `k'` if `k' > k`, and the fact that `ad e` has kernel
`ℝ e` if `k' = k`.

* `TopComb.RankOne.exists_generator_of_finrank_le_one`: a circle generator of a maximal torus.
* `TopComb.RankOne.exists_quaternionTriple`: the Lie algebra is `0`, `ℝ e` or has a quaternion
  triple.
* `TopComb.RankOne.exists_unitary_hom_ker`: the homomorphism `S³ → G`.
* `TopComb.RankOne.classification_of_lieRank_le_one`: the classification.
-/

@[expose] public section

noncomputable section

namespace TopComb.RankOne

open Set TauCeti TauCeti.Lie Quaternion NormedSpace
open Topology
open scoped ContDiff Manifold Real Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] finiteDimensional_lieAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Hm : Type*} [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ E Hm} {G : Type*} [TopologicalSpace G] [ChartedSpace Hm G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [CompactSpace G]

section Generator

omit [CompactSpace G] in
/-- **A torus with a one-dimensional Lie algebra has a circle generator.** -/
theorem exists_generator_of_finrank_eq_one {T : Subgroup G} (hT : IsTorus T)
    (h1 : Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) T) = 1) :
    ∃ e : LeftInvariantDerivation I G, IsCircleGenerator T e := by
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp h1
  set e₀ : LeftInvariantDerivation I G := (v : LeftInvariantDerivation I G)
  have he₀ : ∀ X, X ∈ lieSubalgebraOfSubgroup (I := I) T ↔ ∃ c : ℝ, X = c • e₀ := by
    intro X
    constructor
    · intro hX
      obtain ⟨c, hc⟩ := hv ⟨X, hX⟩
      exact ⟨c, (congrArg Subtype.val hc).symm⟩
    · rintro ⟨c, rfl⟩
      exact (lieSubalgebraOfSubgroup (I := I) T).smul_mem c v.2
  have hT' : ∀ t : G, t ∈ T ↔ ∃ s : ℝ, lieExp (s • e₀) = t := by
    intro t
    rw [← SetLike.mem_coe, ← hT.image_lieExp_lieSubalgebraOfSubgroup (I := I)]
    constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨c, rfl⟩ := (he₀ X).mp hX
      exact ⟨c, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s • e₀, (he₀ _).mpr ⟨s, rfl⟩, rfl⟩
  -- the kernel of `s ↦ exp (s e₀)`
  let K : AddSubgroup ℝ :=
    { carrier := {s | lieExp (I := I) (s • e₀) = 1}
      zero_mem' := by simp [lieExp_zero]
      add_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq] at ha hb ⊢
        rw [← lieExp_add_smul', ha, hb, one_mul]
      neg_mem' := fun {a} ha => by
        simp only [mem_ofPred_eq] at ha ⊢
        rw [neg_smul, lieExp_neg, ha, inv_one] }
  have hKc : IsClosed (K : Set ℝ) :=
    isClosed_eq (continuous_lieExp_smul (I := I) e₀) continuous_const
  -- an element of order two in `T`
  obtain ⟨φ⟩ := hT.nonempty_continuousMulEquiv_pi_circle (I := I)
  let t₀ : T := φ.symm (fun _ => Circle.exp π)
  have ht₀2 : t₀ ^ 2 = 1 := by
    rw [← map_pow]
    convert map_one φ.symm
    funext i
    rw [Pi.pow_apply, ← Circle.exp_natCast_mul, Nat.cast_ofNat, Circle.exp_two_pi, Pi.one_apply]
  have ht₀1 : t₀ ≠ 1 := by
    intro h
    have := congrFun (φ.symm.injective (h.trans (map_one φ.symm).symm)) ⟨0, by omega⟩
    exact Circle.exp_pi_ne_one this
  obtain ⟨s₁, hs₁⟩ := (hT' t₀).mp t₀.2
  have hs₁K : s₁ ∉ K := by
    intro h
    apply ht₀1
    exact Subtype.ext (hs₁.symm.trans h)
  have h2s₁K : s₁ + s₁ ∈ K := by
    change lieExp ((s₁ + s₁) • e₀) = 1
    rw [← lieExp_add_smul', hs₁, ← Subgroup.coe_mul, ← pow_two, ht₀2, Subgroup.coe_one]
  have hs₁0 : s₁ ≠ 0 := by
    rintro rfl
    exact hs₁K K.zero_mem
  rcases AddSubgroup.dense_or_isCyclic K with hd | hc
  · exfalso
    have : (K : Set ℝ) = univ := by rw [← hKc.closure_eq, hd.closure_eq]
    exact hs₁K (show s₁ ∈ (K : Set ℝ) by rw [this]; exact mem_univ s₁)
  obtain ⟨a, ha⟩ := hc.exists_generator
  have hKa : ∀ s : ℝ, s ∈ K ↔ ∃ n : ℤ, s = n * (a : ℝ) := by
    intro s
    constructor
    · intro hs
      obtain ⟨n, hn⟩ := ha ⟨s, hs⟩
      exact ⟨n, by rw [← zsmul_eq_mul]; exact (congrArg Subtype.val hn).symm⟩
    · rintro ⟨n, rfl⟩
      rw [← zsmul_eq_mul]
      exact K.zsmul_mem a.2 n
  have ha0 : (a : ℝ) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := (hKa _).mp h2s₁K
    rw [h0, mul_zero] at hn
    exact hs₁0 (by linarith)
  refine ⟨((a : ℝ) / (2 * π)) • e₀, ⟨fun X => ?_, fun s => ?_, fun t => ?_⟩⟩
  · rw [he₀]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c / ((a : ℝ) / (2 * π)), ?_⟩
      rw [smul_smul, div_mul_cancel₀ _ (div_ne_zero ha0 (by positivity))]
    · rintro ⟨c, rfl⟩
      exact ⟨c * ((a : ℝ) / (2 * π)), by rw [smul_smul]⟩
  · rw [smul_smul]
    change s * ((a : ℝ) / (2 * π)) ∈ K ↔ _
    rw [hKa]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      field_simp at hn
      rw [hn]
      ring
    · rintro ⟨n, rfl⟩
      exact ⟨n, by field_simp⟩
  · rw [hT']
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨s / ((a : ℝ) / (2 * π)), ?_⟩
      rw [smul_smul, div_mul_cancel₀ _ (div_ne_zero ha0 (by positivity))]
    · rintro ⟨s, rfl⟩
      exact ⟨s * ((a : ℝ) / (2 * π)), by rw [smul_smul]⟩

end Generator

section Weights

variable {T : Subgroup G} {e : LeftInvariantDerivation I G}
  {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}

omit [CompactSpace G] in
/-- **Weights are integers**: `exp (2π e) = 1`. -/
theorem exists_nat_weight (he : IsCircleGenerator T e)
    (hB : IsInvariantInnerProduct B) {Y : LeftInvariantDerivation I G} {k : ℝ} (hk : 0 < k)
    (hY : Y ≠ 0) (h : ⁅e, ⁅e, Y⁆⁆ = -(k ^ 2) • Y) : ∃ m : ℕ, 0 < m ∧ k = m := by
  have hk0 : k ≠ 0 := hk.ne'
  have hBY := hB.self_lie e Y
  have hYY := hB.pos Y hY
  -- `k` is an integer, since `exp (2π e) = 1`
  obtain ⟨m, hm⟩ : ∃ m : ℤ, k = m := by
    have h1 := Ad_lieExp_smul_apply_of_lie_lie (I := I) hk0 h (2 * π)
    rw [he.lieExp_two_pi, Ad_one, LieEquiv.refl_apply] at h1
    have h2 := congrArg (fun Z => B Z Y) h1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h2
    rw [hB.symm ⁅e, Y⁆, hBY, mul_zero, add_zero] at h2
    have hcos : Real.cos (k * (2 * π)) = 1 := by
      have := mul_right_cancel₀ hYY.ne' (h2.symm.trans (one_mul _).symm)
      exact this
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hcos
    refine ⟨n, ?_⟩
    have := Real.pi_pos
    nlinarith
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := hm ▸ hk
    exact_mod_cast this
  refine ⟨m.toNat, by omega, ?_⟩
  rw [hm]
  exact_mod_cast (Int.toNat_of_nonneg hm0.le).symm

omit [CompactSpace G] in
/-- **The smallest weight on an invariant subspace.** If `S` is an `ad e`-invariant subspace on
which `ad e` is not zero, there is a smallest positive weight of `ad e` on `S`. -/
theorem exists_minimal_weight (he : IsCircleGenerator T e) (hB : IsInvariantInnerProduct B)
    (S : Submodule ℝ (LeftInvariantDerivation I G)) (hSad : ∀ X ∈ S, ⁅e, X⁆ ∈ S)
    (hD : ∃ X ∈ S, ⁅e, X⁆ ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ (∃ Y ∈ S, Y ≠ 0 ∧ ⁅e, ⁅e, Y⁆⁆ = -((k : ℝ) ^ 2) • Y) ∧
      ∀ j : ℕ, 0 < j → j < k → ∀ Y ∈ S, ⁅e, ⁅e, Y⁆⁆ = -((j : ℝ) ^ 2) • Y → Y = 0 := by
  classical
  obtain ⟨X, hX, hDX⟩ := hD
  have hex : ∃ k : ℕ, 0 < k ∧ ∃ Y ∈ S, Y ≠ 0 ∧ ⁅e, ⁅e, Y⁆⁆ = -((k : ℝ) ^ 2) • Y := by
    let A : S →ₗ[ℝ] S := (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) e).restrict hSad
    let B' : LinearMap.BilinForm ℝ S := B.compl₁₂ S.subtype S.subtype
    obtain ⟨⟨Y, hYS⟩, hY0, k, hk, hYk⟩ := exists_sq_eq_neg_smul B'
      (fun x y => hB.symm x y) (fun x hx => hB.pos x (fun h => hx (Subtype.ext h)))
      A (fun x y => hB.lie e x y) (x₀ := ⟨X, hX⟩) (fun h => hDX (congrArg Subtype.val h))
    have hYk' : ⁅e, ⁅e, Y⁆⁆ = -(k ^ 2) • Y := congrArg Subtype.val hYk
    have hY0' : Y ≠ 0 := fun h => hY0 (Subtype.ext h)
    obtain ⟨m, hm, rfl⟩ := exists_nat_weight he hB hk hY0' hYk'
    exact ⟨m, hm, Y, hYS, hY0', hYk'⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj hjk Y hY h => ?_⟩
  by_contra hY0
  exact Nat.find_min hex hjk ⟨hj, Y, hY, hY0, h⟩

/-- **A quaternion triple in rank one**: if the maximal torus of `G` is a circle with generator
`e` which is not central in the Lie algebra, then the Lie algebra has a quaternion triple. -/
theorem exists_quaternionTriple (hT : IsMaximalTorus T) (he : IsCircleGenerator T e)
    (hB : IsInvariantInnerProduct B) (hD : ∃ X : LeftInvariantDerivation I G, ⁅e, X⁆ ≠ 0) :
    ∃ e' Y K : LeftInvariantDerivation I G, IsQuaternionTriple e' Y K := by
  have he0 := he.ne_zero
  obtain ⟨n, hn, ⟨Y, -, hY, hYk⟩, hmin⟩ := exists_minimal_weight he hB ⊤ (fun _ _ => trivial)
    (by obtain ⟨X, hX⟩ := hD; exact ⟨X, trivial, hX⟩)
  obtain ⟨k, hkn⟩ : ∃ k : ℝ, k = n := ⟨_, rfl⟩
  have hk : 0 < k := by rw [hkn]; exact_mod_cast hn
  rw [← hkn] at hYk
  obtain ⟨c, hc, hYZ⟩ := exists_lie_lie_eq_smul hT he hB hk hY hYk
  have hYZo : B Y ⁅e, Y⁆ = 0 := hB.self_lie e Y
  obtain ⟨Z, hZ⟩ : ∃ Z, ⁅e, Y⁆ = Z := ⟨_, rfl⟩
  rw [hZ] at hYk hYZ hYZo
  have hk2 : k ^ 2 ≠ 0 := by positivity
  have hZ0 : Z ≠ 0 := by
    intro h0
    rw [h0, lie_zero, eq_comm, smul_eq_zero] at hYk
    exact hY (hYk.resolve_left (neg_ne_zero.2 hk2))
  -- orthogonality of `e, Y, Z`
  have heZ : B e Z = 0 := by
    rw [← hZ, ← neg_neg (B e _), ← hB.lie, lie_self, map_zero, LinearMap.zero_apply, neg_zero]
  have heY : B e Y = 0 := by
    have h1 : B e ⁅e, Z⁆ = 0 := by
      rw [← neg_neg (B e _), ← hB.lie, lie_self, map_zero, LinearMap.zero_apply, neg_zero]
    rw [hYk, map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.2 hk2)
  -- the orthogonal complement of `e, Y, Z` is zero
  let S : Submodule ℝ (LeftInvariantDerivation I G) :=
    { carrier := {X | B X e = 0 ∧ B X Y = 0 ∧ B X Z = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, map_add, LinearMap.add_apply] at ha hb ⊢
        refine ⟨?_, ?_, ?_⟩ <;> linarith [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
      zero_mem' := by simp
      smul_mem' := fun r a ha => by
        simp only [mem_ofPred_eq, map_smul, LinearMap.smul_apply, smul_eq_mul] at ha ⊢
        rw [ha.1, ha.2.1, ha.2.2]
        simp }
  have hSad : ∀ X ∈ S, ⁅e, X⁆ ∈ S := by
    rintro X ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hB.lie, lie_self, map_zero, neg_zero]
    · rw [hB.lie, hZ, h3, neg_zero]
    · rw [hB.lie, hYk, map_smul, h2, smul_zero, neg_zero]
  have hSY : ∀ X ∈ S, ⁅Y, X⁆ ∈ S := by
    rintro X ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hB.lie, ← lie_skew Y e, hZ, map_neg, h3, neg_zero, neg_zero]
    · rw [hB.lie, lie_self, map_zero, neg_zero]
    · rw [hB.lie, hYZ, map_smul, h1, smul_zero, neg_zero]
  have hSZ : ∀ X ∈ S, ⁅Z, X⁆ ∈ S := by
    rintro X ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hB.lie, ← lie_skew Z e, hYk, map_neg, map_smul, h2, smul_zero, neg_zero, neg_zero]
    · rw [hB.lie, ← lie_skew Z Y, hYZ, map_neg, map_smul, h1, smul_zero, neg_zero, neg_zero]
    · rw [hB.lie, lie_self, map_zero, neg_zero]
  have hS : ∀ X ∈ S, X = 0 := by
    intro X hX
    by_contra hX0
    have hDX : ⁅e, X⁆ ≠ 0 := fun h0 => hX0 (eq_zero_of_lie_eq_zero_of_orthogonal hT he hB h0 hX.1)
    obtain ⟨n', hn', ⟨Y', hY'S, hY'0, hY'k⟩, hmin'⟩ := exists_minimal_weight he hB S hSad
      ⟨X, hX, hDX⟩
    have hnn : n ≤ n' := by
      by_contra h
      exact hY'0 (hmin n' hn' (by omega) Y' trivial hY'k)
    obtain ⟨k', hkn'⟩ : ∃ k' : ℝ, k' = n' := ⟨_, rfl⟩
    have hk' : 0 < k' := by rw [hkn']; exact_mod_cast hn'
    rw [← hkn'] at hY'k
    obtain ⟨Z', hZ'⟩ : ∃ Z', ⁅e, Y'⁆ = Z' := ⟨_, rfl⟩
    rw [hZ'] at hY'k
    have hZ'S : Z' ∈ S := hZ' ▸ hSad _ hY'S
    obtain ⟨a, ha⟩ : ∃ a, ⁅Y, Y'⁆ = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, ⁅Z, Z'⁆ = b := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, ⁅Z, Y'⁆ = u := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, ⁅Y, Z'⁆ = v := ⟨_, rfl⟩
    have haS : a ∈ S := ha ▸ hSY _ hY'S
    have hbS : b ∈ S := hb ▸ hSZ _ hZ'S
    have huS : u ∈ S := hu ▸ hSZ _ hY'S
    have hvS : v ∈ S := hv ▸ hSY _ hZ'S
    have hDa : ⁅e, a⁆ = u + v := by rw [← ha, leibniz_lie, hZ, hZ', hu, hv]
    have hDu : ⁅e, u⁆ = -(k ^ 2) • a + b := by
      rw [← hu, leibniz_lie, hYk, hZ', smul_lie, ha, hb]
    have hDv : ⁅e, v⁆ = b - (k' ^ 2) • a := by
      rw [← hv, leibniz_lie, hZ, hY'k, lie_smul, ha, hb]
      module
    have hDb : ⁅e, b⁆ = -(k ^ 2) • v - (k' ^ 2) • u := by
      rw [← hb, leibniz_lie, hYk, hY'k, smul_lie, lie_smul, hu, hv]
      module
    -- the lowering combinations, of weight `k' - k`
    set P := a + (k * k')⁻¹ • b with hP
    set Q := k⁻¹ • u - k'⁻¹ • v with hQ
    have hk0 := hk.ne'
    have hk0' := hk'.ne'
    have hDP : ⁅e, P⁆ = -(k' - k) • Q := by
      rw [hP, hQ, lie_add, lie_smul, hDa, hDb]
      match_scalars <;> field_simp <;> ring
    have hDQ : ⁅e, Q⁆ = (k' - k) • P := by
      rw [hP, hQ, lie_sub, lie_smul, lie_smul, hDu, hDv]
      match_scalars <;> field_simp
      ring
    have hPS : P ∈ S := S.add_mem haS (S.smul_mem _ hbS)
    have hQS : Q ∈ S := S.sub_mem (S.smul_mem _ huS) (S.smul_mem _ hvS)
    have hPQ : P = 0 ∧ Q = 0 := by
      rcases hnn.eq_or_lt with h | h
      · have hkk : k' - k = 0 := by rw [hkn, hkn', h, sub_self]
        rw [hkk] at hDP hDQ
        rw [neg_zero, zero_smul] at hDP
        rw [zero_smul] at hDQ
        exact ⟨eq_zero_of_lie_eq_zero_of_orthogonal hT he hB hDP hPS.1,
          eq_zero_of_lie_eq_zero_of_orthogonal hT he hB hDQ hQS.1⟩
      · have hj : ((n' - n : ℕ) : ℝ) = k' - k := by rw [hkn, hkn', Nat.cast_sub h.le]
        have h1 := hmin' (n' - n) (by omega) (by omega)
        rw [hj] at h1
        refine ⟨h1 P hPS ?_, h1 Q hQS ?_⟩
        · rw [hDP, lie_smul, hDQ]
          module
        · rw [hDQ, lie_smul, hDP]
          module
    -- the contradiction from the Jacobi identity
    have hbP : b = -(k * k') • a := by
      have := hPQ.1
      rw [hP] at this
      have h2 : (k * k') • (a + (k * k')⁻¹ • b) = 0 := by rw [this, smul_zero]
      rw [smul_add, smul_inv_smul₀ (by positivity)] at h2
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right h2
    have hvQ : v = (k' / k) • u := by
      have := hPQ.2
      rw [hQ, sub_eq_zero] at this
      have h2 := congrArg (fun x => k' • x) this
      simp only [smul_smul] at h2
      rw [mul_inv_cancel₀ hk0', one_smul] at h2
      rw [← h2, div_eq_mul_inv]
    have hZY : ⁅Z, Y⁆ = -c • e := by rw [← lie_skew, hYZ, neg_smul]
    have hJ : ⁅Z, v⁆ - ⁅Y, b⁆ = (c * k' ^ 2) • Y' := by
      rw [← hv, ← hb, leibniz_lie Z Y Z', hZY, smul_lie, hY'k]
      module
    have h1 : B (⁅Z, v⁆ - ⁅Y, b⁆) Y' = (c * k' ^ 2) * B Y' Y' := by
      rw [hJ, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [map_sub, LinearMap.sub_apply, hB.lie, hB.lie, hu, ha, hvQ, hbP, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h1
    have h2 := hB.nonneg u
    have h3 := hB.nonneg a
    have h4 : 0 < c * k' ^ 2 * B Y' Y' := mul_pos (by positivity) (hB.pos Y' hY'0)
    have h5 : 0 ≤ k' / k * B u u := mul_nonneg (by positivity) h2
    have h6 : 0 ≤ k * k' * B a a := mul_nonneg (by positivity) h3
    linarith
  -- normalization
  set r := 2 / Real.sqrt c with hr
  have hsc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hs0 : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hrc : r * r * c = 4 := by
    rw [hr]
    field_simp
    rw [hsc]
    ring
  have hk0 := hk.ne'
  refine ⟨(2 / k) • e, r • Y, (r / k) • Z, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lie_smul, smul_lie, hZ, smul_smul, smul_smul]
    congr 1
    ring
  · rw [lie_smul, smul_lie, hYZ, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp
    linarith
  · rw [smul_lie, lie_smul, ← lie_skew, hYk, neg_smul, neg_neg, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  · exact smul_ne_zero (div_ne_zero two_ne_zero hk0) he0
  · intro X
    have hY0 := hB.pos Y hY
    have hZ0' := hB.pos Z hZ0
    have he0' := hB.pos e he0
    set X' := X - (B X e / B e e) • e - (B X Y / B Y Y) • Y - (B X Z / B Z Z) • Z with hX'
    have hYe : B Y e = 0 := by rw [hB.symm, heY]
    have hZe : B Z e = 0 := by rw [hB.symm, heZ]
    have hZY : B Z Y = 0 := by rw [hB.symm, hYZo]
    have hX'S : X' ∈ S := by
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [hX', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul, heY, heZ, hYZo, hYe, hZe, hZY, mul_zero, sub_zero]
        rw [div_mul_cancel₀ _ (by positivity), sub_self]
    have h0 := hS X' hX'S
    have hr0 : r ≠ 0 := div_ne_zero two_ne_zero hs0
    refine ⟨(B X e / B e e) / (2 / k), (B X Y / B Y Y) / r, (B X Z / B Z Z) / (r / k), ?_⟩
    rw [smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ (div_ne_zero two_ne_zero hk0),
      div_mul_cancel₀ _ hr0, div_mul_cancel₀ _ (div_ne_zero hr0 hk0)]
    rw [← sub_eq_zero, ← h0, hX']
    abel

end Weights

section Hom

variable {e Y K : LeftInvariantDerivation I G}

/-- **A homomorphism from the unit quaternions** for a compact Lie group whose Lie algebra has a
quaternion triple `e, Y, K`: a continuous homomorphism `ψ : S³ → G` with kernel in `{±1}` and
`ψ (exp u) = exp (L u)` for pure imaginary `u`. -/
theorem exists_unitary_hom_ker (h : IsQuaternionTriple e Y K) :
    ∃ ψ : unitary ℍ[ℝ] →* G, Continuous ψ ∧
      (∀ q : unitary ℍ[ℝ], ψ q = 1 → (q : ℍ[ℝ]) = 1 ∨ (q : ℍ[ℝ]) = -1) ∧
      ∀ (u : ℍ[ℝ]) (hu : u.re = 0), ψ ⟨exp u, exp_mem_unitary hu⟩ = lieExp (quatLie e Y K u) := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := locallyPathConnectedSpace_unitary
  set A := AdUnits (I := I) (G := G) with hA
  let p : G →* A.range := A.rangeRestrict
  have hpc : Continuous p := continuous_AdUnits.subtype_mk _
  have hpq : IsQuotientMap p := hpc.isClosedMap.isQuotientMap hpc A.rangeRestrict_surjective
  have hdisc : IsDiscrete (p.ker : Set G) := by
    rw [MonoidHom.ker_rangeRestrict]
    exact isDiscrete_iff_discreteTopology.mpr (discreteTopology_ker_AdUnits h)
  have hcov : IsCoveringMap p :=
    (hpq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hdisc).isCoveringMap
  have hunit : ∀ q : unitary ℍ[ℝ], conjLie h q * conjLie h (star (q : ℍ[ℝ])) = 1 ∧
      conjLie h (star (q : ℍ[ℝ])) * conjLie h q = 1 := by
    intro q
    rw [← conjLie_mul, ← conjLie_mul, Unitary.mul_star_self_of_mem q.2,
      Unitary.star_mul_self_of_mem q.2, conjLie_one]
    exact ⟨rfl, rfl⟩
  let φU : unitary ℍ[ℝ] → (LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)ˣ :=
    fun q => ⟨conjLie h q, conjLie h (star (q : ℍ[ℝ])), (hunit q).1, (hunit q).2⟩
  have hφexp : ∀ (u : ℍ[ℝ]) (hu : u.re = 0),
      φU ⟨exp u, exp_mem_unitary hu⟩ = A (lieExp (quatLie e Y K u)) := by
    intro u hu
    apply Units.ext
    refine ContinuousLinearMap.ext fun X => ?_
    exact (conjLie_exp h hu X).trans (AdUnits_apply _ _).symm
  have hφR : ∀ q, φU q ∈ A.range := by
    intro q
    obtain ⟨u, hu, hq⟩ := exists_exp_eq_of_mem_unitary q.2
    have : q = ⟨exp u, exp_mem_unitary hu⟩ := Subtype.ext hq.symm
    rw [this, hφexp u hu]
    exact ⟨_, rfl⟩
  have hφc : Continuous φU := Units.continuous_iff.mpr
    ⟨(continuous_conjLie h).comp continuous_subtype_val,
      (continuous_conjLie h).comp (continuous_star.comp continuous_subtype_val)⟩
  let φ : C(unitary ℍ[ℝ], A.range) := ⟨fun q => ⟨φU q, hφR q⟩, hφc.subtype_mk _⟩
  have hφ1 : p 1 = φ 1 := by
    rw [map_one]
    apply Subtype.ext
    apply Units.ext
    exact (conjLie_one h).symm
  have hφmul : ∀ q r, φ (q * r) = φ q * φ r := by
    intro q r
    apply Subtype.ext
    apply Units.ext
    exact conjLie_mul h q r
  obtain ⟨F, ⟨hF1, hFp⟩, -⟩ := hcov.existsUnique_continuousMap_lifts φ 1 1 hφ1
  have hFp' : ∀ q, p (F q) = φ q := fun q => congrFun hFp q
  have hFmul : ∀ q r, F (q * r) = F q * F r := by
    have := hcov.eq_of_comp_eq (A := unitary ℍ[ℝ] × unitary ℍ[ℝ])
      (g₁ := fun x => F (x.1 * x.2)) (g₂ := fun x => F x.1 * F x.2)
      (F.continuous.comp (continuous_fst.mul continuous_snd))
      ((F.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd))
      (by funext x; simp only [Function.comp_apply, map_mul, hFp', hφmul]) (1, 1)
      (by simp only [mul_one, hF1])
    intro q r
    exact congrFun this (q, r)
  let ψ : unitary ℍ[ℝ] →* G := { toFun := F, map_one' := hF1, map_mul' := hFmul }
  have hAd : ∀ q X, Ad (I := I) (ψ q) X = conjLie h q X := by
    intro q X
    have h2 := congrArg (fun r : A.range => ((r : (LeftInvariantDerivation I G →L[ℝ]
      LeftInvariantDerivation I G)ˣ) : LeftInvariantDerivation I G →L[ℝ]
      LeftInvariantDerivation I G) X) (hFp' q)
    rw [← AdUnits_apply]
    exact h2
  have hexp : ∀ (u : ℍ[ℝ]) (hu : u.re = 0),
      ψ ⟨exp u, exp_mem_unitary hu⟩ = lieExp (quatLie e Y K u) := by
    intro u hu
    have hsu : ∀ s : ℝ, (s • u).re = 0 := fun s => by simp [hu]
    have hce : Continuous fun s : ℝ => exp (s • u) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_exp_smul_const u s).continuousAt
    have := hcov.eq_of_comp_eq (A := ℝ)
      (g₁ := fun s => F ⟨exp (s • u), exp_mem_unitary (hsu s)⟩)
      (g₂ := fun s => lieExp (s • quatLie e Y K u))
      (F.continuous.comp (hce.subtype_mk _)) (continuous_lieExp_smul _) ?_ 0 ?_
    · change F ⟨exp u, _⟩ = _
      simpa using congrFun this 1
    · funext s
      simp only [Function.comp_apply, hFp']
      apply Subtype.ext
      change φU _ = A _
      rw [hφexp _ (hsu s), map_smul]
    · simp only [zero_smul, lieExp_zero]
      rw [← hF1]
      congr 1
      exact Subtype.ext (exp_zero)
  refine ⟨ψ, F.continuous, ?_, hexp⟩
  intro q hq
  have hcomm : ∀ w : ℍ[ℝ], w.re = 0 → (q : ℍ[ℝ]) * w = w * q := by
    intro w hw
    have h1 : quatLie e Y K ((q : ℍ[ℝ]) * w * star (q : ℍ[ℝ])) = quatLie e Y K w := by
      have := hAd q (quatLie e Y K w)
      rw [hq, Ad_one, LieEquiv.refl_apply, conjLie_apply, lieQuat_quatLie h hw] at this
      exact this.symm
    have h2 := eq_of_quatLie_eq h (re_mul_mul_star hw _) hw h1
    calc (q : ℍ[ℝ]) * w = q * w * (star (q : ℍ[ℝ]) * q) := by
          rw [Unitary.star_mul_self_of_mem q.2, mul_one]
      _ = (q * w * star (q : ℍ[ℝ])) * q := by simp only [mul_assoc]
      _ = w * q := by rw [h2]
  have hI := hcomm ⟨0, 1, 0, 0⟩ rfl
  have hJ := hcomm ⟨0, 0, 1, 0⟩ rfl
  have hI2 := congrArg QuaternionAlgebra.imJ hI
  have hI3 := congrArg QuaternionAlgebra.imK hI
  have hJ3 := congrArg QuaternionAlgebra.imK hJ
  simp at hI2 hI3 hJ3
  have hb : (q : ℍ[ℝ]).imI = 0 := by linarith
  have hc : (q : ℍ[ℝ]).imJ = 0 := by linarith
  have hd : (q : ℍ[ℝ]).imK = 0 := by linarith
  have hn := normSq_eq_one_of_mem_unitary q.2
  rw [normSq_def', hb, hc, hd] at hn
  have hre : (q : ℍ[ℝ]).re = 1 ∨ (q : ℍ[ℝ]).re = -1 := by
    have : ((q : ℍ[ℝ]).re - 1) * ((q : ℍ[ℝ]).re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h' | h'
    · left; linarith
    · right; linarith
  rcases hre with h' | h'
  · left
    ext <;> simp [h', hb, hc, hd]
  · right
    ext <;> simp [h', hb, hc, hd]

end Hom

section Rank

/-- A torus of covering dimension at most one has a Lie algebra of dimension at most one. -/
theorem finrank_le_one_of_coveringDim_le_one {T : Subgroup G} (hT : IsTorus T)
    (h : coveringDim T ≤ 1) :
    Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) T) ≤ 1 := by
  have hG : TopologicalGroup.IsFiniteDimRealLieGroup G := isFiniteDimRealLieGroup_of_lieGroup I G
  obtain ⟨φ⟩ := hT.nonempty_continuousMulEquiv_pi_circle (I := I)
  set r := Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) T)
  by_contra hr
  push Not at hr
  have hTL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hT.isClosed
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isClosed.isCompact
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, hr⟩
  have h01 : i1 ≠ i0 := fun h => by simpa [i0, i1] using congrArg Fin.val h
  let f : T →* Circle :=
    (Pi.evalMonoidHom (fun _ : Fin r => Circle) i0).comp φ.toMulEquiv.toMonoidHom
  have hf : Continuous f := (continuous_apply i0).comp φ.continuous
  have hfs : Function.Surjective f := fun z => ⟨φ.symm fun _ => z, by simp [f]⟩
  have h1 := coveringDim_eq_coveringDim_ker_add_one hTL hf hfs
  have hker : IsClosed (f.ker : Set T) := isClosed_singleton.preimage hf
  have hKL := isFiniteDimRealLieGroup_subgroup_of_isClosed hTL f.ker hker
  have : CompactSpace f.ker := isCompact_iff_compactSpace.mp hker.isCompact
  let g : f.ker →* Circle :=
    ((Pi.evalMonoidHom (fun _ : Fin r => Circle) i1).comp φ.toMulEquiv.toMonoidHom).comp
      f.ker.subtype
  have hg : Continuous g := ((continuous_apply i1).comp φ.continuous).comp continuous_subtype_val
  have hgs : Function.Surjective g := fun z => by
    refine ⟨⟨φ.symm (Function.update 1 i1 z), ?_⟩, ?_⟩
    · rw [MonoidHom.mem_ker]
      simp [f, Function.update_of_ne h01.symm]
    · simp [g]
  have h2 := coveringDim_eq_coveringDim_ker_add_one hKL hg hgs
  obtain ⟨N, hN⟩ := exists_coveringDim_eq_le hKL
  obtain ⟨j, -, hj⟩ := hN g.ker (isClosed_singleton.preimage hg)
  rw [h1, h2, hj] at h
  have h3 : j + 1 + 1 ≤ 1 := by exact_mod_cast h
  omega

/-- **The one-parameter group of a circle generator**: if `T = G` then `G ≅ S¹`. -/
theorem nonempty_continuousMulEquiv_circle_of_eq_top {T : Subgroup G}
    {e : LeftInvariantDerivation I G} (he : IsCircleGenerator T e) (hall : ∀ x : G, x ∈ T) :
    Nonempty (G ≃ₜ* Circle) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine nonempty_continuousMulEquiv_of_param (C := ℝ) (fun s => lieExp (I := I) (s • e))
    (fun s => Circle.exp s) (K := Icc 0 (2 * π)) (continuous_lieExp_smul e)
    Circle.exp.continuous (fun x => (he.mem_iff x).mp (hall x)) Circle.exp_surjective
    isCompact_Icc (fun s => ?_) (fun s t => ?_)
    (fun s t => ⟨s + t, lieExp_add_smul' e s t, (Circle.exp_add s t).symm⟩)
  · obtain ⟨s', hs', n, hn⟩ := exists_mem_Icc_sub_eq s
    exact ⟨s', hs', (he.lieExp_eq_lieExp_iff s' s).mpr ⟨n, hn⟩⟩
  · rw [he.lieExp_eq_lieExp_iff, Circle.exp_eq_exp]
    exact exists_congr fun n => ⟨fun h => by linarith, fun h => by linarith⟩

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [ChartedSpace Hm G] [T2Space G] in
/-- **Compact connected Lie groups of rank at most one.** Such a group is trivial, isomorphic to
the circle `S¹`, or the image of the unit quaternions `S³` under a continuous homomorphism with
kernel in `{±1}`, that is `S³` or `SO(3)`. -/
theorem classification_of_lieRank_le_one [ConnectedSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hr : lieRank (⊤ : Subgroup G) ≤ 1) :
    Subsingleton G ∨ Nonempty (G ≃ₜ* Circle) ∨
      ∃ ψ : unitary ℍ[ℝ] →* G, Continuous ψ ∧ Function.Surjective ψ ∧
        ∀ q : unitary ℍ[ℝ], ψ q = 1 → (q : ℍ[ℝ]) = 1 ∨ (q : ℍ[ℝ]) = -1 := by
  obtain ⟨_, d, _, hL⟩ := id hG
  have : LieGroup (𝓡 d) ∞ G := hL
  have : IsTopologicalGroup G := hG.isTopologicalGroup
  obtain ⟨T, hT⟩ := exists_isMaximalTorus (𝓡 d) (G := G)
  have hle : Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓡 d) T) ≤ 1 := by
    refine finrank_le_one_of_coveringDim_le_one hT.isTorus ?_
    rw [coveringDim_eq_lieRank_of_isMaximalTorus hG hT]
    exact_mod_cast hr
  -- a closed subgroup containing all exponentials is the whole group
  have htop : ∀ T' : Subgroup G, IsClosed (T' : Set G) →
      range (lieExp (I := 𝓡 d) (G := G)) ⊆ T' → ∀ x, x ∈ T' := by
    intro T' _ h x
    have h1 : (Subgroup.connectedComponentOfOne G : Set G) ⊆ T' := by
      rw [← closure_range_lieExp_eq_connectedComponentOfOne (I := 𝓡 d)]
      exact Subgroup.closure_le T' |>.mpr h
    refine h1 ?_
    change x ∈ connectedComponent (1 : G)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ x
  rcases Nat.lt_or_ge (Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓡 d) T)) 1 with h0 | h1
  · left
    have h := htop ⊥ isClosed_singleton (by
      rintro _ ⟨X, rfl⟩
      rw [eq_zero_of_finrank_eq_zero hT (by omega) X, lieExp_zero]
      rfl)
    exact ⟨fun x y => (Subgroup.mem_bot.1 (h x)).trans (Subgroup.mem_bot.1 (h y)).symm⟩
  · right
    obtain ⟨e, he⟩ := exists_generator_of_finrank_eq_one hT.isTorus (le_antisymm hle h1)
    obtain ⟨B, hB⟩ := exists_isInvariantInnerProduct (I := 𝓡 d) (G := G)
    by_cases hab : ∀ X : LeftInvariantDerivation (𝓡 d) G, ⁅e, X⁆ = 0
    · left
      refine nonempty_continuousMulEquiv_circle_of_eq_top he (htop T hT.isTorus.isClosed ?_)
      rintro _ ⟨X, rfl⟩
      obtain ⟨c, rfl⟩ := exists_eq_smul_of_lie_eq_zero hT he he.ne_zero (hab X)
      exact (he.mem_iff _).mpr ⟨c, rfl⟩
    · right
      push Not at hab
      obtain ⟨e', Y, K, h⟩ := exists_quaternionTriple hT he hB hab
      obtain ⟨ψ, hψ, hker, hexp⟩ := exists_unitary_hom_ker h
      refine ⟨ψ, hψ, fun x => ?_, hker⟩
      have h2 := (range_unitary_hom h ψ hψ hexp).1
      rw [PreconnectedSpace.connectedComponent_eq_univ] at h2
      exact range_eq_univ.1 h2 x

end Rank

end TopComb.RankOne
