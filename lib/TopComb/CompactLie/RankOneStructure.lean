module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TopComb.CompactLie.RankOneCover

/-!
# Compact Lie groups without `ℤ_p ⊕ ℤ_p`

Let `G` be a compact Lie group none of whose subgroups is `ℤ_p ⊕ ℤ_p` for a prime `p`
(`TopComb.RankOne.NoRankTwo G`), with maximal torus `T`, circle generator `e` and identity
component `G₀`.

* `TopComb.RankOne.mem_connectedComponent_of_commute`: an element commuting with `G₀` lies in
  `G₀`, provided `G₀` lies in the image of the exponential map. Otherwise some `k ∉ G₀` with
  `k^p ∈ G₀` and an element of order `p` of a circle through `k^p` would generate `ℤ_p ⊕ ℤ_p`.
* `TopComb.RankOne.Ad_eq_or_eq_neg_of_mem_normalizer`: an element normalizing `T` sends `e` to
  `±e` under `Ad`.
* `TopComb.RankOne.connectedComponent_eq_of_abelian`: if `𝔤` is abelian, then `G₀ = T`, and every
  `g ∈ G` with `Ad g e = e` lies in `G₀`.
* `TopComb.RankOne.exists_Ad_eq_of_triple`: if `𝔤` has a quaternion triple, every automorphism
  `Ad g` is `Ad x` for some `x ∈ G₀` (the automorphisms of `S³` are inner), and
  `TopComb.RankOne.eq_connectedComponent_of_triple`: `G = G₀`.
-/

@[expose] public section

noncomputable section

namespace TopComb.RankOne

open Set TauCeti TauCeti.Lie Quaternion NormedSpace
open scoped ContDiff Manifold Real Topology

/-- **No `ℤ_p ⊕ ℤ_p`**: for every prime `p`, two commuting elements of order dividing `p`
generate a cyclic group (`b` is a power of `a`, or `a = 1`). -/
def NoRankTwo (G : Type*) [Group G] : Prop :=
  ∀ p : ℕ, p.Prime → ∀ a b : G, a ^ p = 1 → b ^ p = 1 → Commute a b →
    a = 1 ∨ b ∈ Subgroup.zpowers a

theorem NoRankTwo.noKleinFour {G : Type*} [Group G] (h : NoRankTwo G) : NoKleinFour G := by
  intro a b ha hb hab
  rcases h 2 Nat.prime_two a b ha hb hab with h1 | h1
  · exact Or.inl h1
  · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp h1
    have ha' : a ^ (2 : ℤ) = 1 := by rw [zpow_ofNat, ha]
    have hn : a ^ n = a ^ (n % 2) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n 2]
      rw [zpow_add, zpow_mul, ha', one_zpow, mul_one]
    rcases Int.emod_two_eq_zero_or_one n with h2 | h2
    · right; left
      rw [hn, h2, zpow_zero]
    · right; right
      rw [hn, h2, zpow_one]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] finiteDimensional_lieAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Hm : Type*} [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ E Hm} {G : Type*} [TopologicalSpace G] [ChartedSpace Hm G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [CompactSpace G]

variable {T : Subgroup G} {e : LeftInvariantDerivation I G}

omit [CompactSpace G] in
theorem lieExp_conj_smul (b : G) (X : LeftInvariantDerivation I G) (s : ℝ) :
    b * lieExp (I := I) (s • X) * b⁻¹ = lieExp (s • Ad (I := I) b X) := by
  rw [conj_lieExp]
  congr 1
  simp

include I in
omit [CompactSpace G] in
/-- The identity component is open. -/
theorem isOpen_connectedComponent_one : IsOpen (connectedComponent (1 : G)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have h := Subgroup.isOpen_of_mem_nhds (Subgroup.connectedComponentOfOne G) (g := 1)
    (Filter.mem_of_superset (range_lieExp_mem_nhds_one (I := I)) (by
      rintro _ ⟨X, rfl⟩
      exact lieExp_mem_connectedComponent_one X))
  exact h

/-- **An element centralizing the identity component lies in it**: for a compact Lie group
without `ℤ_p ⊕ ℤ_p` whose identity component lies in the image of the exponential map. -/
theorem mem_connectedComponent_of_commute (hR : NoRankTwo G) (hT : IsMaximalTorus T)
    (he : IsCircleGenerator T e) (hexp : connectedComponent (1 : G) ⊆ range (lieExp (I := I)))
    {k : G} (hk : ∀ x ∈ connectedComponent (1 : G), Commute k x) :
    k ∈ connectedComponent (1 : G) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set N := Subgroup.connectedComponentOfOne G with hN
  have hNc : ∀ x, x ∈ N ↔ x ∈ connectedComponent (1 : G) := fun x => Iff.rfl
  have hfin : Finite (G ⧸ N) := Subgroup.quotient_finite_of_isOpen N
    (by rw [hN, Subgroup.coe_connectedComponentOfOne]; exact isOpen_connectedComponent_one (I := I))
  have hidx : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hex : ∃ m, 0 < m ∧ k ^ m ∈ N := by
    obtain ⟨m, hm, -, hkm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hidx k
    exact ⟨m, hm, hkm⟩
  classical
  by_contra hkN
  set m := Nat.find hex with hm
  have hm0 : 0 < m := (Nat.find_spec hex).1
  have hkm : k ^ m ∈ N := (Nat.find_spec hex).2
  have hmin : ∀ j, 0 < j → j < m → k ^ j ∉ N := fun j hj hjm hkj =>
    Nat.find_min hex hjm ⟨hj, hkj⟩
  have hm1 : m ≠ 1 := by
    intro h1
    rw [h1, pow_one] at hkm
    exact hkN hkm
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨q, hq⟩ := hpm
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq; omega
    · exact h
  have hqm : q < m := by
    rw [hq]
    exact lt_mul_left hq0 hp.one_lt
  set k₁ := k ^ q
  have hk₁N : k₁ ∉ N := hmin q hq0 hqm
  have hk₁p : k₁ ^ p ∈ N := by
    rw [← pow_mul, mul_comm, ← hq]
    exact hkm
  have hk₁c : ∀ x ∈ connectedComponent (1 : G), Commute k₁ x := fun x hx => (hk x hx).pow_left q
  obtain ⟨X, hX⟩ := hexp hk₁p
  obtain ⟨a, ha⟩ := hT.exists_Ad_mem_lieSubalgebraOfSubgroup X
  obtain ⟨s, hs⟩ := (he.mem_lie_iff _).mp ha
  set b := a⁻¹
  have hXb : X = Ad (I := I) b (s • e) := by
    rw [← hs, ← LieEquiv.trans_apply, ← Ad_mul, inv_mul_cancel, Ad_one, LieEquiv.refl_apply]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set h := b * lieExp (I := I) ((s / p) • e) * b⁻¹ with hh
  set c := b * lieExp (I := I) ((2 * π / p) • e) * b⁻¹ with hc
  have hhN : h ∈ connectedComponent (1 : G) := by
    rw [hh, lieExp_conj_smul]
    exact lieExp_mem_connectedComponent_one _
  have hcN : c ∈ connectedComponent (1 : G) := by
    rw [hc, lieExp_conj_smul]
    exact lieExp_mem_connectedComponent_one _
  have hhp : h ^ p = lieExp X := by
    rw [hh, conj_pow, lieExp_smul_pow, mul_div_cancel₀ _ hp0, lieExp_conj_smul, hXb]
    congr 1
    simp
  have hcp : c ^ p = 1 := by
    rw [hc, conj_pow, lieExp_smul_pow, mul_div_cancel₀ _ hp0, he.lieExp_two_pi, mul_one,
      mul_inv_cancel]
  have hc1 : c ≠ 1 := by
    intro hc1
    rw [hc, conj_eq_one_iff, he.exp_eq_one_iff] at hc1
    obtain ⟨n, hn⟩ := hc1
    have h1 : (1 : ℝ) = n * p := by
      field_simp at hn
      have := Real.pi_pos
      nlinarith
    have h2 : (1 : ℤ) = n * p := by exact_mod_cast h1
    have := hp.two_le
    have h3 : (p : ℤ) ∣ 1 := ⟨n, by rw [h2]; ring⟩
    have := Int.eq_one_of_dvd_one (by positivity) h3
    omega
  have hhc : Commute h c := by
    rw [hh, hc]
    exact ((commute_lieExp_smul e (s / p) (2 * π / p)).conj b)
  set u := k₁ * h⁻¹ with hu
  have hup : u ^ p = 1 := by
    rw [hu, (hk₁c h hhN).inv_right.mul_pow, inv_pow, hhp, hX, mul_inv_cancel]
  have hcu : Commute c u := by
    rw [hu]
    exact ((hk₁c c hcN).symm).mul_right hhc.symm.inv_right
  rcases hR p hp c u hcp hup hcu with h1 | h1
  · exact hc1 h1
  · apply hk₁N
    have huN : u ∈ N := (Subgroup.zpowers_le.mpr hcN) h1
    have : k₁ = u * h := by rw [hu, inv_mul_cancel_right]
    rw [this]
    exact N.mul_mem huN hhN

omit [CompactSpace G] in
/-- **Normalizing elements act on `e` by `±1`.** -/
theorem Ad_eq_or_eq_neg_of_mem_normalizer (hT : IsMaximalTorus T) (he : IsCircleGenerator T e)
    {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)} (hB : IsInvariantInnerProduct B)
    {n : G} (hn : n ∈ Subgroup.normalizer (T : Set G)) :
    Ad (I := I) n e = e ∨ Ad (I := I) n e = -e := by
  have hmem : Ad (I := I) n e ∈ lieSubalgebraOfSubgroup (I := I) T := by
    rw [mem_lieSubalgebraOfSubgroup hT.isTorus.isClosed]
    intro t
    rw [← lieExp_conj_smul]
    exact (Subgroup.mem_normalizer_iff.mp hn _).mp ((he.mem_iff _).mpr ⟨t, rfl⟩)
  obtain ⟨c, hc⟩ := (he.mem_lie_iff _).mp hmem
  have h1 := hB.Ad_apply n e e
  simp only [hc, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  have hpos := hB.pos e he.ne_zero
  have hc2 : (c - 1) * (c + 1) = 0 := by
    have : (c * c - 1) * B e e = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hpos.ne'
  rcases mul_eq_zero.mp hc2 with h | h
  · left
    rw [hc, show c = 1 by linarith, one_smul]
  · right
    rw [hc, show c = -1 by linarith, neg_one_smul]

include I in
/-- For every `g` some `c` in the identity component has `c * g` in the normalizer of `T`. -/
theorem exists_mul_mem_normalizer (hT : IsMaximalTorus T) (g : G) :
    ∃ c ∈ connectedComponent (1 : G), c * g ∈ Subgroup.normalizer (T : Set G) := by
  obtain ⟨c, hc, hcg⟩ := hT.exists_mem_connectedComponentIn_mul_mem_normalizer_of_le I
    (K := ⊤) (by simp) le_top le_top
  exact ⟨c, by simpa [connectedComponentIn_univ] using hc, hcg⟩

omit [CompactSpace G] in
/-- An element with trivial `Ad` commutes with the image of the exponential map. -/
theorem commute_of_Ad_eq {k : G} (hk : ∀ X, Ad (I := I) k X = X)
    (X : LeftInvariantDerivation I G) : Commute k (lieExp X) := by
  rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul, conj_lieExp, hk]

section Abelian

/-- **The abelian case**: if `e` commutes with all of `𝔤`, then the identity component is the
circle `T`, and every `g` with `Ad g e = e` lies in it. -/
theorem connectedComponent_eq_of_abelian (hR : NoRankTwo G) (hT : IsMaximalTorus T)
    (he : IsCircleGenerator T e) (hab : ∀ X : LeftInvariantDerivation I G, ⁅e, X⁆ = 0) :
    connectedComponent (1 : G) = T ∧
      ∀ g : G, Ad (I := I) g e = e → g ∈ connectedComponent (1 : G) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hspan : ∀ X : LeftInvariantDerivation I G, ∃ c : ℝ, X = c • e := fun X =>
    exists_eq_smul_of_lie_eq_zero hT he he.ne_zero (hab X)
  have hrange : range (lieExp (I := I) (G := G)) ⊆ T := by
    rintro _ ⟨X, rfl⟩
    obtain ⟨c, rfl⟩ := hspan X
    exact (he.mem_iff _).mpr ⟨c, rfl⟩
  have hT0 : (T : Set G) ⊆ connectedComponent (1 : G) :=
    hT.isTorus.isConnected.isPreconnected.subset_connectedComponent T.one_mem
  have h0T : connectedComponent (1 : G) = T := by
    refine Set.Subset.antisymm ?_ hT0
    have h1 : (Subgroup.connectedComponentOfOne G : Set G) ⊆ T := by
      rw [← closure_range_lieExp_eq_connectedComponentOfOne (I := I)]
      exact Subgroup.closure_le T |>.mpr hrange
    exact h1
  refine ⟨h0T, fun g hg => ?_⟩
  refine mem_connectedComponent_of_commute hR hT he (h0T.trans_subset ?_) fun x hx => ?_
  · intro t ht
    obtain ⟨s, rfl⟩ := (he.mem_iff t).mp ht
    exact ⟨_, rfl⟩
  · rw [h0T] at hx
    obtain ⟨s, rfl⟩ := (he.mem_iff x).mp hx
    rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul, lieExp_conj_smul, hg]

end Abelian

section Triple

variable {Y K : LeftInvariantDerivation I G}

omit [T2Space G] [CompactSpace G] in
/-- Inner products among `e, Y, K`. -/
theorem IsQuaternionTriple.inner_eq {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
    (hB : IsInvariantInnerProduct B) (h : IsQuaternionTriple e Y K) :
    B e Y = 0 ∧ B e K = 0 ∧ B Y K = 0 ∧ B K K = B Y Y := by
  have heK : ⁅e, K⁆ = -(2 : ℝ) • Y := by rw [← lie_skew, h.lie_Ke, neg_smul]
  have h1 : B e K = 0 := by
    have := hB.lie e e Y
    rw [lie_self, map_zero, LinearMap.zero_apply, h.lie_eY, map_smul, smul_eq_mul] at this
    linarith
  have h2 : B e Y = 0 := by
    have h3 : B e ⁅e, K⁆ = 0 := by
      have := hB.lie e e K
      rw [lie_self, map_zero, LinearMap.zero_apply] at this
      linarith
    rw [heK, map_smul, smul_eq_mul] at h3
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  have h3 : B Y K = 0 := by
    have := hB.self_lie e Y
    rw [h.lie_eY, map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have h4 : B K K = B Y Y := by
    have := hB.lie e Y K
    rw [h.lie_eY, heK, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at this
    linarith
  exact ⟨h2, h1, h3, h4⟩

/-- **Angles on the unit circle.** -/
theorem exists_cos_sin_eq {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
  have hs : Real.sqrt (1 - a ^ 2) = |b| := by
    rw [show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 b with hb | hb
  · refine ⟨Real.arccos a, Real.cos_arccos ha.1 ha.2, ?_⟩
    rw [Real.sin_arccos, hs, abs_of_nonneg hb]
  · refine ⟨-Real.arccos a, by rw [Real.cos_neg, Real.cos_arccos ha.1 ha.2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, hs, abs_of_neg hb, neg_neg]

omit [CompactSpace G] in
/-- **Automorphisms fixing `e` are rotations**: if `Ad n e = e`, then `Ad n = Ad (exp (s e))` for
some `s`. -/
theorem exists_Ad_eq_lieExp_of_Ad_eq {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
    (hB : IsInvariantInnerProduct B) (h : IsQuaternionTriple e Y K) {n : G}
    (hn : Ad (I := I) n e = e) :
    ∃ s : ℝ, ∀ X, Ad (I := I) n X = Ad (I := I) (lieExp (s • e)) X := by
  obtain ⟨heY, heK, hYK, hKK⟩ := h.inner_eq hB
  have heK' : ⁅e, K⁆ = -(2 : ℝ) • Y := by rw [← lie_skew, h.lie_Ke, neg_smul]
  have hY0 : Y ≠ 0 := by
    intro h0
    have := h.lie_Ke
    rw [h0, smul_zero] at this
    have h1 := h.lie_YK
    rw [h0, zero_lie, eq_comm, smul_eq_zero] at h1
    exact h.ne_zero (h1.resolve_left two_ne_zero)
  have hYY := hB.pos Y hY0
  have hee := hB.pos e h.ne_zero
  have hYe : B Y e = 0 := by rw [hB.symm, heY]
  have hKe : B K e = 0 := by rw [hB.symm, heK]
  have hKY : B K Y = 0 := by rw [hB.symm, hYK]
  obtain ⟨a, b, c, habc⟩ := h.span (Ad (I := I) n Y)
  have ha : a = 0 := by
    have h1 := hB.Ad_apply n Y e
    rw [hn, habc] at h1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hYe,
      hKe] at h1
    have : a * B e e = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hee.ne'
  subst ha
  have hbc : b ^ 2 + c ^ 2 = 1 := by
    have h1 := hB.Ad_apply n Y Y
    rw [habc] at h1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      zero_smul, zero_add, hYK, hKY, hKK] at h1
    have : (b ^ 2 + c ^ 2 - 1) * B Y Y = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right hYY.ne'
    linarith
  obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_eq hbc
  refine ⟨θ / 2, fun X => ?_⟩
  have hDDY : ⁅e, ⁅e, Y⁆⁆ = -((2 : ℝ) ^ 2) • Y := by
    rw [h.lie_eY, lie_smul, heK']
    module
  have hrotY : Ad (I := I) (lieExp ((θ / 2) • e)) Y = Ad (I := I) n Y := by
    rw [Ad_lieExp_smul_apply_of_lie_lie two_ne_zero hDDY, habc, h.lie_eY,
      show 2 * (θ / 2) = θ by ring, hcos, hsin, zero_smul, zero_add, smul_smul]
    congr 2
    field_simp
  have hrote : Ad (I := I) (lieExp ((θ / 2) • e)) e = e :=
    Ad_lieExp_smul_apply_eq_self_of_lie_eq_zero (lie_self e) _
  have hK : K = (1 / 2 : ℝ) • ⁅e, Y⁆ := by
    rw [h.lie_eY, smul_smul]
    norm_num
  have hrotK : Ad (I := I) (lieExp ((θ / 2) • e)) K = Ad (I := I) n K := by
    rw [hK, map_smul, map_smul, LieEquiv.map_lie, LieEquiv.map_lie, hrote, hn, hrotY]
  obtain ⟨p, q, r, rfl⟩ := h.span X
  simp only [map_add, map_smul, hrote, hrotY, hrotK, hn]

/-- **Automorphisms are inner** for a quaternion triple: given a Weyl element `w` of the identity
component with `Ad w e = -e`, every `Ad g` equals `Ad x` for some `x` in the identity component. -/
theorem exists_Ad_eq_of_triple (hT : IsMaximalTorus T) (he : IsCircleGenerator T e)
    (h : IsQuaternionTriple e Y K) {w : G} (hw : w ∈ connectedComponent (1 : G))
    (hwe : Ad (I := I) w e = -e) (g : G) :
    ∃ x ∈ connectedComponent (1 : G), ∀ X, Ad (I := I) g X = Ad (I := I) x X := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨B, hB⟩ := exists_isInvariantInnerProduct (I := I) (G := G)
  obtain ⟨c, hc, hcg⟩ := exists_mul_mem_normalizer (I := I) hT g
  have key : ∀ y ∈ connectedComponent (1 : G), Ad (I := I) (y * g) e = e →
      ∃ x ∈ connectedComponent (1 : G), ∀ X, Ad (I := I) g X = Ad (I := I) x X := by
    intro y hy hyg
    obtain ⟨s, hs⟩ := exists_Ad_eq_lieExp_of_Ad_eq hB h hyg
    refine ⟨y⁻¹ * lieExp (s • e), ?_, fun X => ?_⟩
    · exact (Subgroup.connectedComponentOfOne G).mul_mem
        ((Subgroup.connectedComponentOfOne G).inv_mem hy) (lieExp_mem_connectedComponent_one _)
    · rw [Ad_mul, LieEquiv.trans_apply, ← hs, Ad_mul, LieEquiv.trans_apply, ← LieEquiv.trans_apply,
        ← Ad_mul, inv_mul_cancel, Ad_one, LieEquiv.refl_apply]
  rcases Ad_eq_or_eq_neg_of_mem_normalizer hT he hB hcg with h1 | h1
  · exact key c hc h1
  · refine key (w * c) ((Subgroup.connectedComponentOfOne G).mul_mem hw hc) ?_
    rw [mul_assoc, Ad_mul, LieEquiv.trans_apply, h1, map_neg, hwe, neg_neg]

/-- **For a quaternion triple the group is connected**: if moreover the identity component lies
in the image of the exponential map, then every element lies in the identity component. -/
theorem eq_connectedComponent_of_triple (hR : NoRankTwo G) (hT : IsMaximalTorus T)
    (he : IsCircleGenerator T e) (h : IsQuaternionTriple e Y K) {w : G}
    (hw : w ∈ connectedComponent (1 : G)) (hwe : Ad (I := I) w e = -e)
    (hexp : connectedComponent (1 : G) ⊆ range (lieExp (I := I))) (g : G) :
    g ∈ connectedComponent (1 : G) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨x, hx, hgx⟩ := exists_Ad_eq_of_triple hT he h hw hwe g
  have hk : ∀ X, Ad (I := I) (x⁻¹ * g) X = X := by
    intro X
    rw [Ad_mul, LieEquiv.trans_apply, hgx, ← LieEquiv.trans_apply, ← Ad_mul, inv_mul_cancel,
      Ad_one, LieEquiv.refl_apply]
  have hmem := mem_connectedComponent_of_commute hR hT he hexp (k := x⁻¹ * g) fun y hy => by
    obtain ⟨X, rfl⟩ := hexp hy
    exact commute_of_Ad_eq hk X
  have : g = x * (x⁻¹ * g) := by group
  rw [this]
  exact (Subgroup.connectedComponentOfOne G).mul_mem hx hmem

end Triple

end TopComb.RankOne
