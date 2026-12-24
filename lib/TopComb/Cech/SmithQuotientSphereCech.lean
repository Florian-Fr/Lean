module

public import TopComb.Cech.SmithQuotientSphereAlgebra
public import TopComb.Cech.FreeActions
public import TopComb.Cech.IntegralSpheres
public import TopComb.Cech.QuotientIntegral

/-!
# The mod `p` Čech cohomology of the orbit space of a sphere

The cohomology form of the mod `p` part of Exercise III.3 of Bredon, *Introduction to Compact
Transformation Groups* (p. 167), for finitistic spaces: let `G` of prime order `p` act on a
finitistic paracompact Hausdorff space `X` which is a mod `p` Čech cohomology `n`-sphere, with
`X^G` a mod `p` Čech cohomology sphere of dimension `r = s − 1 ≤ n` (`X^G = ∅` for `s = 0`). Then
`Ȟⁱ(X/G; 𝔽_p) ≅ 𝔽_p` for `i = 0` and for `r + 2 ≤ i ≤ n`, and `Ȟⁱ(X/G; 𝔽_p) = 0` otherwise, if
`r < n`; for `r = n`, `Ȟⁱ(X/G; 𝔽_p) ≅ Ȟⁱ(X^G; 𝔽_p)`.

The proof counts ranks in the Smith sequences (7.5) and in the sequence of `(X*, X^G)`. By Theorem
III.7.9 the groups `Ȟⁱ_ρ(X)` have rank at most `1` for `s ≤ i ≤ n` and vanish otherwise, and by
(7.5) their ranks do not decrease from the degree `i` to the degree `i + 1 ≤ n`. The restriction
`Ȟʳ(X*) → Ȟʳ(X^G)` factors through `Ȟʳ(X)` by (7.8).

* `Cech.IsFixedCohomologySphere p G X s`: `X^G` is a mod `p` Čech cohomology sphere of dimension
  `s − 1`.
* `Cech.rankENat_smithCohomology_sphere`: the ranks of `Ȟⁱ_σ(X)`.
* `Cech.rankENat_quotient_cohomology_of_isFixedCohomologySphere`: the ranks of `Ȟⁱ(X/G; 𝔽_p)`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits MulAction
open scoped Pointwise

namespace TopComb.Cech

universe u

/-- **`X^G` is a mod `p` Čech cohomology sphere of dimension `s − 1`**; for `s = 0` this means that
`X^G` is empty. -/
def IsFixedCohomologySphere (p : ℕ) (G : Type*) [Group G] (X : Type u) [TopologicalSpace X]
    [MulAction G X] (s : ℕ) : Prop :=
  (s = 0 ∧ IsEmpty (fixedPoints G X)) ∨
    ∃ r, s = r + 1 ∧ IsModCohomologySphere p (fixedPoints G X) r

section Numbers

/-- The ranks in the sequence of the pair `(X*, X^G)` of the orbit space of a sphere. -/
theorem eq_quotientSphereBetti_of_ranks {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n + 1)
    {τ f b ρ d π : ℕ → ℕ} (hτ : ∀ m, τ m = if s ≤ m ∧ m ≤ n then 1 else 0)
    (hf : ∀ m, f m = (if m = 0 then 1 else 0) + (if m + 1 = s then 1 else 0))
    (hρ : ∀ m, ρ m ≤ sphereBetti n m) (h0 : π 0 = τ 0) (h1 : ∀ m, π (m + 1) + d m = τ (m + 1))
    (h2 : ∀ m, ρ m + π m = b m) (h3 : ∀ m, d m + ρ m = f m) (hb : 1 ≤ b 0) (m : ℕ) :
    b m = quotientSphereBetti n s m := by
  unfold quotientSphereBetti
  simp only [sphereBetti] at hρ
  have I : ∀ (P : Prop) [Decidable P], (P ∧ (if P then 1 else 0 : ℕ) = 1) ∨
      (¬ P ∧ (if P then 1 else 0 : ℕ) = 0) := fun P _ => by by_cases h : P <;> simp [h]
  rcases m with _ | k
  · have a1 := hτ 0
    have a2 := hf 0
    have a3 := hρ 0
    have a4 : π 1 + d 0 = τ 1 := h1 0
    have a5 := h2 0
    have a6 := h3 0
    have a7 := hτ 1
    have i1 := I (s ≤ 0 ∧ 0 ≤ n)
    have i2 := I (0 + 1 = s)
    have i3 := I (0 = n)
    have i4 := I (s ≤ 1 ∧ 1 ≤ n)
    have i5 := I (s + 1 ≤ 0 ∧ 0 ≤ n)
    have i6 := I (0 = n ∧ s = n + 1)
    simp only [ite_true] at *
    omega
  · have b1 := hτ (k + 1)
    have b2 := hf (k + 1)
    have b3 := hρ (k + 1)
    have b4 := h1 (k + 1)
    have b5 := h2 (k + 1)
    have b6 := h3 (k + 1)
    have b7 : τ (k + 1 + 1) = _ := hτ (k + 2)
    have a2 := hf k
    have a3 := hρ k
    have a4 := h1 k
    have a6 := h3 k
    have i1 := I (s ≤ k + 1 ∧ k + 1 ≤ n)
    have i2 := I (k + 1 + 1 = s)
    have i3 := I (k + 1 = n)
    have i4 := I (s ≤ k + 2 ∧ k + 2 ≤ n)
    have i5 := I (k + 1 = s)
    have i6 := I (k = n)
    have i7 := I (k = 0)
    have i8 := I (s + 1 ≤ k + 1 ∧ k + 1 ≤ n)
    have i9 := I (k + 1 = n ∧ s = n + 1)
    simp only [Nat.succ_ne_zero, ite_false, zero_add] at *
    omega

end Numbers

section Ranks

variable {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {p : ℕ} [Fact p.Prime] {g : G}
  (hG : Nat.card G = p) (hg : ∀ h : G, h ∈ Subgroup.zpowers g) (hX : Finitistic X) {n s : ℕ}
  (hS : IsModCohomologySphere p X n)

omit [Finite G] [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [ContinuousConstSMul G X]
  [Fact p.Prime] in
theorem smul_empty_subset_empty (c : G) : c • (∅ : Set X) ⊆ ∅ :=
  (smul_set_empty (a := c)).subset

omit [Finite G] [T2Space X] [ParacompactSpace X] [ContinuousConstSMul G X] in
/-- The ranks of the cohomology of the fixed set. -/
theorem rankENat_fixedPointsCohomology (hF : IsFixedCohomologySphere p G X s) (m : ℕ) :
    rankENat (ZMod p) (fixedPointsCohomology G X p (Smith.fieldCoeff.{0, u} (ZMod p)) ∅ m) =
      (((if m = 0 ∧ s ≠ 0 then 1 else 0) + (if m + 1 = s then 1 else 0) : ℕ) : ℕ∞) := by
  rw [fixedPointsCohomology, preimage_empty]
  rcases hF with ⟨rfl, hF⟩ | ⟨r, rfl, hF⟩
  · rw [rankENat_cohomology_of_isEmpty]
    simp
  · rw [hF m]
    simp

omit [Finite G] [T2Space X] [ParacompactSpace X] [ContinuousConstSMul G X] in
/-- The total rank of a sphere above a degree. -/
theorem tsum_rankENat_sphere (hS : IsModCohomologySphere p X n) (m : ℕ) :
    ∑' j : Set.Ici m, rankENat (ZMod p) (cohomology PUnit.{1} X ∅
      (Smith.fieldCoeff.{0, u} (ZMod p)) j) =
      (((if m = 0 then 1 else 0) + (if m ≤ n then 1 else 0) : ℕ) : ℕ∞) := by
  rw [tsum_congr fun j : Set.Ici m => hS j,
    Smith.tsum_Ici_eq_sum_Ico (f := fun j => (((if j = 0 then 1 else 0) +
      (if j = n then 1 else 0) : ℕ) : ℕ∞)) m (n + 1) fun j hj => by
        simp [show j ≠ 0 by omega, show j ≠ n by omega],
    ← Nat.cast_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_Ico]
  congr 2
  · by_cases hm : m = 0
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left hm]
    · rw [ite_eq_right (by omega), ite_eq_right hm]
  · by_cases hm : m ≤ n
    · rw [ite_eq_left ⟨hm, Nat.lt_succ_self n⟩, ite_eq_left hm]
    · rw [ite_eq_right (by omega), ite_eq_right hm]

include hG hg hX hS in
/-- **The Smith groups of a sphere, upper bound** (Theorem III.7.9): `Ȟᵐ_ρ(X)` vanishes outside the
degrees `s ≤ m ≤ n` and has rank at most `1` in the degrees `m ≠ 0`. -/
theorem rankENat_smithCohomology_sphere_le (hsn : s ≤ n + 1)
    (hF : IsFixedCohomologySphere p G X s) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) {m : ℕ}
    (hm : m ≠ 0 ∨ s ≠ 0) :
    rankENat (ZMod p) (smithCohomology G X smul_empty_subset_empty .rel p g i
      (Smith.fieldCoeff.{0, u} (ZMod p)) m) ≤ ((if s ≤ m ∧ m ≤ n then 1 else 0 : ℕ) : ℕ∞) := by
  have hfl := floyd_rank_inequality (A := (∅ : Set X)) smul_empty_subset_empty
    (Smith.fieldCoeff.{0, u} (ZMod p)) isClosed_empty hG hg hX hi hip m
  rw [tsum_rankENat_sphere hS] at hfl
  by_cases h : s ≤ m ∧ m ≤ n
  · rw [ite_eq_left h]
    rw [ite_eq_right (by omega), ite_eq_left h.2] at hfl
    exact le_self_add.trans hfl
  · rw [ite_eq_right h]
    rcases Nat.lt_or_ge n m with hnm | hnm
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hfl
      exact le_self_add.trans hfl
    · rcases hF with ⟨rfl, -⟩ | ⟨r, rfl, hF⟩
      · omega
      · have hsum : ∑' j : Set.Ici m, rankENat (ZMod p) (fixedPointsCohomology G X p
            (Smith.fieldCoeff.{0, u} (ZMod p)) ∅ j) =
            (((if m = 0 then 1 else 0) + (if m ≤ r then 1 else 0) : ℕ) : ℕ∞) := by
          rw [← tsum_rankENat_sphere hF m]
          refine tsum_congr fun j => ?_
          rw [fixedPointsCohomology, preimage_empty]
        rw [hsum, ite_eq_left (c := m ≤ r) (by omega), ite_eq_left (c := m ≤ n) hnm] at hfl
        have h1 : rankENat (ZMod p) (smithCohomology G X smul_empty_subset_empty .rel p g i
            (Smith.fieldCoeff.{0, u} (ZMod p)) m) + (((if m = 0 then 1 else 0) + 1 : ℕ) : ℕ∞) ≤
              0 + (((if m = 0 then 1 else 0) + 1 : ℕ) : ℕ∞) := by rwa [zero_add]
        exact (WithTop.add_le_add_iff_right (ENat.natCast_ne_top _)).mp h1

include hG hg hS in
/-- **The Smith groups of a sphere without fixed points in degree `0`**, `n ≠ 0`: since `G` acts
trivially on `Ȟ⁰(X) ≅ 𝔽_p`, the maps `i^*` of (7.5) vanish on `Ȟ⁰(X)`. So
`ρ^* : Ȟ⁰_ρ(X) ≅ Ȟ⁰(X)`, and `Ȟ⁰_ρ̄(X) → Ȟ¹_ρ(X)` is injective. -/
theorem one_le_rankENat_smithCohomology_zero_one (hn : n ≠ 0) (hF : IsEmpty (fixedPoints G X))
    {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) :
    1 ≤ rankENat (ZMod p) (smithCohomology G X smul_empty_subset_empty .rel p g i
        (Smith.fieldCoeff.{0, u} (ZMod p)) 0) ∧
      1 ≤ rankENat (ZMod p) (smithCohomology G X smul_empty_subset_empty .rel p g i
        (Smith.fieldCoeff.{0, u} (ZMod p)) 1) := by
  have hrank := rank_cohomology_of_isModCohomologySphere (G := G) hS hn (Or.inl rfl)
  have htriv := cohomologySmul_eq_id_of_rank_eq_one (A := (∅ : Set X)) smul_empty_subset_empty
    .rel 0 (Smith.fieldCoeff.{0, u} (ZMod p)) (g := g) (hG ▸ pow_card_eq_one') hrank
  have hF0 : Subsingleton (fixedPointsCohomology G X p (Smith.fieldCoeff.{0, u} (ZMod p)) ∅ 0) :=
    Smith.subsingleton_of_rankENat_eq_zero (rankENat_cohomology_of_isEmpty p _ 0)
  -- the maps `i^*` vanish in degree `0`
  have h0 : ∀ j, 1 ≤ j → j ≤ p - 1 → ∀ x, (smithCohomologyFixedInclusion G X
      smul_empty_subset_empty p g (Smith.fieldCoeff.{0, u} (ZMod p)) isClosed_empty j 0).hom x =
        0 := by
    intro j hj hjp x
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    exact injective_smithCohomologyProjection_zero smul_empty_subset_empty .rel p _ hG hg hj hjp
      ((smithCohomologyProjection_inclusion_eq_zero smul_empty_subset_empty .rel g _ 0 htriv hj
        x).trans (map_zero _).symm)
  have step : ∀ j, 1 ≤ j → j ≤ p - 1 → 1 ≤ rankENat (ZMod p) (smithCohomology G X
      smul_empty_subset_empty .rel p g j (Smith.fieldCoeff.{0, u} (ZMod p)) 0) := by
    intro j hj hjp
    have hsurj : Function.Surjective (smithCohomologyProjection G X smul_empty_subset_empty .rel p
        g (Smith.fieldCoeff.{0, u} (ZMod p)) j 0).hom := fun x =>
      (exact_smithCohomologyProjection_fixedInclusion X smul_empty_subset_empty p _ isClosed_empty
        hG hg hj hjp 0 x).1 (h0 _ (by omega) (by omega) x)
    have h1 : rankENat (ZMod p) (cohomology G X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0) = 1 := by
      rw [rankENat, hrank, map_one]
    rw [← h1]
    exact OrderHomClass.mono Cardinal.toENat (LinearMap.rank_le_of_surjective _ hsurj)
  refine ⟨step i hi hip, (step (p - i) (by omega) (by omega)).trans ?_⟩
  refine OrderHomClass.mono Cardinal.toENat (LinearMap.rank_le_of_injective
    ((smithCohomologyFixedConnecting G X smul_empty_subset_empty p g _ isClosed_empty hG hg hi hip
      0).hom ∘ₗ LinearMap.inl (ZMod p) _ _) ?_)
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨z, hz⟩ := (exact_smithCohomologyFixedInclusion_connecting X smul_empty_subset_empty p _
    isClosed_empty hG hg hi hip 0 _).1 hx
  rw [h0 _ (by omega) (by omega) z] at hz
  exact (congrArg Prod.fst hz).symm

include hG hg hS in
/-- **The Smith groups of a sphere, lower bound**: `Ȟᵐ_ρ(X) ≠ 0` for `s ≤ m ≤ n`, except possibly
in the case `s = n = 0`. By (7.5) the ranks do not decrease, and the group in degree `s = r + 1`
receives `Ȟʳ(X^G)`. -/
theorem one_le_rankENat_smithCohomology_sphere (hF : IsFixedCohomologySphere p G X s)
    (hsn0 : s ≠ 0 ∨ n ≠ 0) {m : ℕ} (hsm : s ≤ m) (hmn : m ≤ n) {i : ℕ} (hi : 1 ≤ i)
    (hip : i ≤ p - 1) :
    1 ≤ rankENat (ZMod p) (smithCohomology G X smul_empty_subset_empty .rel p g i
      (Smith.fieldCoeff.{0, u} (ZMod p)) m) := by
  have hstep := fun {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p - 1) (k : ℕ) =>
    rank_smithCohomology_fixed_step (A := (∅ : Set X)) smul_empty_subset_empty
      (Smith.fieldCoeff.{0, u} (ZMod p)) isClosed_empty hG hg hj hjp k
  induction m generalizing i with
  | zero =>
    obtain rfl : s = 0 := by omega
    have hF' : IsEmpty (fixedPoints G X) := by
      rcases hF with ⟨-, h⟩ | ⟨r, h, -⟩
      · exact h
      · omega
    exact (one_le_rankENat_smithCohomology_zero_one hG hg hS (by omega) hF' hi hip).1
  | succ k ih =>
    have h := hstep (j := p - i) (by omega) (by omega) k
    rw [show p - (p - i) = i by omega, hS k, rankENat_fixedPointsCohomology hF] at h
    rcases Nat.lt_or_ge k s with hks | hks
    · -- `k = r`
      obtain rfl : s = k + 1 := by omega
      rw [ite_eq_left (c := k + 1 = k + 1) rfl, ite_eq_right (c := k = n) (by omega),
        add_zero] at h
      have h' : (((if k = 0 then 1 else 0 : ℕ) : ℕ) : ℕ∞) + 1 ≤ rankENat (ZMod p)
          (smithCohomology G X smul_empty_subset_empty .rel p g i
            (Smith.fieldCoeff.{0, u} (ZMod p)) (k + 1)) + ((if k = 0 then 1 else 0 : ℕ) : ℕ∞) := by
        refine le_trans ?_ h
        refine le_trans (le_of_eq ?_) le_add_self
        by_cases hk : k = 0 <;> simp [hk, one_add_one_eq_two]
      rw [add_comm] at h'
      exact (WithTop.add_le_add_iff_right (ENat.natCast_ne_top _)).mp h'
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · obtain rfl : s = 0 := by omega
        have hF' : IsEmpty (fixedPoints G X) := by
          rcases hF with ⟨-, h⟩ | ⟨r, h, -⟩
          · exact h
          · omega
        exact (one_le_rankENat_smithCohomology_zero_one hG hg hS (by omega) hF' hi hip).2
      · have h1 := ih hks (by omega) (i := p - i) (by omega) (by omega)
        rw [ite_eq_right (c := k = 0) (by omega), ite_eq_right (c := k = n) (by omega)] at h
        simp only [add_zero, Nat.cast_zero] at h
        exact h1.trans (le_self_add.trans h)

include hG hg hX hS in
/-- **The Smith groups of a sphere**: `Ȟᵐ_ρ(X) ≅ 𝔽_p` for `s ≤ m ≤ n` and `Ȟᵐ_ρ(X) = 0`
otherwise, for every `ρ = τ^i`, if the fixed set is a sphere of dimension `s − 1` and `s ≠ 0` or
`n ≠ 0`. -/
theorem rankENat_smithCohomology_sphere (hsn : s ≤ n + 1) (hF : IsFixedCohomologySphere p G X s)
    (hsn0 : s ≠ 0 ∨ n ≠ 0) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) (m : ℕ) :
    rankENat (ZMod p) (smithCohomology G X smul_empty_subset_empty .rel p g i
      (Smith.fieldCoeff.{0, u} (ZMod p)) m) = ((if s ≤ m ∧ m ≤ n then 1 else 0 : ℕ) : ℕ∞) := by
  have hle : rankENat (ZMod p) (smithCohomology G X smul_empty_subset_empty .rel p g i
      (Smith.fieldCoeff.{0, u} (ZMod p)) m) ≤ ((if s ≤ m ∧ m ≤ n then 1 else 0 : ℕ) : ℕ∞) := by
    by_cases hm : m ≠ 0 ∨ s ≠ 0
    · exact rankENat_smithCohomology_sphere_le hG hg hX hS hsn hF hi hip hm
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ s = 0 := by omega
      rw [ite_eq_left ⟨le_rfl, Nat.zero_le _⟩]
      have h1 := rank_cohomology_of_isModCohomologySphere (G := G) hS (by omega) (Or.inl rfl)
      have h2 := OrderHomClass.mono Cardinal.toENat (LinearMap.rank_le_of_injective _
        (injective_smithCohomologyProjection_zero (A := (∅ : Set X)) smul_empty_subset_empty .rel
          p (Smith.fieldCoeff.{0, u} (ZMod p)) hG hg hi hip))
      rw [h1, map_one] at h2
      exact h2
  by_cases h : s ≤ m ∧ m ≤ n
  · refine le_antisymm hle ?_
    rw [ite_eq_left h]
    exact one_le_rankENat_smithCohomology_sphere hG hg hS hF hsn0 h.1 h.2 hi hip
  · rw [ite_eq_right h] at hle ⊢
    exact le_antisymm hle zero_le

/-- The dimension of the middle term of an exact sequence. -/
theorem _root_.TopComb.finrank_range_add_finrank_range {k A B C : Type*} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    [FiniteDimensional k B] {f : A →ₗ[k] B} {g : B →ₗ[k] C} (h : Function.Exact f g) :
    Module.finrank k (LinearMap.range g) + Module.finrank k (LinearMap.range f) =
      Module.finrank k B := by
  rw [← h.linearMap_ker_eq]
  exact LinearMap.finrank_range_add_finrank_ker g

/-- A rank which is a natural number is the dimension. -/
theorem _root_.TopComb.finrank_eq_of_rankENat {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {a : ℕ} (h : rankENat k V = a) : FiniteDimensional k V ∧ Module.finrank k V = a := by
  have : FiniteDimensional k V := finiteDimensional_of_rankENat_lt_top (by
    rw [h]; exact ENat.natCast_lt_top _)
  rw [rankENat_eq_finrank] at h
  exact ⟨this, by exact_mod_cast h⟩

include hS in
/-- **The restriction `Ȟᵐ(X*) → Ȟᵐ(X^G)` factors through `Ȟᵐ(X)`** ((7.8), p. 143), so its rank is
at most that of `Ȟᵐ(X)`. -/
theorem finrank_range_orbitTripleRestriction_le (m : ℕ) :
    Module.finrank (ZMod p) (LinearMap.range (orbitTripleRestriction (G := G) (A := (∅ : Set X))
      smul_empty_subset_empty (Smith.fieldCoeff.{0, u} (ZMod p)) isClosed_empty m).hom) ≤
        sphereBetti n m := by
  have hZ : rankENat (ZMod p) (cohomology G X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) m) =
      (sphereBetti n m : ℕ) :=
    (rankENat_congr (cohomologyIsoCovering (G := G) .rel ∅ _ m).toLinearEquiv).trans (hS m)
  obtain ⟨hfd, hfr⟩ := finrank_eq_of_rankENat hZ
  let φ : cohomology G X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) m →ₗ[ZMod p]
      fixedPointsCohomology G X p (Smith.fieldCoeff.{0, u} (ZMod p)) ∅ m :=
    LinearMap.snd (ZMod p) _ _ ∘ₗ (smithCohomologyFixedInclusion G X smul_empty_subset_empty p
      (1 : G) (Smith.fieldCoeff.{0, u} (ZMod p)) isClosed_empty (p - (p - 1)) m).hom
  have hle : LinearMap.range (orbitTripleRestriction (G := G) (A := (∅ : Set X))
      smul_empty_subset_empty (Smith.fieldCoeff.{0, u} (ZMod p)) isClosed_empty m).hom ≤
        LinearMap.range φ := by
    rintro _ ⟨y, rfl⟩
    refine ⟨(orbitProjectionCohomology _ m).hom y, ?_⟩
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (orbitTripleRestriction_comp_smithFixedInr (A := (∅ : Set X)) (g := (1 : G))
        smul_empty_subset_empty (Smith.fieldCoeff.{0, u} (ZMod p)) isClosed_empty m)) y
    exact (congrArg Prod.snd h).symm
  exact ((Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le φ)).trans_eq hfr

include hG hg hX hS in
/-- **The mod `p` cohomology of the orbit space of a sphere** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise III.3, p. 167, in cohomology for finitistic spaces): if `G` of
prime order `p` acts on a finitistic mod `p` Čech cohomology `n`-sphere `X` with `X^G` a mod `p`
Čech cohomology sphere of dimension `s − 1 ≤ n`, then the ranks of `Ȟⁱ(X/G; 𝔽_p)` are
`Cech.quotientSphereBetti n s i`. -/
theorem rankENat_quotient_cohomology_of_isFixedCohomologySphere (hsn : s ≤ n + 1)
    (hF : IsFixedCohomologySphere p G X s) (m : ℕ) :
    rankENat (ZMod p) (cohomology PUnit.{1} (orbitRel.Quotient G X) ∅
      (Smith.fieldCoeff.{0, u} (ZMod p)) m) = (quotientSphereBetti n s m : ℕ) := by
  have hp := (Fact.out : p.Prime).two_le
  have hp1 := Smith.one_le_prime_sub_one p
  obtain ⟨x₀⟩ := nonempty_of_isModCohomologySphere hS
  have : Nonempty (orbitRel.Quotient G X) := ⟨Quotient.mk _ x₀⟩
  have hb0 := one_le_rankENat_cohomology_zero p (X := orbitRel.Quotient G X)
  have hset : Quotient.mk (orbitRel G X) '' (∅ : Set X) = ∅ := image_empty _
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hFe : IsEmpty (fixedPoints G X) := by
      rcases hF with ⟨-, h⟩ | ⟨r, h, -⟩
      · exact h
      · omega
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · -- a free action on a `0`-sphere: Euler characteristics
      have hvan : ∀ j, 0 < j → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient G X)
          (Quotient.mk (orbitRel G X) '' ∅) (Smith.fieldCoeff.{0, u} (ZMod p)) j) := fun j hj =>
        subsingleton_quotient_modCohomology_of_finitistic hG hX isClosed_empty
          smul_empty_subset_empty (n := 0)
          (fun i hi => subsingleton_of_isModCohomologySphere hS (by omega) (by omega)) j hj
      obtain ⟨hfin, hχ⟩ := gradedEulerChar_eq_mul_of_isEmpty (A := (∅ : Set X))
        smul_empty_subset_empty isClosed_empty hG hg hX
        (tsum_rank_lt_top_of_isModCohomologySphere hS)
      rw [gradedEulerChar_of_isModCohomologySphere hS,
        gradedEulerChar_eq_sum 1 fun j hj => hvan j (by omega)] at hχ
      rw [hset] at hvan hχ
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp only [pow_zero, Finset.range_one, Finset.sum_singleton, one_mul] at hχ
        set b := Module.finrank (ZMod p) (cohomology PUnit.{1} (orbitRel.Quotient G X) ∅
          (Smith.fieldCoeff.{0, u} (ZMod p)) 0) with hb
        have hχ' : 2 = p * b := by exact_mod_cast hχ
        have hb1 : b = 1 := by
          rcases Nat.lt_or_ge b 2 with h | h
          · interval_cases b <;> omega
          · nlinarith
        have : FiniteDimensional (ZMod p) (cohomology PUnit.{1} (orbitRel.Quotient G X) ∅
            (Smith.fieldCoeff.{0, u} (ZMod p)) 0) :=
          FiniteDimensional.of_finrank_pos (by rw [← hb, hb1]; exact one_pos)
        rw [rankENat_eq_finrank, ← hb, hb1]
        simp [quotientSphereBetti]
      · have := hvan m hm
        rw [rankENat_eq_zero, quotientSphereBetti, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
        rfl
    · have h := rankENat_congr (smithSigmaOrbitCohomologyIsoOfIsEmpty (A := (∅ : Set X))
        smul_empty_subset_empty (Smith.fieldCoeff.{0, u} (ZMod p)) hG hg m).toLinearEquiv
      rw [hset, rankENat_smithCohomology_sphere hG hg hX hS hsn hF (Or.inr hn.ne') hp1 le_rfl]
        at h
      rw [← h, Nat.cast_inj, quotientSphereBetti, ite_eq_right (c := m = n ∧ 0 = n + 1) (by omega)]
      by_cases h1 : m = 0
      · subst h1
        simp
      · by_cases h2 : m ≤ n
        · rw [ite_eq_left ⟨Nat.zero_le _, h2⟩, ite_eq_right h1, ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right (by omega)]
  · -- the sequence of the pair `(X*, X^G)`
    have hT : ∀ j, rankENat (ZMod p) (cohomology PUnit.{1} (orbitRel.Quotient G X)
        (Quotient.mk (orbitRel G X) '' (∅ ∪ fixedPoints G X))
          (Smith.fieldCoeff.{0, u} (ZMod p)) j) = ((if s ≤ j ∧ j ≤ n then 1 else 0 : ℕ) : ℕ∞) :=
      fun j => (rankENat_congr (smithSigmaOrbitCohomologyIso (A := (∅ : Set X))
        smul_empty_subset_empty (Smith.fieldCoeff.{0, u} (ZMod p)) hG hg
          j).toLinearEquiv).symm.trans
            (rankENat_smithCohomology_sphere hG hg hX hS hsn hF (Or.inl hs.ne') hp1 le_rfl j)
    have hFr := rankENat_fixedPointsCohomology (G := G) (X := X) hF
    have e1 := exact_orbitTripleProjection_restriction (G := G) (A := (∅ : Set X))
      smul_empty_subset_empty (Smith.fieldCoeff.{0, u} (ZMod p)) isClosed_empty
    have e2 := exact_orbitTripleRestriction_connecting (G := G) (A := (∅ : Set X))
      smul_empty_subset_empty (Smith.fieldCoeff.{0, u} (ZMod p)) isClosed_empty
    have e3 := exact_orbitTripleConnecting_projection (G := G) (A := (∅ : Set X))
      smul_empty_subset_empty (Smith.fieldCoeff.{0, u} (ZMod p)) isClosed_empty
    have e0 := injective_orbitTripleProjection_zero (G := G) (A := (∅ : Set X))
      smul_empty_subset_empty (Smith.fieldCoeff.{0, u} (ZMod p))
    have hBfd : ∀ j, FiniteDimensional (ZMod p) (cohomology PUnit.{1} (orbitRel.Quotient G X)
        (Quotient.mk (orbitRel G X) '' ∅) (Smith.fieldCoeff.{0, u} (ZMod p)) j) := fun j =>
      finiteDimensional_of_rankENat_lt_top (lt_of_le_of_lt (rankENat_le_of_exact (e1 j)) (by
        rw [hT, hFr]
        exact ENat.add_lt_top.2 ⟨ENat.natCast_lt_top _, ENat.natCast_lt_top _⟩))
    have hTfd := fun j => (finrank_eq_of_rankENat (hT j)).1
    have hFfd := fun j => (finrank_eq_of_rankENat (hFr j)).1
    have key := eq_quotientSphereBetti_of_ranks (n := n) (s := s) hs hsn
      (fun j => (finrank_eq_of_rankENat (hT j)).2)
      (fun j => ((finrank_eq_of_rankENat (hFr j)).2).trans (by simp [hs.ne']))
      (finrank_range_orbitTripleRestriction_le hS)
      (LinearMap.finrank_range_of_inj e0)
      (fun j => finrank_range_add_finrank_range (e3 j))
      (fun j => finrank_range_add_finrank_range (e1 j))
      (fun j => finrank_range_add_finrank_range (e2 j))
      (by
        rw [← hset, rankENat_eq_finrank] at hb0
        exact_mod_cast hb0) m
    rw [← hset, rankENat_eq_finrank, key]

end Ranks

end TopComb.Cech
