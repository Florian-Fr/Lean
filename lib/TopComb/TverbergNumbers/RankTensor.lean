module

public import TopComb.TverbergNumbers.RankWeights
public import TopComb.TverbergNumbers.RankDifferences
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Ranks of powers of unipotent operators

Let `τ` be an operator of order `p` on a finite-dimensional vector space `V` over `ZMod p`.

* `rankSeq τ k`: the rank of `(τ - 1) ^ k`, with `rankSeq_convex` for its convexity;
* `doubled τ`: the tensor product of `τ` with a Jordan block of size two, as an operator on pairs;
* `rankSeq_doubled_succ`: the rank of `(doubled τ - 1) ^ (k + 1)` is the sum of the ranks of
  `(τ - 1) ^ k` and `(τ - 1) ^ (k + 2)`, for `k + 1 < p`;
* `weightedRank_doubled`: the weight of `doubled τ` is `2 cos (π / p)` times the weight of `τ`.

These are steps of the rank bound in Section 3 of A. Lopez, P. Soberón, *Asymptotically sharp bounds
for the number of Tverberg partitions*, arXiv:2612.22686. The rank formula takes the place of the
rule for tensor products of Jordan blocks and is proved by row and column operations.
-/

@[expose] public section

namespace TopComb.TverbergNumbers

open Module LinearMap

attribute [-instance] AddSubgroupClass.instZModModule

variable {p : ℕ} {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [AddCommGroup W] [Module (ZMod p) W]

/-- The rank of `(τ - 1) ^ k`. -/
noncomputable def rankSeq (τ : End (ZMod p) V) (k : ℕ) : ℕ :=
  finrank (ZMod p) (range ((τ - 1) ^ k))

theorem sub_one_pow_comp {τ : End (ZMod p) V} {σ : End (ZMod p) W} (e : V →ₗ[ZMod p] W)
    (h : ∀ v, e (τ v) = σ (e v)) (k : ℕ) (v : V) : e (((τ - 1) ^ k) v) = ((σ - 1) ^ k) (e v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]; simp [h]

theorem rankSeq_congr {τ : End (ZMod p) V} {σ : End (ZMod p) W} (e : V ≃ₗ[ZMod p] W)
    (h : ∀ v, e (τ v) = σ (e v)) (k : ℕ) : rankSeq τ k = rankSeq σ k := by
  have h1 : (range ((τ - 1) ^ k)).map (e : V →ₗ[ZMod p] W) = range ((σ - 1) ^ k) := by
    ext w
    simp only [Submodule.mem_map, mem_range]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨e v, (sub_one_pow_comp (e : V →ₗ[ZMod p] W) h k v).symm⟩
    · rintro ⟨w, rfl⟩
      refine ⟨_, ⟨e.symm w, rfl⟩, ?_⟩
      rw [sub_one_pow_comp (e : V →ₗ[ZMod p] W) h k]
      simp
  rw [rankSeq, rankSeq, ← h1]
  exact (LinearEquiv.finrank_map_eq e _).symm

/-- The tensor product of `τ` with a Jordan block of size two, on pairs. -/
def doubled (τ : End (ZMod p) V) : End (ZMod p) (V × V) where
  toFun v := (τ (v.1 + v.2), τ v.2)
  map_add' v w := by ext <;> simp; abel
  map_smul' c v := by ext <;> simp

@[simp] theorem doubled_apply (τ : End (ZMod p) V) (v : V × V) :
    doubled τ v = (τ (v.1 + v.2), τ v.2) := rfl

theorem doubled_sub_one_pow (τ : End (ZMod p) V) (k : ℕ) (v : V × V) :
    ((doubled τ - 1) ^ (k + 1)) v =
      (((τ - 1) ^ (k + 1)) v.1 + (k + 1 : ZMod p) • ((τ - 1) ^ k) (τ v.2),
        ((τ - 1) ^ (k + 1)) v.2) := by
  induction k with
  | zero => ext <;> simp; abel
  | succ k ih =>
    have hc : ∀ (j : ℕ) (w : V), ((τ - 1) ^ j) (τ w) = τ (((τ - 1) ^ j) w) := fun j w =>
      LinearMap.congr_fun
        ((((Commute.refl τ).sub_right (Commute.one_right τ)).pow_right j).eq).symm w
    rw [pow_succ' _ (k + 1), mul_apply_eq_comp, ih, pow_succ' _ (k + 1), pow_succ' _ k]
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, doubled_apply, one_apply_eq_self, hc]
    ext
    · simp only [map_add, map_smul, map_sub, Prod.fst_sub]
      push_cast
      module
    · simp

section Prime

variable [Fact p.Prime]

theorem finrank_submodule_prod [FiniteDimensional (ZMod p) V] [FiniteDimensional (ZMod p) W]
    (A : Submodule (ZMod p) V) (B : Submodule (ZMod p) W) :
    finrank (ZMod p) (A.prod B) = finrank (ZMod p) A + finrank (ZMod p) B := by
  have h : A.prod B = range (A.subtype.prodMap B.subtype) := by
    rw [range_prodMap, Submodule.range_subtype, Submodule.range_subtype]
  rw [h, finrank_range_of_inj, finrank_prod]
  exact A.injective_subtype.prodMap B.injective_subtype

theorem rankSeq_prodMap [FiniteDimensional (ZMod p) V] [FiniteDimensional (ZMod p) W]
    (τ : End (ZMod p) V) (σ : End (ZMod p) W) (k : ℕ) :
    rankSeq (τ.prodMap σ) k = rankSeq τ k + rankSeq σ k := by
  have h : ∀ k, (τ.prodMap σ - 1) ^ k = ((τ - 1) ^ k).prodMap ((σ - 1) ^ k) := by
    intro k
    induction k with
    | zero => ext <;> simp
    | succ k ih => rw [pow_succ, ih]; ext <;> simp [pow_succ]
  rw [rankSeq, h, range_prodMap, finrank_submodule_prod, rankSeq, rankSeq]

theorem sub_one_pow_eq_zero {τ : End (ZMod p) V} (h : τ ^ p = 1) : (τ - 1) ^ p = 0 := by
  have h1 : (Polynomial.X - 1 : Polynomial (ZMod p)) ^ p = Polynomial.X ^ p - 1 := by
    rw [sub_pow_char, one_pow]
  simpa [h] using congrArg (Polynomial.aeval τ) h1

theorem rankSeq_self {τ : End (ZMod p) V} (h : τ ^ p = 1) : rankSeq τ p = 0 := by
  rw [rankSeq, sub_one_pow_eq_zero h, range_zero, finrank_bot]

theorem rankSeq_zero (τ : End (ZMod p) V) : rankSeq τ 0 = finrank (ZMod p) V := by
  rw [rankSeq, pow_zero, Module.End.one_eq_id, range_id, finrank_top]

/-- The rank sequence is convex: the number of Jordan blocks of a given size is nonnegative. -/
theorem rankSeq_convex [FiniteDimensional (ZMod p) V] (τ : End (ZMod p) V) (s : ℕ) :
    2 * rankSeq τ (s + 1) ≤ rankSeq τ s + rankSeq τ (s + 2) := by
  have h : ∀ s, rankSeq τ (s + 1) + finrank (ZMod p) (ker ((τ - 1).domRestrict
      (range ((τ - 1) ^ s)))) = rankSeq τ s := by
    intro s
    have h1 := finrank_range_add_finrank_ker ((τ - 1).domRestrict (range ((τ - 1) ^ s)))
    rw [range_domRestrict, ← range_comp, ← Module.End.mul_eq_comp, ← pow_succ'] at h1
    exact h1
  have h1 : finrank (ZMod p) (ker ((τ - 1).domRestrict (range ((τ - 1) ^ (s + 1))))) ≤
      finrank (ZMod p) (ker ((τ - 1).domRestrict (range ((τ - 1) ^ s)))) := by
    have hle : range ((τ - 1) ^ (s + 1)) ≤ range ((τ - 1) ^ s) := by
      rw [pow_succ, Module.End.mul_eq_comp]; exact range_comp_le_range _ _
    refine finrank_le_finrank_of_injective
      (f := (Submodule.inclusion hle).restrict (p := ker _) (q := ker _) fun x hx => ?_) ?_
    · rw [mem_ker] at hx ⊢; exact hx
    · intro x y hxy
      exact Subtype.ext (Subtype.ext (congrArg (fun z : ker ((τ - 1).domRestrict
        (range ((τ - 1) ^ s))) => (z.1.1 : V)) hxy))
  have h2 := h s
  have h3 : rankSeq τ (s + 2) + _ = _ := h (s + 1)
  omega

/-- The ranks for the tensor product with a Jordan block of size two. -/
theorem rankSeq_doubled_succ [FiniteDimensional (ZMod p) V] {τ : End (ZMod p) V} (hτ : τ ^ p = 1)
    {k : ℕ} (hk : k + 1 < p) : rankSeq (doubled τ) (k + 1) = rankSeq τ k + rankSeq τ (k + 2) := by
  have hu : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  rw [Nat.cast_succ] at hu
  set T := τ - 1 with hT
  set u : End (ZMod p) V := (k + 1 : ZMod p) • τ with hudef
  set v : End (ZMod p) V := (k + 1 : ZMod p)⁻¹ • τ ^ (p - 1) with hvdef
  have hp : p - 1 + 1 = p := by omega
  have huv : v * u = 1 := by
    rw [hudef, hvdef, smul_mul_smul_comm, inv_mul_cancel₀ hu, ← pow_succ, hp, hτ, one_smul]
  have huv' : u * v = 1 := by
    rw [hudef, hvdef, smul_mul_smul_comm, mul_inv_cancel₀ hu, ← pow_succ', hp, hτ, one_smul]
  have cT : Commute T τ := (Commute.refl τ).sub_left (Commute.one_left τ)
  have cu : Commute T u := cT.smul_right _
  have cv : Commute T v := (cT.pow_right _).smul_right _
  have cu1 : ∀ x : V, u (T x) = T (u x) := fun x => (LinearMap.congr_fun cu.eq x).symm
  have cv' : ∀ (j : ℕ) (x : V), v ((T ^ j) x) = (T ^ j) (v x) := fun j x =>
    (LinearMap.congr_fun (cv.pow_left j).eq x).symm
  have cv1 : ∀ x : V, v (T x) = T (v x) := fun x => (LinearMap.congr_fun cv.eq x).symm
  have e1 : ∀ x, v (u x) = x := fun x => LinearMap.congr_fun huv x
  have e2 : ∀ x, u (v x) = x := fun x => LinearMap.congr_fun huv' x
  have hT1 : ∀ (j : ℕ) (x : V), (T ^ j) (T x) = (T ^ (j + 1)) x := fun j x => by
    rw [pow_succ, mul_apply_eq_comp]
  have hT2 : ∀ (j : ℕ) (x : V), T ((T ^ j) x) = (T ^ (j + 1)) x := fun j x => by
    rw [pow_succ', mul_apply_eq_comp]
  have hform : ∀ w : V × V, ((doubled τ - 1) ^ (k + 1)) w =
      ((T ^ (k + 1)) w.1 + (T ^ k) (u w.2), (T ^ (k + 1)) w.2) := fun w => by
    rw [doubled_sub_one_pow, hudef, LinearMap.smul_apply, map_smul]
  let e : (V × V) ≃ₗ[ZMod p] V × V :=
    LinearEquiv.skewProd (LinearEquiv.refl _ V) (LinearEquiv.refl _ V) (-(v * T))
  have he : ∀ w, e w = (w.1, w.2 - v (T w.1)) := fun w => by
    simp [e, sub_eq_add_neg]
  have key : (range ((doubled τ - 1) ^ (k + 1))).map (e : (V × V) →ₗ[ZMod p] V × V) =
      (range (T ^ k)).prod (range (T ^ (k + 2))) := by
    ext ⟨x, y⟩
    simp only [Submodule.mem_map, mem_range, Submodule.mem_prod]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, hw⟩
      rw [LinearEquiv.coe_coe, he, hform, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      refine ⟨⟨T w.1 + u w.2, by rw [map_add, hT1]⟩, ⟨-(v w.1), ?_⟩⟩
      simp only [map_add, map_neg, hT2, cv', e1]
      abel
    · rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      refine ⟨_, ⟨(-(u y), v (x + T (u y))), rfl⟩, ?_⟩
      rw [LinearEquiv.coe_coe, he, hform]
      simp only [map_add, map_neg, hT1, hT2, cv', cv1, cu1, e1, e2]
      rw [Prod.mk.injEq]
      constructor <;> abel
  rw [rankSeq, ← LinearEquiv.finrank_map_eq e, key, finrank_submodule_prod, rankSeq, rankSeq]

theorem weightedRank_doubled [FiniteDimensional (ZMod p) V] {τ : End (ZMod p) V} (hτ : τ ^ p = 1) :
    weightedRank p (fun k => rankSeq (doubled τ) k) =
      2 * Real.cos (Real.pi / p) * weightedRank p (fun k => rankSeq τ k) := by
  have hp := (Fact.out : p.Prime)
  refine weightedRank_double hp.two_le ?_ ?_ ?_ ?_
  · rw [rankSeq_self hτ, Nat.cast_zero]
  · obtain ⟨q, hq⟩ : ∃ q, p = q + 1 + 1 := ⟨p - 2, by have := hp.two_le; omega⟩
    have h : (τ - 1) ^ p = 0 := sub_one_pow_eq_zero hτ
    have h2 : (doubled τ - 1) ^ p = 0 := by
      ext v
      all_goals
        have h3 := doubled_sub_one_pow τ (q + 1)
        rw [← hq, h] at h3
        have h4 : ((q + 1 : ℕ) + 1 : ZMod p) = 0 := by
          rw [← Nat.cast_succ, Nat.succ_eq_add_one, ← hq, ZMod.natCast_self]
        rw [h4] at h3
        simp [h3]
    rw [rankSeq, h2, range_zero, finrank_bot, Nat.cast_zero]
  · rw [rankSeq_zero, rankSeq_zero, finrank_prod]; push_cast; ring
  · intro k hk
    rw [rankSeq_doubled_succ hτ hk]; push_cast; ring

end Prime

end TopComb.TverbergNumbers
