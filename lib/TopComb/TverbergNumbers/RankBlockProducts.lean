module

public import TopComb.TverbergNumbers.RankTensor

/-!
# Weights of tensor products with a Jordan block

Let `τ` be an operator of order `p` on a finite-dimensional vector space `V` over `ZMod p`. It acts
on the functions `f : ZMod p → V` of degree less than `s` by `x ↦ τ (f (x + 1))`; this is the tensor
product of `τ` with a Jordan block of size `s`.

* `shiftLT τ s`: this operator;
* `doubledEquiv`: the tensor product of blocks of sizes `2` and `s + 1` is the sum of blocks of
  sizes `s` and `s + 2`, for `s + 1 < p`, by explicit formulas and with coefficients in `V`;
* `weightedRank_shiftLT`: the tensor product with a block of size `s ≤ p` multiplies the weight
  `weightedRank` by `sineWeight p s`.

This is a step of the rank bound in Section 3 of A. Lopez, P. Soberón, *Asymptotically sharp bounds
for the number of Tverberg partitions*, arXiv:2612.22686. The rule for tensor products of blocks,
which is quoted there from the literature, is proved here by explicit formulas.
-/

@[expose] public section

namespace TopComb.TverbergNumbers

open Module LinearMap

attribute [-instance] AddSubgroupClass.instZModModule

variable {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- The functions `ZMod p → V` of degree less than `s`. -/
def degreeLT (p : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] (s : ℕ) :
    Submodule (ZMod p) (ZMod p → V) := ker (diff ^ s)

theorem mem_degreeLT {s : ℕ} {f : ZMod p → V} : f ∈ degreeLT p V s ↔ (diff ^ s) f = 0 := Iff.rfl

theorem comp_translate_mem_degreeLT (τ : End (ZMod p) V) {s : ℕ} {f : ZMod p → V}
    (hf : f ∈ degreeLT p V s) : (fun x => τ (f (x + 1))) ∈ degreeLT p V s := by
  rw [mem_degreeLT] at hf ⊢
  ext x
  have h := diff_pow_comp τ (translate f) s x
  rw [diff_pow_translate, hf, map_zero, Pi.zero_apply, map_zero] at h
  exact h

/-- The tensor product of `τ` with a Jordan block of size `s`: the operator `f ↦ τ ∘ f ∘ (· + 1)` on
functions of degree less than `s`. -/
def shiftLT (τ : End (ZMod p) V) (s : ℕ) : End (ZMod p) (degreeLT p V s) where
  toFun f := ⟨fun x => τ (f.1 (x + 1)), comp_translate_mem_degreeLT τ f.2⟩
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

@[simp] theorem shiftLT_apply (τ : End (ZMod p) V) (s : ℕ) (f : degreeLT p V s) (x : ZMod p) :
    (shiftLT τ s f).1 x = τ (f.1 (x + 1)) := rfl

theorem shiftLT_pow {τ : End (ZMod p) V} (hτ : τ ^ p = 1) (s : ℕ) : shiftLT τ s ^ p = 1 := by
  have h : ∀ (k : ℕ) (f : degreeLT p V s) (x : ZMod p),
      ((shiftLT τ s ^ k) f).1 x = (τ ^ k) (f.1 (x + k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro f x
      rw [pow_succ', mul_apply_eq_comp, shiftLT_apply, ih, pow_succ', mul_apply_eq_comp]
      rw [show x + 1 + (k : ZMod p) = x + ((k + 1 : ℕ) : ZMod p) by push_cast; ring]
  ext f x
  rw [h, hτ]; simp

theorem translate_eq_self_of_degreeLT {k : ℕ} {f : ZMod p → V} (h : f ∈ degreeLT p V (k + 1)) :
    translate ((diff ^ k) f) = (diff ^ k) f := by
  rw [mem_degreeLT, diff_pow_succ_apply'] at h
  exact sub_eq_zero.1 h

theorem degreeLT_mono {i j : ℕ} (hij : i ≤ j) : degreeLT p V i ≤ degreeLT p V j :=
  fun _ h => diff_pow_eq_zero_of_le h hij

theorem smul_mem_degreeLT {s : ℕ} {B : ZMod p → V} (h : B ∈ degreeLT p V s) :
    (fun y => y • B y) ∈ degreeLT p V (s + 1) := by
  have h1 := diff_pow_smul B s
  rw [mem_degreeLT] at h
  rw [mem_degreeLT, h1, h, diff_pow_eq_zero_of_le h (Nat.le_succ s)]
  ext y; simp

theorem diff_mem_degreeLT {s : ℕ} {f : ZMod p → V} (h : f ∈ degreeLT p V (s + 1)) :
    diff f ∈ degreeLT p V s := by
  rwa [mem_degreeLT, ← diff_pow_succ_apply]

variable [Fact p.Prime]

theorem sub_smul_mem_degreeLT {s : ℕ} (hs : ((s : ZMod p) + 1) ≠ 0) {B f : ZMod p → V}
    (hB : B ∈ degreeLT p V s) (hf : f ∈ degreeLT p V (s + 2)) :
    (fun y => f y - y • (B y + (s + 1 : ZMod p)⁻¹ • diff f y)) ∈ degreeLT p V (s + 1) := by
  set g : ZMod p → V := B + (s + 1 : ZMod p)⁻¹ • diff f with hg
  have h0 : (fun y => f y - y • (B y + (s + 1 : ZMod p)⁻¹ • diff f y)) = f - fun y => y • g y := rfl
  have h1 : (diff ^ s) g = (s + 1 : ZMod p)⁻¹ • (diff ^ (s + 1)) f := by
    rw [hg, map_add, map_smul, mem_degreeLT.1 hB, zero_add, ← diff_pow_succ_apply]
  have h2 : (diff ^ (s + 1)) g = 0 :=
    add_mem (degreeLT_mono s.le_succ hB) (Submodule.smul_mem _ _ (diff_mem_degreeLT hf))
  rw [h0, mem_degreeLT, map_sub, diff_pow_smul, h1, h2, map_smul, smul_smul, mul_inv_cancel₀ hs,
    translate_eq_self_of_degreeLT hf]
  ext y; simp

theorem sub_diff_mem_degreeLT {s : ℕ} (hs : ((s : ZMod p) + 1) ≠ 0) {A B : ZMod p → V}
    (hA : A ∈ degreeLT p V (s + 1)) (hB : B ∈ degreeLT p V (s + 1)) :
    (fun y => B y - (s + 1 : ZMod p)⁻¹ • diff (fun y => A y + y • B y) y) ∈ degreeLT p V s := by
  have h0 : (fun y => B y - (s + 1 : ZMod p)⁻¹ • diff (fun y => A y + y • B y) y) =
    B - (s + 1 : ZMod p)⁻¹ • diff (A + fun y => y • B y) := rfl
  rw [h0, mem_degreeLT, map_sub, map_smul, ← diff_pow_succ_apply, map_add, mem_degreeLT.1 hA,
    diff_pow_smul, mem_degreeLT.1 hB, translate_eq_self_of_degreeLT hB]
  ext y
  simp [smul_smul, inv_mul_cancel₀ hs]

/-- The tensor product of blocks of sizes `2` and `s + 1` is the sum of blocks of sizes `s` and
`s + 2`, for `s + 1 < p`. The pair `(A, B)` stands for the function `A y + x B y`, and it
corresponds to `f y = A y + y B y` and `B - diff f / (s + 1)`. -/
def doubledEquiv {s : ℕ} (hs : ((s : ZMod p) + 1) ≠ 0) :
    (degreeLT p V s × degreeLT p V (s + 2)) ≃ₗ[ZMod p]
      degreeLT p V (s + 1) × degreeLT p V (s + 1) where
  toFun v := (⟨_, sub_smul_mem_degreeLT hs v.1.2 v.2.2⟩,
    ⟨fun y => v.1.1 y + (s + 1 : ZMod p)⁻¹ • diff v.2.1 y,
      add_mem (degreeLT_mono s.le_succ v.1.2) (Submodule.smul_mem _ _ (diff_mem_degreeLT v.2.2))⟩)
  map_add' v w := by
    refine Prod.ext (Subtype.ext (funext fun y => ?_)) (Subtype.ext (funext fun y => ?_))
    · simp; module
    · simp; module
  map_smul' c v := by
    refine Prod.ext (Subtype.ext (funext fun y => ?_)) (Subtype.ext (funext fun y => ?_))
    · simp; module
    · simp; module
  invFun v := (⟨_, sub_diff_mem_degreeLT hs v.1.2 v.2.2⟩,
    ⟨fun y => v.1.1 y + y • v.2.1 y,
      add_mem (degreeLT_mono (Nat.le_succ _) v.1.2) (smul_mem_degreeLT v.2.2)⟩)
  left_inv v := by
    refine Prod.ext (Subtype.ext (funext fun y => ?_)) (Subtype.ext (funext fun y => ?_)) <;> simp
  right_inv v := by
    refine Prod.ext (Subtype.ext (funext fun y => ?_)) (Subtype.ext (funext fun y => ?_)) <;> simp

theorem doubledEquiv_shift (τ : End (ZMod p) V) {s : ℕ} (hs : ((s : ZMod p) + 1) ≠ 0)
    (v : degreeLT p V s × degreeLT p V (s + 2)) :
    doubledEquiv hs ((shiftLT τ s).prodMap (shiftLT τ (s + 2)) v) =
      doubled (shiftLT τ (s + 1)) (doubledEquiv hs v) := by
  refine Prod.ext (Subtype.ext (funext fun y => ?_)) (Subtype.ext (funext fun y => ?_))
  · simp [doubledEquiv]; module
  · simp [doubledEquiv]

/-- The tensor product with a Jordan block of size `s` multiplies the weight by `sineWeight p s`. -/
theorem weightedRank_shiftLT [FiniteDimensional (ZMod p) V] {τ : End (ZMod p) V} (hτ : τ ^ p = 1)
    {s : ℕ} (hs : s ≤ p) : weightedRank p (fun k => rankSeq (shiftLT τ s) k) =
      sineWeight p s * weightedRank p (fun k => rankSeq τ k) := by
  have hp := (Fact.out : p.Prime)
  induction s using Nat.twoStepInduction with
  | zero =>
    have h : ∀ k, rankSeq (shiftLT τ 0) k = 0 := fun k => by
      have : Subsingleton (degreeLT p V 0) := by
        rw [degreeLT, pow_zero, Module.End.one_eq_id, ker_id]; infer_instance
      exact finrank_zero_of_subsingleton
    simp [h, weightedRank]
  | one =>
    let e : degreeLT p V 1 ≃ₗ[ZMod p] V :=
      { toFun := fun f => f.1 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v => ⟨fun _ => v, by rw [mem_degreeLT]; ext x; simp⟩
        left_inv := fun f => by
          ext x; exact apply_eq_of_diff (by simpa using mem_degreeLT.1 f.2) _ _
        right_inv := fun _ => rfl }
    have h : ∀ k, rankSeq (shiftLT τ 1) k = rankSeq τ k := rankSeq_congr e fun f => by
      change τ (f.1 (0 + 1)) = τ (f.1 0)
      rw [apply_eq_of_diff (f := f.1) (by simpa using mem_degreeLT.1 f.2) (0 + 1) 0]
    simp only [h]
    rw [sineWeight_one hp.two_le, one_mul]
  | more s ih0 ih1 =>
    have hu : (s : ZMod p) + 1 ≠ 0 := by
      rw [← Nat.cast_succ, Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
    have h := weightedRank_doubled (shiftLT_pow hτ (s + 1))
    have h1 : ∀ k, (rankSeq (doubled (shiftLT τ (s + 1))) k : ℝ) =
        rankSeq (shiftLT τ s) k + rankSeq (shiftLT τ (s + 2)) k := fun k => by
      rw [← rankSeq_congr (doubledEquiv hu) (doubledEquiv_shift τ hu), rankSeq_prodMap,
        Nat.cast_add]
    simp only [h1] at h
    rw [weightedRank_add, ih0 (by omega), ih1 (by omega)] at h
    have h2 := sineWeight_add_two (p := p) s
    linear_combination h - weightedRank p (fun k => rankSeq τ k) * h2

end TopComb.TverbergNumbers
