module

public import TopComb.Tverberg.RadonSetConnected
public import TopComb.Dimension.ManifoldDimension

@[expose] public section

/-!
# Covering dimension and Kalai's cascade

The one-part Tverberg set of an affine map contains an embedded open
Euclidean piece of dimension at least the number of vertices minus one
minus the nullity of the augmented weight map.
-/

noncomputable section
open Set Finset Metric Module
open scoped BigOperators
namespace TopComb
open FairDivision

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Points shared by `r` disjoint simplex faces. -/
def affineTverbergPoints (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E) (r : ℕ) : Set E :=
  {p | ∃ a : Fin r → Fin (n + 1) → ℝ, (∀ i, a i ∈ affineFiber L p) ∧
    ∀ i j, i ≠ j → Disjoint (supp (a i)) (supp (a j))}

theorem affineTverbergPoints_one (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E) :
    affineTverbergPoints L 1 = L '' Simplex n := by
  ext p
  constructor
  · rintro ⟨a, ha, hd⟩
    exact ⟨a 0, (ha 0).1, (ha 0).2⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun _ => x, fun _ => ⟨hx, rfl⟩, fun i j hij => ?_⟩
    exact (hij (Subsingleton.elim i j)).elim

/-- The two-part Tverberg set is the Radon set. -/
theorem affineTverbergPoints_two (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E) :
    affineTverbergPoints L 2 = radonPoints L := by
  ext p
  constructor
  · rintro ⟨a, ha, hd⟩
    exact ⟨a 0, a 1, (ha 0).1, (ha 1).1, hd 0 1 (by decide),
      (ha 0).2, (ha 1).2, by simp⟩
  · rintro ⟨a, b, ha, hb, hd, hpa, hpb, -⟩
    let w : Fin 2 → Fin (n + 1) → ℝ := ![a,b]
    refine ⟨w, fun i => ?_, fun i j h => ?_⟩
    · fin_cases i
      · exact ⟨ha, hpa⟩
      · exact ⟨hb, hpb⟩
    · fin_cases i <;> fin_cases j
      · exact (h rfl).elim
      · exact hd
      · exact hd.symm
      · exact (h rfl).elim

/-- The dimension of the one-part Tverberg set is at least the dimension of
the domain simplex minus the nullity of the augmented map. -/
theorem le_coveringDim_affineTverbergPoints_one (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E) :
    ((n - finrank ℝ (augmentedWeightMap L).ker : ℕ) : WithBot ℕ∞) ≤
      coveringDim (affineTverbergPoints L 1) := by
  classical
  let K := (augmentedWeightMap L).ker
  obtain ⟨C, hC⟩ := K.exists_isCompl
  let S : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have hS (x : Fin (n + 1) → ℝ) : S x = ∑ i, x i := by simp [S]
  let P := (S.comp C.subtype).ker
  have hdim : n - finrank ℝ K ≤ finrank ℝ P := by
    have h₁ := Submodule.finrank_add_eq_of_isCompl hC
    have h₂ := (S.comp C.subtype).finrank_range_add_finrank_ker
    have h₃ := Submodule.finrank_le (S.comp C.subtype).range
    simp at h₁ h₃
    change finrank ℝ (S.comp C.subtype).range + finrank ℝ P = finrank ℝ C at h₂
    omega
  let w (x : P) : Fin (n + 1) → ℝ := x.1.1
  have hwc : Continuous w := continuous_subtype_val.comp continuous_subtype_val
  let b := barycenter (Fin (n + 1))
  have hb : b ∈ Simplex n := barycenter_mem
  let ε : ℝ := (n + 1 : ℝ)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  let f : P → E := fun x => L (b + w x)
  have hfc : Continuous f := L.continuous_of_finiteDimensional.comp (continuous_const.add hwc)
  have hfinj : Function.Injective f := by
    intro x y he
    have hL : L (w x - w y) = 0 := by
      change L (b + w x) = L (b + w y) at he
      rw [map_add, map_add, add_right_inj] at he
      rw [map_sub, he, sub_self]
    have hS0 (z : P) : ∑ i, w z i = 0 := by
      rw [← hS]
      exact LinearMap.mem_ker.mp z.2
    have hsum : ∑ i, (w x - w y) i = 0 := by
      simp [Pi.sub_apply, Finset.sum_sub_distrib, hS0]
    have hK' : w x - w y ∈ K := by
      rw [LinearMap.mem_ker, augmentedWeightMap_apply, hL, hsum]
      rfl
    have hC' : w x - w y ∈ C := C.sub_mem x.1.2 y.1.2
    have h0 : w x - w y = 0 := by
      have hi : w x - w y ∈ K ⊓ C := ⟨hK', hC'⟩
      rw [hC.inf_eq_bot] at hi
      exact (Submodule.mem_bot ℝ).mp hi
    exact Subtype.ext (Subtype.ext (sub_eq_zero.mp h0))
  have hmaps : f '' ball (0 : P) ε ⊆ affineTverbergPoints L 1 := by
    rintro y ⟨x, hx, rfl⟩
    rw [affineTverbergPoints_one]
    refine ⟨b + w x, ⟨fun i => ?_, ?_⟩, rfl⟩
    · have hn : ‖w x i‖ ≤ ‖x‖ := norm_le_pi_norm (w x) i
      have hlt : ‖x‖ < ε := by
        change dist (w x) (0 : Fin (n + 1) → ℝ) < ε at hx
        rwa [dist_zero_right] at hx
      have hbi : b i = ε := by simp [b, barycenter, ε]
      change 0 ≤ b i + w x i
      rw [hbi]
      rw [Real.norm_eq_abs] at hn
      exact le_of_lt (by have := abs_le.mp hn; linarith [this.1])
    · have hsum : ∑ i, w x i = 0 := by
        rw [← hS]
        exact LinearMap.mem_ker.mp x.2
      simp [Pi.add_apply, Finset.sum_add_distrib, hb.2, hsum]
  have h₀ : (finrank ℝ P : WithBot ℕ∞) ≤ coveringDim (affineTverbergPoints L 1) :=
    le_coveringDim_of_injOn (isCompact_closedBall (0 : P) ε) isOpen_ball
      ball_subset_closedBall hfc hfinj.injOn (mem_ball_self hε)
      (isLocallyEuclideanAt_finiteDimensional (0 : P)) hmaps
  exact (by exact_mod_cast hdim : ((n - finrank ℝ K : ℕ) : WithBot ℕ∞) ≤
    (finrank ℝ P : WithBot ℕ∞)).trans h₀

/-- Every Tverberg set in a finite-dimensional real normed space has
finite covering dimension, bounded by the ambient dimension. -/
theorem coveringDim_affineTverbergPoints_le [FiniteDimensional ℝ E]
    (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E) (r : ℕ) :
    coveringDim (affineTverbergPoints L r) ≤ (finrank ℝ E : WithBot ℕ∞) :=
  (coveringDim_subtype_le _).trans (coveringDim_eq_of_chartedSpace (E := E) (X := E)).le

/-- Integer-valued covering dimension for finite-dimensional spaces, with the
empty space assigned dimension `-1`. -/
def coveringDimInt (X : Type*) [TopologicalSpace X] : ℤ := by
  classical
  exact if IsEmpty X then -1 else ((coveringDim X).unbotD 0).toNat

theorem neg_one_le_coveringDimInt (X : Type*) [TopologicalSpace X] :
    -1 ≤ coveringDimInt X := by
  classical
  unfold coveringDimInt
  split_ifs <;> omega

theorem zero_le_coveringDimInt (X : Type*) [TopologicalSpace X] [Nonempty X] :
    0 ≤ coveringDimInt X := by
  classical
  simp only [coveringDimInt, not_isEmpty_of_nonempty, ↓reduceIte]
  omega

theorem le_coveringDimInt_of_le {X : Type*} [TopologicalSpace X] [Nonempty X] {a b : ℕ}
    (ha : (a : WithBot ℕ∞) ≤ coveringDim X) (hb : coveringDim X ≤ (b : WithBot ℕ∞)) :
    (a : ℤ) ≤ coveringDimInt X := by
  classical
  unfold coveringDimInt
  simp only [not_isEmpty_of_nonempty, ↓reduceIte]
  cases h : coveringDim X with
  | bot => exact (not_isEmpty_of_nonempty X (coveringDim_eq_bot_iff.mp h)).elim
  | coe d =>
    have hd : d ≠ ⊤ := by
      intro htop
      rw [h, htop] at hb
      simp at hb
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hd
    rw [h, ← hm] at ha
    rw [← hm]
    have hle : a ≤ m := by exact_mod_cast ha
    simpa using hle

/-- **Kalai's cascade for a zero-dimensional Radon set** (Theorem 4 of
arXiv:2605.21305v2): the sum of covering dimensions of the Tverberg sets
of an affine map, with the empty set in dimension `-1`, is nonnegative.
Repeated vertex images are allowed, interpreted with their vertex labels. -/
theorem cascade_nonneg_of_zero_dim_radon [FiniteDimensional ℝ E]
    (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E)
    (hdim : CoveringDimLE (affineTverbergPoints L 2) 0) :
    0 ≤ ∑ i : Fin (n + 1), coveringDimInt (affineTverbergPoints L (i.val + 1)) := by
  classical
  let k := finrank ℝ (augmentedWeightMap L).ker
  obtain ⟨p, a, ha, hd⟩ := exists_tverberg_of_zero_dim_radon_nullity L
    (affineTverbergPoints_two L ▸ hdim)
  have hs (i : Fin (k + 1)) : (supp (a i)).Nonempty := supp_nonempty_of_mem_Simplex (ha i).1
  choose v hv using hs
  have hvinj : Function.Injective v := by
    intro i j h
    by_contra hne
    exact Finset.disjoint_left.mp (hd i j hne) (hv i) (h ▸ hv j)
  have hkle : k ≤ n := by
    have := Fintype.card_le_of_injective _ hvinj
    simpa using this
  have hnon (i : Fin (n + 1)) (hi : i.val < k + 1) :
      Nonempty (affineTverbergPoints L (i.val + 1)) := by
    let e : Fin (i.val + 1) → Fin (k + 1) := Fin.castLE hi
    exact ⟨⟨p, a ∘ e, fun j => ha (e j), fun j j' hne => hd _ _ (Fin.castLE_injective _ |>.ne hne)⟩⟩
  have hupper := coveringDim_affineTverbergPoints_le L 1
  have hfirst : ((n - k : ℕ) : ℤ) ≤ coveringDimInt (affineTverbergPoints L 1) := by
    have hne : Nonempty (affineTverbergPoints L 1) := hnon 0 (Nat.zero_lt_succ k)
    exact le_coveringDimInt_of_le (le_coveringDim_affineTverbergPoints_one L) hupper
  let A (i : Fin (n + 1)) : ℤ := if i.val < k + 1 then 1 else 0
  let B (i : Fin (n + 1)) : ℤ := if i = 0 then (n - k : ℕ) else 0
  have hlo (i : Fin (n + 1)) :
      A i + B i - 1 ≤ coveringDimInt (affineTverbergPoints L (i.val + 1)) := by
    by_cases hi : i = 0
    · subst i
      have hA0 : A 0 = 1 := ite_eq_left (Nat.zero_lt_succ k)
      have hB0 : B 0 = (n - k : ℕ) := ite_eq_left rfl
      rw [hA0, hB0]
      change 1 + ((n - k : ℕ) : ℤ) - 1 ≤ coveringDimInt (affineTverbergPoints L 1)
      omega
    · have hB0 : B i = 0 := ite_eq_right hi
      rw [hB0]
      by_cases h : i.val < k + 1
      · have hAi : A i = 1 := ite_eq_left h
        rw [hAi]
        have := hnon i h
        simpa only [add_zero, sub_self] using zero_le_coveringDimInt (affineTverbergPoints L (i.val + 1))
      · have hAi : A i = 0 := ite_eq_right h
        rw [hAi]
        simpa only [add_zero, zero_sub] using neg_one_le_coveringDimInt (affineTverbergPoints L (i.val + 1))
  have hA : ∑ i, A i = (k + 1 : ℕ) := by
    simp only [A, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul, mul_one, add_zero]
    rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
  have hB : ∑ i, B i = (n - k : ℕ) := by simp [B]
  have hsum : ∑ i : Fin (n + 1), (A i + B i - 1) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hA, hB]
    simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    omega
  rw [← hsum]
  exact Finset.sum_le_sum fun i _ => hlo i

end TopComb
