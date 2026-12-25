module

public import TopComb.Configuration.SylvesterGallai
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Configurations with many special flats

Let `T` be a finite family of `n` vectors, no two of them proportional, over a field of
characteristic zero, and let `D` be the dimension of its span. For `k` independent vectors of `T`
with span `W`, count the vectors `u` of `T` that are in `W` or for which the span of `W` and `u`
contains a vector of `T` other than `u` outside `W`. If there are at least `δ n` such vectors for
all choices, then `D ≤ k - 1 + 4 k / δ`. If the span of `W` and `u` is only required to contain a
vector of `T` other than `u` and the `k` vectors, then `D ≤ 5 ^ (k - 1) - 1 + 4 * 5 ^ (k - 1) / δ`.

## Main results

* `exists_card_ordinaryObstruction_le`: independent vectors with few such vectors `u`.
* `finrank_span_le_of_ordinaryObstruction`: the bound `k - 1 + 4 k / δ`.
* `finrank_span_le_of_elementaryObstruction`: the bound `5 ^ (k - 1) - 1 + 4 * 5 ^ (k - 1) / δ`.
* `finrank_vectorSpan_le_of_ordinary`, `finrank_vectorSpan_le_of_elementary`: the statements for
  flats of an affine space.

The independent vectors are chosen one after the other: in the quotient by the span of the vectors
chosen so far there is a vector with few special neighbors.

## References

* Z. Dvir, S. Saraf, A. Wigderson, *Improved rank bounds for design matrices and a new proof of
  Kelly's theorem*, Forum of Mathematics, Sigma 2 (2014), e4, arXiv:1211.0330.
-/

@[expose] public section

open Finset Module Submodule

namespace TopComb.Configuration

variable {K E P κ : Type*} [Field K] [AddCommGroup E] [Module K E] [AddTorsor E P]

open scoped Classical in
variable (K) in
/-- The indices `u ∈ T` whose vector is in the span `W` of the vectors with index in `F`, or for
which the span of `W` and `x u` contains a vector with index in `T`, other than `u`, outside `W`. -/
noncomputable def ordinaryObstruction (x : κ → E) (T F : Finset κ) : Finset κ :=
  T.filter fun u => x u ∈ span K (x '' F) ∨
    ∃ w ∈ T, w ≠ u ∧ x w ∉ span K (x '' F) ∧ x w ∈ span K (x '' F) ⊔ K ∙ x u

open scoped Classical in
variable (K) in
/-- The indices `u ∈ T` whose vector is in the span `W` of the vectors with index in `F`, or for
which the span of `W` and `x u` contains a vector with index in `T`, other than `u` and the elements
of `F`. -/
noncomputable def elementaryObstruction (x : κ → E) (T F : Finset κ) : Finset κ :=
  T.filter fun u => x u ∈ span K (x '' F) ∨
    ∃ w ∈ T, w ≠ u ∧ w ∉ F ∧ x w ∈ span K (x '' F) ⊔ K ∙ x u

theorem mem_ordinaryObstruction {x : κ → E} {T F : Finset κ} {u : κ} :
    u ∈ ordinaryObstruction K x T F ↔ u ∈ T ∧ (x u ∈ span K (x '' F) ∨
      ∃ w ∈ T, w ≠ u ∧ x w ∉ span K (x '' F) ∧ x w ∈ span K (x '' F) ⊔ K ∙ x u) := by
  classical
  exact Finset.mem_filter

theorem mem_elementaryObstruction {x : κ → E} {T F : Finset κ} {u : κ} :
    u ∈ elementaryObstruction K x T F ↔ u ∈ T ∧ (x u ∈ span K (x '' F) ∨
      ∃ w ∈ T, w ≠ u ∧ w ∉ F ∧ x w ∈ span K (x '' F) ⊔ K ∙ x u) := by
  classical
  exact Finset.mem_filter

theorem mem_sup_span_swap {W : Submodule K E} {v w : E} (hw : w ∉ W) (h : w ∈ W ⊔ K ∙ v) :
    v ∈ W ⊔ K ∙ w := by
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 h
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hz
  have hc : c ≠ 0 := by
    rintro rfl
    exact hw (by simpa using hy)
  have h1 : c⁻¹ • (y + c • v) - c⁻¹ • y = v := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, add_sub_cancel_left]
  have h2 : c⁻¹ • (y + c • v) - c⁻¹ • y ∈ W ⊔ K ∙ (y + c • v) :=
    sub_mem (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
      (mem_sup_left (W.smul_mem _ hy))
  rwa [h1] at h2

/-- **Independent vectors with few obstructions**: let `T` be a family of `n` vectors over a field
of characteristic zero, no two of them proportional, that span a space of dimension `D`. If `k ≤ D`
and `4 n < (r + 5) (D + 1 - k)`, there are `k` independent vectors of `T` such that for all but `k
(r + 1)` vectors `u` of `T` the span of the `k` vectors and `u` contains no vector of `T` other than
`u` outside the span of the `k` vectors. -/
theorem exists_card_ordinaryObstruction_le [CharZero K] {x : κ → E} (hx0 : ∀ i, x i ≠ 0)
    (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j) (T : Finset κ) (r k : ℕ)
    (hk : 0 < k → 4 * T.card < (r + 5) * (finrank K (span K (x '' T)) + 1 - k)) :
    ∃ F ⊆ T, F.card = k ∧ LinearIndepOn K x (F : Set κ) ∧
      (ordinaryObstruction K x T F).card ≤ k * (r + 1) := by
  classical
  induction k with
  | zero =>
    refine ⟨∅, Finset.empty_subset _, rfl, by simp, ?_⟩
    rw [zero_mul, Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨-, h | ⟨w, -, hwu, -, h⟩⟩ := mem_ordinaryObstruction.1 hu
    · rw [Finset.coe_empty, Set.image_empty, span_empty, mem_bot] at h
      exact hx0 u h
    · rw [Finset.coe_empty, Set.image_empty, span_empty, bot_sup_eq, mem_span_singleton] at h
      obtain ⟨c, hc⟩ := h
      exact hx w u hwu c hc.symm
  | succ k ih =>
    have hk' := hk k.succ_pos
    obtain ⟨F, hFT, hFk, hF, hFc⟩ := ih fun _ => hk'.trans_le (Nat.mul_le_mul_left _ (by omega))
    set W := span K (x '' F) with hW
    have hWfin : FiniteDimensional K W :=
      FiniteDimensional.span_of_finite K (F.finite_toSet.image _)
    have hTfin : FiniteDimensional K (span K (x '' T)) :=
      FiniteDimensional.span_of_finite K (T.finite_toSet.image _)
    have hWdim : finrank K W = k := by
      have h := finrank_span_eq_card (b := fun i : F => x i) hF
      have hr : Set.range (fun i : F => x i) = x '' F := by ext y; simp
      rw [hr, Fintype.card_coe, hFk] at h
      exact h
    have hWT : W ≤ span K (x '' T) := span_mono (Set.image_mono (Finset.coe_subset.2 hFT))
    -- the points of the quotient
    have hπ : ∀ {i}, x i ∉ W → W.mkQ (x i) ≠ 0 := fun h h' => h ((Quotient.mk_eq_zero W).1 h')
    let R := T.filter fun i => x i ∉ W
    let m : κ → Option (Projectivization K (E ⧸ W)) := fun i =>
      if h : x i ∉ W then some (Projectivization.mk K (W.mkQ (x i)) (hπ h)) else none
    let V : Finset (Projectivization K (E ⧸ W)) := Finset.eraseNone (R.image m)
    have hmV : ∀ i (_ : i ∈ T) (h : x i ∉ W), Projectivization.mk K (W.mkQ (x i)) (hπ h) ∈ V := by
      intro i hi h
      refine Finset.mem_eraseNone.2 (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨hi, h⟩, ?_⟩)
      simp only [m, h, not_false_eq_true, dite_true]
    have hVm : ∀ p ∈ V, ∃ i ∈ T, ∃ h : x i ∉ W, Projectivization.mk K (W.mkQ (x i)) (hπ h) = p := by
      intro p hp
      obtain ⟨i, hi, hip⟩ := Finset.mem_image.1 (Finset.mem_eraseNone.1 hp)
      obtain ⟨hiT, h⟩ := Finset.mem_filter.1 hi
      refine ⟨i, hiT, h, ?_⟩
      simp only [m, h, not_false_eq_true, dite_true, Option.some.injEq] at hip
      exact hip
    have hVcard : V.card ≤ T.card :=
      (Finset.card_eraseNone_le _).trans (Finset.card_image_le.trans (Finset.card_filter_le _ _))
    have hrep : ∀ i (h : x i ∉ W),
        (K ∙ (Projectivization.mk K (W.mkQ (x i)) (hπ h)).rep) = K ∙ W.mkQ (x i) := fun i h => by
      rw [← Projectivization.submodule_eq, Projectivization.submodule_mk]
    have hVdim : finrank K (span K (x '' T)) ≤
        finrank K (span K (Projectivization.rep '' (V : Set (Projectivization K (E ⧸ W))))) +
          k := by
      let U := span K (x '' T)
      let φ : U →ₗ[K] E ⧸ W := W.mkQ.domRestrict U
      have h1 := φ.finrank_range_add_finrank_ker
      let ψ : LinearMap.ker φ →ₗ[K] W := LinearMap.codRestrict W
        (U.subtype.comp (LinearMap.ker φ).subtype) fun u => (Quotient.mk_eq_zero W).1 u.2
      have hψ : Function.Injective ψ := fun u v h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : W => (z : E)) h))
      have h2 := LinearMap.finrank_le_finrank_of_injective hψ
      have h3 : LinearMap.range φ ≤
          span K (Projectivization.rep '' (V : Set (Projectivization K (E ⧸ W)))) := by
        rw [LinearMap.range_domRestrict, map_span, span_le]
        rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        by_cases h : x i ∈ W
        · rw [show W.mkQ (x i) = 0 from (Quotient.mk_eq_zero W).2 h]
          exact zero_mem _
        · have h4 : W.mkQ (x i) ∈ K ∙ (Projectivization.mk K (W.mkQ (x i)) (hπ h)).rep := by
            rw [hrep i h]
            exact mem_span_singleton_self _
          exact span_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (hmV i hi h))) h4
      have : FiniteDimensional K
          (span K (Projectivization.rep '' (V : Set (Projectivization K (E ⧸ W))))) :=
        FiniteDimensional.span_of_finite K (V.finite_toSet.image _)
      have h4 := finrank_mono h3
      rw [hWdim] at h2
      change finrank K U ≤ _
      omega
    -- a point of the quotient with few special neighbors
    obtain ⟨p, hpV, hp⟩ : ∃ p ∈ V, (specialIn K Projectivization.rep V p).card ≤ r := by
      by_contra hc
      push Not at hc
      have h1 := finrank_span_image_mul_le (K := K) (x := (Projectivization.rep :
        Projectivization K (E ⧸ W) → E ⧸ W)) (fun i j hij c h => hij (by
          rw [← i.mk_rep, ← j.mk_rep]
          exact (Projectivization.mk_eq_mk_iff' K _ _ i.rep_ne_zero j.rep_ne_zero).2 ⟨c, h.symm⟩))
        V (s := r + 1) hc
      have h2 : (r + 5) * (finrank K (span K (x '' T)) + 1 - (k + 1)) ≤
          (r + 1 + 4) * finrank K
            (span K (Projectivization.rep '' (V : Set (Projectivization K (E ⧸ W))))) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    obtain ⟨v, hvT, hvW, rfl⟩ := hVm p hpV
    have hvF : v ∉ F := fun h => hvW (subset_span ⟨v, h, rfl⟩)
    have hW' : span K (x '' (insert v F : Finset κ)) = W ⊔ K ∙ x v := by
      rw [Finset.coe_insert, Set.image_insert_eq, span_insert, sup_comm]
    refine ⟨insert v F, Finset.insert_subset hvT hFT, by rw [Finset.card_insert_of_notMem hvF, hFk],
      by
        rw [Finset.coe_insert]
        exact hF.insert hvW, ?_⟩
    -- a further obstruction gives a special neighbor
    let B := ordinaryObstruction K x T F
    let S := (ordinaryObstruction K x T (insert v F)).filter fun u => u ∉ B ∧ u ≠ v
    have hSW : ∀ u ∈ S, x u ∉ W := fun u hu h => by
      obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hu
      exact h2 (mem_ordinaryObstruction.2 ⟨(mem_ordinaryObstruction.1 h1).1, Or.inl h⟩)
    have hfib : ∀ u ∈ S, ∀ w ∈ T, w ≠ u → x w ∉ W → x w ∉ W ⊔ K ∙ x u := by
      intro u hu w hw hwu hwW h
      obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hu
      exact h2 (mem_ordinaryObstruction.2 ⟨(mem_ordinaryObstruction.1 h1).1,
        Or.inr ⟨w, hw, hwu, hwW, h⟩⟩)
    have hmk : ∀ i j (hi : x i ∉ W) (hj : x j ∉ W),
        Projectivization.mk K (W.mkQ (x i)) (hπ hi) = Projectivization.mk K (W.mkQ (x j)) (hπ hj) →
          x i ∈ W ⊔ K ∙ x j := by
      intro i j hi hj h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ (hπ hi) (hπ hj)).1 h
      rw [← map_smul] at hc
      have h1 : x i - c • x j ∈ W := (Submodule.Quotient.eq W).1 hc.symm
      have h2 := add_mem (mem_sup_left (T := K ∙ x j) h1)
        (mem_sup_right (smul_mem (K ∙ x j) c (mem_span_singleton_self _)))
      rwa [sub_add_cancel] at h2
    have hScard : S.card ≤ r := by
      refine le_trans (Finset.card_le_card_of_injOn (fun u => if h : x u ∉ W then
        Projectivization.mk K (W.mkQ (x u)) (hπ h) else
          Projectivization.mk K (W.mkQ (x v)) (hπ hvW)) (fun u hu => ?_) ?_) hp
      · have huW := hSW u hu
        obtain ⟨h1, -, huv⟩ := Finset.mem_filter.1 hu
        obtain ⟨huT, h2⟩ := mem_ordinaryObstruction.1 h1
        rw [hW'] at h2
        simp only [huW, not_false_eq_true, dite_true]
        have h3 : x u ∉ W ⊔ K ∙ x v := fun h =>
          hfib u hu v hvT (Ne.symm huv) hvW (mem_sup_span_swap huW h)
        obtain ⟨w, hwT, hwu, hwW', hw⟩ := h2.resolve_left h3
        have hwW : x w ∉ W := fun h => hwW' (mem_sup_left h)
        refine Finset.mem_coe.2 (mem_specialIn.2 ⟨hmV u huT huW,
          Projectivization.mk K (W.mkQ (x w)) (hπ hwW), hmV w hwT hwW,
          fun h => h3 (hmk u v huW hvW h.symm), fun h => hwW' (hmk w v hwW hvW h),
          fun h => hfib u hu w hwT hwu hwW (hmk w u hwW huW h), ?_⟩)
        have h4 : W.mkQ (x w) ∈ K ∙ W.mkQ (x v) ⊔ K ∙ W.mkQ (x u) := by
          have h5 := mem_map_of_mem (f := W.mkQ) hw
          rw [Submodule.map_sup, Submodule.map_sup, mkQ_map_self, bot_sup_eq, map_span,
            map_span, Set.image_singleton, Set.image_singleton] at h5
          exact h5
        rw [← hrep v hvW, ← hrep u huW, ← span_insert] at h4
        have h6 : (K ∙ (Projectivization.mk K (W.mkQ (x w)) (hπ hwW)).rep) ≤ span K
            {(Projectivization.mk K (W.mkQ (x v)) (hπ hvW)).rep,
              (Projectivization.mk K (W.mkQ (x u)) (hπ huW)).rep} := by
          rw [hrep w hwW, span_singleton_le_iff_mem]
          exact h4
        exact h6 (mem_span_singleton_self _)
      · intro u hu w hw huw
        have huW := hSW u hu
        have hwW := hSW w hw
        simp only [huW, hwW, not_false_eq_true, dite_true] at huw
        by_contra hne
        have hwT := (mem_ordinaryObstruction.1 (Finset.mem_filter.1 hw).1).1
        exact hfib u hu w hwT (Ne.symm hne) hwW (hmk w u hwW huW huw.symm)
    have hsub : ordinaryObstruction K x T (insert v F) ⊆ B ∪ ({v} ∪ S) := by
      intro u hu
      by_cases h1 : u ∈ B
      · exact Finset.mem_union_left _ h1
      by_cases h2 : u = v
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton.2 h2))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, h1, h2⟩))
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le {v} S
    rw [Finset.card_singleton] at h2
    have h3 : (k + 1) * (r + 1) = k * (r + 1) + (r + 1) := by ring
    have h4 : B.card ≤ k * (r + 1) := hFc
    omega

theorem dim_le_of_forall {n D m : ℕ} {δ : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hD : D ≤ n)
    (h : ∀ r : ℕ, 4 * n < (r + 5) * (D + 1 - m) → δ * n ≤ m * (r + 1)) :
    (D : ℝ) ≤ m - 1 + 4 * m / δ := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h0 : (0 : ℝ) ≤ 4 * m / δ := by positivity
  rcases le_or_gt (D + 1) m with hDm | hDm
  · have h1 : (D : ℝ) + 1 ≤ m := by exact_mod_cast hDm
    linarith
  rcases le_or_gt (δ * n / m) 1 with hy | hy
  · rw [div_le_one (by linarith)] at hy
    have h1 : (n : ℝ) ≤ m / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    have h2 : (D : ℝ) ≤ n := Nat.cast_le.2 hD
    have h3 : 4 * (m : ℝ) / δ = 4 * (m / δ) := by ring
    have h4 : (0 : ℝ) ≤ m / δ := by positivity
    linarith
  · obtain ⟨r, hr⟩ : ∃ r, ⌈δ * n / m⌉₊ = r + 2 := by
      have : 1 < ⌈δ * n / m⌉₊ := Nat.lt_ceil.2 (by simpa using hy)
      exact ⟨⌈δ * n / m⌉₊ - 2, by omega⟩
    have h1 : ((r + 1 : ℕ) : ℝ) < δ * n / m := Nat.lt_ceil.1 (by omega)
    have h2 : δ * n / m ≤ ((r + 2 : ℕ) : ℝ) := hr ▸ Nat.le_ceil _
    push_cast at h1 h2
    have h3 : (r + 5) * (D + 1 - m) ≤ 4 * n := by
      by_contra hc
      have h4 := h r (not_le.1 hc)
      rw [lt_div_iff₀ (by linarith)] at h1
      linarith
    have h4 : ((r : ℝ) + 5) * (D + 1 - m) ≤ 4 * n := by
      have h5 : (((r + 5) * (D + 1 - m) : ℕ) : ℝ) ≤ ((4 * n : ℕ) : ℝ) := Nat.cast_le.2 h3
      rwa [Nat.cast_mul, Nat.cast_sub hDm.le, Nat.cast_mul, Nat.cast_add, Nat.cast_add,
        Nat.cast_ofNat, Nat.cast_one, Nat.cast_ofNat] at h5
    have hX : (0 : ℝ) ≤ D + 1 - m := by
      have : (m : ℝ) ≤ D + 1 := by exact_mod_cast hDm.le
      linarith
    have hn : (0 : ℝ) < n := by
      by_contra hc
      have h5 : (n : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg _)
      rw [h5, mul_zero, zero_div] at hy
      linarith
    have h5 : δ * n / m * (D + 1 - m) ≤ 4 * n :=
      (mul_le_mul_of_nonneg_right (by linarith) hX).trans h4
    have h6 : (n : ℝ) * (δ * (D + 1 - m)) ≤ n * (4 * m) := by
      calc (n : ℝ) * (δ * (D + 1 - m)) = δ * n / m * (D + 1 - m) * m := by field_simp
        _ ≤ 4 * n * m := mul_le_mul_of_nonneg_right h5 (by linarith)
        _ = _ := by ring
    have h7 := le_of_mul_le_mul_left h6 hn
    have h8 : (D : ℝ) + 1 - m ≤ 4 * m / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    linarith

theorem finrank_span_image_le_card (x : κ → E) (T : Finset κ) :
    finrank K (span K (x '' T)) ≤ T.card := by
  classical
  rw [← Finset.coe_image]
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

/-- **Many special flats** (the linear form of Theorem 1.14 (1) of arXiv:1211.0330, with explicit
constants): let `T` be a family of `n` vectors over a field of characteristic zero, no two of them
proportional. If for any `k ≥ 1` independent vectors of `T` with span `W` at least `δ n` vectors `u`
of `T` are in `W` or span with `W` a space that contains a vector of `T` other than `u` outside `W`,
then `T` spans a space of dimension at most `k - 1 + 4 k / δ`. -/
theorem finrank_span_le_of_ordinaryObstruction [CharZero K] {x : κ → E} (hx0 : ∀ i, x i ≠ 0)
    (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j) (T : Finset κ) {k : ℕ} (hk : 0 < k) {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ F ⊆ T, F.card = k → LinearIndepOn K x (F : Set κ) →
      δ * T.card ≤ (ordinaryObstruction K x T F).card) :
    (finrank K (span K (x '' T)) : ℝ) ≤ k - 1 + 4 * k / δ := by
  refine dim_le_of_forall hδ hk (finrank_span_image_le_card x T) fun r hr => ?_
  obtain ⟨F, hFT, hFk, hF, hc⟩ := exists_card_ordinaryObstruction_le hx0 hx T r k fun _ => hr
  exact (h F hFT hFk hF).trans (by exact_mod_cast hc)

/-- If every family that spans a space of dimension at least `c` contains `k` independent vectors
whose span contains no other vector of the family, there are such `k` vectors with few elementary
obstructions. -/
theorem exists_card_elementaryObstruction_le [CharZero K] {x : κ → E} (hx0 : ∀ i, x i ≠ 0)
    (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j) {c k : ℕ}
    (hc : ∀ T : Finset κ, c ≤ finrank K (span K (x '' T)) → ∃ F ⊆ T, F.card = k ∧
      LinearIndepOn K x (F : Set κ) ∧ ∀ w ∈ T, x w ∈ span K (x '' F) → w ∈ F)
    (T : Finset κ) (r : ℕ) (hr : 4 * T.card < (r + 5) * (finrank K (span K (x '' T)) + 1 - c)) :
    ∃ F ⊆ T, F.card = k ∧ LinearIndepOn K x (F : Set κ) ∧
      (elementaryObstruction K x T F).card ≤ c * (r + 1) := by
  classical
  obtain ⟨G, hGT, hGc, hG, hGcard⟩ := exists_card_ordinaryObstruction_le hx0 hx T r c fun _ => hr
  let T' := T.filter fun i => x i ∈ span K (x '' G)
  have hGT' : G ⊆ T' := fun i hi => Finset.mem_filter.2 ⟨hGT hi, subset_span ⟨i, hi, rfl⟩⟩
  have hdim : c ≤ finrank K (span K (x '' T')) := by
    have h := finrank_span_eq_card (b := fun i : G => x i) hG
    have hr : Set.range (fun i : G => x i) = x '' G := by ext y; simp
    rw [hr, Fintype.card_coe, hGc] at h
    rw [← h]
    have : FiniteDimensional K (span K (x '' T')) :=
      FiniteDimensional.span_of_finite K (T'.finite_toSet.image _)
    exact finrank_mono (span_mono (Set.image_mono (Finset.coe_subset.2 hGT')))
  obtain ⟨F, hFT', hFk, hF, hFe⟩ := hc T' hdim
  have hFG : span K (x '' F) ≤ span K (x '' G) := by
    rw [span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.1 (hFT' hi)).2
  refine ⟨F, hFT'.trans (Finset.filter_subset _ _), hFk, hF,
    le_trans (Finset.card_le_card ?_) hGcard⟩
  intro u hu
  obtain ⟨huT, h⟩ := mem_elementaryObstruction.1 hu
  refine mem_ordinaryObstruction.2 ⟨huT, ?_⟩
  by_cases huG : x u ∈ span K (x '' G)
  · exact Or.inl huG
  obtain ⟨w, hwT, hwu, hwF, hw⟩ := h.resolve_left fun h => huG (hFG h)
  refine Or.inr ⟨w, hwT, hwu, fun hwG => ?_, sup_le_sup_right hFG _ hw⟩
  -- a vector of `span G` in the span of `F` and `x u` is in the span of `F`
  refine hwF (hFe w (Finset.mem_filter.2 ⟨hwT, hwG⟩) ?_)
  by_contra hwF'
  have h1 := mem_sup_span_swap hwF' hw
  exact huG ((sup_le hFG ((span_singleton_le_iff_mem _ _).2 hwG)) h1)

/-- A family that spans a space of dimension at least `5 ^ k` contains `k + 1` independent vectors
whose span contains no further vector of the family. -/
theorem exists_elementary [CharZero K] {x : κ → E} (hx0 : ∀ i, x i ≠ 0)
    (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j) (k : ℕ) (T : Finset κ)
    (hT : 5 ^ k ≤ finrank K (span K (x '' T))) : ∃ F ⊆ T, F.card = k + 1 ∧
      LinearIndepOn K x (F : Set κ) ∧ ∀ w ∈ T, x w ∈ span K (x '' F) → w ∈ F := by
  classical
  induction k generalizing T with
  | zero =>
    have h1 := hT.trans (finrank_span_image_le_card x T)
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.one_pos h1)
    refine ⟨{i}, Finset.singleton_subset_iff.2 hi, by simp, ?_, fun w _ hw => ?_⟩
    · rw [Finset.coe_singleton]
      exact LinearIndepOn.singleton (hx0 i)
    · rw [Finset.coe_singleton, Set.image_singleton, mem_span_singleton] at hw
      obtain ⟨c, hc⟩ := hw
      by_contra hwi
      exact hx w i (by simpa using hwi) c hc.symm
  | succ k ih =>
    obtain ⟨r, hr1, hr2⟩ : ∃ r : ℕ,
        4 * T.card < (r + 5) * (finrank K (span K (x '' T)) + 1 - 5 ^ k) ∧
        5 ^ k * (r + 1) < T.card := by
      by_contra hc
      push Not at hc
      have h1 := dim_le_of_forall (δ := 1) one_pos (pow_pos (by norm_num : 0 < 5) k)
        (finrank_span_image_le_card (K := K) x T) fun r hr => by
          rw [one_mul]
          exact_mod_cast hc r hr
      have h2 : ((5 ^ (k + 1) : ℕ) : ℝ) ≤ finrank K (span K (x '' T)) := Nat.cast_le.2 hT
      push_cast at h1 h2
      rw [pow_succ] at h2
      linarith
    obtain ⟨F, hFT, hFk, hF, hFc⟩ := exists_card_elementaryObstruction_le hx0 hx ih T r hr1
    obtain ⟨u, huT, hu⟩ : ∃ u ∈ T, u ∉ elementaryObstruction K x T F := by
      by_contra hc
      push Not at hc
      exact absurd (Finset.card_le_card fun u hu => hc u hu) (not_le.2 (hFc.trans_lt hr2))
    have h1 : x u ∉ span K (x '' F) := fun h => hu (mem_elementaryObstruction.2 ⟨huT, Or.inl h⟩)
    have huF : u ∉ F := fun h => h1 (subset_span ⟨u, h, rfl⟩)
    refine ⟨insert u F, Finset.insert_subset huT hFT,
      by rw [Finset.card_insert_of_notMem huF, hFk], ?_, fun w hwT hw => ?_⟩
    · rw [Finset.coe_insert]
      exact hF.insert h1
    · rw [Finset.coe_insert, Set.image_insert_eq, span_insert, sup_comm] at hw
      by_contra hwu
      rw [Finset.mem_insert, not_or] at hwu
      exact hu (mem_elementaryObstruction.2 ⟨huT, Or.inr ⟨w, hwT, hwu.1, hwu.2, hw⟩⟩)

/-- **Many non-elementary flats** (the linear form of Theorem 1.14 (2) of arXiv:1211.0330, with
explicit constants): let `T` be a family of `n` vectors over a field of characteristic zero, no two
of them proportional. If for any `k + 1` independent vectors of `T` with span `W` at least `δ n`
vectors `u` of `T` are in `W` or span with `W` a space that contains a vector of `T` other than `u`
and the `k + 1` vectors, then `T` spans a space of dimension at most `5 ^ k - 1 + 4 * 5 ^ k / δ`. -/
theorem finrank_span_le_of_elementaryObstruction [CharZero K] {x : κ → E} (hx0 : ∀ i, x i ≠ 0)
    (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j) (T : Finset κ) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ F ⊆ T, F.card = k + 1 → LinearIndepOn K x (F : Set κ) →
      δ * T.card ≤ (elementaryObstruction K x T F).card) :
    (finrank K (span K (x '' T)) : ℝ) ≤ 5 ^ k - 1 + 4 * 5 ^ k / δ := by
  have h1 := dim_le_of_forall hδ (pow_pos (by norm_num : 0 < 5) k)
    (finrank_span_image_le_card (K := K) x T) fun r hr => by
      obtain ⟨F, hFT, hFk, hF, hc⟩ := exists_card_elementaryObstruction_le hx0 hx
        (exists_elementary hx0 hx k) T r hr
      exact (h F hFT hFk hF).trans (by exact_mod_cast hc)
  exact_mod_cast h1

section Affine

omit [Module K E] in
theorem homogenize_ne_zero (o p : P) : homogenize K o p ≠ 0 := fun h => by
  simpa [homogenize] using congrArg Prod.fst h

theorem sum_smul_homogenize {ι : Type*} (o : P) (s : Finset ι) (w : ι → K) (p : ι → P) :
    ∑ i ∈ s, w i • homogenize K o (p i) = (∑ i ∈ s, w i, s.weightedVSubOfPoint p o w) := by
  refine Prod.ext ?_ ?_
  · simp only [homogenize, Prod.fst_sum, Prod.smul_mk, smul_eq_mul, mul_one]
  · simp only [homogenize, Prod.snd_sum, Prod.smul_mk, Finset.weightedVSubOfPoint_apply]

theorem homogenize_mem_span_iff (o : P) (F : Set P) (p : P) :
    homogenize K o p ∈ span K (homogenize K o '' F) ↔ p ∈ affineSpan K F := by
  have hF : homogenize K o '' F = Set.range fun i : F => homogenize K o (i : P) := by
    ext y
    simp
  rw [hF]
  conv_rhs => rw [← Subtype.range_coe (s := F)]
  rw [mem_affineSpan_iff_eq_affineCombination]
  constructor
  · intro h
    obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
    rw [Finsupp.sum, sum_smul_homogenize] at hl
    have h1 : ∑ i ∈ l.support, l i = 1 := congrArg Prod.fst hl
    have h2 : l.support.weightedVSubOfPoint ((↑) : F → P) o l = p -ᵥ o := congrArg Prod.snd hl
    refine ⟨l.support, l, h1, ?_⟩
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ h1 o, h2,
      vsub_vadd]
  · rintro ⟨s, w, hw, rfl⟩
    have h1 : homogenize K o (s.affineCombination K ((↑) : F → P) w) =
        ∑ i ∈ s, w i • homogenize K o (i : P) := by
      rw [sum_smul_homogenize, hw,
        Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw o]
      simp [homogenize]
    rw [h1]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)

theorem affineIndependent_of_linearIndepOn (o : P) {F : Finset P}
    (h : LinearIndepOn K (homogenize K o) (F : Set P)) :
    AffineIndependent K ((↑) : F → P) := by
  intro s w hw hs i hi
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw o] at hs
  exact linearIndependent_iff'.1 h s w (by
    refine (sum_smul_homogenize o s w ((↑) : F → P)).trans ?_
    rw [hw, hs]
    rfl) i hi

/-- **`δ`-SG*ₖ-configurations** (Theorem 1.14 (1) of arXiv:1211.0330, with explicit constants): let
`S` be a finite set of points of an affine space over a field of characteristic zero, let `k ≥ 1`
and `δ > 0`. Suppose that for any `k` affinely independent points of `S` with affine span `L` there
are at least `δ |S|` points `u` of `S` such that `u` is in `L`, or the affine span of `L` and `u`
contains a point of `S` that is not in `L` and different from `u`. Then the affine dimension of `S`
is at most `k - 2 + 4 k / δ` if `S` is nonempty. -/
theorem finrank_vectorSpan_le_of_ordinary [CharZero K] {S : Finset P} (hS : S.Nonempty) {k : ℕ}
    (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) (h : ∀ F ⊆ S, F.card = k →
      AffineIndependent K ((↑) : F → P) → δ * S.card ≤ Set.ncard {u ∈ (S : Set P) |
        u ∈ affineSpan K (F : Set P) ∨ ∃ w ∈ S, w ≠ u ∧ w ∉ affineSpan K (F : Set P) ∧
          w ∈ affineSpan K (insert u (F : Set P))}) :
    (finrank K (vectorSpan K (S : Set P)) : ℝ) ≤ k - 2 + 4 * k / δ := by
  classical
  obtain ⟨o, ho⟩ := hS
  have h1 := finrank_vectorSpan_add_one_le (K := K) o S.finite_toSet ⟨o, ho⟩
  have h2 := finrank_span_le_of_ordinaryObstruction (homogenize_ne_zero (K := K) o)
    (homogenize_ne_smul o) S hk hδ fun F hFS hFk hF => by
      refine (h F hFS hFk (affineIndependent_of_linearIndepOn o hF)).trans (Nat.cast_le.2 ?_)
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun u hu => ?_) (Finset.finite_toSet _)
      refine mem_ordinaryObstruction.2 ⟨hu.1, ?_⟩
      simpa only [← span_insert, ← sup_comm (K ∙ homogenize K o _), ← Set.image_insert_eq,
        homogenize_mem_span_iff] using hu.2
  have h3 : (finrank K (vectorSpan K (S : Set P)) : ℝ) + 1 ≤
      finrank K (span K (homogenize K o '' (S : Set P))) := by exact_mod_cast h1
  linarith

/-- **`δ`-SGₖ-configurations** (Theorem 1.14 (2) of arXiv:1211.0330, with explicit constants): let
`S` be a finite set of points of an affine space over a field of characteristic zero, and let `δ >
0`. Suppose that for any `k + 1` affinely independent points of `S` with affine span `L` there are
at least `δ |S|` points `u` of `S` such that `u` is in `L`, or the affine span of `L` and `u`
contains a point of `S` different from `u` and the `k + 1` points. Then the affine dimension of `S`
is at most `5 ^ k - 2 + 4 * 5 ^ k / δ` if `S` is nonempty. -/
theorem finrank_vectorSpan_le_of_elementary [CharZero K] {S : Finset P} (hS : S.Nonempty) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ F ⊆ S, F.card = k + 1 →
      AffineIndependent K ((↑) : F → P) → δ * S.card ≤ Set.ncard {u ∈ (S : Set P) |
        u ∈ affineSpan K (F : Set P) ∨ ∃ w ∈ S, w ≠ u ∧ w ∉ F ∧
          w ∈ affineSpan K (insert u (F : Set P))}) :
    (finrank K (vectorSpan K (S : Set P)) : ℝ) ≤ 5 ^ k - 2 + 4 * 5 ^ k / δ := by
  classical
  obtain ⟨o, ho⟩ := hS
  have h1 := finrank_vectorSpan_add_one_le (K := K) o S.finite_toSet ⟨o, ho⟩
  have h2 := finrank_span_le_of_elementaryObstruction (homogenize_ne_zero (K := K) o)
    (homogenize_ne_smul o) S k hδ fun F hFS hFk hF => by
      refine (h F hFS hFk (affineIndependent_of_linearIndepOn o hF)).trans (Nat.cast_le.2 ?_)
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun u hu => ?_) (Finset.finite_toSet _)
      refine mem_elementaryObstruction.2 ⟨hu.1, ?_⟩
      simpa only [← span_insert, ← sup_comm (K ∙ homogenize K o _), ← Set.image_insert_eq,
        homogenize_mem_span_iff] using hu.2
  have h3 : (finrank K (vectorSpan K (S : Set P)) : ℝ) + 1 ≤
      finrank K (span K (homogenize K o '' (S : Set P))) := by exact_mod_cast h1
  linarith

end Affine

end TopComb.Configuration
