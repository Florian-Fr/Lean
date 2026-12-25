module

public import TopComb.Configuration.SylvesterGallai
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Sets of points with few third points on their lines

Let `A` be a finite set of points of an affine space over a field of characteristic zero, and choose
on each line through two points of `A` a further point. If the number of chosen points is at most
`M |A|`, the affine dimension of `A` is less than `26 (M + 1) ^ 2`. If the points at infinity are
chosen, this is a statement on the number of directions determined by `A`.

## Main results

* `finrank_span_le_of_triples`: the statement for vectors, no two of which are proportional.
* `finrank_vectorSpan_lt_of_collinear`: the variation on Freiman's lemma of Dvir, Saraf and
  Wigderson.
* `finrank_vectorSpan_lt_of_directions`: sets with at most `M |A|` directions.

## References

* Z. Dvir, S. Saraf, A. Wigderson, *Improved rank bounds for design matrices and a new proof of
  Kelly's theorem*, Forum of Mathematics, Sigma 2 (2014), e4, arXiv:1211.0330.
-/

@[expose] public section

open Finset Module

namespace TopComb.Configuration

variable {K E P κ : Type*} [Field K] [AddCommGroup E] [Module K E] [AddTorsor E P]

/-- Let every two indices of `A` form a dependent triple with an index of `B`. If `A'` is a subset
of `A`, the dimension of the span grows by at most `|B| / |A'|` from `A'` to `A`. -/
theorem exists_finrank_span_le_add {x : κ → E} (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j)
    {A B A' : Finset κ} (hA' : A' ⊆ A)
    (hB : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃ l ∈ B, IsTriple K x i j l) :
    ∃ t : ℕ, t * A'.card ≤ B.card ∧ finrank K (Submodule.span K (x '' A)) ≤
      finrank K (Submodule.span K (x '' A')) + t := by
  classical
  set W := Submodule.span K (x '' A') with hW
  let v : κ → E ⧸ W := fun i => W.mkQ (x i)
  obtain ⟨T, hTA, -, hspan, hT⟩ := exists_linearIndepOn_extension (K := K) (v := v)
    (linearIndepOn_empty K v) (Set.empty_subset (A : Set κ))
  have hTfin : T.Finite := A.finite_toSet.subset hTA
  have hv : ∀ i ∈ A', v i = 0 := fun i hi =>
    (Submodule.Quotient.mk_eq_zero W).2 (Submodule.subset_span ⟨i, hi, rfl⟩)
  have hvT : ∀ i ∈ T, v i ≠ 0 := fun i hi => hT.ne_zero hi
  have hTA' : ∀ i ∈ T, ∀ j ∈ A', i ≠ j := fun i hi j hj h => hvT i hi (h ▸ hv j hj)
  choose! g hgB hg using hB
  refine ⟨hTfin.toFinset.card, ?_, ?_⟩
  · rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun p => g p.1 p.2) (fun p hp => ?_) ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      have h1' := hTfin.mem_toFinset.1 h1
      exact hgB _ (hTA h1') _ (hA' h2) (hTA' _ h1' _ h2)
    · rintro ⟨t, a⟩ hp ⟨s, b⟩ hq hpq
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      obtain ⟨h3, h4⟩ := Finset.mem_product.1 hq
      have h1' := hTfin.mem_toFinset.1 h1
      have h3' := hTfin.mem_toFinset.1 h3
      dsimp only at hpq h1' h2 h3' h4
      have hta := hg t (hTA h1') a (hA' h2) (hTA' _ h1' _ h2)
      have hsb := hg s (hTA h3') b (hA' h4) (hTA' _ h3' _ h4)
      rw [← hpq] at hsb
      obtain ⟨c, d, hc, -, hcd⟩ := hta.exists_coeff hx
      obtain ⟨c', d', hc', -, hcd'⟩ := hsb.exists_coeff hx
      have h5 : c • v t = c' • v s := by
        have h6 := congrArg W.mkQ (hcd.trans hcd'.symm)
        rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul] at h6
        change c • v t + d • v a = c' • v s + d' • v b at h6
        rwa [hv a h2, hv b h4, smul_zero, smul_zero, add_zero, add_zero] at h6
      have h7 : (⟨t, h1'⟩ : T) = ⟨s, h3'⟩ :=
        LinearIndependent.eq_of_smul_apply_eq_smul_apply hT c c' ⟨t, h1'⟩ ⟨s, h3'⟩ hc h5
      obtain rfl : t = s := congrArg Subtype.val h7
      refine Prod.ext rfl ?_
      by_contra hab
      dsimp only at hab
      have h8 : x b ∈ Submodule.span K {x t, x a} := by
        rw [← hta.span_eq hx, hsb.span_eq hx]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      obtain ⟨α, β, h9⟩ := Submodule.mem_span_pair.1 h8
      have h10 := congrArg W.mkQ h9
      rw [map_add, map_smul, map_smul] at h10
      change α • v t + β • v a = v b at h10
      rw [hv a h2, hv b h4, smul_zero, add_zero] at h10
      rcases smul_eq_zero.1 h10 with h11 | h11
      · rw [h11, zero_smul, zero_add] at h9
        exact hx b a (Ne.symm hab) β h9.symm
      · exact hvT t h1' h11
  · have hle : Submodule.span K (x '' A) ≤ W ⊔ Submodule.span K (x '' T) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have h1 := hspan ⟨i, hi, rfl⟩
      have h2 : Submodule.span K (v '' T) = (Submodule.span K (x '' T)).map W.mkQ := by
        rw [Submodule.map_span, Set.image_image]
      rw [SetLike.mem_coe, h2, ← Submodule.mem_comap, Submodule.comap_map_mkQ] at h1
      exact h1
    have hf1 : FiniteDimensional K W :=
      FiniteDimensional.span_of_finite K (A'.finite_toSet.image _)
    have hf2 : FiniteDimensional K (Submodule.span K (x '' T)) :=
      FiniteDimensional.span_of_finite K (hTfin.image _)
    refine (Submodule.finrank_mono hle).trans
      ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add_left ?_ _))
    have h3 : x '' T = ((hTfin.toFinset.image x : Finset E) : Set E) := by simp
    rw [h3]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le

/-- **Few third vectors in the planes of pairs** (the linear form of Theorem 1.16 of
arXiv:1211.0330): let `x` be a family of vectors over a field of characteristic zero, no two of them
proportional, and let `A` and `B` be finite sets of indices such that every two indices of `A` form
a dependent triple with an index of `B`. If `|B| ≤ M |A|`, the vectors with index in `A` span a
space of dimension at most `26 (M + 1) ^ 2`. -/
theorem finrank_span_le_of_triples [CharZero K] {x : κ → E}
    (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j) {A B : Finset κ} {M : ℝ} (hM : 0 ≤ M)
    (hcard : (B.card : ℝ) ≤ M * A.card)
    (hB : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃ l ∈ B, IsTriple K x i j l) :
    (finrank K (Submodule.span K (x '' A)) : ℝ) ≤ 26 * (M + 1) ^ 2 := by
  classical
  have hdimA : finrank K (Submodule.span K (x '' A)) ≤ A.card := by
    rw [← Finset.coe_image]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  rcases le_or_gt (A.card : ℝ) (26 * (M + 1) ^ 2) with hsmall | hbig
  · exact (Nat.cast_le.2 hdimA).trans hsmall
  set n : ℝ := (A.card : ℝ) with hn
  have hM1 : 1 ≤ M + 1 := by linarith
  have hn26 : 26 < n := lt_of_le_of_lt (by nlinarith) hbig
  let T := A ∪ B
  have hTcard : (T.card : ℝ) ≤ (M + 1) * n := by
    have := Finset.card_union_le A B
    have h1 : (T.card : ℝ) ≤ A.card + B.card := by exact_mod_cast this
    linarith
  have hy : 0 < (n - 1) / (6 * (M + 1)) := div_pos (by linarith) (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, ⌈(n - 1) / (6 * (M + 1))⌉₊ = r + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Nat.ceil_pos.2 hy)).symm⟩
  have hr1 : (r : ℝ) < (n - 1) / (6 * (M + 1)) := Nat.lt_ceil.1 (by omega)
  have hr2 : (n - 1) / (6 * (M + 1)) ≤ r + 1 := by
    have := Nat.le_ceil ((n - 1) / (6 * (M + 1)))
    rw [hr] at this
    exact_mod_cast this
  rw [lt_div_iff₀ (by linarith)] at hr1
  rw [div_le_iff₀ (by linarith)] at hr2
  obtain ⟨T', hT'T, hT', hdel⟩ := exists_subset_forall_le_card hx r (A.offDiag : Set (κ × κ)) T
  have h1 : A.offDiag.card ≤ Set.ncard {p ∈ (A.offDiag : Set (κ × κ)) | p.1 ∈ T ∧
      p.2 ∈ specialIn K x T p.1} := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun p hp => ⟨hp, ?_⟩)
      (A.offDiag.finite_toSet.subset fun p hp => hp.1)
    obtain ⟨h2, h3, h4⟩ := Finset.mem_offDiag.1 hp
    obtain ⟨l, hl, h5⟩ := hB _ h2 _ h3 h4
    exact ⟨Finset.mem_union_left _ h2, mem_specialIn.2 ⟨Finset.mem_union_left _ h3, l,
      Finset.mem_union_right _ hl, h5⟩⟩
  let A' := A ∩ T'
  have h2 : Set.ncard {p ∈ (A.offDiag : Set (κ × κ)) | p.1 ∈ T' ∧
      p.2 ∈ specialIn K x T' p.1} ≤ A'.card * A'.card := by
    rw [← Finset.card_product, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun p hp => ?_) (Finset.finite_toSet _)
    obtain ⟨h2, h3, -⟩ := Finset.mem_offDiag.1 hp.1
    exact Finset.mem_product.2 ⟨Finset.mem_inter.2 ⟨h2, hp.2.1⟩,
      Finset.mem_inter.2 ⟨h3, (mem_specialIn.1 hp.2.2).1⟩⟩
  have h3 : n * n - n ≤ A'.card * A'.card + 3 * r * T.card := by
    have h4 := h1.trans (hdel.trans (Nat.add_le_add_right h2 _))
    rw [Finset.offDiag_card, Nat.sub_le_iff_le_add] at h4
    have h5 : n * n ≤ A'.card * A'.card + 3 * r * T.card + n := by
      rw [hn]
      exact_mod_cast h4
    linarith
  have h4 : 3 * (r : ℝ) * T.card ≤ n * (n - 1) / 2 := by
    calc 3 * (r : ℝ) * T.card ≤ 3 * r * ((M + 1) * n) :=
          mul_le_mul_of_nonneg_left hTcard (by positivity)
      _ = r * (6 * (M + 1)) * n / 2 := by ring
      _ ≤ (n - 1) * n / 2 := by
          have := mul_le_mul_of_nonneg_right hr1.le (by linarith : 0 ≤ n)
          linarith
      _ = _ := by ring
  have h5 : n / 2 ≤ A'.card := by
    refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨t, ht, hdim⟩ := exists_finrank_span_le_add hx (A' := A') Finset.inter_subset_left hB
  -- the dimension of `A'`
  have h6 := finrank_span_image_mul_le hx T' hT'
  have hf : FiniteDimensional K (Submodule.span K (x '' T')) :=
    FiniteDimensional.span_of_finite K (T'.finite_toSet.image _)
  have h7 : finrank K (Submodule.span K (x '' A')) ≤ finrank K (Submodule.span K (x '' T')) :=
    Submodule.finrank_mono (Submodule.span_mono (Set.image_mono
      (Finset.coe_subset.2 Finset.inter_subset_right)))
  set f : ℝ := (finrank K (Submodule.span K (x '' T')) : ℝ) with hfdef
  have hf0 : 0 ≤ f := Nat.cast_nonneg _
  have h8 : ((r : ℝ) + 1 + 4) * f ≤ 4 * ((M + 1) * n) := by
    have h9 : ((r : ℝ) + 1 + 4) * f ≤ 4 * T'.card := by
      rw [hfdef]
      exact_mod_cast h6
    have h10 : (T'.card : ℝ) ≤ T.card := Nat.cast_le.2 (Finset.card_le_card hT'T)
    linarith
  have h9 : n * f ≤ n * (24 * (M + 1) ^ 2) := by
    have h10 : (n - 1 + 4 * (6 * (M + 1))) * f ≤ 4 * ((M + 1) * n) * (6 * (M + 1)) := by
      calc (n - 1 + 4 * (6 * (M + 1))) * f ≤ ((r + 1) * (6 * (M + 1)) + 4 * (6 * (M + 1))) * f :=
            mul_le_mul_of_nonneg_right (by linarith) hf0
        _ = (r + 1 + 4) * f * (6 * (M + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h8 (by linarith)
    have h11 : n * f ≤ (n - 1 + 4 * (6 * (M + 1))) * f :=
      mul_le_mul_of_nonneg_right (by linarith) hf0
    linarith
  have h10 : f ≤ 24 * (M + 1) ^ 2 := le_of_mul_le_mul_left h9 (by linarith)
  have h11 : (t : ℝ) ≤ 2 * M := by
    have h12 : (t : ℝ) * A'.card ≤ B.card := by exact_mod_cast ht
    have h13 : (t : ℝ) * (n / 2) ≤ M * n :=
      (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)).trans (h12.trans hcard)
    have h14 : n * (t : ℝ) ≤ n * (2 * M) := by linarith
    exact le_of_mul_le_mul_left h14 (by linarith)
  have h12 : (finrank K (Submodule.span K (x '' A)) : ℝ) ≤ f + t := by
    rw [hfdef]
    exact_mod_cast hdim.trans (Nat.add_le_add_right h7 t)
  nlinarith

section Affine

variable (K) in
/-- Vectors for the points of the projective completion of an affine space: `(1, p - o)` for a point
`p`, and `(0, d)` for a representative `d` of a direction. -/
noncomputable def completionVector (o : P) : P ⊕ Projectivization K E → K × E
  | Sum.inl p => homogenize K o p
  | Sum.inr d => (0, d.rep)

theorem completionVector_ne_smul (o : P) (i j : P ⊕ Projectivization K E) (hij : i ≠ j) (c : K) :
    completionVector K o i ≠ c • completionVector K o j := by
  rcases i with p | d <;> rcases j with q | e
  · exact homogenize_ne_smul o p q (fun h => hij (congrArg _ h)) c
  · intro h
    simpa [completionVector, homogenize] using congrArg Prod.fst h
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [completionVector, homogenize, Prod.smul_mk, smul_eq_mul, mul_one] at h1 h2
    rw [← h1, zero_smul] at h2
    exact d.rep_ne_zero h2
  · intro h
    have h2 := congrArg Prod.snd h
    simp only [completionVector, Prod.smul_mk] at h2
    refine hij (congrArg _ ?_)
    rw [← d.mk_rep, ← e.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' K _ _ d.rep_ne_zero e.rep_ne_zero).2 ⟨c, h2.symm⟩

/-- **A variation on Freiman's lemma, with points at infinity** (Theorem 1.16 and Corollary 6.3 of
arXiv:1211.0330): let `A` and `B` be finite sets of points and let `D` be a finite set of directions
such that each line through two points of `A` contains a third point in `B` or has its direction in
`D`. If `|B| + |D| ≤ M |A|`, the affine dimension of `A` is less than `26 (M + 1) ^ 2`. -/
theorem finrank_vectorSpan_lt_of_collinear_or_direction [CharZero K] {A B : Finset P}
    {D : Finset (Projectivization K E)} {M : ℝ} (hM : 0 ≤ M)
    (hcard : (B.card : ℝ) + D.card ≤ M * A.card)
    (hB : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → (∃ r ∈ B, r ≠ p ∧ r ≠ q ∧ Collinear K {p, q, r}) ∨
      ∃ d ∈ D, q -ᵥ p ∈ d.submodule) :
    (finrank K (vectorSpan K (A : Set P)) : ℝ) < 26 * (M + 1) ^ 2 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · rw [Finset.coe_empty, vectorSpan_empty, finrank_bot, Nat.cast_zero]
    have : 0 < M + 1 := by linarith
    positivity
  have h1 := finrank_vectorSpan_add_one_le (K := K) o A.finite_toSet ⟨o, ho⟩
  have h2 := finrank_span_le_of_triples (completionVector_ne_smul (K := K) o)
    (A := A.map Function.Embedding.inl)
    (B := B.map Function.Embedding.inl ∪ D.map Function.Embedding.inr) hM (by
      rw [Finset.card_map]
      refine le_trans ?_ hcard
      have := Finset.card_union_le (B.map (Function.Embedding.inl (β := Projectivization K E)))
        (D.map (Function.Embedding.inr (α := P)))
      rw [Finset.card_map, Finset.card_map] at this
      exact_mod_cast this) (by
    intro i hi j hj hij
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hj
    have hpq : p ≠ q := fun h => hij (by rw [h])
    rcases hB p hp q hq hpq with ⟨r, hr, hrp, hrq, h⟩ | ⟨d, hd, h⟩
    · refine ⟨Sum.inl r, Finset.mem_union_left _ (Finset.mem_map.2 ⟨r, hr, rfl⟩), hij,
        fun h' => hrp (Sum.inl_injective h'), fun h' => hrq (Sum.inl_injective h'), ?_⟩
      exact (isTriple_homogenize o hpq hrp hrq h).2.2.2
    · refine ⟨Sum.inr d, Finset.mem_union_right _ (Finset.mem_map.2 ⟨d, hd, rfl⟩), hij,
        Sum.inr_ne_inl, Sum.inr_ne_inl, ?_⟩
      rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at h
      obtain ⟨c, hc⟩ := h
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        exact hpq (vsub_eq_zero_iff_eq.1 hc.symm).symm
      refine Submodule.mem_span_pair.2 ⟨-c⁻¹, c⁻¹, ?_⟩
      simp only [completionVector, homogenize, Function.Embedding.inl_apply, Prod.smul_mk,
        smul_eq_mul, mul_one, Prod.mk_add_mk, neg_add_cancel]
      refine Prod.ext rfl ?_
      dsimp only
      rw [neg_smul, neg_add_eq_sub, ← smul_sub, vsub_sub_vsub_cancel_right, ← hc, smul_smul,
        inv_mul_cancel₀ hc0, one_smul])
  have h3 : completionVector K o '' (A.map (Function.Embedding.inl (β := Projectivization K E)) :
      Set (P ⊕ Projectivization K E)) = homogenize K o '' A := by
    rw [Finset.coe_map, Set.image_image]
    rfl
  rw [h3] at h2
  have h4 : (finrank K (vectorSpan K (A : Set P)) : ℝ) + 1 ≤
      finrank K (Submodule.span K (homogenize K o '' (A : Set P))) := by exact_mod_cast h1
  linarith

/-- **A variation on Freiman's lemma** (Theorem 1.16 of arXiv:1211.0330, with explicit constants):
let `f p q` be a point of the line through `p` and `q` different from `p` and `q`, for any two
points `p ≠ q` of a finite set `A` of points of an affine space over a field of characteristic zero.
If `f` takes at most `M |A|` values, the affine dimension of `A` is less than `26 (M + 1) ^ 2`. -/
theorem finrank_vectorSpan_lt_of_collinear [CharZero K] {A B : Finset P} {M : ℝ} (hM : 0 ≤ M)
    (f : P → P → P) (hf : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → f p q ∈ B ∧ f p q ≠ p ∧ f p q ≠ q ∧
      Collinear K {p, q, f p q}) (hcard : (B.card : ℝ) ≤ M * A.card) :
    (finrank K (vectorSpan K (A : Set P)) : ℝ) < 26 * (M + 1) ^ 2 :=
  finrank_vectorSpan_lt_of_collinear_or_direction (B := B) (D := ∅) hM (by simpa using hcard)
    fun p hp q hq hpq => Or.inl ⟨f p q, hf p hp q hq hpq⟩

/-- **Sets with few directions** (Corollary 6.3 of arXiv:1211.0330, with explicit constants): a
finite set `A` of points of an affine space over a field of characteristic zero that determines at
most `M |A|` directions has affine dimension less than `26 (M + 1) ^ 2`. -/
theorem finrank_vectorSpan_lt_of_directions [CharZero K] {A : Finset P}
    {D : Finset (Projectivization K E)} {M : ℝ} (hM : 0 ≤ M)
    (hD : ∀ p ∈ A, ∀ q ∈ A, ∀ h : p ≠ q, Projectivization.mk K (q -ᵥ p) (vsub_ne_zero.2 h.symm) ∈ D)
    (hcard : (D.card : ℝ) ≤ M * A.card) :
    (finrank K (vectorSpan K (A : Set P)) : ℝ) < 26 * (M + 1) ^ 2 :=
  finrank_vectorSpan_lt_of_collinear_or_direction (B := ∅) (D := D) hM (by simpa using hcard)
    fun p hp q hq hpq => Or.inr ⟨_, hD p hp q hq hpq, by
      rw [Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self _⟩

end Affine

end TopComb.Configuration
