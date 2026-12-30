module

public import TopComb.ShatterHelly.ExBetti
public import TopComb.ShatterHelly.ExHyper
public import TopComb.ShatterHelly.ExDefs
public import Mathlib.Data.Finset.Sum

/-!
# Families of cylinders and hyperplanes

Let `L ℓ`, for `ℓ` in a finite set `Λ`, be pairwise intersecting finite sets of real numbers with
at most `B` elements, such that every real number lies in at most `D` of them. In `ℝ^(k+1)` the
family consists of `2 m` copies of each cylinder `ℝ^k × L ℓ` and of `k m |Λ|` hyperplanes `H_t` in
general position. Its intersections are finite unions of parallel affine subspaces, with
`b_0 ≤ B` and no homology in positive degrees. Any two cylinders and any `k` hyperplanes meet,
and no point lies in more than `k + 1 + 2 m D` members. So the fractional Helly property with
constant `c` gives an inequality between `c`, binomial coefficients and `D`.

## Main results

* `TopComb.ShatterHelly.lowBettiLE_exFin`: the bound for the Betti numbers of the intersections.
* `TopComb.ShatterHelly.card_le_of_inter_exFin`: the bound for the intersecting subfamilies.
* `TopComb.ShatterHelly.le_intersectingCount_exFin`: the lower bound for the number of intersecting
  `(k + 2)`-element subfamilies.
* `TopComb.ShatterHelly.le_of_hasFractionalHellyConst`: the resulting inequality for the constant
  `c`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.ShatterHelly

variable (k m : ℕ) {Λ : Type} [Fintype Λ] (L : Λ → Finset ℝ)

/-- The indices: `2 m` copies of every `ℓ ∈ Λ`, and `k m |Λ|` hyperplanes. -/
abbrev ExIndex (Λ : Type) [Fintype Λ] : Type := (Fin (2 * m) × Λ) ⊕ Fin (k * m * Fintype.card Λ)

/-- The family of cylinders `ℝ^k × L ℓ` and hyperplanes `H_t`, `t = 0, 1, 2, …`. -/
def exFamily : ExIndex k m Λ → Set (EuclideanSpace ℝ (Fin (k + 1)))
  | .inl p => cyl k (L p.2)
  | .inr i => hyp k ((i : ℕ) : ℝ)

/-- The family, indexed by `Fin n`. -/
def exFin : Fin (Fintype.card (ExIndex k m Λ)) → Set (EuclideanSpace ℝ (Fin (k + 1))) :=
  exFamily k m L ∘ (Fintype.equivFin _).symm

theorem card_exIndex :
    Fintype.card (ExIndex k m Λ) = (k + 2) * m * Fintype.card Λ := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

variable {k m L}

theorem mem_inter_exFin {S : Finset (Fin (Fintype.card (ExIndex k m Λ)))}
    {x : EuclideanSpace ℝ (Fin (k + 1))} :
    x ∈ inter (exFin k m L) S ↔
      ∀ j ∈ S.map (Fintype.equivFin (ExIndex k m Λ)).symm.toEmbedding, x ∈ exFamily k m L j := by
  rw [mem_inter]
  constructor
  · intro h j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hj
    exact h i hi
  · intro h i hi
    exact h _ (mem_map_of_mem _ hi)

open Classical in
/-- **No point lies in many members.** A point lies in at most `k + 1 + 2 m D` members. -/
theorem card_filter_exFamily_le {D : ℕ} (hD : ∀ v : ℝ, (univ.filter fun l => v ∈ L l).card ≤ D)
    (x : EuclideanSpace ℝ (Fin (k + 1))) :
    (univ.filter fun j => x ∈ exFamily k m L j).card ≤ k + 1 + 2 * m * D := by
  classical
  set A1 : Finset (Fin (2 * m) × Λ) := univ ×ˢ (univ.filter fun l => lastCoord k x ∈ L l)
  set A2 : Finset (Fin (k * m * Fintype.card Λ)) :=
    univ.filter fun i => x ∈ hyp k ((i : ℕ) : ℝ)
  have hsub : (univ.filter fun j => x ∈ exFamily k m L j) ⊆ A1.disjSum A2 := by
    intro j hj
    rw [mem_filter] at hj
    rcases j with ⟨a, l⟩ | i
    · rw [inl_mem_disjSum]
      exact mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, by
        simpa [exFamily, cyl, lastCoord] using hj.2⟩⟩
    · rw [inr_mem_disjSum]
      exact mem_filter.2 ⟨mem_univ _, by simpa [exFamily] using hj.2⟩
  have h1 : A1.card ≤ 2 * m * D := by
    rw [card_product, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (hD _)
  have h2 : A2.card ≤ k + 1 := by
    have hinj : Set.InjOn (fun i : Fin (k * m * Fintype.card Λ) => ((i : ℕ) : ℝ)) A2 :=
      fun i _ j _ h => by
        have h' : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := h
        exact Fin.ext (by exact_mod_cast h')
    rw [← card_image_of_injOn hinj]
    refine card_le_of_mem_hyp (x := x) fun t ht => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
    exact (mem_filter.1 hi).2
  calc _ ≤ (A1.disjSum A2).card := card_le_card hsub
    _ = A1.card + A2.card := card_disjSum _ _
    _ ≤ k + 1 + 2 * m * D := by omega

/-- An intersecting subfamily has at most `k + 1 + 2 m D` members. -/
theorem card_le_of_inter_exFin {D : ℕ} (hD : ∀ v : ℝ, (univ.filter fun l => v ∈ L l).card ≤ D)
    {S : Finset (Fin (Fintype.card (ExIndex k m Λ)))} (hS : (inter (exFin k m L) S).Nonempty) :
    S.card ≤ k + 1 + 2 * m * D := by
  classical
  obtain ⟨x, hx⟩ := hS
  rw [mem_inter_exFin] at hx
  refine le_trans ?_ (card_filter_exFamily_le (m := m) hD x)
  rw [← card_map (Fintype.equivFin (ExIndex k m Λ)).symm.toEmbedding]
  exact card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, hx j hj⟩

/-- **The Betti numbers of the intersections.** Every intersection has finite-dimensional homology,
at most `B` components and no homology in positive degrees. -/
theorem lowBettiLE_exFin (F : Type) [Field F] {B : ℕ} (hB : 1 ≤ B) (hL : ∀ l, (L l).card ≤ B)
    (S : Finset (Fin (Fintype.card (ExIndex k m Λ)))) (q : ℕ) :
    Module.Finite F (fieldHomology F (inter (exFin k m L) S) q) ∧
      bettiInter F (exFin k m L) S q ≤ B := by
  classical
  set T := S.map (Fintype.equivFin (ExIndex k m Λ)).symm.toEmbedding
  have hY : inter (exFin k m L) S = ⋂ j ∈ T, exFamily k m L j := by
    ext x
    rw [mem_inter_exFin, Set.mem_iInter₂]
  have hfib (v : ℝ) : Convex ℝ (inter (exFin k m L) S ∩ lastCoord k ⁻¹' {v}) := by
    have : inter (exFin k m L) S ∩ lastCoord k ⁻¹' {v} =
        (⋂ j ∈ T, (exFamily k m L j ∩ lastCoord k ⁻¹' {v})) ∩ lastCoord k ⁻¹' {v} := by
      rw [hY]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter₂]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun j hj => ⟨h1 j hj, h2⟩, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun j hj => (h1 j hj).1, h2⟩
    rw [this]
    refine Convex.inter (convex_iInter₂ fun j _ => ?_) (convex_lastCoord_preimage v)
    rcases j with p | i
    · exact convex_cyl_inter _ v
    · exact convex_hyp_inter _ v
  by_cases hT : ∃ p : Fin (2 * m) × Λ, Sum.inl p ∈ T
  · obtain ⟨p, hp⟩ := hT
    have hV : ∀ y ∈ inter (exFin k m L) S, lastCoord k y ∈ L p.2 := by
      intro y hy
      rw [hY, Set.mem_iInter₂] at hy
      exact hy _ hp
    obtain ⟨h1, h2⟩ := finite_betti_of_convex_fibres F _ (lastCoord k) continuous_lastCoord
      (L p.2) hV hfib q
    refine ⟨h1, h2.trans ?_⟩
    split_ifs
    · exact hL _
    · exact Nat.zero_le _
  · push Not at hT
    have hconv : Convex ℝ (inter (exFin k m L) S) := by
      rw [hY]
      refine convex_iInter₂ fun j hj => ?_
      rcases j with p | i
      · exact absurd hj (hT p)
      · exact convex_hyp _
    obtain ⟨h1, h2⟩ := finite_betti_of_convex F hconv q
    refine ⟨h1, h2.trans ?_⟩
    split_ifs
    · exact hB
    · exact Nat.zero_le _

/-- The family has finite low-order Betti numbers, at most `B`. -/
theorem lowBettiLE_exFin' (F : Type) [Field F] {B : ℕ} (hB : 1 ≤ B) (hL : ∀ l, (L l).card ≤ B) :
    LowBettiLE F (exFin k m L) (k + 1) B :=
  ⟨fun S _ q _ => (lowBettiLE_exFin F hB hL S q).1,
    fun S _ q _ => (lowBettiLE_exFin F hB hL S q).2⟩

/-- **Many intersecting tuples.** Any two cylinders and any `k` hyperplanes have a common point, so
at least `C(2 m |Λ|, 2) C(k m |Λ|, k)` of the `(k + 2)`-element subfamilies intersect. -/
theorem le_intersectingCount_exFin (hint : ∀ l l', ∃ v, v ∈ L l ∧ v ∈ L l') :
    (2 * m * Fintype.card Λ).choose 2 * (k * m * Fintype.card Λ).choose k ≤
      intersectingCount (exFin k m L) (k + 1) := by
  classical
  let e := Fintype.equivFin (ExIndex k m Λ)
  let f : Finset (Fin (2 * m) × Λ) × Finset (Fin (k * m * Fintype.card Λ)) →
      Finset (Fin (Fintype.card (ExIndex k m Λ))) :=
    fun PH => (PH.1.disjSum PH.2).map e.toEmbedding
  let U := (univ : Finset (Fin (2 * m) × Λ)).powersetCard 2 ×ˢ
    (univ : Finset (Fin (k * m * Fintype.card Λ))).powersetCard k
  have hU : U.card = (2 * m * Fintype.card Λ).choose 2 * (k * m * Fintype.card Λ).choose k := by
    simp [U, card_powersetCard, mul_assoc]
  have hinj : Set.InjOn f U := by
    rintro ⟨P, H⟩ - ⟨P', H'⟩ - h
    have h' : P.disjSum H = P'.disjSum H' := map_injective _ h
    have hP : P = P' := by
      ext p
      rw [← inl_mem_disjSum (t := H), h', inl_mem_disjSum]
    have hH : H = H' := by
      ext i
      rw [← inr_mem_disjSum (s := P), h', inr_mem_disjSum]
    rw [hP, hH]
  rw [← hU, ← card_image_of_injOn hinj, intersectingCount]
  refine card_le_card fun S hS => ?_
  obtain ⟨⟨P, H⟩, hPH, rfl⟩ := mem_image.1 hS
  obtain ⟨hP, hH⟩ := mem_product.1 hPH
  rw [mem_powersetCard] at hP hH
  dsimp only at hP hH
  refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
  · simp [f, card_disjSum, hP.2, hH.2]
    omega
  · obtain ⟨p1, p2, -, hp⟩ := card_eq_two.1 hP.2
    obtain ⟨v, hv1, hv2⟩ := hint p1.2 p2.2
    have hTc : (H.image fun i : Fin (k * m * Fintype.card Λ) => ((i : ℕ) : ℝ)).card = k := by
      rw [card_image_of_injOn (fun i _ j _ h => by
        have h' : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := h
        exact Fin.ext (by exact_mod_cast h')), hH.2]
    obtain ⟨x, hxv, hx⟩ := exists_mem_hyp hTc v
    refine ⟨x, mem_inter_exFin.2 fun j hj => ?_⟩
    simp only [f, map_map, Equiv.toEmbedding, Function.Embedding.trans] at hj
    have hj' : j ∈ P.disjSum H := by
      simpa [e] using hj
    rcases j with p | i
    · rw [inl_mem_disjSum, hp, mem_insert, mem_singleton] at hj'
      simp only [exFamily, cyl, Set.mem_ofPred_eq]
      rcases hj' with rfl | rfl
      · have : lastCoord k x ∈ L p.2 := hxv ▸ hv1
        exact this
      · have : lastCoord k x ∈ L p.2 := hxv ▸ hv2
        exact this
    · rw [inr_mem_disjSum] at hj'
      exact hx _ (mem_image_of_mem _ hj')

/-- **The inequality for the constant.** If the families with `b_q(S) ≤ B` for `|S| + q ≤ k + 1`
in `ℝ^(k+1)` with at least `n₀` members have the fractional Helly property with constant `c`, then
for `n = (k + 2) m |Λ| ≥ n₀` members,
`c C(2 m |Λ|, 2) C(k m |Λ|, k) n ≤ (k + 1 + 2 m D) C(n, k + 2)`. -/
theorem le_of_hasFractionalHellyConst (F : Type) [Field F] {B D n₀ : ℕ} {c : ℝ}
    (hFH : HasFractionalHellyConst (X := EuclideanSpace ℝ (Fin (k + 1)))
      (fun _ A => LowBettiLE F A (k + 1) B) (k + 1) n₀ c)
    (hB : 1 ≤ B) [Nonempty Λ] (hL : ∀ l, (L l).card ≤ B)
    (hint : ∀ l l', ∃ v, v ∈ L l ∧ v ∈ L l')
    (hD : ∀ v : ℝ, (univ.filter fun l => v ∈ L l).card ≤ D) (hm : 1 ≤ m)
    (hn₀ : n₀ ≤ (k + 2) * m * Fintype.card Λ) :
    c * (((2 * m * Fintype.card Λ).choose 2 * (k * m * Fintype.card Λ).choose k : ℕ) : ℝ) *
        ((k + 2) * m * Fintype.card Λ : ℕ) ≤
      ((k + 1 + 2 * m * D : ℕ) : ℝ) * (((k + 2) * m * Fintype.card Λ).choose (k + 2) : ℕ) := by
  classical
  set Q := Fintype.card Λ
  have hQ : 1 ≤ Q := Fintype.card_pos
  set n := Fintype.card (ExIndex k m Λ) with hn
  have hn' : n = (k + 2) * m * Q := card_exIndex k m
  set N := (2 * m * Q).choose 2 * (k * m * Q).choose k
  have hkn : k + 2 ≤ n := by
    rw [hn']
    nlinarith [Nat.mul_le_mul hm hQ]
  have hC : 0 < (n.choose (k + 2) : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hN : 0 < N := by
    refine Nat.mul_pos (Nat.choose_pos ?_) (Nat.choose_pos ?_)
    · nlinarith [Nat.mul_le_mul hm hQ]
    · nlinarith [Nat.mul_le_mul hm hQ]
  have hNf : N ≤ intersectingCount (exFin k m L) (k + 1) := le_intersectingCount_exFin hint
  have hfC : intersectingCount (exFin k m L) (k + 1) ≤ n.choose (k + 2) := by
    rw [intersectingCount, ← card_fin n, ← card_powersetCard]
    refine card_le_card fun S hS => ?_
    rw [mem_powersetCard]
    exact ⟨subset_univ _, (mem_filter.1 hS).2.1⟩
  set α : ℝ := N / n.choose (k + 2)
  have hα0 : 0 < α := div_pos (by exact_mod_cast hN) hC
  have hα1 : α ≤ 1 := (div_le_one hC).2 (by exact_mod_cast hNf.trans hfC)
  have hαN : α * n.choose (k + 2) = N := div_mul_cancel₀ _ hC.ne'
  obtain ⟨S, hS, hcS⟩ := hFH n (exFin k m L) (lowBettiLE_exFin' F hB hL) (by omega)
    (by omega) α hα0 hα1 (by rw [hαN]; exact_mod_cast hNf)
  have hSc : (S.card : ℝ) ≤ ((k + 1 + 2 * m * D : ℕ) : ℝ) := by
    exact_mod_cast card_le_of_inter_exFin hD hS
  rw [← hn']
  calc c * (N : ℝ) * n = (c * α * n) * n.choose (k + 2) := by rw [← hαN]; ring
    _ ≤ ((k + 1 + 2 * m * D : ℕ) : ℝ) * n.choose (k + 2) :=
      mul_le_mul_of_nonneg_right (hcS.trans hSc) hC.le

end TopComb.ShatterHelly
