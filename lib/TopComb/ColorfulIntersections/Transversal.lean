module

public import TopComb.ColorfulIntersections.Main
public import Mathlib.Analysis.Convex.Join
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Flat transversals of families with the colorful intersection property

* `exists_mem_convexHull_image_of_mem_convexHull_iUnion`: a point of the convex hull of a finite
  union of nonempty convex sets is in the convex hull of points, one from each set.
* `HasTverbergPartition.exists_transversal`: a finite family of `n` nonempty convex sets with a
  Tverberg partition into `k` parts has a flat of dimension at most `n - k` that meets all its
  members.
* `ColorfulIntersectionProperty.exists_transversal`: let `k` be a prime power and
  `d (k - 1) < (r + 1) m`. If `m` families of `k + r` convex sets in `ℝ^d` have the colorful
  intersection property, the members of one of the families have a common transversal flat of
  dimension `r` (Corollary 1.5 of arXiv:2403.14909, M. G. Dobbins, A. F. Holmsen, D. Lee,
  *Colorful intersections and Tverberg partitions*).
-/

@[expose] public section

open Function Set Module

namespace TopComb.ColorfulIntersections

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A point of the convex hull of a finite union of nonempty convex sets is in the convex hull of
points, one from each set. -/
theorem exists_mem_convexHull_image_of_mem_convexHull_iUnion {C : ι → Set E}
    (hconv : ∀ v, Convex ℝ (C v)) (hne : ∀ v, (C v).Nonempty) {s : Finset ι} {y : E}
    (hy : y ∈ convexHull ℝ (⋃ v ∈ s, C v)) :
    ∃ x : ι → E, (∀ v, x v ∈ C v) ∧ y ∈ convexHull ℝ (x '' s) := by
  classical
  choose c hc using hne
  induction s using Finset.induction_on generalizing y with
  | empty => simp at hy
  | insert v s hv ih =>
    rw [Finset.set_biUnion_insert] at hy
    rcases s.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty,
        (hconv v).convexHull_eq] at hy
      refine ⟨update c v y, fun w => ?_, ?_⟩
      · by_cases h : w = v
        · subst h
          rwa [update_self]
        · rw [update_of_ne h]
          exact hc w
      · simp
    · rw [convexHull_union ⟨c v, hc v⟩ ⟨c w, mem_iUnion₂.2 ⟨w, hw, hc w⟩⟩,
        (hconv v).convexHull_eq, mem_convexJoin] at hy
      obtain ⟨a, ha, b, hb, hab⟩ := hy
      obtain ⟨x, hx, hbx⟩ := ih hb
      have himage : update x v a '' (s : Set ι) = x '' s :=
        image_congr fun u hu => update_of_ne (ne_of_mem_of_not_mem (Finset.mem_coe.1 hu) hv) _ _
      refine ⟨update x v a, fun u => ?_, ?_⟩
      · by_cases h : u = v
        · subst h
          rwa [update_self]
        · rw [update_of_ne h]
          exact hx u
      · rw [Finset.coe_insert, image_insert_eq, update_self, himage]
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (mem_insert _ _))
          (convexHull_mono (subset_insert _ _) hbx) hab

/-- The dimension of the sum of finitely many subspaces is at most the sum of the dimensions. -/
theorem finrank_iSup_le_sum [FiniteDimensional ℝ E] {κ : Type*} [Fintype κ]
    (V : κ → Submodule ℝ E) : finrank ℝ ↥(⨆ j, V j) ≤ ∑ j, finrank ℝ (V j) := by
  classical
  have h (s : Finset κ) : finrank ℝ ↥(⨆ j ∈ s, V j) ≤ ∑ j ∈ s, finrank ℝ (V j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.iSup_insert, Finset.sum_insert hj]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)
  have h1 := h Finset.univ
  rwa [show ⨆ j ∈ Finset.univ, V j = ⨆ j, V j by simp] at h1

/-- A subspace of dimension at most `r ≤ dim E` is contained in one of dimension `r`. -/
theorem exists_le_finrank_eq [FiniteDimensional ℝ E] (V : Submodule ℝ E) {r : ℕ}
    (hV : finrank ℝ V ≤ r) (hr : r ≤ finrank ℝ E) :
    ∃ W : Submodule ℝ E, V ≤ W ∧ finrank ℝ W = r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hV
  clear hV
  induction s generalizing V with
  | zero => exact ⟨V, le_rfl, rfl⟩
  | succ s ih =>
    obtain ⟨x, hx⟩ := V.exists_of_finrank_lt (by omega)
    have hxV : x ∉ V := fun h => hx 1 one_ne_zero (by rwa [one_smul])
    have h1 : finrank ℝ ↥(V ⊔ Submodule.span ℝ {x}) = finrank ℝ V + 1 := by
      refine le_antisymm ?_ (Submodule.finrank_lt_finrank_of_lt (left_lt_sup.2 fun h => hxV
        (h (Submodule.mem_span_singleton_self x))))
      rw [← finrank_span_singleton (K := ℝ) (v := x) fun h => hxV (h ▸ V.zero_mem)]
      exact Submodule.finrank_add_le_finrank_add_finrank _ _
    obtain ⟨W, hW, hWr⟩ := ih (V ⊔ Submodule.span ℝ {x}) (by omega)
    exact ⟨W, le_sup_left.trans hW, by omega⟩

/-- A finite family of `n` nonempty convex sets that has a Tverberg partition into `k` parts has a
flat of dimension at most `n - k` that meets all its members. -/
theorem HasTverbergPartition.exists_transversal [FiniteDimensional ℝ E] [Fintype ι]
    {C : ι → Set E} {k r : ℕ} (h : HasTverbergPartition C k) (hconv : ∀ v, Convex ℝ (C v))
    (hne : ∀ v, (C v).Nonempty) (hcard : Fintype.card ι = k + r) :
    ∃ A : AffineSubspace ℝ E, finrank ℝ A.direction ≤ r ∧ ∀ v, ((A : Set E) ∩ C v).Nonempty := by
  classical
  obtain ⟨φ, hφ, y, hy⟩ := h
  let s (j : Fin k) : Finset ι := {v | φ v = j}
  have h (j : Fin k) : ∃ x : ι → E, (∀ v, x v ∈ C v) ∧ y ∈ convexHull ℝ (x '' s j) :=
    exists_mem_convexHull_image_of_mem_convexHull_iUnion hconv hne (by
      simpa [s] using mem_iInter.1 hy j)
  choose x hxC hxy using h
  let V (j : Fin k) : Submodule ℝ E := vectorSpan ℝ (x j '' s j)
  refine ⟨AffineSubspace.mk' y (⨆ j, V j), ?_, fun v => ⟨x (φ v) v, ?_, hxC _ v⟩⟩
  · rw [AffineSubspace.direction_mk']
    refine (finrank_iSup_le_sum V).trans ?_
    have hs (j : Fin k) : finrank ℝ (V j) + 1 ≤ (s j).card := by
      obtain ⟨v, hv⟩ := hφ j
      have hpos : 0 < (s j).card := Finset.card_pos.2 ⟨v, by simpa [s] using hv⟩
      have h := finrank_vectorSpan_image_finset_le ℝ (x j) (s j) (n := (s j).card - 1) (by omega)
      rw [Finset.coe_image] at h
      change finrank ℝ (V j) ≤ _ at h
      omega
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hs j
    have h2 : ∑ j, (s j).card = Fintype.card ι :=
      (Finset.card_eq_sum_card_fiberwise fun v _ => Finset.mem_coe.2 (Finset.mem_univ (φ v))).symm
    rw [Finset.sum_add_distrib, h2, hcard] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  · rw [SetLike.mem_coe, AffineSubspace.mem_mk']
    refine Submodule.mem_iSup_of_mem (φ v) ?_
    change _ ∈ vectorSpan ℝ (x (φ v) '' s (φ v))
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ _ (mem_image_of_mem _ (by simp [s])))
      (convexHull_subset_affineSpan _ (hxy (φ v)))

variable [FiniteDimensional ℝ E] {k m r : ℕ} {C : Fin m → Fin (k + r) → Set E}

/-- Let `k` be a prime power and `d (k - 1) < (r + 1) m`. If `m` families of `k + r` convex sets in
a real vector space of dimension `d` have the colorful intersection property, there is a flat of
dimension at most `r` that meets all members of one of the families (Corollary 1.5 of
arXiv:2403.14909). -/
theorem ColorfulIntersectionProperty.exists_transversal_le
    (hC : ColorfulIntersectionProperty C) (hk : IsPrimePow k)
    (hconv : ∀ i v, Convex ℝ (C i v)) (hd : finrank ℝ E * (k - 1) < (r + 1) * m) :
    ∃ i, ∃ A : AffineSubspace ℝ E, finrank ℝ A.direction ≤ r ∧
      ∀ v, ((A : Set E) ∩ C i v).Nonempty := by
  obtain ⟨i, hi⟩ := hC.exists_hasTverbergPartition hk (by
    obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by have := hk.pos; omega⟩
    rw [Nat.add_sub_cancel] at hd ⊢
    linarith)
  exact ⟨i, hi.exists_transversal (hconv i) (hC.nonempty i) (by simp)⟩

/-- **Flat transversals from colorful intersections** (Corollary 1.5 of arXiv:2403.14909). Let `k`
be a prime power, `r ≤ d` and `d (k - 1) < (r + 1) m`, that is `d < (r + 1) m / (k - 1)`. If `m`
families of `k + r` convex sets in a real vector space of dimension `d` have the colorful
intersection property, there is a flat of dimension `r` that meets all members of one of the
families. -/
theorem ColorfulIntersectionProperty.exists_transversal
    (hC : ColorfulIntersectionProperty C) (hk : IsPrimePow k)
    (hconv : ∀ i v, Convex ℝ (C i v)) (hr : r ≤ finrank ℝ E)
    (hd : finrank ℝ E * (k - 1) < (r + 1) * m) :
    ∃ i, ∃ A : AffineSubspace ℝ E, finrank ℝ A.direction = r ∧
      ∀ v, ((A : Set E) ∩ C i v).Nonempty := by
  obtain ⟨i, A, hA, hAC⟩ := hC.exists_transversal_le hk hconv hd
  obtain ⟨y, hyA, -⟩ := hAC ⟨0, Nat.add_pos_left hk.pos r⟩
  obtain ⟨W, hAW, hW⟩ := exists_le_finrank_eq A.direction hA hr
  refine ⟨i, AffineSubspace.mk' y W, by rw [AffineSubspace.direction_mk', hW], fun v => ?_⟩
  obtain ⟨x, hxA, hx⟩ := hAC v
  refine ⟨x, ?_, hx⟩
  rw [SetLike.mem_coe, AffineSubspace.mem_mk']
  exact hAW (AffineSubspace.vsub_mem_direction hxA hyA)

/-- Three red and three blue convex sets in a real vector space of dimension `3`, where every red
set meets every blue set: there is a line that meets all red sets or a line that meets all blue
sets. This is the example in Section 1.3 of arXiv:2403.14909, a case of the theorems of Karasev and
Montejano. -/
theorem exists_line_transversal_of_three (hE : finrank ℝ E = 3) {R B : Fin 3 → Set E}
    (hR : ∀ v, Convex ℝ (R v)) (hB : ∀ v, Convex ℝ (B v)) (h : ∀ v w, (R v ∩ B w).Nonempty) :
    ∃ A : AffineSubspace ℝ E, finrank ℝ A.direction = 1 ∧
      ((∀ v, ((A : Set E) ∩ R v).Nonempty) ∨ ∀ v, ((A : Set E) ∩ B v).Nonempty) := by
  have hC : ColorfulIntersectionProperty (![R, B] : Fin 2 → Fin (2 + 1) → Set E) := fun a => by
    obtain ⟨y, h0, h1⟩ := h (a 0) (a 1)
    exact ⟨y, mem_iInter.2 (Fin.forall_fin_two.2 ⟨h0, h1⟩)⟩
  obtain ⟨i, A, hA, hAC⟩ := hC.exists_transversal Nat.prime_two.isPrimePow
    (Fin.forall_fin_two.2 ⟨hR, hB⟩) (by omega) (by omega)
  refine ⟨A, hA, ?_⟩
  revert hAC
  refine Fin.cases Or.inl (fun i => ?_) i
  obtain rfl := Fin.fin_one_eq_zero i
  exact Or.inr

end TopComb.ColorfulIntersections
