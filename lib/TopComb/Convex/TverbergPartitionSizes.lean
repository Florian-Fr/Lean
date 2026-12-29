module

public import TopComb.Convex.TverbergPartitions
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Tverberg partitions with prescribed sizes of the parts

By Tverberg's theorem every set of `n = (d + 1)(r - 1) + 1` points in `ℝ^d` has a partition into `r`
parts whose convex hulls have a common point. For integers `a_1, …, a_r ≤ d + 1` with sum `n` there
is a set of `n` points such that the parts of every such partition have the sizes `a_1, …, a_r`, and
it has exactly `((r - 1)!)^d` such partitions:

* `TopComb.exists_finset_tverbergPartitions_card_parts`.

The source is M. J. White, *On Tverberg partitions*, Israel J. Math. 219 (2017), arXiv:1508.07262.
The set consists of the points `k e_j`, `1 ≤ k ≤ r - 1`, on the `d` coordinate rays, and of `r`
points `x^i` whose coordinates are `0` or `-i`. In terms of labeled partitions the Tverberg
partitions are described in `TopComb.TverbergSizes.hullsMeet_iff`.
-/

@[expose] public section

open Finset

namespace TopComb

namespace TverbergSizes

variable {d s : ℕ}

/-- The points of the configuration for a map `f` from the coordinates to the `s + 1` labels: the
point `x^i` has the coordinate `0` at `j` if `f j = i` and `-(i + 1)` otherwise; the other points
are the multiples `(k + 1) e_j`, `k < s`, of the unit vectors. -/
noncomputable def point (f : Fin d → Fin (s + 1)) : Fin (s + 1) ⊕ (Fin d × Fin s) → Fin d → ℝ
  | .inl i => fun j => if i = f j then 0 else -(i + 1)
  | .inr (j, k) => Pi.single j (k + 1 : ℝ)

variable (f : Fin d → Fin (s + 1))

theorem point_inl (i : Fin (s + 1)) (j : Fin d) :
    point f (.inl i) j = if i = f j then 0 else -(i + 1 : ℝ) := rfl

theorem point_inr (p : Fin d × Fin s) (j : Fin d) :
    point f (.inr p) j = if j = p.1 then (p.2 + 1 : ℝ) else 0 := by
  simp [point, Pi.single_apply]

/-- For `d ≥ 1` the points are pairwise different. -/
theorem point_injective (hd : 1 ≤ d) : Function.Injective (point f) := by
  have hinl : ∀ i j, point f (.inl i) j ≤ 0 := fun i j => by
    rw [point_inl]; split_ifs
    · exact le_rfl
    · have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      linarith
  have hinr : ∀ p, 0 < point f (.inr p) p.1 := fun p => by
    rw [point_inr, ite_eq_left rfl]; positivity
  rintro (i | p) (i' | q) h
  · have h0 := congrFun h ⟨0, hd⟩
    simp only [point_inl] at h0
    split_ifs at h0 with h1 h2 h2
    · rw [h1, h2]
    · have : (0 : ℝ) ≤ i' := Nat.cast_nonneg _
      linarith
    · have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      linarith
    · have : (i : ℝ) = i' := by linarith
      rw [Fin.ext (Nat.cast_injective this)]
  · exact absurd (hinr q) (not_lt.2 (h ▸ hinl i q.1))
  · exact absurd (hinr p) (not_lt.2 (h ▸ hinl i' p.1))
  · have h1 := hinr p
    rw [h, point_inr] at h1
    split_ifs at h1 with h2
    · have h3 := congrFun h p.1
      rw [point_inr, point_inr, ite_eq_left rfl, ite_eq_left h2] at h3
      have : (p.2 : ℝ) = q.2 := by linarith
      rw [Prod.ext h2 (Fin.ext (Nat.cast_injective this))]
    · exact absurd h1 (lt_irrefl _)

/-- A linear functional has a value at most `l y` at some point of a set whose convex hull contains
`y`. -/
theorem exists_le_of_mem_convexHull {S : Set (Fin d → ℝ)} (l : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    {y : Fin d → ℝ} (hy : y ∈ convexHull ℝ S) : ∃ x ∈ S, l x ≤ l y := by
  by_contra! h
  exact lt_irrefl (l y) (convexHull_min (t := {x | l y < l x}) h
    (convex_halfSpace_gt l.isLinear (l y)) hy)

/-- The condition on the labelings `c` of the points that describes the Tverberg partitions: every
class contains one of the points `x^i`, and for every `j` the points on the `j`th ray belong to
different classes, none of which is the class of `x^{f j}`. -/
def IsGood (c : Fin (s + 1) ⊕ (Fin d × Fin s) → Fin (s + 1)) : Prop :=
  Function.Injective (fun i => c (.inl i)) ∧
    ∀ j, Function.Injective (fun k => c (.inr (j, k))) ∧ ∀ k, c (.inr (j, k)) ≠ c (.inl (f j))

variable {f}

/-- For a good labeling the class of `x^i` contains a point of the `j`th ray if `f j ≠ i`. -/
theorem IsGood.exists_eq {c : Fin (s + 1) ⊕ (Fin d × Fin s) → Fin (s + 1)} (h : IsGood f c)
    {j : Fin d} {m : Fin (s + 1)} (hm : m ≠ c (.inl (f j))) : ∃ k, c (.inr (j, k)) = m := by
  have h1 : univ.image (fun k => c (.inr (j, k))) = univ.erase (c (.inl (f j))) := by
    refine eq_of_subset_of_card_le (fun m hm => ?_) ?_
    · obtain ⟨k, -, rfl⟩ := mem_image.1 hm
      exact mem_erase.2 ⟨(h.2 j).2 k, mem_univ _⟩
    · rw [card_image_of_injective _ (h.2 j).1, card_erase_of_mem (mem_univ _)]
      simp
  obtain ⟨k, -, hk⟩ := mem_image.1 (h1 ▸ mem_erase.2 ⟨hm, mem_univ _⟩)
  exact ⟨k, hk⟩

theorem sum_point_inr (p : Fin d × Fin s) : ∑ j, point f (.inr p) j = p.2 + 1 := by
  simp [point_inr]

/-- **The Tverberg partitions of the configuration** (Lemma 3.1 and Corollaries 3.2 and 3.3 of
arXiv:1508.07262): the convex hulls of the classes of a labeling have a common point if and only if
the labeling is good. -/
theorem hullsMeet_iff (c : Fin (s + 1) ⊕ (Fin d × Fin s) → Fin (s + 1)) :
    HullsMeet c (point f) ↔ IsGood f c := by
  constructor
  · rintro ⟨y, hy⟩
    -- the only common point is the origin
    have hy0 : y = 0 := by
      funext j
      refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
      · have : ∀ m, ∃ k, c (.inr (j, k)) = m := fun m => by
          obtain ⟨_, ⟨p | ⟨j', k⟩, hp, rfl⟩, h1⟩ :=
            exists_le_of_mem_convexHull (-LinearMap.proj j) (hy m)
          all_goals simp only [LinearMap.neg_apply, LinearMap.proj_apply, neg_le_neg_iff] at h1
          · rw [point_inl] at h1
            have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
            simp only [Pi.zero_apply] at h
            split_ifs at h1 <;> linarith
          · rw [point_inr] at h1
            simp only [Pi.zero_apply] at h
            split_ifs at h1 with h2
            · obtain rfl : j = j' := h2
              exact ⟨k, hp⟩
            · linarith
        choose g hg using this
        have hinj : Function.Injective g := fun m m' h => by rw [← hg m, h, hg]
        simpa using Fintype.card_le_of_injective g hinj
      · have : ∀ m, ∃ i, i ≠ f j ∧ c (.inl i) = m := fun m => by
          obtain ⟨_, ⟨p | p, hp, rfl⟩, h1⟩ :=
            exists_le_of_mem_convexHull (LinearMap.proj j) (hy m)
          all_goals simp only [LinearMap.proj_apply] at h1
          · refine ⟨p, fun h2 => ?_, hp⟩
            rw [point_inl, ite_eq_left h2] at h1
            simp only [Pi.zero_apply] at h
            linarith
          · rw [point_inr] at h1
            have : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
            simp only [Pi.zero_apply] at h
            split_ifs at h1 <;> linarith
        choose g hg hg' using this
        have hinj : Function.Injective g := fun m m' h => by rw [← hg' m, h, hg']
        obtain ⟨m, hm⟩ := Finite.injective_iff_surjective.1 hinj (f j)
        exact hg m hm
    subst hy0
    -- every class contains a point `x^i`
    have hinj : Function.Injective fun i => c (.inl i) := by
      refine Finite.injective_iff_surjective.2 fun m => ?_
      obtain ⟨_, ⟨p | p, hp, rfl⟩, h1⟩ :=
        exists_le_of_mem_convexHull (∑ j, LinearMap.proj j) (hy m)
      · exact ⟨p, hp⟩
      · have : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
        simp only [LinearMap.sum_apply, LinearMap.proj_apply, sum_point_inr, Pi.zero_apply,
          sum_const_zero] at h1
        linarith
    refine ⟨hinj, fun j => ?_⟩
    -- the class of `x^i` contains a point of the `j`th ray if `f j ≠ i`
    have hsurj : ∀ i ≠ f j, ∃ k, c (.inr (j, k)) = c (.inl i) := fun i hi => by
      obtain ⟨_, ⟨i' | ⟨j', k⟩, hp, rfl⟩, h1⟩ :=
        exists_le_of_mem_convexHull (∑ l, LinearMap.proj l - (d + 1 : ℝ) • LinearMap.proj j)
          (hy (c (.inl i)))
      all_goals simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        LinearMap.proj_apply, smul_eq_mul, sum_point_inr, Pi.zero_apply, sum_const_zero, mul_zero,
        sub_zero] at h1
      · obtain rfl : i' = i := hinj hp
        have h0 : (0 : ℝ) ≤ i' := Nat.cast_nonneg _
        have h2 : ∑ _l : Fin d, (-(i' + 1 : ℝ)) ≤ ∑ l, point f (.inl i') l :=
          sum_le_sum fun l _ => by rw [point_inl]; split_ifs <;> linarith
        rw [point_inl, ite_eq_right hi] at h1
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        nlinarith
      · have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        rw [point_inr] at h1
        split_ifs at h1 with h2
        · obtain rfl : j = j' := h2
          exact ⟨k, hp⟩
        · linarith
    have hsub : univ.erase (c (.inl (f j))) ⊆ univ.image fun k => c (.inr (j, k)) := fun m hm => by
      obtain ⟨i, rfl⟩ := Finite.injective_iff_surjective.1 hinj m
      obtain ⟨k, hk⟩ := hsurj i fun h => (mem_erase.1 hm).1 (by rw [h])
      exact mem_image.2 ⟨k, mem_univ _, hk⟩
    have hcard : #(univ.erase (c (.inl (f j)))) = s := by
      rw [card_erase_of_mem (mem_univ _)]; simp
    have hle : #(univ.image fun k => c (.inr (j, k))) ≤ s := card_image_le.trans (by simp)
    have heq := eq_of_subset_of_card_le hsub (hle.trans hcard.ge)
    constructor
    · have := card_image_iff (s := univ) (f := fun k => c (.inr (j, k)))
      rw [← heq, hcard] at this
      simpa using this
    · intro k hk
      have : c (.inr (j, k)) ∈ univ.erase (c (.inl (f j))) :=
        heq ▸ mem_image_of_mem (fun k => c (.inr (j, k))) (mem_univ k)
      exact (mem_erase.1 this).1 hk
  · intro h
    refine ⟨0, fun m => ?_⟩
    obtain ⟨i, rfl⟩ := Finite.injective_iff_surjective.1 h.1 m
    have h1 : ∀ j, ∃ p, c p = c (.inl i) ∧ (i ≠ f j → ∃ k, p = .inr (j, k)) := fun j => by
      by_cases hj : i = f j
      · exact ⟨.inl i, rfl, fun h => absurd hj h⟩
      · obtain ⟨k, hk⟩ := h.exists_eq (j := j) (m := c (.inl i)) fun h' => hj (h.1 h')
        exact ⟨_, hk, fun _ => ⟨k, rfl⟩⟩
    choose p hp hp' using h1
    -- the weights of the points of the class
    let w : Option (Fin d) → ℝ := fun o => o.elim 1 fun j =>
      if i = f j then 0 else (i + 1) / point f (p j) j
    let z : Option (Fin d) → Fin d → ℝ := fun o => point f (o.elim (.inl i) p)
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hw : ∀ o, 0 ≤ w o := by
      rintro (_ | j)
      · exact zero_le_one
      · simp only [w, Option.elim_some]
        split_ifs with hj
        · exact le_rfl
        · obtain ⟨k, hk⟩ := hp' j hj
          rw [hk, point_inr, ite_eq_left rfl]
          positivity
    have hw0 : 0 < ∑ o, w o := by
      rw [Fintype.sum_option]
      exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ => hw _)
    have hz : ∑ o, w o • z o = 0 := by
      funext j
      rw [Fintype.sum_option, Pi.add_apply, Finset.sum_apply, sum_eq_single j]
      · simp only [w, z, Option.elim_none, Option.elim_some, one_smul, point_inl]
        split_ifs with hj
        · simp
        · obtain ⟨k, hk⟩ := hp' j hj
          rw [hk]
          simp only [Pi.smul_apply, point_inr, smul_eq_mul]
          have : (0 : ℝ) < k + 1 := by positivity
          simp only [Pi.zero_apply]
          field_simp
          ring
      · intro j' _ hj'
        simp only [w, z, Option.elim_some]
        split_ifs with hj
        · simp
        · obtain ⟨k, hk⟩ := hp' j' hj
          rw [hk, Pi.smul_apply, point_inr, point_inr, ite_eq_right (Ne.symm hj'), smul_zero]
      · simp
    have := centerMass_mem_convexHull univ (fun o _ => hw o) hw0 (z := z)
      (s := point f '' {k | c k = c (.inl i)}) (by
        rintro (_ | j) _
        · exact ⟨_, rfl, rfl⟩
        · exact ⟨_, hp j, rfl⟩)
    rwa [centerMass, hz, smul_zero] at this

/-- The class of `x^i` in a good labeling has `1 + #{j | f j ≠ i}` elements. -/
theorem IsGood.card_class {c : Fin (s + 1) ⊕ (Fin d × Fin s) → Fin (s + 1)} (h : IsGood f c)
    (i : Fin (s + 1)) : #{p | c p = c (.inl i)} = 1 + #{j | f j ≠ i} := by
  rw [card_filter, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · rw [sum_eq_single i]
    · simp
    · exact fun i' _ hi => ite_eq_right fun h' => hi (h.1 h')
    · simp
  · refine sum_congr rfl fun j _ => ?_
    by_cases hj : f j = i
    · subst hj
      simp [(h.2 j).2]
    · obtain ⟨k, hk⟩ := h.exists_eq (j := j) (m := c (.inl i)) fun h' => hj (h.1 h').symm
      rw [ite_eq_left hj, sum_eq_single k]
      · simp [hk]
      · exact fun k' _ hk' => ite_eq_right fun h' => hk' ((h.2 j).1 (h'.trans hk.symm))
      · simp

/-- The good labelings are given by the labels of the points `x^i` and an injection for every
ray. -/
def goodEquiv (f : Fin d → Fin (s + 1)) :
    {c : Fin (s + 1) ⊕ (Fin d × Fin s) → Fin (s + 1) // IsGood f c} ≃
      Σ π : Fin (s + 1) ↪ Fin (s + 1), ∀ j, Fin s ↪ {m // m ≠ π (f j)} where
  toFun c := ⟨⟨_, c.2.1⟩, fun j => ⟨fun k => ⟨_, (c.2.2 j).2 k⟩, fun k k' h =>
    (c.2.2 j).1 (congrArg Subtype.val h)⟩⟩
  invFun e := ⟨Sum.elim e.1 fun p => e.2 p.1 p.2, e.1.injective, fun j =>
    ⟨fun k k' h => (e.2 j).injective (Subtype.ext h), fun k => (e.2 j k).2⟩⟩
  left_inv c := Subtype.ext (funext fun p => by rcases p with p | p <;> rfl)
  right_inv e := rfl

/-- The number of labeled Tverberg partitions. -/
theorem ncard_hullsMeet (f : Fin d → Fin (s + 1)) :
    {c : _ → Fin (s + 1) | HullsMeet c (point f)}.ncard = (s + 1).factorial * s.factorial ^ d := by
  classical
  have h1 : ∀ x : Fin (s + 1), Fintype.card {m // m ≠ x} = s := fun x => by simp
  simp_rw [hullsMeet_iff]
  rw [← Nat.card_coe_set_eq, Set.coe_ofPred, Nat.card_congr (goodEquiv f),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_pi, Fintype.card_embedding_eq, h1, Fintype.card_fin,
    Nat.descFactorial_self, prod_const, sum_const, card_univ, smul_eq_mul]

/-- For integers `a_i ≤ d + 1` with sum `(d + 1) s + 1` there is a map from the `d` coordinates to
the labels that takes the value `i` exactly `d + 1 - a_i` times. -/
theorem exists_card_fiber (a : Fin (s + 1) → ℕ) (ha : ∀ i, a i ≤ d + 1)
    (hs : ∑ i, a i = (d + 1) * s + 1) :
    ∃ f : Fin d → Fin (s + 1), ∀ i, 1 + #{j | f j ≠ i} = a i := by
  have h1 : ∑ i, (d + 1 - a i) = d := by
    have : ∑ i, (d + 1 - a i) + ∑ i, a i = (s + 1) * (d + 1) := by
      rw [← sum_add_distrib, sum_congr rfl fun i _ => Nat.sub_add_cancel (ha i)]
      simp
    rw [hs] at this
    linarith
  let e : Fin d ≃ Σ i, Fin (d + 1 - a i) := Fintype.equivOfCardEq (by simp [h1])
  refine ⟨fun j => (e j).1, fun i => ?_⟩
  have h2 : #{j | (e j).1 = i} = d + 1 - a i := by
    rw [card_filter, Equiv.sum_comp e fun x => if x.1 = i then 1 else 0, Fintype.sum_sigma,
      sum_eq_single i]
    · simp
    · intro i' _ hi
      simp [hi]
    · simp
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) fun j => (e j).1 = i
  have h4 : d + 1 - a i ≤ d := (single_le_sum (f := fun i => d + 1 - a i)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h1.le
  have := ha i
  rw [h2, card_univ, Fintype.card_fin] at h3
  change 1 + #{j | ¬(e j).1 = i} = a i
  omega

end TverbergSizes

open TverbergSizes

/-- **Tverberg partitions with prescribed sizes** (Theorem 1 of M. J. White, *On Tverberg
partitions*, arXiv:1508.07262): for integers `a_i ≤ d + 1` with sum `n = (d + 1)(r - 1) + 1` there
is a set `X` of `n` points in `ℝ^d` such that the parts of every partition of `X` into `r` parts
whose convex hulls have a common point have the sizes `a_1, …, a_r` in some order. The set `X` has
exactly `((r - 1)!)^d` such partitions (Proposition at the end of Section 3). -/
theorem exists_finset_tverbergPartitions_card_parts {d r : ℕ} (hd : 1 ≤ d) (a : Fin r → ℕ)
    (ha : ∀ i, a i ≤ d + 1) (hs : ∑ i, a i = (d + 1) * (r - 1) + 1) :
    ∃ X : Finset (Fin d → ℝ), #X = (d + 1) * (r - 1) + 1 ∧
      (∀ P ∈ tverbergPartitions (Subtype.val : X → Fin d → ℝ) r,
        ∃ e : Fin r ≃ P.parts, ∀ i, #(e i : Finset X) = a i) ∧
      (tverbergPartitions (Subtype.val : X → Fin d → ℝ) r).ncard = (r - 1).factorial ^ d := by
  classical
  obtain _ | s := r
  · simp at hs
  rw [Nat.add_sub_cancel] at *
  obtain ⟨f, hf⟩ := exists_card_fiber a ha hs
  have hinj := point_injective f hd
  let X := univ.image (point f)
  let g : Fin (s + 1) ⊕ (Fin d × Fin s) ≃ X := Equiv.ofBijective
    (fun p => ⟨point f p, mem_image_of_mem _ (mem_univ p)⟩)
    ⟨fun p q h => hinj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨p, -, rfl⟩ := mem_image.1 hx
      exact ⟨p, rfl⟩⟩
  have hmeet : ∀ c : X → Fin (s + 1), HullsMeet c Subtype.val ↔ HullsMeet (c ∘ g) (point f) := by
    intro c
    have : ∀ m, Subtype.val '' {x : X | c x = m} = point f '' {p | (c ∘ g) p = m} := fun m => by
      have h1 : {x : X | c x = m} = g '' {p | (c ∘ g) p = m} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_image, Function.comp_apply]
        exact ⟨fun h => ⟨g.symm x, by simpa using h, by simp⟩, by rintro ⟨p, hp, rfl⟩; exact hp⟩
      rw [h1, Set.image_image]
      rfl
    simp only [HullsMeet, this]
  refine ⟨X, ?_, fun P hP => ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_sum, Fintype.card_prod]
    simp only [Fintype.card_fin]
    ring
  · let σ : Fin (s + 1) ≃ P.parts := (Fintype.equivFinOfCardEq
      ((Fintype.card_coe _).trans hP.1)).symm
    have hc : HullsMeet (labeling P σ) (Subtype.val : X → Fin d → ℝ) := by
      obtain ⟨-, y, hy⟩ := hP
      refine ⟨y, fun j => ?_⟩
      rw [filter_labeling]
      exact Set.mem_iInter₂.1 hy _ (σ j).2
    have hgood := (hullsMeet_iff _).1 ((hmeet _).1 hc)
    refine ⟨(Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hgood.1)).trans σ, fun i => ?_⟩
    rw [← hf i, ← hgood.card_class i]
    refine (card_bij (fun p _ => g p) (fun p hp => ?_) (fun p _ q _ h => g.injective h)
      fun x hx => ⟨g.symm x, ?_, by simp⟩).symm
    · rw [← mem_coe, Equiv.trans_apply, ← filter_labeling]
      exact (mem_filter.1 hp).2
    · rw [← mem_coe, Equiv.trans_apply, ← filter_labeling] at hx
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [Function.comp_apply, Equiv.apply_symm_apply]
      exact hx
  · have h1 := factorial_mul_ncard_tverbergPartitions (Subtype.val : X → Fin d → ℝ) (s + 1)
    have h2 : {c : X → Fin (s + 1) | HullsMeet c Subtype.val}.ncard =
        {c : _ → Fin (s + 1) | HullsMeet c (point f)}.ncard := by
      rw [← Set.ncard_image_of_injective _ (g.arrowCongr (Equiv.refl _)).injective]
      congr 1
      ext c
      rw [Equiv.image_eq_preimage_symm]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmeet]
      exact iff_of_eq (congrArg (HullsMeet · _) (funext fun p => by simp))
    rw [h2, ncard_hullsMeet] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) h1

end TopComb
