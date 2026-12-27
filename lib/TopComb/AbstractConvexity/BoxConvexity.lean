module

public import TopComb.AbstractConvexity.SeparableFractionalHelly
import Mathlib.Analysis.Convex.Topology
import TopComb.AbstractConvexity.Euclidean

/-!
# Box convexity

The convex sets of the *box convexity* on `ℝ^d` are the empty set and the products of `d` intervals,
which may be open, closed, half-open, unbounded or degenerate. The space is separable, its
halfspaces are given by conditions on one coordinate, and their dual VC dimension is at most `d`. So
the fractional Helly number is at most `d + 1`, although the Helly number of boxes is `2` and the
Radon number is of the order `log d`. The bound is sharp: consider `m` parallel hyperplanes
orthogonal to each of the `d` coordinate axes. A positive proportion of all `d`-tuples of these
`d m` hyperplanes has a common point, but no point lies in more than `d` of them.

* `TopComb.AbstractConvexity.boxConvexity`: the convexity space.
* `TopComb.AbstractConvexity.isSeparable_boxConvexity`: box convexity is separable.
* `TopComb.AbstractConvexity.mem_halfspaces_boxConvexity_iff`: the halfspaces are `∅`, the whole
  space and the sets `{x | x i ∈ J}`, where `J ⊆ ℝ` is a lower set or an upper set.
* `TopComb.AbstractConvexity.dualVCDimLE_halfspaces_boxConvexity`: the halfspaces have dual VC
  dimension at most `d`.
* `TopComb.AbstractConvexity.exists_boxes_card_le_ncard`: the family of hyperplanes.
* `TopComb.AbstractConvexity.fractionalHellyNumber_boxConvexity`: **the fractional Helly number of
  boxes in `ℝ^d` is `d + 1`**.

## References

* A. F. Holmsen, Z. Patáková, *The fractional Helly number for separable convexity spaces*,
  arXiv:2412.01445.
-/

@[expose] public section

open Finset TopComb.Piercing

namespace TopComb.AbstractConvexity

variable (ι : Type*)

/-- *Box convexity* on `ι → ℝ`: the convex sets are the empty set and the products of intervals. An
interval is an order-connected subset of `ℝ`. -/
def boxConvexity : Convex.ClosureSpace (ι → ℝ) where
  sets := {B | B = ∅ ∨ ∃ I : ι → Set ℝ, (∀ i, (I i).OrdConnected) ∧ B = Set.univ.pi I}
  empty_mem := Or.inl rfl
  univ_mem := Or.inr ⟨fun _ => Set.univ, fun _ => Set.ordConnected_univ, (Set.pi_univ _).symm⟩
  sInter_mem D hD := by
    by_cases h : ∃ B ∈ D, B = ∅
    · obtain ⟨B, hB, rfl⟩ := h
      exact Or.inl (Set.subset_empty_iff.1 (Set.sInter_subset_of_mem hB))
    · push Not at h
      choose! I hI hBI using fun B (hB : B ∈ D) =>
        (hD hB).resolve_left (h B hB).ne_empty
      refine Or.inr ⟨fun i => ⋂ B ∈ D, I B i,
        fun i => Set.ordConnected_biInter fun B hB => hI B hB i, ?_⟩
      ext x
      simp only [Set.mem_sInter, Set.mem_univ_pi, Set.mem_iInter]
      refine ⟨fun hx i B hB => ?_, fun hx B hB => ?_⟩
      · have := hx B hB
        rw [hBI B hB] at this
        exact this i trivial
      · rw [hBI B hB]
        exact fun i _ => hx i B hB

variable {ι}

/-- The convex sets of box convexity are the empty set and the products of intervals. -/
theorem mem_boxConvexity_sets {B : Set (ι → ℝ)} : B ∈ (boxConvexity ι).sets ↔
    B = ∅ ∨ ∃ I : ι → Set ℝ, (∀ i, (I i).OrdConnected) ∧ B = Set.univ.pi I := Iff.rfl

/-- The condition that one coordinate lies in an interval defines a box. -/
theorem setOf_apply_mem_boxConvexity (i : ι) {J : Set ℝ} (hJ : J.OrdConnected) :
    {x : ι → ℝ | x i ∈ J} ∈ (boxConvexity ι).sets := by
  classical
  refine Or.inr ⟨Function.update (fun _ => Set.univ) i J, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simpa using hJ
    · simpa [hj] using Set.ordConnected_univ
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine ⟨fun hx j => ?_, fun hx => by simpa using hx i⟩
    by_cases hj : j = i
    · subst hj
      simpa using hx
    · simp [hj]

/-- The condition that one coordinate lies in a lower set or in an upper set of `ℝ` defines a
halfspace of box convexity. -/
theorem setOf_apply_mem_halfspaces (i : ι) {J : Set ℝ} (hJ : IsLowerSet J ∨ IsUpperSet J) :
    {x : ι → ℝ | x i ∈ J} ∈ halfspaces (boxConvexity ι) := by
  refine ⟨setOf_apply_mem_boxConvexity i ?_, setOf_apply_mem_boxConvexity i (J := Jᶜ) ?_⟩
  · exact hJ.elim IsLowerSet.ordConnected IsUpperSet.ordConnected
  · exact hJ.elim (fun h => h.compl.ordConnected) fun h => h.compl.ordConnected

/-- If a subset of `ℝ` and its complement are intervals, then the set is a lower set or an upper
set. -/
theorem isLowerSet_or_isUpperSet_of_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    (hJ' : Jᶜ.OrdConnected) : IsLowerSet J ∨ IsUpperSet J := by
  refine or_iff_not_imp_left.2 fun hl => ?_
  simp only [IsLowerSet, not_forall] at hl
  obtain ⟨x, y, hyx, hx, hy⟩ := hl
  intro u v huv hu
  by_contra hv
  rcases le_total y u with h | h
  · exact hJ'.out hy hv ⟨h, huv⟩ hu
  · exact hy (hJ.out hu hx ⟨h, hyx⟩)

/-- **The halfspaces of box convexity** (Section 1.3 of arXiv:2412.01445) are `∅`, the whole space
and the sets `{x | x i ∈ J}`, where `J ⊆ ℝ` is a lower set or an upper set, that is, a ray. -/
theorem mem_halfspaces_boxConvexity_iff {γ : Set (ι → ℝ)} : γ ∈ halfspaces (boxConvexity ι) ↔
    γ = ∅ ∨ γ = Set.univ ∨
      ∃ i, ∃ J : Set ℝ, (IsLowerSet J ∨ IsUpperSet J) ∧ γ = {x | x i ∈ J} := by
  classical
  refine ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
  · rcases h1 with h1 | ⟨I, hI, rfl⟩
    · exact Or.inl h1
    rcases h2 with h2 | ⟨J, hJ, hIJ⟩
    · exact Or.inr (Or.inl (Set.compl_empty_iff.1 h2))
    rcases (Set.univ.pi I).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · exact Or.inl h0
    rcases (Set.univ.pi I)ᶜ.eq_empty_or_nonempty with h0 | ⟨b, hb⟩
    · exact Or.inr (Or.inl (Set.compl_empty_iff.1 h0))
    refine Or.inr (Or.inr ?_)
    have hmem (x : ι → ℝ) : (∃ j, x j ∉ I j) ↔ ∀ j, x j ∈ J j := by
      have := Set.ext_iff.1 hIJ x
      simpa only [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] using this
    replace ha : ∀ j, a j ∈ I j := fun j => ha j trivial
    obtain ⟨i, hi⟩ : ∃ i, b i ∉ I i := by simpa only [Set.mem_compl_iff, Set.mem_univ_pi,
      not_forall] using hb
    -- the other coordinates of `a` lie in both products
    have haJ (j : ι) (hj : j ≠ i) : a j ∈ J j := by
      have := (hmem (Function.update a i (b i))).1 ⟨i, by simpa using hi⟩ j
      simpa [hj] using this
    have hdisj (t : ℝ) : t ∉ I i ↔ t ∈ J i := by
      refine ⟨fun ht => ?_, fun ht htI => ?_⟩
      · simpa using (hmem (Function.update a i t)).1 ⟨i, by simpa using ht⟩ i
      · obtain ⟨j, hj⟩ := (hmem (Function.update a i t)).2 fun j => by
          by_cases hj : j = i
          · subst hj
            simpa using ht
          · simpa [hj] using haJ j hj
        by_cases hji : j = i
        · subst hji
          exact hj (by simpa using htI)
        · exact hj (by simpa [hji] using ha j)
    have hc : (I i)ᶜ = J i := Set.ext hdisj
    refine ⟨i, I i, isLowerSet_or_isUpperSet_of_ordConnected (hI i) (hc ▸ hJ i), ?_⟩
    ext x
    refine ⟨fun hx => hx i trivial, fun hx => ?_⟩
    by_contra hn
    simp only [Set.mem_univ_pi, not_forall] at hn
    exact (hdisj _).2 ((hmem x).1 hn i) hx
  · rintro (rfl | rfl | ⟨i, J, hJ, rfl⟩)
    · exact empty_mem_halfspaces _
    · exact univ_mem_halfspaces _
    · exact setOf_apply_mem_halfspaces i hJ

variable (ι) in
/-- Box convexity is separable (Section 1.3 of arXiv:2412.01445): a point outside a box is separated
from the box by one coordinate. -/
theorem isSeparable_boxConvexity : IsSeparable (boxConvexity ι) := by
  rintro S (rfl | ⟨I, hI, rfl⟩) x hx
  · exact ⟨∅, empty_mem_halfspaces _, subset_rfl, hx⟩
  · simp only [Set.mem_univ_pi, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    by_cases h : ∀ t ∈ I i, t < x i
    · exact ⟨{y | y i ∈ Set.Iio (x i)}, setOf_apply_mem_halfspaces i (Or.inl (IsLowerSet.Iio _)),
        fun y hy => h _ (hy i trivial), fun h => lt_irrefl _ h⟩
    · push Not at h
      obtain ⟨t, ht, hxt⟩ := h
      refine ⟨{y | y i ∈ Set.Ioi (x i)}, setOf_apply_mem_halfspaces i (Or.inr (IsUpperSet.Ioi _)),
        fun y hy => ?_, fun h => lt_irrefl _ h⟩
      by_contra hle
      exact hi ((hI i).out (hy i trivial) ht ⟨not_lt.1 hle, hxt⟩)

/-- One of the four regions of the Venn diagram of two rays in `ℝ` is empty. -/
private theorem exists_region_eq_empty {J K : Set ℝ} (hJ : IsLowerSet J ∨ IsUpperSet J)
    (hK : IsLowerSet K ∨ IsUpperSet K) : ∃ p q : Prop, ∀ t, ¬ ((t ∈ J ↔ p) ∧ (t ∈ K ↔ q)) := by
  have key : ∀ {J K : Set ℝ}, IsLowerSet J → IsLowerSet K →
      ∃ p q : Prop, ∀ t, ¬ ((t ∈ J ↔ p) ∧ (t ∈ K ↔ q)) := fun hJ hK => by
    rcases hJ.total hK with h | h
    · exact ⟨True, False, fun t ht => ht.2.1 (h (ht.1.2 trivial))⟩
    · exact ⟨False, True, fun t ht => ht.1.1 (h (ht.2.2 trivial))⟩
  have hc : ∀ (K : Set ℝ) (q : Prop) (t : ℝ), (t ∈ Kᶜ ↔ q) ↔ (t ∈ K ↔ ¬ q) := fun K q t => by
    rw [Set.mem_compl_iff]
    tauto
  rcases hJ with hJ | hJ <;> rcases hK with hK | hK
  · exact key hJ hK
  · obtain ⟨p, q, h⟩ := key hJ hK.compl
    exact ⟨p, ¬ q, fun t ht => h t ⟨ht.1, (hc _ _ _).2 ht.2⟩⟩
  · obtain ⟨p, q, h⟩ := key hJ.compl hK
    exact ⟨¬ p, q, fun t ht => h t ⟨(hc _ _ _).2 ht.1, ht.2⟩⟩
  · obtain ⟨p, q, h⟩ := key hJ.compl hK.compl
    exact ⟨¬ p, ¬ q, fun t ht => h t ⟨(hc _ _ _).2 ht.1, (hc _ _ _).2 ht.2⟩⟩

variable [Fintype ι]

variable (ι) in
/-- The halfspaces of box convexity on `ℝ^d` have dual VC dimension at most `d`: among `d + 1`
halfspaces there are two that are given by conditions on the same coordinate, and one of the regions
of their Venn diagram is empty. -/
theorem dualVCDimLE_halfspaces_boxConvexity :
    DualVCDimLE (halfspaces (boxConvexity ι)) (Fintype.card ι) := by
  rintro ⟨γ, hγ, hT⟩
  have h1 (k) : ∃ i, ∃ J : Set ℝ, (IsLowerSet J ∨ IsUpperSet J) ∧ γ k = {x | x i ∈ J} := by
    rcases mem_halfspaces_boxConvexity_iff.1 (hγ k) with h | h | h
    · obtain ⟨x, hx⟩ := hT Set.univ
      exact ((h ▸ (hx k).2 trivial : x ∈ (∅ : Set (ι → ℝ)))).elim
    · obtain ⟨x, hx⟩ := hT ∅
      exact ((hx k).1 (h ▸ Set.mem_univ x)).elim
    · exact h
  choose i J hJ hγJ using h1
  obtain ⟨k, l, hkl, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simp)
  obtain ⟨p, q, hpq⟩ := exists_region_eq_empty (hJ k) (hJ l)
  obtain ⟨x, hx⟩ := hT {j | (j = k ∧ p) ∨ (j = l ∧ q)}
  have h2 := hx k
  have h3 := hx l
  rw [hγJ] at h2 h3
  refine hpq (x (i k)) ⟨?_, ?_⟩
  · simpa [hkl] using h2
  · rw [hi]
    simpa [hkl.symm] using h3

variable (ι) in
/-- The Radon number of box convexity on `ℝ^d` is at most `d + 2`, the Radon number of the convex
sets, since boxes are convex. -/
theorem radonNumber_boxConvexity_le :
    (boxConvexity ι).radonNumber 2 ≤ (Fintype.card ι + 2 : ℕ) := by
  refine partitionBound_two_iff.1 fun x => ?_
  have h := partitionBound_two_iff.2 (radonNumber_two_ofModule (ι → ℝ)).le
  rw [Module.finrank_fintype_fun_eq_card] at h
  obtain ⟨π, z, hz⟩ := h x
  refine ⟨π, z, Set.mem_iInter.2 fun j => ?_⟩
  refine Convex.ClosureSpace.hull_min _ ((boxConvexity ι).subset_hull _) ?_ (Set.mem_iInter.1 hz j)
  rcases (boxConvexity ι).hull_mem (x '' (π ⁻¹' {j})) with h | ⟨I, hI, h⟩
  · rw [h]
    exact Convex.ClosureSpace.empty_mem _
  · rw [h]
    exact convex_pi fun i _ => (hI i).convex

/-- **Parallel hyperplanes** (Section 1.3 of arXiv:2412.01445): in `ℝ^d` there are `d m` distinct
boxes, `m` hyperplanes orthogonal to each of the `d` coordinate axes, such that at least `m ^ d` of
the subfamilies with `d` members have a common point, but no point lies in more than `d` of the
boxes. -/
theorem exists_boxes_card_le_ncard (ι : Type*) [Fintype ι] (m : ℕ) :
    ∃ U : ι × Fin m → Set (ι → ℝ), Function.Injective U ∧ (∀ p, U p ∈ (boxConvexity ι).sets) ∧
      m ^ Fintype.card ι ≤
        {s : Finset (ι × Fin m) | #s = Fintype.card ι ∧ (⋂ p ∈ s, U p).Nonempty}.ncard ∧
      ∀ x, {p | x ∈ U p}.ncard ≤ Fintype.card ι := by
  classical
  refine ⟨fun p => {x | x p.1 ∈ ({(p.2 : ℝ)} : Set ℝ)}, ?_, fun p =>
    setOf_apply_mem_boxConvexity _ Set.ordConnected_singleton, ?_, fun x => ?_⟩
  · rintro ⟨i, c⟩ ⟨j, c'⟩ h
    have h1 := Set.ext_iff.1 h fun k => if k = i then (c : ℝ) else c' + 1
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ite_true, true_iff] at h1
    split_ifs at h1 with hij
    · exact Prod.ext hij.symm (Fin.ext (by exact_mod_cast h1))
    · linarith
  · -- each choice of one hyperplane for each coordinate has a common point
    rw [show m ^ Fintype.card ι = (Set.univ : Set (ι → Fin m)).ncard by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]]
    refine Set.ncard_le_ncard_of_injOn (fun g => univ.image fun i => (i, g i))
      (fun g _ => ⟨?_, fun i => (g i : ℝ), by simp⟩) ?_ (Set.toFinite _)
    · exact card_image_of_injective _ fun i j h => congrArg Prod.fst h
    · intro g _ g' _ h
      ext i
      have h1 : (i, g i) ∈ univ.image fun i => (i, g' i) := by
        change _ = univ.image _ at h
        rw [← h]
        exact mem_image_of_mem _ (mem_univ i)
      obtain ⟨j, -, hj⟩ := mem_image.1 h1
      obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 hj
      exact congrArg Fin.val h2.symm
  · rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    refine Set.ncard_le_ncard_of_injOn Prod.fst (fun _ _ => trivial) ?_ (Set.toFinite _)
    rintro ⟨i, c⟩ hc ⟨j, c'⟩ hc' (rfl : i = j)
    have h1 : (c : ℝ) = c' := (Set.mem_singleton_iff.1 hc).symm.trans (Set.mem_singleton_iff.1 hc')
    exact Prod.ext rfl (Fin.ext (by exact_mod_cast h1))

variable (ι) in
/-- **The fractional Helly number of boxes** in `ℝ^d` is `d + 1` (Section 1.3 of
arXiv:2412.01445). -/
theorem fractionalHellyNumber_boxConvexity :
    fractionalHellyNumber (boxConvexity ι).sets = (Fintype.card ι + 1 : ℕ) := by
  refine le_antisymm (fractionalHellyNumber_le_of_isSeparable (isSeparable_boxConvexity ι)
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (radonNumber_boxConvexity_le ι))
    (dualVCDimLE_halfspaces_boxConvexity ι)) ?_
  rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top _)]
  by_contra! hle
  have hle := fractionalHellyNumber_le_iff.1 hle
  let d := Fintype.card ι
  have hdd : (0 : ℝ) < (d : ℝ) ^ d := by exact_mod_cast Nat.pow_self_pos
  obtain ⟨β, hβ, h⟩ := hle (1 / (d : ℝ) ^ d) (by positivity)
  rcases Nat.eq_zero_or_pos d with h0 | hd
  · -- for `d = 0` the empty box is a counterexample
    obtain ⟨x, hx⟩ := h (n := 1) (fun _ => ∅) (fun _ => (boxConvexity ι).empty_mem)
      (by change d ≤ 1; omega) (by
        change 1 / (d : ℝ) ^ d * (Nat.choose 1 d : ℕ) ≤ _
        have : (∅ : Finset (Fin 1)) ∈ {s : Finset (Fin 1) | #s = Fintype.card ι ∧
            (⋂ i ∈ s, (∅ : Set (ι → ℝ))).Nonempty} := ⟨h0.symm, by simp⟩
        rw [h0]
        have h1 : 1 ≤ {s : Finset (Fin 1) | #s = Fintype.card ι ∧
            (⋂ i ∈ s, (∅ : Set (ι → ℝ))).Nonempty}.ncard :=
          (Set.ncard_pos (Set.toFinite _)).2 ⟨_, this⟩
        simpa only [pow_zero, div_one, Nat.choose_zero_right, Nat.cast_one, mul_one] using
          (Nat.cast_le (α := ℝ)).2 h1)
    simp only [Set.mem_empty_iff_false, Set.ofPred_false, Set.ncard_empty, Nat.cast_one,
      Nat.cast_zero] at hx
    linarith
  · obtain ⟨m, hm⟩ := exists_nat_gt (1 / β)
    have hm0 : (0 : ℝ) < m := (by positivity : 0 < 1 / β).trans hm
    obtain ⟨U, -, hU, hUm, hUx⟩ := exists_boxes_card_le_ncard ι m
    have hc : Fintype.card (ι × Fin m) = d * m := by simp [d]
    have hm1 : 0 < m := by exact_mod_cast hm0
    obtain ⟨x, hx⟩ := h.exists_mul_card_le_ncard hU
      (by rw [hc]; exact Nat.le_mul_of_pos_right _ hm1) (by
        refine le_trans ?_ (Nat.cast_le.2 hUm)
        rw [hc, one_div_mul_eq_div, div_le_iff₀ hdd]
        have h1 : (d * m).choose d ≤ m ^ d * d ^ d :=
          (Nat.choose_le_pow _ _).trans_eq (by rw [mul_pow, Nat.mul_comm])
        exact_mod_cast h1)
    have h2 : β * (d * m : ℕ) ≤ d := by
      rw [← hc]
      exact hx.trans (Nat.cast_le.2 (hUx x))
    push_cast at h2
    rw [div_lt_iff₀ hβ] at hm
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    nlinarith

end TopComb.AbstractConvexity
