module

public import Mathlib.Topology.Instances.Real.Lemmas
import TopComb.SparseKomiya.Matching
import TopComb.SparseKomiya.Slots
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Colorful matchings of `d`-intervals

* `IsDInterval d f`: `f ⊆ ℝ` is a union of `d` closed bounded intervals.
* `IsSeparatedDInterval d f`: `f` is a union of closed intervals `f_t ⊆ (t, t + 1)`, `0 ≤ t < d`;
  some of the sets `f_t` may be empty.

Let `F i`, for `n` colors `i`, be families of such sets.

* `exists_matching_of_isDInterval`: if at least `k` points are necessary to pierce the families of
  any `n - k + 1` colors, `k ≤ n`, then there are at least `k / (d² - d + 1)` pairwise disjoint sets
  of distinct colors.
* `exists_matching_of_isSeparatedDInterval`: for separated `d`-intervals, `d ≥ 2`, if at least
  `(m - 1) d + 1` points are necessary to pierce the families of any `n - (m - 1) d` colors,
  `(m - 1) d < n`, then there are at least `m / (d - 1)` pairwise disjoint sets of distinct colors.

These are the two parts of Theorem 1.8 of D. McGinnis and S. Zerbib, *A sparse colorful polytopal
KKM theorem*, arXiv:2112.14421. The case that the number of colors is `k` or `(m - 1) d + 1` is due
to F. Frick and S. Zerbib (arXiv:1710.07722), the case of equal families to G. Tardos and T. Kaiser.
-/

@[expose] public section

open Set

namespace TopComb.SparseKomiya

/-- A **`d`-interval**: a union of `d` closed bounded intervals, which need not be disjoint and may
be single points. -/
def IsDInterval (d : ℕ) (f : Set ℝ) : Prop :=
  ∃ a b : Fin d → ℝ, (∀ s, a s ≤ b s) ∧ f = ⋃ s, Icc (a s) (b s)

/-- A **separated `d`-interval**: a union of closed intervals `f_t ⊆ (t, t + 1)`, `0 ≤ t < d`. The
components `f_t = [a t, b t]` may be empty. -/
def IsSeparatedDInterval (d : ℕ) (f : Set ℝ) : Prop :=
  ∃ a b : Fin d → ℝ, (∀ t : Fin d, Icc (a t) (b t) ⊆ Ioo (t : ℝ) (t + 1)) ∧
    f = ⋃ t, Icc (a t) (b t)

variable {ι : Type*}

/-- Pairwise disjoint sets with distinct colors, as a function on a set of colors. -/
private theorem exists_extend {κ : Type*} {π : κ → ι} (hπ : Function.Injective π)
    {F : ι → Set (Set ℝ)} {f : κ → Set ℝ} (hf : ∀ a, f a ∈ F (π a)) {M : Finset κ}
    (hM : (M : Set κ).PairwiseDisjoint f) :
    ∃ (M' : Finset ι) (f' : ι → Set ℝ), M'.card = M.card ∧ (∀ i ∈ M', f' i ∈ F i) ∧
      (M' : Set ι).PairwiseDisjoint f' := by
  classical
  refine ⟨M.image π, Function.extend π f fun _ => ∅, Finset.card_image_of_injective _ hπ,
    fun i hi => ?_, ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
    rw [hπ.extend_apply]
    exact hf a
  · intro i hi i' hi' hii'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi')
    simp only [Function.onFun, hπ.extend_apply]
    exact hM ha hb fun hab => hii' (congrArg π hab)

variable [Fintype ι]

/-- **Colorful matchings of `d`-intervals** (Theorem 1.8 (1) of D. McGinnis and S. Zerbib, *A sparse
colorful polytopal KKM theorem*, arXiv:2112.14421). Let `F i`, for `n ≥ k` colors `i`, be finite
families of `d`-intervals, `d ≥ 1`, such that for every set `I` of `n - k + 1` colors at least `k`
points are necessary to pierce all members of the families `F i`, `i ∈ I`. Then there are a set `M`
of at least `k / (d² - d + 1)` colors and pairwise disjoint members `f i ∈ F i`, `i ∈ M`. One member
is chosen for each color of `M`, also if a `d`-interval belongs to several families. -/
theorem exists_matching_of_isDInterval {k d : ℕ} (hd : 1 ≤ d) (hk : k ≤ Fintype.card ι)
    {F : ι → Set (Set ℝ)} (hfin : ∀ i, (F i).Finite) (hF : ∀ i, ∀ f ∈ F i, IsDInterval d f)
    (hτ : ∀ I : Finset ι, I.card = Fintype.card ι - k + 1 → ∀ T : Finset ℝ,
      (∀ i ∈ I, ∀ f ∈ F i, ∃ s ∈ T, s ∈ f) → k ≤ T.card) :
    ∃ (M : Finset ι) (f : ι → Set ℝ), (∀ i ∈ M, f i ∈ F i) ∧ (M : Set ι).PairwiseDisjoint f ∧
      (k : ℝ) / ((d : ℝ) ^ 2 - d + 1) ≤ M.card := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact ⟨∅, fun _ => ∅, by simp, by simp, by simp⟩
  -- all members lie in a bounded interval `(-r, r)`
  obtain ⟨r, hr, hFr⟩ : ∃ r : ℝ, 0 < r ∧ ∀ i, ∀ f ∈ F i, f ⊆ Ioo (-r) r := by
    have hb : Bornology.IsBounded (⋃ i, ⋃ f ∈ F i, f) := by
      refine Bornology.isBounded_iUnion.2 fun i => (Bornology.isBounded_biUnion (hfin i)).2
        fun f hf => ?_
      obtain ⟨a, b, -, rfl⟩ := hF i f hf
      exact (isCompact_iUnion fun _ => isCompact_Icc).isBounded
    obtain ⟨r, hr, h⟩ := hb.subset_ball_lt 0 0
    refine ⟨r, hr, fun i f hf y hy => ?_⟩
    have := h (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨f, hf, hy⟩⟩)
    rwa [Real.ball_eq_Ioo, zero_sub, zero_add] at this
  have hIoo : Ioo (-r) (-r + 2 * r) = Ioo (-r) r := by ring_nf
  obtain ⟨N, π, f, S, μ, hπ, hf, hS, hμ, hbal, hdisj⟩ := exists_injective_balanced_slots
    (e := 1) hk0 hd (by omega) (α := fun _ => -r) (mul_pos two_pos hr) (F := F)
    (fun i f hf => by rw [iUnion_const, hIoo]; exact hFr i f hf)
    (fun i f hf t => by
      obtain ⟨a, b, -, hab⟩ := hF i f hf
      exact ⟨a, b, by rw [hIoo, inter_eq_self_of_subset_left (hFr i f hf), hab]⟩)
    fun I hI T hT => by
      have := hτ I (by omega) T hT
      omega
  -- the perfect fractional matching of the sets `S a 0`
  obtain ⟨M, hM, hMc⟩ := exists_pairwiseDisjoint_of_ncard_le (V := Fin k)
    (E := fun a => (S a 0 : Set (Fin k))) (μ := fun a => k * (μ a / (S a 0).card))
    (fun a => mul_nonneg (Nat.cast_nonneg k) (div_nonneg (hμ a) (Nat.cast_nonneg _)))
    (fun j => by
      rw [← Finset.mul_sum]
      convert mul_one_div_cancel (Nat.cast_ne_zero.2 hk0.ne' : (k : ℝ) ≠ 0) using 2
      rw [← hbal 0 j]
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl) hd
    (fun a => Finset.coe_nonempty.2 (hS a 0).1) fun a => by
      rw [ncard_coe_finset]
      exact (hS a 0).2
  obtain ⟨M', f', hc, hf', hM'⟩ := exists_extend hπ hf (M := M) fun a ha b hb hab =>
    hdisj a b fun t => by
      rw [Subsingleton.elim t 0]
      exact Finset.disjoint_coe.1 (hM ha hb hab)
  exact ⟨M', f', hf', hM', by rwa [hc, ← Fintype.card_fin k]⟩

/-- **Colorful matchings of separated `d`-intervals** (Theorem 1.8 (2) of D. McGinnis and S. Zerbib,
*A sparse colorful polytopal KKM theorem*, arXiv:2112.14421). Let `F i`, for `n ≥ (m - 1) d + 1`
colors `i`, be families of separated `d`-intervals, `d ≥ 2`, such that for every set `I` of
`n - (m - 1) d` colors at least `(m - 1) d + 1` points are necessary to pierce all members of the
families `F i`, `i ∈ I`. Then there are a set `M` of at least `m / (d - 1)` colors and pairwise
disjoint members `f i ∈ F i`, `i ∈ M`. One member is chosen for each color of `M`. The families need
not be finite. -/
theorem exists_matching_of_isSeparatedDInterval {m d : ℕ} (hd : 2 ≤ d)
    (hn : (m - 1) * d + 1 ≤ Fintype.card ι) {F : ι → Set (Set ℝ)}
    (hF : ∀ i, ∀ f ∈ F i, IsSeparatedDInterval d f)
    (hτ : ∀ I : Finset ι, I.card = Fintype.card ι - (m - 1) * d → ∀ T : Finset ℝ,
      (∀ i ∈ I, ∀ f ∈ F i, ∃ s ∈ T, s ∈ f) → (m - 1) * d + 1 ≤ T.card) :
    ∃ (M : Finset ι) (f : ι → Set ℝ), (∀ i ∈ M, f i ∈ F i) ∧ (M : Set ι).PairwiseDisjoint f ∧
      (m : ℝ) / (d - 1) ≤ M.card := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨∅, fun _ => ∅, by simp, by simp, by simp⟩
  rw [mul_comm (m - 1) d] at hn hτ
  obtain ⟨N, π, f, S, μ, hπ, hf, hS, hμ, hbal, hdisj⟩ := exists_injective_balanced_slots
    (e := d) hm le_rfl hn (α := fun t => (t : ℝ)) one_pos (F := F)
    (fun i f hf => by
      obtain ⟨a, b, hab, rfl⟩ := hF i f hf
      exact iUnion_mono hab)
    (fun i f hf t => by
      obtain ⟨a, b, hab, rfl⟩ := hF i f hf
      refine ⟨fun _ => a t, fun _ => b t, ?_⟩
      rw [iUnion_const]
      refine Subset.antisymm ?_ (subset_inter (subset_iUnion (fun t => Icc (a t) (b t)) t) (hab t))
      rintro y ⟨hy, hyt⟩
      obtain ⟨s, hs⟩ := mem_iUnion.1 hy
      have hys := hab s hs
      have h1 : ((s : ℕ) : ℝ) < (t : ℕ) + 1 := hys.1.trans hyt.2
      have h2 : ((t : ℕ) : ℝ) < (s : ℕ) + 1 := hyt.1.trans hys.2
      have : s = t := Fin.ext (by
        have h1' : (s : ℕ) < t + 1 := by exact_mod_cast h1
        have h2' : (t : ℕ) < s + 1 := by exact_mod_cast h2
        omega)
      exact this ▸ hs)
    fun I hI T hT => hτ I hI T hT
  -- the sets `S a t` have one element
  have hS1 : ∀ a t, ∃ j, S a t = {j} := fun a t =>
    Finset.card_eq_one.1 (le_antisymm (hS a t).2 (hS a t).1.card_pos)
  choose T hT using hS1
  obtain ⟨M, hM, hMc⟩ := exists_pairwise_forall_ne hd (T := T) hμ fun t j => by
    simpa [hT, eq_comm] using hbal t j
  obtain ⟨M', f', hc, hf', hM'⟩ := exists_extend hπ hf (M := M) fun a ha b hb hab =>
    hdisj a b fun t => by
      rw [hT, hT, Finset.disjoint_singleton]
      exact hM ha hb hab t
  exact ⟨M', f', hf', hM', by rwa [hc]⟩

end TopComb.SparseKomiya
