module

public import TopComb.Convex.GeneralPositionBisection
public import TopComb.OrderTypes.SeparatedSets
import TopComb.Convex.OddBisection
import TopComb.Convex.RainbowPartition

/-!
# The same-type lemma

Let `X i`, `i ∈ ι`, be `m` disjoint finite sets in `ℝ^d` whose union is in general position. Then
there are subsets `Y i ⊆ X i` with same-type transversals such that `Y i` contains at least the
fraction `2^(-(2^d - 1) C(m - 1, d))` of the points of `X i`.

For `d + 1` sets and a set `I` of indices a hyperplane is taken that bisects the first `d` of the
sets. In one of the two closed half-spaces the points of the sets `X i`, `i ∈ I`, are kept, in the
other one the points of the remaining sets. This keeps at least one half of each set, if the sides
are chosen by the last set. The points on the hyperplane are affinely independent, so a small tilt
of the hyperplane separates the two unions strictly. This is done for the `2^d - 1` pairs `{I, Iᶜ}`
of nonempty sets. The separated sets have same-type transversals. For `m` sets this is applied to
all subfamilies of `d + 1` sets; each set belongs to `C(m - 1, d)` of them.

## Main results

* `TopComb.OrderTypes.exists_tilt`: the tilt of a hyperplane.
* `TopComb.OrderTypes.exists_half_separated`: **the halving step**.
* `TopComb.OrderTypes.exists_subset_forall_separated`: separation of all subfamilies of `d + 1`
  sets.
* `TopComb.OrderTypes.exists_subset_hasSameTypeTransversals`: **the same-type lemma** of I. Bárány
  and P. Valtr, with an explicit constant.

## References

* I. Bárány, P. Valtr, *A positive fraction Erdős–Szekeres theorem*, Discrete Comput. Geom. 19
  (1998), 335–342.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 9.3.1.
-/

@[expose] public section

noncomputable section

open Finset Filter Function
open scoped RealInnerProductSpace Topology

namespace TopComb.OrderTypes

open TopComb.Transversal

variable {ι : Type*} {d : ℕ}

/-! ### The halving step -/

/-- **The tilt of a hyperplane.** Let `U` be a finite set in general position in `ℝ^d` and
`⟪u, x⟫ = c` a hyperplane. For every property `P` some hyperplane close to it has all points of `U`
with the property `P` and `⟪u, x⟫ ≤ c` strictly on one side, and all points without the property `P`
and with `c ≤ ⟪u, x⟫` strictly on the other side. -/
theorem exists_tilt {U : Finset (Pt d)} (hU : InGeneralPosition U) {u : Pt d} (hu : u ≠ 0) (c : ℝ)
    (P : Pt d → Prop) : ∃ (u' : Pt d) (c' : ℝ), u' ≠ 0 ∧
      ∀ x ∈ U, (P x → ⟪u, x⟫ ≤ c → ⟪u', x⟫ < c') ∧ (¬ P x → c ≤ ⟪u, x⟫ → c' < ⟪u', x⟫) := by
  classical
  have hB : AffineIndependent ℝ ((↑) : {x ∈ U | ⟪u, x⟫ = c} → Pt d) :=
    hU _ (filter_subset _ _) ((hU.card_hyperplane_le hu c).trans d.le_succ)
  obtain ⟨w, e, hwe⟩ := exists_inner_add_eq hB fun x => if P x then -1 else 1
  have hval : ∀ (ε : ℝ) (x : Pt d),
      ⟪u + ε • w, x⟫ - (c - ε * e) = (⟪u, x⟫ - c) + ε * (⟪w, x⟫ + e) :=
    fun ε x => by
      rw [inner_add_left, real_inner_smul_left]
      ring
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hne : ∀ᶠ ε : ℝ in 𝓝[>] 0, u + ε • w ≠ 0 := by
    have h1 : Tendsto (fun ε : ℝ => u + ε • w) (𝓝[>] 0) (𝓝 (u + (0 : ℝ) • w)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    exact h1.eventually_ne (by simpa using hu)
  have hside : ∀ x ∈ U, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (P x → ⟪u, x⟫ ≤ c → ⟪u + ε • w, x⟫ < c - ε * e) ∧
        (¬ P x → c ≤ ⟪u, x⟫ → c - ε * e < ⟪u + ε • w, x⟫) := by
    intro x hx
    have h1 : Tendsto (fun ε : ℝ => (⟪u, x⟫ - c) + ε * (⟪w, x⟫ + e)) (𝓝[>] 0)
        (𝓝 ((⟪u, x⟫ - c) + 0 * (⟪w, x⟫ + e))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul, add_zero] at h1
    rcases lt_trichotomy ⟪u, x⟫ c with h | h | h
    · filter_upwards [h1.eventually_lt_const (sub_neg.2 h)] with ε hε
      exact ⟨fun _ _ => by linarith [hval ε x], fun _ h' => absurd h h'.not_gt⟩
    · have h2 := hwe x (mem_filter.2 ⟨hx, h⟩)
      filter_upwards [hpos] with ε hε
      have h3 := hval ε x
      rw [h2, h] at h3
      refine ⟨fun hP _ => ?_, fun hP _ => ?_⟩
      · rw [ite_eq_left hP] at h3
        linarith
      · rw [ite_eq_right hP] at h3
        linarith
    · filter_upwards [h1.eventually_const_lt (sub_pos.2 h)] with ε hε
      exact ⟨fun _ h' => absurd h h'.not_gt, fun _ _ => by linarith [hval ε x]⟩
  obtain ⟨ε, h1, h2⟩ := (hne.and ((eventually_all_finset U).2 hside)).exists
  exact ⟨u + ε • w, c - ε * e, h1, h2⟩

/-- A hyperplane that bisects the first `d` of `d + 1` finite sets in `ℝ^d`, and that has at most
half of the points of the last set on a given side. -/
private theorem exists_bisecting_with_side (hd : 1 ≤ d) (X : Fin (d + 1) → Finset (Pt d))
    (I : Set (Fin (d + 1))) : ∃ (u : Pt d) (c : ℝ), u ≠ 0 ∧
      (∀ i ∈ I, 2 * #{x ∈ X i | c < ⟪u, x⟫} ≤ #(X i)) ∧
        ∀ i ∉ I, 2 * #{x ∈ X i | ⟪u, x⟫ < c} ≤ #(X i) := by
  classical
  obtain ⟨u, c, hu, h⟩ := exists_bisecting_hyperplane hd fun i => X i.castSucc
  have hlast := card_sides_add (X (Fin.last d)) u c
  have hneg : ∀ x : Pt d, ⟪-u, x⟫ = -⟪u, x⟫ := fun x => inner_neg_left u x
  by_cases hs : 2 * #{x ∈ X (Fin.last d) | c < ⟪u, x⟫} ≤ #(X (Fin.last d)) ↔ Fin.last d ∈ I
  · refine ⟨u, c, hu, fun i => ?_, fun i => ?_⟩ <;>
      refine Fin.lastCases (fun hi => ?_) (fun i _ => ?_) i
    · exact hs.2 hi
    · exact (h i).1
    · have := mt hs.1 hi
      omega
    · exact (h i).2
  · refine ⟨-u, -c, neg_ne_zero.2 hu, fun i => ?_, fun i => ?_⟩ <;>
      refine Fin.lastCases (fun hi => ?_) (fun i _ => ?_) i <;>
      simp only [hneg, neg_lt_neg_iff]
    · have : ¬ 2 * #{x ∈ X (Fin.last d) | c < ⟪u, x⟫} ≤ #(X (Fin.last d)) := fun h' =>
        hs (iff_of_true h' hi)
      omega
    · exact (h i).2
    · by_contra h'
      exact hs (iff_of_false h' hi)
    · exact (h i).1

/-- **The halving step.** Let `X 0, …, X d` be disjoint finite sets in `ℝ^d`, `d ≥ 1`, whose union
is in general position, and let `I` be a set of indices. Then there are subsets `Y i ⊆ X i` with at
least half of the points and a hyperplane that separates the sets `Y i`, `i ∈ I`, strictly from the
sets `Y i`, `i ∉ I`. -/
theorem exists_half_separated (hd : 1 ≤ d) {X : Fin (d + 1) → Finset (Pt d)}
    (hdisj : Pairwise (Disjoint on X)) (hgp : InGeneralPosition (univ.biUnion X))
    (I : Set (Fin (d + 1))) : ∃ Y : Fin (d + 1) → Finset (Pt d),
      (∀ i, Y i ⊆ X i) ∧ (∀ i, #(X i) ≤ 2 * #(Y i)) ∧ ∃ (u : Pt d) (c : ℝ), u ≠ 0 ∧
        (∀ i ∈ I, ∀ x ∈ Y i, ⟪u, x⟫ < c) ∧ ∀ i ∉ I, ∀ x ∈ Y i, c < ⟪u, x⟫ := by
  classical
  obtain ⟨u, c, hu, h1, h2⟩ := exists_bisecting_with_side hd X I
  obtain ⟨u', c', hu', h⟩ := exists_tilt hgp hu c fun x => ∃ i ∈ I, x ∈ X i
  have hU : ∀ i, X i ⊆ univ.biUnion X := fun i => subset_biUnion_of_mem X (mem_univ i)
  refine ⟨fun i => if i ∈ I then {x ∈ X i | ¬ c < ⟪u, x⟫} else {x ∈ X i | ¬ ⟪u, x⟫ < c},
    fun i => ?_, fun i => ?_, u', c', hu', fun i hi x hx => ?_, fun i hi x hx => ?_⟩
  · dsimp only
    split_ifs <;> exact filter_subset _ _
  · dsimp only
    split_ifs with hi
    · have h3 := h1 i hi
      have h4 := card_filter_add_card_filter_not (s := X i) fun x => c < ⟪u, x⟫
      omega
    · have h3 := h2 i hi
      have h4 := card_filter_add_card_filter_not (s := X i) fun x => ⟪u, x⟫ < c
      omega
  · simp only [ite_eq_left hi, mem_filter] at hx
    exact (h x (hU i hx.1)).1 ⟨i, hi, hx.1⟩ (not_lt.1 hx.2)
  · simp only [ite_eq_right hi, mem_filter] at hx
    refine (h x (hU i hx.1)).2 ?_ (not_lt.1 hx.2)
    rintro ⟨j, hj, hxj⟩
    exact disjoint_left.1 (hdisj (ne_of_mem_of_not_mem hj hi)) hxj hx.1

private theorem inGeneralPosition_biUnion_mono [Fintype ι] {X Y : ι → Finset (Pt d)}
    (hgp : InGeneralPosition (univ.biUnion X)) (hY : ∀ i, Y i ⊆ X i) :
    InGeneralPosition (univ.biUnion Y) :=
  hgp.mono (biUnion_mono fun i _ => hY i)

/-- **Separation of all subfamilies.** Let `X 0, …, X d` be disjoint finite sets in `ℝ^d`, `d ≥ 1`,
whose union is in general position. Then there are subsets `Y i ⊆ X i` with at least the fraction
`2^(-(2^d - 1))` of the points such that for every set `I` of indices with `I ≠ ∅` and `Iᶜ ≠ ∅` a
hyperplane separates the sets `Y i`, `i ∈ I`, strictly from the sets `Y i`, `i ∉ I`. -/
theorem exists_subset_forall_separated (hd : 1 ≤ d) {X : Fin (d + 1) → Finset (Pt d)}
    (hdisj : Pairwise (Disjoint on X)) (hgp : InGeneralPosition (univ.biUnion X)) :
    ∃ Y : Fin (d + 1) → Finset (Pt d), (∀ i, Y i ⊆ X i) ∧
      (∀ i, #(X i) ≤ 2 ^ (2 ^ d - 1) * #(Y i)) ∧
        ∀ I : Set (Fin (d + 1)), I.Nonempty → Iᶜ.Nonempty → ∃ (u : Pt d) (c : ℝ), u ≠ 0 ∧
          (∀ i ∈ I, ∀ x ∈ Y i, ⟪u, x⟫ < c) ∧ ∀ i ∉ I, ∀ x ∈ Y i, c < ⟪u, x⟫ := by
  classical
  have key : ∀ F : Finset (Finset (Fin (d + 1))), ∃ Y : Fin (d + 1) → Finset (Pt d),
      (∀ i, Y i ⊆ X i) ∧ (∀ i, #(X i) ≤ 2 ^ #F * #(Y i)) ∧
        ∀ I ∈ F, ∃ (u : Pt d) (c : ℝ), u ≠ 0 ∧ (∀ i ∈ I, ∀ x ∈ Y i, ⟪u, x⟫ < c) ∧
          ∀ i ∉ I, ∀ x ∈ Y i, c < ⟪u, x⟫ := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨X, fun i => Subset.rfl, fun i => by simp, by simp⟩
    | insert I F hI ih =>
      obtain ⟨Y, hY, hcard, hsep⟩ := ih
      obtain ⟨Z, hZ, hcard', u, c, hu, h1, h2⟩ := exists_half_separated hd
        (fun i j hij => disjoint_of_subset_left (hY i)
          (disjoint_of_subset_right (hY j) (hdisj hij)))
        (inGeneralPosition_biUnion_mono hgp hY) (I : Set (Fin (d + 1)))
      refine ⟨Z, fun i => (hZ i).trans (hY i), fun i => ?_, fun J hJ => ?_⟩
      · rw [card_insert_of_notMem hI, pow_succ, mul_assoc]
        exact (hcard i).trans (Nat.mul_le_mul_left _ (hcard' i))
      · rcases mem_insert.1 hJ with rfl | hJ
        · exact ⟨u, c, hu, by simpa using h1, by simpa using h2⟩
        · obtain ⟨u, c, hu, h1, h2⟩ := hsep J hJ
          exact ⟨u, c, hu, fun i hi x hx => h1 i hi x (hZ i hx),
            fun i hi x hx => h2 i hi x (hZ i hx)⟩
  -- the sets of indices that do not contain the last index
  obtain ⟨Y, hY, hcard, hsep⟩ := key ((univ.erase (Fin.last d)).powerset.erase ∅)
  have hF : #((univ.erase (Fin.last d)).powerset.erase ∅) = 2 ^ d - 1 := by
    rw [card_erase_of_mem (empty_mem_powerset _), card_powerset, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  rw [hF] at hcard
  refine ⟨Y, hY, hcard, fun I hI hI' => ?_⟩
  by_cases hl : Fin.last d ∈ I
  · obtain ⟨u, c, hu, h1, h2⟩ := hsep Iᶜ.toFinset (by
      simp only [mem_erase, mem_powerset, subset_iff, Set.mem_toFinset, mem_univ, and_true]
      refine ⟨?_, fun i hi h => hi (h ▸ hl)⟩
      rwa [Ne, Set.toFinset_eq_empty, ← Ne, ← Set.nonempty_iff_ne_empty])
    refine ⟨-u, -c, neg_ne_zero.2 hu, fun i hi x hx => ?_, fun i hi x hx => ?_⟩ <;>
      rw [inner_neg_left, neg_lt_neg_iff]
    · exact h2 i (by simpa using hi) x hx
    · exact h1 i (by simpa using hi) x hx
  · obtain ⟨u, c, hu, h1, h2⟩ := hsep I.toFinset (by
      simp only [mem_erase, mem_powerset, subset_iff, Set.mem_toFinset, mem_univ, and_true]
      refine ⟨?_, fun i hi h => hl (h ▸ hi)⟩
      rwa [Ne, Set.toFinset_eq_empty, ← Ne, ← Set.nonempty_iff_ne_empty])
    exact ⟨u, c, hu, fun i hi => h1 i (by simpa using hi), fun i hi => h2 i (by simpa using hi)⟩

/-! ### The same-type lemma -/

/-- **The same-type lemma for `d + 1` sets.** Let `X 0, …, X d` be disjoint finite sets in `ℝ^d`
whose union is in general position. Then there are subsets `Y i ⊆ X i` with same-type transversals
and with at least the fraction `2^(-(2^d - 1))` of the points. -/
theorem exists_subset_hasSameTypeTransversals_of_fin {X : Fin (d + 1) → Finset (Pt d)}
    (hdisj : Pairwise (Disjoint on X)) (hgp : InGeneralPosition (univ.biUnion X)) :
    ∃ Y : Fin (d + 1) → Finset (Pt d), (∀ i, Y i ⊆ X i) ∧
      (∀ i, #(X i) ≤ 2 ^ (2 ^ d - 1) * #(Y i)) ∧
        HasSameTypeTransversals fun i => (Y i : Set (Pt d)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨X, fun i => Subset.rfl, fun i => by simp, fun y y' _ _ =>
      congrArg orderType (Subsingleton.elim y y')⟩
  · obtain ⟨Y, h1, h2, h3⟩ := exists_subset_forall_separated hd hdisj hgp
    refine ⟨Y, h1, h2, hasSameTypeTransversals_of_forall_separated fun I hI hI' => ?_⟩
    obtain ⟨u, c, -, h⟩ := h3 I hI hI'
    exact ⟨innerₛₗ ℝ u, c, h⟩

/-- The number of subsets of `d + 1` elements that contain a given element. -/
private theorem card_filter_mem_powersetCard [Fintype ι] [DecidableEq ι] (i : ι) :
    #{s ∈ powersetCard (d + 1) (univ : Finset ι) | i ∈ s} = (Fintype.card ι - 1).choose d := by
  have h1 := card_filter_powersetCard_subset {i} (univ : Finset ι) (d + 1) (subset_univ _)
    (by simp)
  simpa using h1

/-- **The same-type lemma** (I. Bárány and P. Valtr). Let `X i` be `m` disjoint finite sets in `ℝ^d`
whose union is in general position. Then there are subsets `Y i ⊆ X i` with same-type transversals
such that `|Y i| ≥ c |X i|` with `c = 2^(-(2^d - 1) C(m - 1, d))`. -/
theorem exists_subset_hasSameTypeTransversals [Fintype ι] {X : ι → Finset (Pt d)}
    (hdisj : Pairwise (Disjoint on X)) (hgp : InGeneralPosition (univ.biUnion X)) :
    ∃ Y : ι → Finset (Pt d), (∀ i, Y i ⊆ X i) ∧
      (∀ i, #(X i) ≤ 2 ^ ((2 ^ d - 1) * (Fintype.card ι - 1).choose d) * #(Y i)) ∧
        HasSameTypeTransversals fun i => (Y i : Set (Pt d)) := by
  classical
  have key : ∀ F : Finset (Finset ι), (∀ s ∈ F, #s = d + 1) → ∃ Y : ι → Finset (Pt d),
      (∀ i, Y i ⊆ X i) ∧ (∀ i, #(X i) ≤ 2 ^ ((2 ^ d - 1) * #{s ∈ F | i ∈ s}) * #(Y i)) ∧
        ∀ s ∈ F, ∃ t : Fin (d + 1) → ι, Set.range t = s ∧
          HasSameTypeTransversals fun j => (Y (t j) : Set (Pt d)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨X, fun i => Subset.rfl, fun i => by simp, by simp⟩
    | insert s F hs ih =>
      intro hF
      obtain ⟨Y, hY, hcard, hsame⟩ := ih fun r hr => hF r (mem_insert_of_mem hr)
      let e : Fin (d + 1) ≃ s := (s.equivFinOfCardEq (hF s (mem_insert_self s F))).symm
      have he : Injective fun j => (e j : ι) := Subtype.val_injective.comp e.injective
      obtain ⟨Z, hZ, hcard', hsame'⟩ := exists_subset_hasSameTypeTransversals_of_fin
        (X := fun j => Y (e j))
        (fun i j hij => disjoint_of_subset_left (hY _)
          (disjoint_of_subset_right (hY _) (hdisj (he.ne hij))))
        ((inGeneralPosition_biUnion_mono hgp hY).mono (biUnion_subset.2 fun j _ =>
          subset_biUnion_of_mem Y (mem_univ (e j : ι))))
      -- the sets with an index in `s` are replaced
      let W : ι → Finset (Pt d) := fun i => if h : i ∈ s then Z (e.symm ⟨i, h⟩) else Y i
      have hW : ∀ j, W (e j) = Z j := fun j => by simp [W]
      have hWY : ∀ i, W i ⊆ Y i := fun i => by
        by_cases hi : i ∈ s
        · obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
          have hj' : (e j : ι) = i := congrArg Subtype.val hj
          rw [← hj', hW]
          exact hZ j
        · simp [W, hi]
      refine ⟨W, fun i => (hWY i).trans (hY i), fun i => ?_, fun r hr => ?_⟩
      · by_cases hi : i ∈ s
        · obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
          have hj' : (e j : ι) = i := congrArg Subtype.val hj
          rw [filter_insert, ite_eq_left hi, card_insert_of_notMem fun h => hs (mem_filter.1 h).1,
            mul_add, mul_one, pow_add, mul_assoc]
          refine (hcard i).trans (Nat.mul_le_mul_left _ ?_)
          rw [← hj', hW]
          exact hcard' j
        · rw [filter_insert, ite_eq_right hi]
          simpa [W, hi] using hcard i
      · rcases mem_insert.1 hr with rfl | hr
        · refine ⟨fun j => e j, ?_, by simpa only [hW] using hsame'⟩
          ext i
          exact ⟨fun ⟨j, hj⟩ => hj ▸ (e j).2, fun hi => ⟨e.symm ⟨i, hi⟩, by simp⟩⟩
        · obtain ⟨t, ht, h⟩ := hsame r hr
          exact ⟨t, ht, h.mono fun j => coe_subset.2 (hWY _)⟩
  obtain ⟨Y, hY, hcard, hsame⟩ := key (powersetCard (d + 1) univ) fun s hs =>
    (mem_powersetCard.1 hs).2
  refine ⟨Y, hY, fun i => by simpa only [card_filter_mem_powersetCard] using hcard i,
    fun y y' hy hy' => funext fun t => ?_⟩
  by_cases ht : Injective t
  · obtain ⟨t', ht', h⟩ := hsame (univ.image t) (mem_powersetCard.2 ⟨subset_univ _, by
      rw [card_image_of_injective _ ht, card_univ, Fintype.card_fin]⟩)
    refine orderType_apply_congr_of_range_eq ht (t := t') (by simpa using ht') ?_
    exact congrFun (h (y := y ∘ t') (y' := y' ∘ t') (fun j => hy _) fun j => hy' _) id
  · rw [orderType_eq_zero y ht, orderType_eq_zero y' ht]

end TopComb.OrderTypes
