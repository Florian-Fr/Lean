module

public import TopComb.Convex.GeneralPositionBisection

/-!
# Rainbow partitions with disjoint convex hulls

Theorem 3.2.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003; Akiyama and
Alon): if `A₁, …, A_d ⊆ ℝ^d` are disjoint sets of `n` points each (colors) in general position,
their union can be partitioned into `n` rainbow `d`-tuples (one point of each color) with pairwise
disjoint convex hulls (`exists_rainbow_partition`). A partition into rainbow tuples is a finite
set `P` of maps `t : Fin d → ℝ^d` with `t i ∈ Aᵢ`, such that every point of `Aᵢ` is `t i` for
exactly one `t ∈ P`.

As in the book, the proof is by induction on `n`: a hyperplane from the general position ham
sandwich theorem (`exists_bisecting_hyperplane_of_generalPosition`) leaves `⌊n/2⌋` points of
each color on each side and, for odd `n`, one point of each color on itself; these form one tuple,
and the two sides are partitioned by induction. Hulls of tuples from different sides lie in the
two open half-spaces, the hull of the middle tuple in the hyperplane.
-/

@[expose] public section

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace TopComb.Transversal

variable {d : ℕ}

theorem InGeneralPosition.mono {U V : Finset (Pt d)} (h : InGeneralPosition V) (hUV : U ⊆ V) :
    InGeneralPosition U :=
  fun S hS hcard => h S (hS.trans hUV) hcard

/-- `P` is a partition of `A₁ ∪ ⋯ ∪ A_d` into rainbow `d`-tuples with pairwise disjoint convex
hulls. -/
def IsRainbowPartition (A : Fin d → Finset (Pt d)) (P : Finset (Fin d → Pt d)) : Prop :=
  (∀ t ∈ P, ∀ i, t i ∈ A i) ∧ (∀ i, ∀ x ∈ A i, ∃! t, t ∈ P ∧ t i = x) ∧
    (P : Set (Fin d → Pt d)).PairwiseDisjoint fun t => convexHull ℝ (Set.range t)

/-- A tuple with all points in a convex set has its hull there. -/
theorem convexHull_range_subset {t : Fin d → Pt d} {R : Set (Pt d)} (hR : Convex ℝ R)
    (ht : ∀ i, t i ∈ R) : convexHull ℝ (Set.range t) ⊆ R :=
  convexHull_min (Set.range_subset_iff.mpr ht) hR

/-- **Akiyama–Alon** (Theorem 3.2.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem*), for sets in
general position in the sense that any at most `d + 1` points of the union are affinely
independent. -/
theorem exists_rainbowPartition_of_generalPosition (A : Fin d → Finset (Pt d)) {n : ℕ}
    (hcard : ∀ i, (A i).card = n) (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hgp : InGeneralPosition (univ.biUnion A)) : ∃ P, IsRainbowPartition A P := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), fun i => i.elim0,
      by simp⟩
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), fun i x hx => ?_, by simp⟩
    rw [Finset.card_eq_zero.mp (hcard i)] at hx
    exact absurd hx (Finset.notMem_empty _)
  obtain ⟨u, c, hu, hbis⟩ := exists_bisecting_hyperplane_of_generalPosition hd A hdisj hgp
  let Ap : Fin d → Finset (Pt d) := fun i => (A i).filter fun x => c < ⟪u, x⟫
  let Am : Fin d → Finset (Pt d) := fun i => (A i).filter fun x => ⟪u, x⟫ < c
  let A0 : Fin d → Finset (Pt d) := fun i => (A i).filter fun x => ⟪u, x⟫ = c
  have hsub : ∀ (B : Fin d → Finset (Pt d)), (∀ i, B i ⊆ A i) →
      (Pairwise fun i j => Disjoint (B i) (B j)) ∧ InGeneralPosition (univ.biUnion B) :=
    fun B hB => ⟨fun i j hij => Finset.disjoint_of_subset_left (hB i)
        (Finset.disjoint_of_subset_right (hB j) (hdisj hij)),
      hgp.mono (Finset.biUnion_mono fun i _ => hB i)⟩
  obtain ⟨Pp, hPp⟩ := ih (n / 2) (Nat.div_lt_self hn one_lt_two) Ap (fun i => (hbis i).1.trans
    (by rw [hcard i])) (hsub Ap fun i => Finset.filter_subset _ _).1
    (hsub Ap fun i => Finset.filter_subset _ _).2
  obtain ⟨Pm, hPm⟩ := ih (n / 2) (Nat.div_lt_self hn one_lt_two) Am (fun i => (hbis i).2.1.trans
    (by rw [hcard i])) (hsub Am fun i => Finset.filter_subset _ _).1
    (hsub Am fun i => Finset.filter_subset _ _).2
  -- the points on the hyperplane: `n % 2` of each color
  have hA0 : ∀ i, (A0 i).card = n % 2 := fun i => by
    have := card_sides_add (A i) u c
    have h1 := (hbis i).1
    have h2 := (hbis i).2.1
    rw [hcard i] at this h1 h2
    simp only [A0]
    omega
  -- the middle tuple
  let P0 : Finset (Fin d → Pt d) :=
    if h : n % 2 = 1 then
      {fun i => (Finset.card_eq_one.mp ((hA0 i).trans h)).choose}
    else ∅
  have hP0 : ∀ t ∈ P0, ∀ i, t i ∈ A0 i := by
    intro t ht i
    simp only [P0] at ht
    split_ifs at ht with h
    · rw [Finset.mem_singleton.mp ht]
      have := (Finset.card_eq_one.mp ((hA0 i).trans h)).choose_spec
      rw [this]
      exact Finset.mem_singleton_self _
    · exact absurd ht (Finset.notMem_empty _)
  have hP0ex : ∀ i, ∀ x ∈ A0 i, ∃ t ∈ P0, t i = x := by
    intro i x hx
    have h : n % 2 = 1 := by
      have := hA0 i
      have : 0 < (A0 i).card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    refine ⟨_, by simp only [P0, dite_eq_left h]; exact Finset.mem_singleton_self _, ?_⟩
    have := (Finset.card_eq_one.mp ((hA0 i).trans h)).choose_spec
    rw [this] at hx
    exact (Finset.mem_singleton.mp hx).symm
  have hP0card : P0.card ≤ 1 := by
    simp only [P0]
    split_ifs <;> simp
  -- the three regions
  let Rp : Set (Pt d) := {x | c < ⟪u, x⟫}
  let Rm : Set (Pt d) := {x | ⟪u, x⟫ < c}
  let R0 : Set (Pt d) := {x | ⟪u, x⟫ = c}
  have hRp : Convex ℝ Rp := convex_halfSpace_gt (innerₗ (Pt d) u).isLinear c
  have hRm : Convex ℝ Rm := convex_halfSpace_lt (innerₗ (Pt d) u).isLinear c
  have hR0 : Convex ℝ R0 := convex_hyperplane (innerₗ (Pt d) u).isLinear c
  have hhullp : ∀ t ∈ Pp, convexHull ℝ (Set.range t) ⊆ Rp := fun t ht =>
    convexHull_range_subset hRp fun i => (Finset.mem_filter.mp (hPp.1 t ht i)).2
  have hhullm : ∀ t ∈ Pm, convexHull ℝ (Set.range t) ⊆ Rm := fun t ht =>
    convexHull_range_subset hRm fun i => (Finset.mem_filter.mp (hPm.1 t ht i)).2
  have hhull0 : ∀ t ∈ P0, convexHull ℝ (Set.range t) ⊆ R0 := fun t ht =>
    convexHull_range_subset hR0 fun i => (Finset.mem_filter.mp (hP0 t ht i)).2
  have hdpm : Disjoint Rp Rm := Set.disjoint_left.mpr fun x (h1 : c < _) (h2 : _ < c) => by
    linarith
  have hdp0 : Disjoint Rp R0 := Set.disjoint_left.mpr fun x (h1 : c < _) (h2 : _ = c) => by
    linarith
  have hdm0 : Disjoint Rm R0 := Set.disjoint_left.mpr fun x (h1 : _ < c) (h2 : _ = c) => by
    linarith
  refine ⟨Pp ∪ Pm ∪ P0, ?_, ?_, ?_⟩
  · intro t ht i
    rcases Finset.mem_union.mp ht with ht | ht
    · rcases Finset.mem_union.mp ht with ht | ht
      · exact (Finset.mem_filter.mp (hPp.1 t ht i)).1
      · exact (Finset.mem_filter.mp (hPm.1 t ht i)).1
    · exact (Finset.mem_filter.mp (hP0 t ht i)).1
  · intro i x hx
    -- the tuples of the other parts do not contain `x`
    have hp : ∀ t ∈ Pp, t i ∈ Rp := fun t ht => (Finset.mem_filter.mp (hPp.1 t ht i)).2
    have hm : ∀ t ∈ Pm, t i ∈ Rm := fun t ht => (Finset.mem_filter.mp (hPm.1 t ht i)).2
    have h0 : ∀ t ∈ P0, t i ∈ R0 := fun t ht => (Finset.mem_filter.mp (hP0 t ht i)).2
    have hmem : ∀ t, t ∈ Pp ∪ Pm ∪ P0 ↔ t ∈ Pp ∨ t ∈ Pm ∨ t ∈ P0 := fun t => by
      simp
    rcases lt_trichotomy ⟪u, x⟫ c with h | h | h
    · obtain ⟨t, ⟨ht, hti⟩, huniq⟩ := hPm.2.1 i x (Finset.mem_filter.mpr ⟨hx, h⟩)
      refine ⟨t, ⟨(hmem t).mpr (Or.inr (Or.inl ht)), hti⟩, fun t' ⟨ht', hti'⟩ => ?_⟩
      rcases (hmem t').mp ht' with h' | h' | h'
      · have := hp t' h'
        rw [hti'] at this
        change c < ⟪u, x⟫ at this
        linarith
      · exact huniq t' ⟨h', hti'⟩
      · have := h0 t' h'
        rw [hti'] at this
        change ⟪u, x⟫ = c at this
        linarith
    · obtain ⟨t, ht, hti⟩ := hP0ex i x (Finset.mem_filter.mpr ⟨hx, h⟩)
      refine ⟨t, ⟨(hmem t).mpr (Or.inr (Or.inr ht)), hti⟩, fun t' ⟨ht', hti'⟩ => ?_⟩
      rcases (hmem t').mp ht' with h' | h' | h'
      · have := hp t' h'
        rw [hti'] at this
        change c < ⟪u, x⟫ at this
        linarith
      · have := hm t' h'
        rw [hti'] at this
        change ⟪u, x⟫ < c at this
        linarith
      · exact Finset.card_le_one.mp hP0card t' h' t ht
    · obtain ⟨t, ⟨ht, hti⟩, huniq⟩ := hPp.2.1 i x (Finset.mem_filter.mpr ⟨hx, h⟩)
      refine ⟨t, ⟨(hmem t).mpr (Or.inl ht), hti⟩, fun t' ⟨ht', hti'⟩ => ?_⟩
      rcases (hmem t').mp ht' with h' | h' | h'
      · exact huniq t' ⟨h', hti'⟩
      · have := hm t' h'
        rw [hti'] at this
        change ⟪u, x⟫ < c at this
        linarith
      · have := h0 t' h'
        rw [hti'] at this
        change ⟪u, x⟫ = c at this
        linarith
  · intro t ht t' ht' hne
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at ht ht'
    rcases ht with (ht | ht) | ht <;> rcases ht' with (ht' | ht') | ht'
    · exact hPp.2.2 ht ht' hne
    · exact hdpm.mono (hhullp t ht) (hhullm t' ht')
    · exact hdp0.mono (hhullp t ht) (hhull0 t' ht')
    · exact hdpm.symm.mono (hhullm t ht) (hhullp t' ht')
    · exact hPm.2.2 ht ht' hne
    · exact hdm0.mono (hhullm t ht) (hhull0 t' ht')
    · exact hdp0.symm.mono (hhull0 t ht) (hhullp t' ht')
    · exact hdm0.symm.mono (hhull0 t ht) (hhullm t' ht')
    · exact absurd (Finset.card_le_one.mp hP0card t ht t' ht') hne

/-- **Akiyama–Alon** (Theorem 3.2.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem*): disjoint
sets `A₁, …, A_d ⊆ ℝ^d` of `n` points each, with no `d + 1` points of their union on a common
hyperplane, have a partition of their union into rainbow `d`-tuples with pairwise disjoint convex
hulls. -/
theorem exists_rainbowPartition (A : Fin d → Finset (Pt d)) {n : ℕ}
    (hcard : ∀ i, (A i).card = n) (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hgp : ∀ u : Pt d, u ≠ 0 → ∀ c, ((univ.biUnion A).filter fun x => ⟪u, x⟫ = c).card ≤ d) :
    ∃ P, IsRainbowPartition A P := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), fun i => i.elim0, by simp⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · refine exists_rainbowPartition_of_generalPosition A hcard hdisj fun S hS _ => ?_
      have hU : univ.biUnion A = ∅ := by
        ext x
        simp [Finset.card_eq_zero.mp (hcard _)]
      rw [hU, Finset.subset_empty] at hS
      subst hS
      exact affineIndependent_of_subsingleton ℝ _
    · -- one tuple
      choose p hp using fun i => Finset.card_eq_one.mp (hcard i)
      refine ⟨{p}, fun t ht i => ?_, fun i x hx => ⟨p, ⟨Finset.mem_singleton_self _, ?_⟩,
        fun t ⟨ht, _⟩ => Finset.mem_singleton.mp ht⟩, by simp⟩
      · rw [Finset.mem_singleton.mp ht, hp i]
        exact Finset.mem_singleton_self _
      · rw [hp i] at hx
        exact (Finset.mem_singleton.mp hx).symm
  · refine exists_rainbowPartition_of_generalPosition A hcard hdisj
      (inGeneralPosition_of_card_hyperplane_le ?_ hgp)
    rw [Finset.card_biUnion fun i _ j _ hij => hdisj hij]
    simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith

end TopComb.Transversal
