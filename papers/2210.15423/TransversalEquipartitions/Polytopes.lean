module

public import TransversalEquipartitions.Finite
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Finset.Union
public import TopComb.Kneser.Family

/-!
# Transversals of finite convex families

Dolnikov's theorem for polytopes (Theorem 1.2 of arXiv:2210.15423) and its discrete
ham-sandwich consequence (Theorem 1.1).
-/

@[expose] public section
noncomputable section

open Set TopComb
open scoped RealInnerProductSpace

namespace TransversalEquipartitions

variable {d : ℕ}

/-- Theorem 1.2 of arXiv:2210.15423 (Dolnikov): intersecting families of polytopes
admit a common affine hyperplane transversal. -/
theorem theorem_1_2 (hd : 1 ≤ d) (P : Fin d → Finset (Finset (Pt d)))
    (hint : ∀ i, ∀ A ∈ P i, ∀ B ∈ P i,
      (convexHull ℝ (A : Set (Pt d)) ∩ convexHull ℝ (B : Set (Pt d))).Nonempty) :
    ∃ (u : Pt d) (c : ℝ), u ≠ 0 ∧
      ∀ i, ∀ A ∈ P i, ∃ z ∈ convexHull ℝ (A : Set (Pt d)), ⟪u, z⟫ = c := by
  classical
  let Q (i : Fin d) := {A // A ∈ P i}
  have hpoint (i : Fin d) (A B : Q i) :
      ∃ z, z ∈ convexHull ℝ (A.val : Set (Pt d)) ∧
        z ∈ convexHull ℝ (B.val : Set (Pt d)) := hint i A.val A.property B.val B.property
  choose z hz using hpoint
  let expand (i : Fin d) (A : Q i) : Finset (Pt d) :=
    A.val ∪ Finset.univ.image (z i A) ∪ Finset.univ.image (fun B => z i B A)
  have hexpand (i : Fin d) (A : Q i) :
      convexHull ℝ (expand i A : Set (Pt d)) ⊆ convexHull ℝ (A.val : Set (Pt d)) := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact subset_convexHull ℝ _ hx
      · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hx
        exact (hz i A B).1
    · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hz i B A).2
  let R : Finset (Finset (Pt d)) :=
    Finset.univ.biUnion (fun i => Finset.univ.image (expand i))
  have hχ : FamilyColorable 2 d (R : Set (Finset (Pt d))) := by
    apply (familyColorable_iff_cover (by decide)).mpr
    refine ⟨fun i => Set.range (expand i), ?_, ?_⟩
    · intro i
      apply noDisjointFamily_two_iff.mpr
      rintro A ⟨A, rfl⟩ B ⟨B, rfl⟩ hdis
      have hA : z i A B ∈ expand i A :=
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨B, Finset.mem_univ _, rfl⟩))
      have hB : z i A B ∈ expand i B :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨A, Finset.mem_univ _, rfl⟩)
      exact Finset.disjoint_left.mp hdis hA hB
    · intro A hA
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hA
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hi
      exact Set.mem_iUnion.mpr ⟨i, B, rfl⟩
  obtain ⟨u, c, hu, hall⟩ := proposition_2_2_finset hd R hχ
  refine ⟨u, c, hu, ?_⟩
  intro i A hA
  let B : Q i := ⟨A, hA⟩
  have hB : expand i B ∈ R := Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨B, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨x, hx, hc⟩ := hall (expand i B) hB
  exact ⟨x, hexpand i B hx, hc⟩

/-- Theorem 1.1 of arXiv:2210.15423: a single hyperplane bisects `d` finite point sets
in `ℝ^d`, with points on the hyperplane excluded from both counts. -/
theorem theorem_1_1 (hd : 1 ≤ d) (X : Fin d → Finset (Pt d)) :
    ∃ (u : Pt d) (c : ℝ), u ≠ 0 ∧ ∀ i,
      2 * ((X i).filter fun x => c < ⟪u, x⟫).card ≤ (X i).card ∧
        2 * ((X i).filter fun x => ⟪u, x⟫ < c).card ≤ (X i).card := by
  classical
  let P (i : Fin d) : Finset (Finset (Pt d)) :=
    (X i).powerset.filter (fun A => (X i).card < 2 * A.card)
  have hmem {i : Fin d} {A : Finset (Pt d)} :
      A ∈ P i ↔ A ⊆ X i ∧ (X i).card < 2 * A.card := by
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
  have hint : ∀ i, ∀ A ∈ P i, ∀ B ∈ P i,
      (convexHull ℝ (A : Set (Pt d)) ∩ convexHull ℝ (B : Set (Pt d))).Nonempty := by
    intro i A hA B hB
    obtain ⟨hAX, hAc⟩ := hmem.mp hA
    obtain ⟨hBX, hBc⟩ := hmem.mp hB
    have hdis : ¬ Disjoint A B := by
      intro h
      have hc : A.card + B.card ≤ (X i).card := by
        rw [← Finset.card_union_of_disjoint h]
        exact Finset.card_le_card (Finset.union_subset hAX hBX)
      omega
    obtain ⟨x, hxA, hxB⟩ := Finset.not_disjoint_iff.mp hdis
    exact ⟨x, subset_convexHull ℝ _ hxA, subset_convexHull ℝ _ hxB⟩
  obtain ⟨u, c, hu, hall⟩ := theorem_1_2 hd P hint
  refine ⟨u, c, hu, ?_⟩
  intro i
  constructor
  · by_contra hn
    have hA : (X i).filter (fun x => c < ⟪u, x⟫) ∈ P i :=
      hmem.mpr ⟨Finset.filter_subset _ _, Nat.lt_of_not_ge hn⟩
    obtain ⟨z, hz, hc⟩ := hall i _ hA
    have hhalf : convexHull ℝ (((X i).filter (fun x => c < ⟪u, x⟫)) : Set (Pt d)) ⊆
        {z | c < ⟪u, z⟫} := by
      apply convexHull_min
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · exact convex_halfSpace_gt (innerₗ (Pt d) u).isLinear c
    have hlt := hhalf hz
    exact (ne_of_gt hlt) hc
  · by_contra hn
    have hA : (X i).filter (fun x => ⟪u, x⟫ < c) ∈ P i :=
      hmem.mpr ⟨Finset.filter_subset _ _, Nat.lt_of_not_ge hn⟩
    obtain ⟨z, hz, hc⟩ := hall i _ hA
    have hhalf : convexHull ℝ (((X i).filter (fun x => ⟪u, x⟫ < c)) : Set (Pt d)) ⊆
        {z | ⟪u, z⟫ < c} := by
      apply convexHull_min
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · exact convex_halfSpace_lt (innerₗ (Pt d) u).isLinear c
    have hlt := hhalf hz
    exact (ne_of_lt hlt) hc

end TransversalEquipartitions
