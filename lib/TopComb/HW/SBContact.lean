module

public import TopComb.HW.Trace
public import TopComb.MW.Global.Ball.Generic
public import TopComb.Unknot.PointCollapse
public import TopComb.Polytope.Simplex
public import TopComb.PLTop.Star

@[expose] public section

/-!
# The single-ball proof of Step B: Lemma 2, the collapsible contact set (cases without new theory)

Lemma 2 of the single-ball proof of Step B of the PL Haefliger–Weber theorem.

**Lemma 2.** Let `ρ` be a nonempty face of `Δ_N`, `k ≥ 0`, and `L₀ ⊆ face ρ` a compact polyhedron
of dimension `≤ k - 1`. Then a compact polyhedron `A` with `L₀ ⊆ A ⊆ face ρ` and `dim A ≤ k`
collapses onto a point (`CollapsibleContactStmt`).

This file proves the three cases that need no new collapse theory:

* `exists_contact_of_empty`: `L₀ = ∅`; a point of `face ρ`;
* `exists_contact_of_card_le`: `dim ρ ≤ k`; the whole face, a simplex, collapses onto a vertex;
* `exists_contact_of_two_mul_le`: `2k ≤ dim ρ`; the straight cone on `L₀` from an apex in the open
  face off the joins `Pᵢ ⊔ Pⱼ` of the affine subspaces covering `L₀` is cone-injective, so it
  collapses onto its apex (`collapses_coneSet`).

`collapsibleContact_of_cases` collects them. The remaining case, `k < dim ρ < 2k` (`2 ≤ k`), needs
the radial collapse of a star-shaped polyhedron (`HW/SBContactStar.lean`).
-/

noncomputable section

open Set Finset Module

namespace TopComb.HW

variable {N : ℕ}

/-- **Lemma 2 of the single-ball proof** (the collapsible contact set): a compact polyhedron
`L₀ ⊆ face ρ` of dimension `≤ k - 1` lies in a collapsible compact polyhedron `A ⊆ face ρ` of
dimension `≤ k`. -/
def CollapsibleContactStmt : Prop :=
  ∀ (N : ℕ) (ρ : Finset (Fin (N + 1))) (L₀ : Set (Fin (N + 1) → ℝ)) (k : ℤ), ρ.Nonempty →
    0 ≤ k → IsCompactPolyhedron L₀ → L₀ ⊆ face ρ → DimLE L₀ (k - 1) →
    ∃ A : Set (Fin (N + 1) → ℝ), IsCompactPolyhedron A ∧ L₀ ⊆ A ∧ A ⊆ face ρ ∧ DimLE A k ∧
      ∃ a ∈ A, Collapses A {a}

/-! ### Elementary facts -/

/-- A point has dimension `≤ k` for every `k ≥ 0`. -/
theorem dimLE_singleton_of_nonneg {M : ℕ} (a : Fin M → ℝ) {k : ℤ} (hk : 0 ≤ k) :
    DimLE ({a} : Set (Fin M → ℝ)) k := by
  refine dimLE_of_subset (P := affineSpan ℝ {a}) (subset_affineSpan ℝ _) ?_
  rw [direction_affineSpan, vectorSpan_singleton, finrank_bot]
  exact_mod_cast hk

/-- A closed face of `Δ_N` collapses onto a point of it. -/
theorem exists_collapses_face {ρ : Finset (Fin (N + 1))} (hρ : ρ.Nonempty) :
    ∃ a ∈ face ρ, Collapses (face ρ) {a} := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, #ρ = m + 1 := ⟨#ρ - 1, by have := hρ.card_pos; omega⟩
  let c : Fin (m + 1) → Fin (N + 1) → ℝ := fun j => Pi.single (ρ.orderEmbOfFin hm j) 1
  have hc : AffineIndependent ℝ c :=
    (Polytope.affineIndependent_single (N := N)).comp_embedding (ρ.orderEmbOfFin hm).toEmbedding
  have hrange : range c = (fun v : Fin (N + 1) => (Pi.single v 1 : Fin (N + 1) → ℝ)) '' ρ := by
    have : c = (fun v : Fin (N + 1) => (Pi.single v 1 : Fin (N + 1) → ℝ)) ∘
        (ρ.orderEmbOfFin hm) := rfl
    rw [this, range_comp]
    congr 1
    exact Finset.range_orderEmbOfFin ρ hm
  have hface : face ρ = convexHull ℝ (range c) := by rw [hrange, face_eq_convexHull]
  refine ⟨c 0, hface ▸ subset_convexHull ℝ _ (mem_range_self 0), ?_⟩
  rw [hface]
  exact collapses_convexHull_point hc (subset_convexHull ℝ _ (mem_range_self 0))

/-- A closed face of `Δ_N` has dimension `≤ #ρ - 1`. -/
theorem dimLE_face {ρ : Finset (Fin (N + 1))} (hρ : ρ.Nonempty) :
    DimLE (face ρ) ((#ρ : ℤ) - 1) := by
  refine dimLE_of_subset (P := affineSpan ℝ (face ρ)) (subset_affineSpan ℝ _) ?_
  rw [direction_affineSpan]
  have h := (isPolytopeLE_face hρ).2.2
  have := hρ.card_pos
  omega

/-- The cone from a point of a face on a subset of the face lies in the face. -/
theorem coneSet_subset_face {ρ : Finset (Fin (N + 1))} {a : Fin (N + 1) → ℝ} (ha : a ∈ face ρ)
    {L : Set (Fin (N + 1) → ℝ)} (hL : L ⊆ face ρ) : coneSet a L ⊆ face ρ := by
  rintro _ ⟨y, hy, t, ht, rfl⟩
  exact (isConvexPolyhedron_face ρ).convex (hL hy) ha ht.1 (by linarith [ht.2]) (by ring)

/-! ### The three cases -/

/-- **Lemma 2, `L₀ = ∅`**: a point of the face. -/
theorem exists_contact_of_empty {ρ : Finset (Fin (N + 1))} (hρ : ρ.Nonempty) {k : ℤ}
    (hk : 0 ≤ k) :
    ∃ A : Set (Fin (N + 1) → ℝ), IsCompactPolyhedron A ∧ ∅ ⊆ A ∧ A ⊆ face ρ ∧ DimLE A k ∧
      ∃ a ∈ A, Collapses A {a} := by
  obtain ⟨a, ha, -⟩ := MW.exists_mem_openFace_forall_notMem hρ ∅ (by simp)
  have hcol : Collapses ({a} : Set (Fin (N + 1) → ℝ)) {a} := Collapses.refl _
  exact ⟨{a}, isCompactPolyhedron_of_collapses_point hcol, empty_subset _,
    singleton_subset_iff.2 (openFace_subset_face ρ ha), dimLE_singleton_of_nonneg a hk,
    a, rfl, hcol⟩

/-- **Lemma 2, `dim ρ ≤ k`**: the whole face. -/
theorem exists_contact_of_card_le {ρ : Finset (Fin (N + 1))} (hρ : ρ.Nonempty)
    {L₀ : Set (Fin (N + 1) → ℝ)} (hL₀ : L₀ ⊆ face ρ) {k : ℤ} (hρk : (#ρ : ℤ) - 1 ≤ k) :
    ∃ A : Set (Fin (N + 1) → ℝ), IsCompactPolyhedron A ∧ L₀ ⊆ A ∧ A ⊆ face ρ ∧ DimLE A k ∧
      ∃ a ∈ A, Collapses A {a} := by
  obtain ⟨a, ha, hcol⟩ := exists_collapses_face hρ
  exact ⟨face ρ, isCompactPolyhedron_of_collapses_point hcol, hL₀, subset_rfl,
    (dimLE_face hρ).mono subset_rfl hρk, a, ha, hcol⟩

/-- **Lemma 2, `2k ≤ dim ρ`**: the straight cone on `L₀` from a generic apex in the open face is
cone-injective, hence collapses onto its apex. -/
theorem exists_contact_of_two_mul_le {ρ : Finset (Fin (N + 1))} (hρ : ρ.Nonempty)
    {L₀ : Set (Fin (N + 1) → ℝ)} (hL₀p : IsCompactPolyhedron L₀) (hL₀ : L₀ ⊆ face ρ) {k : ℤ}
    (hk : 0 ≤ k) (hL₀k : DimLE L₀ (k - 1)) (hρk : 2 * k ≤ (#ρ : ℤ) - 1) :
    ∃ A : Set (Fin (N + 1) → ℝ), IsCompactPolyhedron A ∧ L₀ ⊆ A ∧ A ⊆ face ρ ∧ DimLE A k ∧
      ∃ a ∈ A, Collapses A {a} := by
  classical
  rcases L₀.eq_empty_or_nonempty with rfl | hne
  · exact exists_contact_of_empty hρ hk
  obtain ⟨n, P, hLP, hP⟩ := hL₀k
  let Qs : Finset (AffineSubspace ℝ (Fin (N + 1) → ℝ)) :=
    Finset.univ.image fun ij : Fin n × Fin n => P ij.1 ⊔ P ij.2
  obtain ⟨a, haO, ha⟩ := MW.exists_mem_openFace_forall_notMem hρ Qs (by
    intro Q hQ
    obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 hQ
    simp only
    have h := finrank_direction_sup_le (P i) (P j)
    have hi := hP i
    have hj := hP j
    have h' : (finrank ℝ (P i ⊔ P j).direction : ℤ) ≤
        finrank ℝ (P i).direction + finrank ℝ (P j).direction + 1 := by exact_mod_cast h
    omega)
  have hinj : IsConeInjective a L₀ := isConeInjective_of_not_mem_sup hLP fun i j =>
    ha _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hcol : Collapses (coneSet a L₀) {a} := collapses_coneSet hL₀p hne hinj
  have haf : a ∈ face ρ := openFace_subset_face ρ haO
  obtain ⟨y₀, hy₀⟩ := hne
  refine ⟨coneSet a L₀, isCompactPolyhedron_of_collapses_point hcol,
    fun x hx => ⟨x, hx, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩, coneSet_subset_face haf hL₀, ?_, a,
    ⟨y₀, hy₀, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩, hcol⟩
  have := DimLE.coneSet ⟨n, P, hLP, hP⟩ a
  simpa using this

/-- **Lemma 2 in the cases `L₀ = ∅`, `dim ρ ≤ k` and `2k ≤ dim ρ`.** -/
theorem collapsibleContact_of_cases {ρ : Finset (Fin (N + 1))} {L₀ : Set (Fin (N + 1) → ℝ)}
    {k : ℤ} (hρ : ρ.Nonempty) (hk : 0 ≤ k) (hL₀p : IsCompactPolyhedron L₀) (hL₀ : L₀ ⊆ face ρ)
    (hL₀k : DimLE L₀ (k - 1))
    (hcase : L₀ = ∅ ∨ (#ρ : ℤ) - 1 ≤ k ∨ 2 * k ≤ (#ρ : ℤ) - 1) :
    ∃ A : Set (Fin (N + 1) → ℝ), IsCompactPolyhedron A ∧ L₀ ⊆ A ∧ A ⊆ face ρ ∧ DimLE A k ∧
      ∃ a ∈ A, Collapses A {a} := by
  rcases hcase with rfl | h | h
  · exact exists_contact_of_empty hρ hk
  · exact exists_contact_of_card_le hρ hL₀ h
  · exact exists_contact_of_two_mul_le hρ hL₀p hL₀ hk hL₀k h

end TopComb.HW
