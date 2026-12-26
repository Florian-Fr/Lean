module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import TopComb.TriangulatedSurfaces.Basic

/-!
# Face numbers of triangulated surfaces

Let `K` be a triangulated closed surface with `n` vertices and Euler characteristic `χ`.

* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.two_mul_faceCount_one`: `2 f₁ = 3 f₂`.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.faceCount_one_eq`,
  `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.faceCount_two_eq`: `f₁ = 3 (n - χ)` and
  `f₂ = 2 (n - χ)`.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.neg_six_mul_eulerChar_le`: **Heawood's
  inequality** `n (n - 7) ≥ -6 χ`, and
  `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.heawood_le`: `n ≥ (7 + √(49 - 24 χ)) / 2`.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.neighborly_iff`: equality holds exactly for
  the neighbourly triangulations, in which any two vertices are joined by an edge.

By theorems of G. Ringel (nonorientable surfaces) and of M. Jungerman and G. Ringel (orientable
surfaces) every closed surface, with the exception of the Klein bottle, the orientable surface of
genus two and the nonorientable surface with `χ = -1`, has a triangulation in which `n` is the
smallest integer that satisfies Heawood's inequality. These theorems are not proved here.

## References

* P. J. Heawood, *Map-colour theorem*, Quart. J. Pure Appl. Math. 24 (1890), 332–338.
* M. Jungerman, G. Ringel, *Minimal triangulations on orientable surfaces*, Acta Math. 145 (1980),
  121–154.
* G. Ringel, *Wie man die geschlossenen nichtorientierbaren Flächen in möglichst wenig Dreiecke
  zerlegen kann*, Math. Ann. 130 (1955).
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Pseudomanifold

namespace TopComb.TriangulatedSurfaces

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}

/-- A complex is **neighbourly** if any two of its vertices are joined by an edge. -/
def IsNeighborly (K : PreAbstractSimplicialComplex ι) : Prop :=
  ∀ x y, ({x} : Finset ι) ∈ K → ({y} : Finset ι) ∈ K → ({x, y} : Finset ι) ∈ K

omit [DecidableEq ι] in
theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

namespace IsTriangulatedSurface

variable (h : IsTriangulatedSurface K)

include h

/-- Each triangle has three edges, and each edge lies in two triangles. -/
theorem two_mul_faceCount_one : 2 * K.faceCount 1 = 3 * K.faceCount 2 := by
  classical
  have hfin := h.finite
  let E := hfin.toFinset.filter fun σ => σ.card = 1 + 1
  let T := hfin.toFinset.filter fun σ => σ.card = 2 + 1
  have hE : K.faceCount 1 = E.card := faceCount_eq_card_filter hfin 1
  have hT : K.faceCount 2 = T.card := faceCount_eq_card_filter hfin 2
  have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := E) (t := T)
    (fun e t => e ⊆ t)
  have h2 : ∀ e ∈ E, (T.bipartiteAbove (fun e t => e ⊆ t) e).card = 2 := fun e he => by
    have he' := Finset.mem_filter.1 he
    rw [← h.ncard_incidentFacets (hfin.mem_toFinset.1 he'.1) he'.2, ← Set.ncard_coe_finset]
    congr 1
    ext t
    simp only [Finset.coe_bipartiteAbove, T, Finset.mem_filter, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, mem_incidentFacets_iff]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  have h3 : ∀ t ∈ T, (E.bipartiteBelow (fun e t => e ⊆ t) t).card = 3 := fun t ht => by
    have ht' := Finset.mem_filter.1 ht
    have h4 : E.bipartiteBelow (fun e t => e ⊆ t) t = t.powersetCard 2 := by
      ext e
      simp only [Finset.mem_bipartiteBelow, E, Finset.mem_filter, Set.Finite.mem_toFinset,
        Finset.mem_powersetCard]
      refine ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩
      exact (K.isRelLowerSet_faces (hfin.mem_toFinset.1 ht'.1)).2 h.1
        (Finset.card_pos.1 (by omega))
    rw [h4, Finset.card_powersetCard, ht'.2]
    rfl
  rw [Finset.sum_congr rfl h2, Finset.sum_congr rfl h3, Finset.sum_const, Finset.sum_const] at h1
  simp only [smul_eq_mul] at h1
  omega

theorem eulerChar_eq : K.eulerChar = K.faceCount 0 - K.faceCount 1 + K.faceCount 2 := by
  rw [eulerChar_eq_sum_faceCount h.finite (d := 3) fun σ hσ => h.card_le hσ]
  simp [Finset.sum_range_succ]
  ring

/-- `f₁ = 3 (n - χ)`. -/
theorem faceCount_one_eq : (K.faceCount 1 : ℤ) = 3 * (K.faceCount 0 - K.eulerChar) := by
  have h1 := h.two_mul_faceCount_one
  have h2 := h.eulerChar_eq
  omega

/-- `f₂ = 2 (n - χ)`. -/
theorem faceCount_two_eq : (K.faceCount 2 : ℤ) = 2 * (K.faceCount 0 - K.eulerChar) := by
  have h1 := h.two_mul_faceCount_one
  have h2 := h.eulerChar_eq
  omega

omit h in
/-- The number of edges is at most the number of pairs of vertices, with equality for the
neighbourly complexes. -/
theorem _root_.TopComb.TriangulatedSurfaces.faceCount_one_le (hfin : K.faces.Finite) :
    K.faceCount 1 ≤ (K.faceCount 0).choose 2 ∧
      (K.faceCount 1 = (K.faceCount 0).choose 2 ↔ IsNeighborly K) := by
  classical
  have hV : {v : ι | ({v} : Finset ι) ∈ K}.Finite :=
    hfin.preimage Finset.singleton_injective.injOn
  have h0 : K.faceCount 0 = hV.toFinset.card := by
    rw [faceCount_def, ← Set.ncard_eq_toFinset_card _ hV,
      ← Set.ncard_image_of_injective _ (Finset.singleton_injective (α := ι))]
    congr 1
    ext s
    constructor
    · rintro ⟨hs, hc⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
      exact ⟨v, hs, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, Finset.card_singleton v⟩
  have hsub : (hfin.toFinset.filter fun σ => σ.card = 1 + 1) ⊆ hV.toFinset.powersetCard 2 := by
    intro σ hσ
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hσ
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => hV.mem_toFinset.2 ?_, hσ.2⟩
    exact (K.isRelLowerSet_faces hσ.1).2 (Finset.singleton_subset_iff.2 hx) (by simp)
  rw [faceCount_eq_card_filter hfin 1, h0, ← Finset.card_powersetCard]
  refine ⟨Finset.card_le_card hsub, fun h => ?_, fun h => ?_⟩
  · intro x y hx hy
    by_cases hxy : x = y
    · subst hxy
      simpa using hx
    have h1 : ({x, y} : Finset ι) ∈ hV.toFinset.powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      refine ⟨fun z hz => ?_, Finset.card_pair hxy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hV.mem_toFinset.2 hx
      · exact hV.mem_toFinset.2 hy
    rw [← Finset.eq_of_subset_of_card_le hsub h.ge, Finset.mem_filter,
      Set.Finite.mem_toFinset] at h1
    exact h1.1
  · refine le_antisymm (Finset.card_le_card hsub) (Finset.card_le_card fun σ hσ => ?_)
    rw [Finset.mem_powersetCard] at hσ
    obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.1 hσ.2
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨h x y (hV.mem_toFinset.1 (hσ.1 (by simp))) (hV.mem_toFinset.1 (hσ.1 (by simp))), hσ.2⟩

/-- **Heawood's inequality.** A triangulated closed surface with `n` vertices and Euler
characteristic `χ` satisfies `n (n - 7) ≥ -6 χ`. For triangulations of closed topological surfaces
the equivalent inequality `3 (2 - χ) ≤ binom (n - 3) 2` is
`TopComb.ManifoldFaceNumbers.heawood_inequality`. -/
theorem neg_six_mul_eulerChar_le :
    -6 * K.eulerChar ≤ K.faceCount 0 * ((K.faceCount 0 : ℤ) - 7) := by
  have h1 := h.faceCount_one_eq
  have h2 : 2 * (K.faceCount 1 : ℤ) ≤ K.faceCount 0 * ((K.faceCount 0 : ℤ) - 1) := by
    have := Nat.mul_le_mul_left 2 (faceCount_one_le h.finite).1
    rw [two_mul_choose_two] at this
    have h3 : ((K.faceCount 0 * (K.faceCount 0 - 1) : ℕ) : ℤ) =
        K.faceCount 0 * ((K.faceCount 0 : ℤ) - 1) := by
      rcases Nat.eq_zero_or_pos (K.faceCount 0) with h0 | h0
      · simp [h0]
      · push_cast [Nat.cast_sub h0]; ring
    rw [← h3]
    exact_mod_cast this
  linarith

/-- **Neighbourly triangulations.** Equality holds in Heawood's inequality if and only if any two
vertices are joined by an edge. -/
theorem neighborly_iff :
    IsNeighborly K ↔ -6 * K.eulerChar = K.faceCount 0 * ((K.faceCount 0 : ℤ) - 7) := by
  rw [← (faceCount_one_le h.finite).2, ← Nat.mul_right_inj (two_ne_zero (α := ℕ))]
  rw [two_mul_choose_two]
  have h1 := h.faceCount_one_eq
  have h3 : ((K.faceCount 0 * (K.faceCount 0 - 1) : ℕ) : ℤ) =
      K.faceCount 0 * ((K.faceCount 0 : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos (K.faceCount 0) with h0 | h0
    · simp [h0]
    · push_cast [Nat.cast_sub h0]; ring
  rw [← Nat.cast_inj (R := ℤ), h3]
  push_cast
  constructor <;> intro h2 <;> linarith

/-- A triangulated surface with a vertex has at least four vertices. -/
theorem four_le_faceCount_zero {v : ι} (hv : ({v} : Finset ι) ∈ K) : 4 ≤ K.faceCount 0 := by
  classical
  obtain ⟨m, c, hc, hL⟩ := h.isCycleComplex_link hv
  have h1 : ∀ j, v ≠ c j ∧ ({c j} : Finset ι) ∈ K := fun j => by
    have h2 := (singleton_mem_of_cycle hL).2 ⟨j, rfl⟩
    exact ⟨by simpa using ((mem_link_singleton (by simp)).1 h2).1, (mem_link.1 h2).1⟩
  have h2 : (insert v (Finset.univ.image c)).image (fun x => ({x} : Finset ι)) ⊆
      h.finite.toFinset.filter fun σ => σ.card = 0 + 1 := by
    intro σ hσ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hσ
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨?_, by simp⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hv
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact (h1 j).2
  have h3 := Finset.card_le_card h2
  rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_insert_of_notMem
    (by simpa using fun j => (h1 j).1.symm), Finset.card_image_of_injective _ hc,
    Finset.card_univ, Fintype.card_fin, ← faceCount_eq_card_filter h.finite 0] at h3
  omega

/-- **Heawood's bound** for the number `n` of vertices: `n ≥ (7 + √(49 - 24 χ)) / 2`. -/
theorem heawood_le (hK : K ≠ ⊥) :
    (7 + √(49 - 24 * (K.eulerChar : ℝ))) / 2 ≤ K.faceCount 0 := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∈ K := by
    by_contra! h0
    exact hK (SetLike.ext fun σ => ⟨fun h1 => absurd h1 (h0 σ), fun h1 => h1.elim⟩)
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  have h1 := h.four_le_faceCount_zero
    ((K.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hv) (by simp))
  have h2 : (-6 * K.eulerChar : ℝ) ≤ K.faceCount 0 * ((K.faceCount 0 : ℝ) - 7) := by
    exact_mod_cast h.neg_six_mul_eulerChar_le
  have h3 : (4 : ℝ) ≤ K.faceCount 0 := by exact_mod_cast h1
  have h4 : √(49 - 24 * (K.eulerChar : ℝ)) ≤ 2 * K.faceCount 0 - 7 :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

end IsTriangulatedSurface

end TopComb.TriangulatedSurfaces
