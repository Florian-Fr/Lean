module

public import TopComb.FaceNumbers.SimplicialSphere
public import TopComb.PolyhedralProducts.EulerCharacteristic
public import TopComb.QuasitoricManifolds.BettiNumbers
public import TopComb.QuasitoricManifolds.Charts

/-!
# Small covers and quasitoric manifolds of polygons

The boundary `polygon m` of the polygon with `m + 3` vertices has a characteristic function over
every commutative ring. The small covers are closed surfaces, and the quasitoric manifolds are
closed manifolds of dimension four.

* `isCharacteristic_polygonCharacteristic`: a characteristic function for the polygon.
* `finrank_smallCoverCohomology_polygon`: the mod 2 Betti numbers `1, m + 1, 1` of the small covers,
  with `nonempty_chartedSpace_smallCover_polygon`.
* `finrank_quasitoricCohomology_polygon`: the Betti numbers `1, m + 1, 1` in the degrees `0, 2, 4`
  of the quasitoric manifolds, with `nonempty_chartedSpace_quasitoricSpace_polygon`.

## References

* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
-/

@[expose] public section

open Module Set TopComb.FaceRing TopComb.PolyhedralProducts PreAbstractSimplicialComplex

namespace TopComb.QuasitoricManifolds

variable {m : ℕ}

/-- The matrix for the polygon with the column `(1, 1)` at the vertex `0`, the column `(1, 0)` at
the odd vertices and the column `(0, 1)` at the other even vertices. -/
def polygonCharacteristic (S : Type*) [CommRing S] (m : ℕ) : Matrix (Fin 2) (Fin (m + 3)) S :=
  Matrix.of ![fun i => if i.val = 0 ∨ i.val % 2 = 1 then 1 else 0,
    fun i => if i.val % 2 = 1 then 0 else 1]

/-- **Every polygon has a characteristic function**, over every commutative ring. -/
theorem isCharacteristic_polygonCharacteristic (S : Type*) [CommRing S] (m : ℕ) :
    IsCharacteristic (polygon m) (polygonCharacteristic S m) := by
  refine isCharacteristic_of_facets (polygonEdge m) (fun σ hσ => (mem_polygon.mp hσ).2) fun j => ?_
  let e : Fin 2 ≃ polygonEdge m j := Equiv.ofBijective
    ![⟨j, mem_polygonEdge.mpr (.inl rfl)⟩, ⟨j + 1, mem_polygonEdge.mpr (.inr rfl)⟩] (by
      constructor
      · intro a b h
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd (congrArg Subtype.val h) (polygonEdge_succ_ne j)
        · exact absurd (congrArg Subtype.val h).symm (polygonEdge_succ_ne j)
        · rfl
      · rintro ⟨x, hx⟩
        rcases mem_polygonEdge.mp hx with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩)
  rw [spansFace_iff_isUnit_det e, Matrix.det_fin_two]
  change IsUnit (polygonCharacteristic S m 0 j * polygonCharacteristic S m 1 (j + 1) -
    polygonCharacteristic S m 0 (j + 1) * polygonCharacteristic S m 1 j)
  have hv := Fin.val_add_one j
  simp only [polygonCharacteristic, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hj : j = Fin.last (m + 2)
  · rw [ite_eq_left hj] at hv
    have hj' : j.val = m + 2 := congrArg Fin.val hj
    rw [hv, hj']
    rcases Nat.mod_two_eq_zero_or_one (m + 2) with h | h <;> simp [h]
  · rw [ite_eq_right hj] at hv
    rw [hv]
    by_cases h₀ : j.val = 0
    · simp [h₀]
    · rcases Nat.mod_two_eq_zero_or_one j.val with h | h
      · have h' : (j.val + 1) % 2 = 1 := by omega
        simp [h, h', h₀]
      · have h' : (j.val + 1) % 2 = 0 := by omega
        simp [h, h']

/-- The `h`-numbers of the polygon with `m + 3` vertices are `1, m + 1, 1`. -/
theorem hNumber_polygon (m : ℕ) : (polygon m).hNumber 2 0 = 1 ∧
    (polygon m).hNumber 2 1 = m + 1 ∧ (polygon m).hNumber 2 2 = 1 := by
  have h₀ := hNumber_zero (polygon m) 2
  refine ⟨h₀, ?_, ?_⟩
  · rw [hNumber_one one_le_two]
    have h : (polygon m).faceCount 0 = m + 3 := by
      rw [faceCount_def]
      have : {σ | σ ∈ polygon m ∧ σ.card = 0 + 1} =
          range fun i : Fin (m + 3) => ({i} : Finset (Fin (m + 3))) := by
        ext σ
        constructor
        · rintro ⟨-, h⟩
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨mem_polygon.mpr ⟨Finset.singleton_nonempty i, i,
            Finset.singleton_subset_iff.mpr (mem_polygonEdge.mpr (.inl rfl))⟩,
            Finset.card_singleton i⟩
      rw [this, ← image_univ, ncard_image_of_injective _ Finset.singleton_injective, ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [h]
    push_cast
    ring
  · exact ((FaceNumbers.isEulerianSphere_of_isCombinatorialSphere
      (isCombinatorialSphere_polygon m)).hNumber_sub_eq (Nat.zero_le _)).trans h₀

/-- **The small covers of a polygon are closed surfaces.** -/
theorem nonempty_chartedSpace_smallCover_polygon {Λ : Matrix (Fin 2) (Fin (m + 3)) (ZMod 2)}
    (hΛ : IsCharacteristic (polygon m) Λ) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (smallCover (polygon m) Λ)) :=
  nonempty_chartedSpace_smallCover hΛ (nonempty_polygon_homeomorph_circle m).some

/-- **The quasitoric manifolds of a polygon have dimension four.** -/
theorem nonempty_chartedSpace_quasitoricSpace_polygon {Λ : Matrix (Fin 2) (Fin (m + 3)) ℤ}
    (hΛ : IsCharacteristic (polygon m) Λ) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 4)) (quasitoricSpace (polygon m) Λ)) :=
  nonempty_chartedSpace_quasitoricSpace hΛ (nonempty_polygon_homeomorph_circle m).some

/-- **The mod 2 Betti numbers of the small covers of the polygon** with `m + 3` vertices are
`1, m + 1, 1`. -/
theorem finrank_smallCoverCohomology_polygon {Λ : Matrix (Fin 2) (Fin (m + 3)) (ZMod 2)}
    (hΛ : IsCharacteristic (polygon m) Λ) :
    finrank (ZMod 2) (CohomologyGroup (ZMod 2) (TopCat.of (smallCover (polygon m) Λ)) 0) = 1 ∧
      finrank (ZMod 2) (CohomologyGroup (ZMod 2) (TopCat.of (smallCover (polygon m) Λ)) 1) =
        m + 1 ∧
      finrank (ZMod 2) (CohomologyGroup (ZMod 2) (TopCat.of (smallCover (polygon m) Λ)) 2) = 1 := by
  have h (i : ℕ) := finrank_smallCoverCohomology (Nat.succ_pos _) isShellingOrder_polygonEdge hΛ i
  obtain ⟨h₀, h₁, h₂⟩ := hNumber_polygon m
  exact ⟨by exact_mod_cast (h 0).trans h₀, by exact_mod_cast (h 1).trans h₁,
    by exact_mod_cast (h 2).trans h₂⟩

/-- **The Betti numbers of the quasitoric manifolds of the polygon** with `m + 3` vertices are
`1, m + 1, 1` in the degrees `0, 2, 4`, for every nontrivial ring of coefficients. The cohomology
groups are free by `finrank_quasitoricCohomology`, and zero in the other degrees by
`subsingleton_quasitoricCohomology`. -/
theorem finrank_quasitoricCohomology_polygon (R : Type) [CommRing R] [Nontrivial R]
    {Λ : Matrix (Fin 2) (Fin (m + 3)) ℤ} (hΛ : IsCharacteristic (polygon m) Λ) :
    finrank R (CohomologyGroup R (TopCat.of (quasitoricSpace (polygon m) Λ)) 0) = 1 ∧
      finrank R (CohomologyGroup R (TopCat.of (quasitoricSpace (polygon m) Λ)) 2) = m + 1 ∧
      finrank R (CohomologyGroup R (TopCat.of (quasitoricSpace (polygon m) Λ)) 4) = 1 := by
  have h (i : ℕ) :=
    (finrank_quasitoricCohomology R (Nat.succ_pos _) isShellingOrder_polygonEdge hΛ i).2
  obtain ⟨h₀, h₁, h₂⟩ := hNumber_polygon m
  exact ⟨by exact_mod_cast (h 0).trans h₀, by exact_mod_cast (h 1).trans h₁,
    by exact_mod_cast (h 2).trans h₂⟩

end TopComb.QuasitoricManifolds
