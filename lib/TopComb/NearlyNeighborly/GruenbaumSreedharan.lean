module

public import TopComb.NearlyNeighborly.FourPolytopes
public import TopComb.NearlyNeighborly.Polytopality
public import TopComb.StrictImplications.MaskCertificates
public import TopComb.StrictImplications.MaskLinks

/-!
# The sphere of Grünbaum and Sreedharan

There is a neighborly triangulation of the sphere of dimension `3` with eight vertices that is not
polytopal. The links of two of its vertices have one missing face of dimension `2`, and in a
polytopal neighborly sphere of dimension `3` with eight vertices all links have three such missing
faces.

* `TopComb.NearlyNeighborly.missingFaceCount_ofMasks`: the number of missing faces of a complex
  given by bit masks.
* `TopComb.NearlyNeighborly.isCombinatorialSphere_grunbaumSreedharan`,
  `TopComb.NearlyNeighborly.isNeighborlyComplex_grunbaumSreedharan`: the complex is a neighborly
  combinatorial sphere.
* `TopComb.NearlyNeighborly.missingFaceCount_link_grunbaumSreedharan`: the missing faces of
  dimension `2` of two vertex links.
* `TopComb.NearlyNeighborly.not_isPolytopal_grunbaumSreedharan`: **the sphere is not polytopal**.

## References

* B. Grünbaum, V. P. Sreedharan, *An enumeration of simplicial 4-polytopes with 8 vertices*,
  J. Combinatorial Theory 2 (1967), 437-465.
* I. Novik, H. Zheng, *Missing faces of neighborly and nearly neighborly polytopes and spheres*,
  arXiv:2505.20699, Example 4.4.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopComb.StrictImplications

namespace TopComb.NearlyNeighborly

variable {n : ℕ} {G : List ℕ}

theorem isFaceMask_iff_mem {w : ℕ} (hw : w < 2 ^ n) (hne : (maskFace n w).Nonempty) :
    isFaceMask n G w = true ↔ maskFace n w ∈ ofMasks n G := by
  rw [isFaceMask_iff, and_iff_right hw, mem_augFaces, or_iff_right hne.ne_empty]

/-- The test that a mask is a missing face with `k + 1` elements. -/
def missingTest (n k : ℕ) (G : List ℕ) (w : ℕ) : Bool :=
  digitCount n w == k + 1 && !isFaceMask n G w &&
    (List.range n).all fun x => !w.testBit x || isFaceMask n G (w ^^^ 2 ^ x)

theorem missingTest_iff {k w : ℕ} (hk : 1 ≤ k) (hw : w < 2 ^ n) : missingTest n k G w = true ↔
    (ofMasks n G).IsMinimalNonFace (maskFace n w) ∧ #(maskFace n w) = k + 1 := by
  rw [missingTest, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, ← card_maskFace, and_assoc,
    and_comm]
  refine and_congr_left fun hc => ?_
  have hne : (maskFace n w).Nonempty := card_pos.1 (by omega)
  have key : ∀ x : Fin n, w.testBit x = true →
      (isFaceMask n G (w ^^^ 2 ^ (x : ℕ)) = true ↔ (maskFace n w).erase x ∈ ofMasks n G) :=
    fun x hx => by
      rw [← maskFace_xor_two_pow x hx]
      refine isFaceMask_iff_mem (Nat.xor_lt_two_pow hw (Nat.pow_lt_pow_right one_lt_two x.2)) ?_
      rw [maskFace_xor_two_pow x hx]
      exact card_pos.1 (by rw [card_erase_of_mem (mem_maskFace.2 hx)]; omega)
  rw [isMinimalNonFace_iff, and_iff_right hne, Bool.not_eq_true', ← Bool.not_eq_true,
    isFaceMask_iff_mem hw hne]
  refine and_congr_right fun _ => ?_
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h t ht hts
    obtain ⟨x, hx, hxt⟩ := exists_of_ssubset hts
    have h1 := (key x (mem_maskFace.1 hx)).1
      ((h x x.2).resolve_left (by simp [mem_maskFace.1 hx]))
    exact ((ofMasks n G).isRelLowerSet_faces h1).2 (subset_erase.2 ⟨hts.subset, hxt⟩) ht
  · intro h x hx
    by_cases hxw : w.testBit x = true
    · refine Or.inr ((key ⟨x, hx⟩ hxw).2 (h ?_ (erase_ssubset (mem_maskFace.2 hxw))))
      exact card_pos.1 (by rw [card_erase_of_mem (mem_maskFace.2 hxw)]; omega)
    · exact Or.inl (Bool.not_eq_true _ ▸ hxw)

theorem missingFaceCount_ofMasks {k : ℕ} (hk : 1 ≤ k) :
    missingFaceCount (ofMasks n G) k = (List.range (2 ^ n)).countP (missingTest n k G) :=
  ncard_eq_countP fun _ hw => missingTest_iff hk hw

theorem faceCount_ofMasks (k : ℕ) : (ofMasks n G).faceCount k =
    (List.range (2 ^ n)).countP fun w => isFaceMask n G w && digitCount n w == k + 1 := by
  rw [faceCount_def]
  refine ncard_eq_countP (P := fun σ => σ ∈ ofMasks n G ∧ #σ = k + 1) fun w hw => ?_
  rw [Bool.and_eq_true, beq_iff_eq, ← card_maskFace]
  exact and_congr_left fun hc => isFaceMask_iff_mem hw (card_pos.1 (by omega))

/-- The facets of the sphere of Grünbaum and Sreedharan as binary numbers, in the order of a
shelling. The digit `i` stands for the vertex `i + 1` of the list in arXiv:2505.20699. -/
def grunbaumSreedharanMasks : List ℕ :=
  [15, 23, 27, 45, 53, 89, 105, 177, 209, 225, 54, 178, 154, 142, 226, 102, 198, 108, 204, 216]

/-- The sphere of Grünbaum and Sreedharan. -/
def grunbaumSreedharan : PreAbstractSimplicialComplex (Fin 8) := ofMasks 8 grunbaumSreedharanMasks

/-- The facets with the vertices `0, …, 7`. -/
theorem map_maskFace_grunbaumSreedharanMasks : grunbaumSreedharanMasks.map (maskFace 8) =
    [{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 5}, {0, 2, 4, 5}, {0, 3, 4, 6},
      {0, 3, 5, 6}, {0, 4, 5, 7}, {0, 4, 6, 7}, {0, 5, 6, 7}, {1, 2, 4, 5}, {1, 4, 5, 7},
      {1, 3, 4, 7}, {1, 2, 3, 7}, {1, 5, 6, 7}, {1, 2, 5, 6}, {1, 2, 6, 7}, {2, 3, 5, 6},
      {2, 3, 6, 7}, {3, 4, 6, 7}] := by
  decide +kernel

theorem isCombinatorialSphere_grunbaumSreedharan : grunbaumSreedharan.IsCombinatorialSphere 3 :=
  isCombinatorialSphere_ofMasks (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem faceCount_grunbaumSreedharan :
    grunbaumSreedharan.faceCount 0 = 8 ∧ grunbaumSreedharan.faceCount 1 = 28 := by
  rw [grunbaumSreedharan, faceCount_ofMasks, faceCount_ofMasks]
  decide +kernel

theorem isNeighborlyComplex_grunbaumSreedharan : IsNeighborlyComplex grunbaumSreedharan 2 := by
  rw [IsNeighborlyComplex, augFaceCount_succ, faceCount_grunbaumSreedharan.1,
    faceCount_grunbaumSreedharan.2]
  rfl

/-- The links of the vertices `3` and `5` have one missing face of dimension `2`. -/
theorem missingFaceCount_link_grunbaumSreedharan :
    missingFaceCount (link grunbaumSreedharan {3}) 2 = 1 ∧
      missingFaceCount (link grunbaumSreedharan {5}) 2 = 1 := by
  rw [grunbaumSreedharan, link_ofMasks, link_ofMasks, missingFaceCount_ofMasks one_le_two,
    missingFaceCount_ofMasks one_le_two]
  decide +kernel

/-- **The sphere of Grünbaum and Sreedharan is not polytopal.** -/
theorem not_isPolytopal_grunbaumSreedharan : ¬IsPolytopal grunbaumSreedharan := by
  refine not_isPolytopal_of_missingFaceCount_link_ne (k := 2) (v := 3) le_rfl
    (FaceNumbers.isEulerianSphere_of_isCombinatorialSphere isCombinatorialSphere_grunbaumSreedharan)
    (by rw [faceCount_grunbaumSreedharan.1]; decide) isNeighborlyComplex_grunbaumSreedharan ?_ ?_
  · exact mem_ofMasks.2 ⟨singleton_nonempty _, 15, by decide, by decide +kernel⟩
  · rw [missingFaceCount_link_grunbaumSreedharan.1, faceCount_grunbaumSreedharan.1]
    decide

end TopComb.NearlyNeighborly
