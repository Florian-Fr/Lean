module

public import TopComb.KuehnelBounds.Equality
public import TopComb.ManifoldFaceNumbers.Examples

/-!
# A manifold with nine vertices that meets Kühnel's bound

* `TopComb.KuehnelBounds.manifoldNine`: a complex with 9 vertices and 27 facets of dimension 3, due
  to W. Kühnel. Its facets are the sets `{i, …, i + 4} \ {j}` of residues modulo 9, where `j` is one
  of `i + 1, i + 2, i + 3`.
* `TopComb.KuehnelBounds.isHomologyManifold_manifoldNine`: this complex is a closed homology
  manifold of dimension 3 over every field.
* `TopComb.KuehnelBounds.finrank_homology_manifoldNine`: over the fields of characteristic zero or
  two its first Betti number is 1, and it meets the bound
  `(5 choose 2) β_1 ≤ binom (n - 4) 2` for the manifolds of dimension 3.
* `TopComb.KuehnelBounds.finrank_ne_zero_of_cocycle`: a criterion for nonzero homology by an integer
  valued cocycle.

The polyhedron is the nonorientable bundle over the circle whose fibre is the 2-sphere; see W.
Kühnel, *Higher dimensional analogues of Császár's torus*, Results Math. 9 (1986), 95–106. This is
not proved here.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.SetChain
  TopComb.FaceRing TopComb.MonomialIdeals TopComb.Embedding TopComb.ManifoldFaceNumbers

namespace TopComb.KuehnelBounds

/-! ### A criterion for nonzero homology -/

/-- **Nonzero homology from a cocycle.** Let `w` be a function on finite sets with integer values
whose alternating sum over the boundary of each member of `S` with `j + 1` elements is zero. If the
boundary of a set `τ` with `j + 1` elements consists of members of `S` and the alternating sum over
it is `1` or `-1`, then the reduced homology of `S` for the sets with `j` elements is not zero over
every field. -/
theorem finrank_ne_zero_of_cocycle {ι : Type*} [LinearOrder ι] [Finite ι] (k : Type*) [Field k]
    {S : Set (Finset ι)} {j : ℕ} (w : Finset ι → ℤ)
    (hw : ∀ t ∈ S, t.card = j + 1 → ∑ v ∈ t, (-1) ^ pos t v * w (t.erase v) = 0) {τ : Finset ι}
    (hc : τ.card = j + 1) (hτ : ∀ v ∈ τ, τ.erase v ∈ S)
    (hne : IsUnit (∑ v ∈ τ, (-1) ^ pos τ v * w (τ.erase v))) :
    Module.finrank k (homologyOfCard k S j) ≠ 0 := by
  classical
  rw [Ne, finrank_homologyOfCard_eq_zero_iff]
  intro h
  let Φ : (Finset ι →₀ k) →ₗ[k] k := Finsupp.linearCombination k fun s => (w s : k)
  have hΦ : ∀ t : Finset ι, Φ (bdFace k t) =
      ((∑ v ∈ t, (-1) ^ pos t v * w (t.erase v) : ℤ) : k) := fun t => by
    rw [bdFace, map_sum, Int.cast_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [map_smul, Finsupp.linearCombination_single, one_smul, sgn, smul_eq_mul]
    push_cast
    rfl
  have hsupp : SetChain.supp k S j (bdFace k τ) := (supp_iff k).mpr fun s hs => by
    rw [bdFace_apply] at hs
    obtain ⟨v, hv, hvs⟩ := exists_ne_zero_of_sum_ne_zero hs
    obtain rfl : τ.erase v = s := by_contra fun h' => hvs (ite_eq_right h')
    exact ⟨hτ v hv, by rw [card_erase_of_mem hv, hc, Nat.add_sub_cancel]⟩
  obtain ⟨y, hy, hyτ⟩ := h (bdFace k τ) hsupp (bd_bdFace k τ)
  have h1 : Φ (bd k y) = 0 := by
    have h2 : bd k y = ∑ t ∈ y.support, y t • bdFace k t := Finsupp.linearCombination_apply _ _
    rw [h2, map_sum]
    refine sum_eq_zero fun t ht => ?_
    obtain ⟨htS, htc⟩ := (supp_iff k).mp hy t (Finsupp.mem_support_iff.mp ht)
    rw [map_smul, hΦ, hw t htS htc, Int.cast_zero, smul_zero]
  rw [hyτ, hΦ] at h1
  exact (hne.map (Int.castRingHom k)).ne_zero h1

/-! ### The complex with nine vertices -/

/-- The 27 sets `{i, …, i + 4} \ {i + j}`, `j = 1, 2, 3`, of residues modulo 9. -/
def manifoldNineFacets : Finset (Finset (Fin 9)) :=
  univ.image fun p : Fin 9 × Fin 3 => ({p.1, p.1 + 1, p.1 + 2, p.1 + 3, p.1 + 4} :
    Finset (Fin 9)).erase (p.1 + 1 + p.2.castLE (by decide))

/-- **The manifold of dimension 3 with nine vertices** of W. Kühnel. -/
def manifoldNine : PreAbstractSimplicialComplex (Fin 9) where
  faces := {s | s.Nonempty ∧ facetFace manifoldNineFacets s}
  isRelLowerSet_faces := fun {_} ⟨h, t, ht, hs⟩ =>
    ⟨h, fun _ hτ hτ0 => ⟨hτ0, t, ht, hτ.trans hs⟩⟩

theorem mem_manifoldNine {s : Finset (Fin 9)} :
    s ∈ manifoldNine ↔ s.Nonempty ∧ facetFace manifoldNineFacets s := Iff.rfl

/-- The facets of the complex, encoded by numbers. -/
def manifoldNineCodes : Fin 27 → ℕ :=
  ![29, 27, 23, 58, 54, 46, 116, 108, 92, 232, 216, 184, 464, 432, 368, 417, 353, 225, 323, 195,
    450, 135, 390, 389, 270, 269, 267]

/-- Shellings of the links of the vertices of the complex. The links are spheres of dimension 2 with
8 vertices and 12 facets. -/
def manifoldNineLinks : Fin 9 → Fin 12 → ℕ :=
  ![![28, 26, 22, 134, 194, 224, 416, 352, 322, 388, 268, 266],
    ![25, 21, 56, 52, 44, 133, 193, 321, 448, 388, 268, 265],
    ![25, 19, 50, 112, 88, 104, 42, 131, 386, 385, 266, 265],
    ![21, 19, 50, 84, 208, 176, 224, 100, 38, 262, 261, 259],
    ![13, 11, 7, 42, 38, 100, 76, 200, 168, 448, 416, 352],
    ![26, 22, 14, 84, 76, 200, 152, 400, 336, 385, 321, 193],
    ![52, 44, 28, 168, 152, 400, 304, 289, 161, 259, 131, 386],
    ![104, 88, 56, 336, 304, 289, 97, 67, 322, 7, 262, 261],
    ![208, 176, 112, 161, 97, 67, 194, 134, 133, 14, 13, 11]]

/-- The complex is a closed homology manifold of dimension 3 over every field. -/
theorem isHomologyManifold_manifoldNine (k : Type*) [Field k] :
    IsHomologyManifold k manifoldNine 3 := by
  have h1 : ∀ t ∈ manifoldNineFacets, ∃ i, t ⊆ bits 9 (manifoldNineCodes i) := by decide +kernel
  have h2 : ∀ i, bits 9 (manifoldNineCodes i) ∈ manifoldNineFacets := by decide +kernel
  exact isHomologyManifold_of_shellings k (by decide) (by decide)
    (fun _ => mem_manifoldNine.trans (and_congr_right fun _ => facetFace_iff h1 h2))
    (g := manifoldNineLinks) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem manifoldNine_ne_bot : manifoldNine ≠ ⊥ := fun h =>
  notMem_bot (h ▸ mem_manifoldNine.mpr (by decide +kernel) : ({0} : Finset (Fin 9)) ∈ _)

/-- The complex has the face numbers `(9, 36, 54, 27)`. -/
theorem manifoldNine_face_counts : facetFaceCount manifoldNineFacets 1 = 9 ∧
    facetFaceCount manifoldNineFacets 2 = 36 ∧ facetFaceCount manifoldNineFacets 3 = 54 ∧
      facetFaceCount manifoldNineFacets 4 = 27 := by
  decide +kernel

theorem faceCount_manifoldNine : manifoldNine.faceCount 0 = 9 :=
  (faceCount_eq fun _ => mem_manifoldNine).trans manifoldNine_face_counts.1

theorem singleton_mem_manifoldNine (v : Fin 9) : ({v} : Finset (Fin 9)) ∈ manifoldNine :=
  mem_manifoldNine.mpr ⟨singleton_nonempty v, by revert v; decide +kernel⟩

/-- The function on the pairs of vertices that counts how often the edge from the smaller to the
larger vertex passes from `8` to `0` on the cycle of the residues modulo 9. -/
def manifoldNineCocycle (s : Finset (Fin 9)) : ℤ :=
  if ∃ a ∈ s, ∃ b ∈ s, (a : ℕ) + 5 ≤ b then 1 else 0

/-- The first homology of the complex is not zero over every field: the closed path `0, 3, 6, 0`
passes once around the cycle of the residues modulo 9. -/
theorem finrank_homology_manifoldNine_ne_zero (k : Type*) [Field k] :
    Module.finrank k (homologyOfCard k (augFaces manifoldNine) 2) ≠ 0 := by
  have h1 : ∀ t : Finset (Fin 9), facetFace manifoldNineFacets t → t.card = 2 + 1 →
      ∑ v ∈ t, (-1) ^ pos t v * manifoldNineCocycle (t.erase v) = 0 := by decide +kernel
  have h2 : ∀ v ∈ ({0, 3, 6} : Finset (Fin 9)), (({0, 3, 6} : Finset (Fin 9)).erase v).Nonempty ∧
      facetFace manifoldNineFacets (({0, 3, 6} : Finset (Fin 9)).erase v) := by decide +kernel
  have h3 : ∑ v ∈ ({0, 3, 6} : Finset (Fin 9)), (-1) ^ pos ({0, 3, 6} : Finset (Fin 9)) v *
      manifoldNineCocycle (({0, 3, 6} : Finset (Fin 9)).erase v) = -1 := by decide +kernel
  refine finrank_ne_zero_of_cocycle k manifoldNineCocycle (fun t ht hc => ?_)
    (τ := {0, 3, 6}) (by decide) (fun v hv => .inr (h2 v hv)) (h3 ▸ isUnit_one.neg)
  rcases ht with rfl | ht
  · exact absurd hc (by decide)
  · exact h1 t ht.2 hc

/-- **The complex with nine vertices meets Kühnel's bound.** Over a field of characteristic two and
over a field of characteristic zero, the first Betti number is `1`, and
`(5 choose 2) β_1 = binom (9 - 4) 2`. -/
theorem finrank_homology_manifoldNine (F : Type*) [Field F] (hF : CharP F 2 ∨ CharZero F) :
    Module.finrank F (homologyOfCard F (augFaces manifoldNine) 2) = 1 ∧
      (3 + 2).choose 2 * Module.finrank F (homologyOfCard F (augFaces manifoldNine) 2) =
        (manifoldNine.faceCount 0 - (3 + 1) + 2 - 2).choose 2 := by
  have h1 : (3 + 2).choose 2 * Module.finrank F (homologyOfCard F (augFaces manifoldNine) 2) ≤
      (manifoldNine.faceCount 0 - (3 + 1) + 2 - 2).choose 2 := by
    rcases hF with hF | hF
    · exact choose_mul_finrank_le (isHomologyManifold_manifoldNine F) manifoldNine_ne_bot
        (by decide) (by decide)
    · exact choose_mul_finrank_le_of_charZero F (isHomologyManifold_manifoldNine (ZMod 2))
        manifoldNine_ne_bot (by decide) (by decide)
  have h2 := finrank_homology_manifoldNine_ne_zero F
  have h3 : (9 - (3 + 1) + 2 - 2).choose 2 = 10 := by decide
  have h4 : (3 + 2).choose 2 = 10 := by decide
  rw [faceCount_manifoldNine, h3] at h1 ⊢
  omega

/-- By the case of equality any two vertices of the complex with nine vertices form an edge. -/
theorem pair_mem_manifoldNine (x y : Fin 9) : ({x, y} : Finset (Fin 9)) ∈ manifoldNine :=
  mem_of_eq (isHomologyManifold_manifoldNine (ZMod 2)) manifoldNine_ne_bot (j := 2) (by decide)
    (by decide) (finrank_homology_manifoldNine (ZMod 2) (.inl inferInstance)).2
    (insert_nonempty _ _) card_le_two fun v _ => singleton_mem_manifoldNine v

end TopComb.KuehnelBounds
