module

public import TopComb.TriangulatedSurfaces.Distinct
public import TopComb.TriangulatedSurfaces.Numbers
public import TopComb.TriangulatedSurfaces.Realization

/-!
# The classification of closed surfaces

* `TopComb.TriangulatedSurfaces.existsUnique_surfaceType`: **the classification of closed
  surfaces.** Every compact connected surface without boundary is homeomorphic to the polygon with
  exactly one of the normal forms `a a⁻¹`, `a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯ a_g b_g a_g⁻¹ b_g⁻¹` with `g ≥ 1`, and
  `a₁ a₁ ⋯ a_k a_k` with `k ≥ 1`.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.existsUnique_surfaceType`: the same for
  connected triangulated closed surfaces; the Euler characteristic of the normal form is the
  alternating sum of the numbers of faces.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.eulerChar_le_two`: connected triangulated
  closed surfaces have Euler characteristic at most two.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.nonempty_homeomorph_sphere_iff`: **a connected
  triangulated closed surface is a sphere if and only if its Euler characteristic is two.**

A polygon model of a compact surface comes from
`TopComb.Surface.hasModel_of_isManifoldWithBoundaryOfDim` and
`TopComb.Surface.PolyComplex.exists_homeomorph_polygon`. The reduction to a normal form is
`TopComb.TriangulatedSurfaces.IsSurfaceWord.exists_wordEquiv`, and normal forms of different types
are distinguished in `TopComb.TriangulatedSurfaces.SurfaceType.eq_of_homeomorph`.

## References

* J. Gallier, D. Xu, *A Guide to the Classification Theorem for Compact Surfaces*, Springer, 2013.
-/

@[expose] public section

open Set Topology Function TopComb.Surface PreAbstractSimplicialComplex TopComb.Pseudomanifold

universe u

namespace TopComb.TriangulatedSurfaces

/-! ### The word of a polygon -/

section Polygon

variable {n : ℕ} (w : EdgePairing n)

/-- The letter of a side: the smaller one of the numbers of the side and of its partner. The
exponents are equal if and only if the sides are glued in the same direction. -/
def pairingLetter (i : Fin (2 * n)) : Letter :=
  ((min i (w.pair i) : Fin (2 * n)), if i < w.pair i then true else !w.inv i)

/-- The word of a polygon with paired sides. -/
def pairingWord : List Letter := List.ofFn (pairingLetter w)

variable {w}

theorem pairingLetter_fst_eq {i j : Fin (2 * n)} :
    (pairingLetter w i).1 = (pairingLetter w j).1 ↔ j = i ∨ j = w.pair i := by
  simp only [pairingLetter, Fin.val_inj]
  constructor
  · intro h
    rcases min_choice i (w.pair i) with h1 | h1 <;> rcases min_choice j (w.pair j) with h2 | h2 <;>
      rw [h1, h2] at h
    · exact .inl h.symm
    · exact .inr (by rw [h, w.pair_pair])
    · exact .inr h.symm
    · exact .inl (by rw [← w.pair_pair j, ← h, w.pair_pair])
  · rintro (rfl | rfl)
    · rfl
    · rw [w.pair_pair, min_comm]

theorem xor_pairingLetter (i : Fin (2 * n)) :
    xor (pairingLetter w i).2 (pairingLetter w (w.pair i)).2 = w.inv i := by
  have h := w.pair_ne i
  simp only [pairingLetter, w.pair_pair, w.inv_pair]
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [ite_eq_right h1.not_gt, ite_eq_left h1]
    simp
  · rw [ite_eq_left h1, ite_eq_right h1.not_gt]
    simp

@[simp] theorem length_pairingWord : (pairingWord w).length = 2 * n := List.length_ofFn

theorem getElem?_pairingWord {k : ℕ} {x : Letter} :
    (pairingWord w)[k]? = some x ↔ ∃ h : k < 2 * n, pairingLetter w ⟨k, h⟩ = x := by
  rw [List.getElem?_eq_some_iff]
  simp [pairingWord]

theorem isSurfaceWord_pairingWord : IsSurfaceWord (pairingWord w) := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  have h1 : (pairingWord w).map Prod.fst =
      (List.finRange (2 * n)).map fun j => (pairingLetter w j).1 := by
    rw [pairingWord, List.ofFn_eq_map, List.map_map]
    rfl
  rw [h1, ← Multiset.coe_count, ← Multiset.map_coe, Multiset.count_map]
  have h2 : (Finset.univ.filter fun j => (pairingLetter w i).1 = (pairingLetter w j).1) =
      {i, w.pair i} := by
    ext j
    simp [pairingLetter_fst_eq]
  have h3 := congrArg Finset.card h2
  rw [Finset.card_pair (w.pair_ne i).symm] at h3
  exact h3

/-- A polygon with paired sides is the space of its word. -/
theorem nonempty_homeomorph_pairingWord : Nonempty (Polygon w ≃ₜ WordSpace (pairingWord w)) := by
  refine ⟨quotHomeomorphOfMap (fun z : Disk => (⟨(), z⟩ : Σ _ : Unit, Disk))
    (isQuotientMap_of_compact
      (continuous_sigmaMk : Continuous (Sigma.mk (β := fun _ : Unit => Disk) ())) fun ⟨_, z⟩ =>
        ⟨z, rfl⟩) (fun a b hab => ?_) ?_ ?_⟩
  · rw [sigma_mk_injective hab]
    exact .refl _
  · rintro _ _ ⟨i, τ, hτ, rfl, rfl⟩
    refine .rel _ _ ⟨(), (), i, w.pair i, (pairingLetter w i).1, (pairingLetter w i).2,
      (pairingLetter w (w.pair i)).2, getElem?_pairingWord.2 ⟨i.2, rfl⟩,
      getElem?_pairingWord.2 ⟨(w.pair i).2, ?_⟩, ?_, τ, hτ, ?_, ?_⟩
    · exact Prod.ext (pairingLetter_fst_eq.2 (.inr rfl)).symm rfl
    · exact fun h => w.pair_ne i (Fin.ext (congrArg Prod.snd h)).symm
    · rw [edgePointDisk_eq_edgeDisk, length_pairingWord]
    · rw [edgePointDisk_eq_edgeDisk, length_pairingWord, xor_pairingLetter,
        PolyComplex.flipParam_eq_partnerParam]
  · rintro _ _ ⟨⟨⟩, ⟨⟩, k, l, a, s, t, hk, hl, hne, τ, hτ, rfl, rfl⟩
    obtain ⟨hk', hk⟩ := getElem?_pairingWord.1 hk
    obtain ⟨hl', hl⟩ := getElem?_pairingWord.1 hl
    have h1 : (⟨l, hl'⟩ : Fin (2 * n)) = w.pair ⟨k, hk'⟩ := by
      rcases pairingLetter_fst_eq.1 ((congrArg Prod.fst hk).trans (congrArg Prod.fst hl).symm)
        with h | h
      · exact (hne (by rw [Fin.mk.inj h])).elim
      · exact h
    have h2 : xor s t = w.inv ⟨k, hk'⟩ := by
      rw [← xor_pairingLetter, ← h1, hk, hl]
    refine ⟨_, _, rfl, rfl, .rel _ _ ⟨⟨k, hk'⟩, τ, hτ, ?_, ?_⟩⟩
    · rw [edgePointDisk_eq_edgeDisk, length_pairingWord]
    · rw [← h1, edgePointDisk_eq_edgeDisk, length_pairingWord, h2,
        PolyComplex.flipParam_eq_partnerParam]

end Polygon

/-- A polygon without sides is the disc. -/
def polygonZeroHomeomorph (w : EdgePairing 0) : Polygon w ≃ₜ Disk where
  toFun := Quot.lift id fun _ _ ⟨i, _⟩ => i.elim0
  invFun := Quot.mk _
  left_inv := by rintro ⟨z⟩; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ continuous_id
  continuous_invFun := continuous_quot_mk

/-! ### Compact surfaces -/

section Surface

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **The classification of closed surfaces.** Every compact connected surface without boundary is
homeomorphic to the polygon with exactly one of the normal forms. -/
theorem existsUnique_surfaceType (h : IsManifoldWithBoundaryOfDim M 1)
    (hb : manifoldBoundary M 1 = ∅) :
    ∃! t : SurfaceType, Nonempty (M ≃ₜ WordSpace t.word) := by
  obtain ⟨m⟩ := hasModel_of_isManifoldWithBoundaryOfDim h
  have hfb : m.C.freeBoundary = ∅ :=
    m.he.symm.trans (image_eq_empty.2 hb)
  have hcl : m.C.IsClosed := by
    intro x hx hfree
    have : m.C.proj (m.C.point x 0) ∈ m.C.freeBoundary :=
      ⟨x, hx, hfree, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    rw [hfb] at this
    exact this
  have : ConnectedSpace m.C.Space := m.e.surjective.connectedSpace m.e.continuous
  obtain ⟨n, w, ⟨e⟩⟩ := m.C.exists_homeomorph_polygon hcl m.two
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ((manifoldBoundary_nonempty_of_disk h
      ((m.e.trans e).trans (polygonZeroHomeomorph w))).ne_empty hb).elim
  · obtain ⟨e'⟩ := nonempty_homeomorph_pairingWord (w := w)
    obtain ⟨t, ⟨e''⟩, -⟩ := isSurfaceWord_pairingWord.exists_wordEquiv (u := pairingWord w)
      (List.ne_nil_of_length_pos (by rw [length_pairingWord]; omega))
    refine ⟨t, ⟨((m.e.trans e).trans e').trans e''⟩, fun t' ⟨e₁⟩ => ?_⟩
    exact SurfaceType.eq_of_homeomorph (e₁.symm.trans (((m.e.trans e).trans e').trans e''))

end Surface

/-! ### Triangulated surfaces -/

namespace IsTriangulatedSurface

variable {ι : Type} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  (h : IsTriangulatedSurface K) (hc : IsConnectedComplex K)

include h hc

/-- **The classification of triangulated closed surfaces.** The polyhedron of a connected
triangulated closed surface is homeomorphic to the polygon with exactly one of the normal forms, and
the Euler characteristic of the normal form is the alternating sum of the numbers of faces. -/
theorem existsUnique_surfaceType :
    ∃! t : SurfaceType, Nonempty (Nerve.Poly K ≃ₜ WordSpace t.word) := by
  have := compactSpace_poly h.finite
  have := connectedSpace_poly h.finite hc
  exact TriangulatedSurfaces.existsUnique_surfaceType h.isManifoldWithBoundaryOfDim.1
    h.isManifoldWithBoundaryOfDim.2

omit hc in
theorem eulerChar_surfaceType {t : SurfaceType} (e : Nerve.Poly K ≃ₜ WordSpace t.word) :
    t.eulerChar = K.eulerChar := by
  have := finiteCWType_poly h.finite
  rw [← SurfaceType.eulerChar_word, ← eulerChar_poly h.finite]
  exact e.symm.eulerChar_eq

/-- Connected triangulated closed surfaces have Euler characteristic at most two. -/
theorem eulerChar_le_two : K.eulerChar ≤ 2 := by
  obtain ⟨t, ⟨e⟩, -⟩ := h.existsUnique_surfaceType hc
  rw [← h.eulerChar_surfaceType e]
  cases t <;> simp only [SurfaceType.eulerChar] <;> omega

/-- **A connected triangulated closed surface is a sphere if and only if its Euler characteristic is
two.** -/
theorem nonempty_homeomorph_sphere_iff :
    Nonempty (Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔
      K.eulerChar = 2 := by
  constructor
  · rintro ⟨e⟩
    have := finiteCWType_poly h.finite
    rw [← eulerChar_poly h.finite, e.eulerChar_eq, TauCeti.eulerChar_sphere (n := 2) (by simp)]
    norm_num
  · intro h2
    obtain ⟨t, ⟨e⟩, -⟩ := h.existsUnique_surfaceType hc
    have h3 := h.eulerChar_surfaceType e
    rw [h2] at h3
    obtain rfl : t = .orientable 0 := by
      cases t with
      | orientable g =>
        simp only [SurfaceType.eulerChar] at h3
        congr 1
        omega
      | nonorientable k =>
        simp only [SurfaceType.eulerChar] at h3
        omega
    exact nonempty_homeomorph_sphere.map fun e' => e.trans e'

end IsTriangulatedSurface

end TopComb.TriangulatedSurfaces
