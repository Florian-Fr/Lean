module

public import HypercubeRips.Facets
public import TopComb.FaceRing.CohenMacaulayRing
public import TopComb.FaceRingLocalCohomology.Depth

@[expose] public section

/-!
# The Cohen–Macaulay property and the depth

Theorem 6.4 of arXiv:2611.20820.

* `HypercubeRips.IsCohenMacaulayOver`: the face ring of a complex on the points of the cube is a
  Cohen–Macaulay ring.
* `HypercubeRips.theorem_6_4`: for `n > r ≥ 1` the complex `VR(I_n; r)` is vertex decomposable if
  and only if it is Cohen–Macaulay over some field, or over every field, if and only if it is pure,
  if and only if `r = 1` or `n = r + 1` (Theorem 1.3 (v)).
* `HypercubeRips.theorem_6_4_depth`: the bounds for the depth and the projective dimension of the
  face ring.
-/

open Finset TopComb TopComb.Leray TopComb.MonomialIdeals HypercubeRips.Point

namespace HypercubeRips

universe u

variable {n r : ℕ}

/-- A complex `S` on the points of the cube is **Cohen–Macaulay** over the field `k` if its
Stanley–Reisner ring is a Cohen–Macaulay ring. -/
def IsCohenMacaulayOver (k : Type u) [Field k] (S : Set (Finset (Point n))) (hS : IsLowerSet S) :
    Prop :=
  TauCeti.Ring.IsCohenMacaulay ((toComplex S hS).StanleyReisnerRing k)

theorem isCohenMacaulayOver_iff {k : Type u} [Field k] {S : Set (Finset (Point n))}
    {hS : IsLowerSet S} : IsCohenMacaulayOver k S hS ↔ IsCohenMacaulay k (toComplex S hS) :=
  FaceRing.ringIsCohenMacaulay_stanleyReisnerRing_iff k _

/-- `VR(I_n; r)` is pure if `r = 1` or `n = r + 1`. All facets have `2^r` elements. -/
theorem card_of_maximal (h : r < n) (hc : r = 1 ∨ n = r + 1) {σ : Finset (Point n)}
    (hσ : Maximal (· ∈ cubeRips n r) σ) : #σ = 2 ^ r := by
  rcases hc with rfl | rfl
  · exact card_of_maximal_one (by omega) hσ
  · exact card_of_maximal_codim_one hσ

/-- (iii) ⇒ (iv) in Theorem 6.4 of arXiv:2611.20820. -/
theorem eq_of_isPure (hr : 1 ≤ r) (h : r < n) (hp : IsPure (cubeRips n r)) : r = 1 ∨ n = r + 1 := by
  by_contra! hcon
  obtain ⟨s, hs⟩ := exists_dim h.le
  obtain ⟨σ, hσ, h1⟩ := exists_two_pow_lt_card (n := n) (r := r) (by omega) (by omega)
  obtain ⟨τ, hστ, hτ⟩ := (Set.toFinite (cubeRips n r)).exists_le_maximal hσ
  have h2 := hp _ _ (maximal_subcube hs (origin n)) hτ
  rw [card_subcube, hs] at h2
  have := card_le_card hστ
  omega

/-- (i) ⇒ (iv) in Theorem 6.4 of arXiv:2611.20820. -/
theorem eq_of_isVertexDecomposable (hr : 1 ≤ r) (h : r < n)
    (hv : IsVertexDecomposable (cubeRips n r)) : r = 1 ∨ n = r + 1 := by
  by_contra! hcon
  rcases isVertexDecomposable_iff.1 hv with ⟨ρ, hρ⟩ | ⟨v, -, hshed, -, -⟩
  · have h1 : ({origin n, antipode (origin n)} : Finset (Point n)) ∈ cubeRips n r := by
      have h2 : ∀ x : Point n, x ∈ ρ := fun x => by
        have h3 : ({x} : Finset (Point n)) ∈ cubeRips n r := singleton_mem_rips.2 (mem_univ x)
        rw [hρ] at h3
        exact singleton_subset_iff.1 h3
      rw [hρ]
      exact fun x _ => h2 x
    have h2 := mem_cubeRips.1 h1 _ (mem_insert_self _ _) _
      (mem_insert_of_mem (mem_singleton_self _))
    rw [hammingDist_antipode] at h2
    omega
  · exact not_isSheddingVertex (by omega) (by omega) v hshed

/-- (iv) ⇒ (i) in Theorem 6.4 of arXiv:2611.20820. -/
theorem isVertexDecomposable_of_eq (hc : r = 1 ∨ n = r + 1) :
    IsVertexDecomposable (cubeRips n r) := by
  rcases hc with rfl | rfl
  · exact isVertexDecomposable_one n
  · exact isVertexDecomposable_codim_one r

/-- (iv) ⇒ (ii) in Theorem 6.4 of arXiv:2611.20820. -/
theorem isCohenMacaulayOver_of_eq (h : r < n) (hc : r = 1 ∨ n = r + 1) (k : Type u) [Field k] :
    IsCohenMacaulayOver k (cubeRips n r) (isLowerSet_rips univ r) :=
  isCohenMacaulayOver_iff.2 ((isVertexDecomposable_of_eq hc).isCohenMacaulay
    (isLowerSet_rips univ r) (Set.toFinite _) (fun _ _ hσ hτ =>
      (card_of_maximal h hc hσ).trans (card_of_maximal h hc hτ).symm) (fun _ => Iff.rfl) k)

/-- **Theorem 6.4 of arXiv:2611.20820** and **Theorem 1.3 (v)**. Let `n > r ≥ 1`. The following are
equivalent: `VR(I_n; r)` is vertex decomposable; it is Cohen–Macaulay over every field; it is
Cohen–Macaulay over some field; it is pure; `r = 1` or `n = r + 1`. -/
theorem theorem_6_4 (hr : 1 ≤ r) (h : r < n) :
    List.TFAE [IsVertexDecomposable (cubeRips n r),
      ∀ (k : Type u) [Field k], IsCohenMacaulayOver k (cubeRips n r) (isLowerSet_rips univ r),
      ∃ (k : Type u) (_ : Field k), IsCohenMacaulayOver k (cubeRips n r) (isLowerSet_rips univ r),
      IsPure (cubeRips n r),
      r = 1 ∨ n = r + 1] := by
  tfae_have 1 → 5 := eq_of_isVertexDecomposable hr h
  tfae_have 5 → 1 := isVertexDecomposable_of_eq
  tfae_have 5 → 2 := fun hc k _ => isCohenMacaulayOver_of_eq h hc k
  tfae_have 2 → 3 := fun h1 => ⟨ULift ℚ, inferInstance, h1 _⟩
  tfae_have 3 → 4 := fun ⟨k, _, h1⟩ =>
    isPure_of_isCohenMacaulay (fun _ => Iff.rfl) (isCohenMacaulayOver_iff.1 h1)
  tfae_have 4 → 5 := eq_of_isPure hr h
  tfae_finish

/-! ### The depth -/

/-- The **depth** of the face ring of a complex `S` on the points of the cube: the least `i` with
`Ext^i(k, k[S]) ≠ 0` over the polynomial ring `k[x_v : v ∈ V]`. -/
noncomputable def faceRingDepth (k : Type u) [Field k] (S : Set (Finset (Point n)))
    (hS : IsLowerSet S) : ℕ∞ :=
  FaceRingLocalCohomology.faceDepth k (toComplex S hS)

/-- The **projective dimension** of the face ring of a complex `S` on the points of the cube over
the polynomial ring `k[x_v : v ∈ V]`, the largest `i` with a nonzero Betti number `β_i`. -/
noncomputable def faceRingProjDim (k : Type u) [Field k] (S : Set (Finset (Point n)))
    (hS : IsLowerSet S) : ℕ∞ :=
  @projDim (Point n) k _ _ (Point.order n) _ _ _ _ _
    (ringQuotPiece (MvPolynomial.stanleyReisnerIdeal k (toComplex S hS).faceIdeal))

/-- The points of the cube are joined to the origin by paths of edges. -/
theorem reflTransGen_origin (hr : 1 ≤ r) (v : Point n) : Relation.ReflTransGen
    (fun a b => ({a, b} : Finset (Point n)) ∈ toComplex (cubeRips n r) (isLowerSet_rips univ r))
    (origin n) v := by
  induction hk : hammingDist (origin n) v generalizing v with
  | zero =>
    obtain rfl := hammingDist_eq_zero.1 hk
    exact .refl
  | succ k ih =>
    obtain ⟨i, hi⟩ : ∃ i, v i = true := by
      by_contra h1
      push Not at h1
      rw [show v = origin n from funext fun i => by simpa [origin] using h1 i,
        hammingDist_self] at hk
      omega
    have h1 := hammingDist_origin_flip hi
    refine (ih (flip {i} v) (by omega)).tail ⟨insert_nonempty _ _, ?_⟩
    have h2 : hammingDist v (flip {i} v) = 1 := by rw [hammingDist_flip, card_singleton]
    rw [mem_cubeRips]
    simp [h2, hammingDist_comm _ v, hr]

/-- **Theorem 6.4 of arXiv:2611.20820**, the bounds: for `n > r ≥ 1` and every field `k` the depth
of the face ring `k[VR(I_n; r)]` lies between `2` and `2^r`, and its projective dimension over the
polynomial ring is at least `2^n - 2^r`. The depth is `2^r` if `r = 1` or `n = r + 1`. -/
theorem theorem_6_4_depth (hr : 1 ≤ r) (h : r < n) (k : Type u) [Field k] :
    2 ≤ faceRingDepth k (cubeRips n r) (isLowerSet_rips univ r) ∧
      faceRingDepth k (cubeRips n r) (isLowerSet_rips univ r) ≤ (2 ^ r : ℕ) ∧
      ((2 ^ n - 2 ^ r : ℕ) : ℕ∞) ≤ faceRingProjDim k (cubeRips n r) (isLowerSet_rips univ r) ∧
      (r = 1 ∨ n = r + 1 →
        faceRingDepth k (cubeRips n r) (isLowerSet_rips univ r) = (2 ^ r : ℕ)) := by
  have hlow := isLowerSet_rips (univ : Finset (Point n)) r
  have haug : TopComb.augFaces (toComplex (cubeRips n r) hlow) = cubeRips n r :=
    augFaces_toComplex hlow (mem_cubeRips.2 (by simp))
  obtain ⟨s, hs⟩ := exists_dim h.le
  have hmax := maximal_subcube (n := n) hs (origin n)
  have h2 : faceRingDepth k (cubeRips n r) hlow ≤ (2 ^ r : ℕ) := by
    have h1 := FaceRingLocalCohomology.faceDepth_le_card (k := k)
      (K := toComplex (cubeRips n r) hlow) (σ := subcube s (origin n)) (by rwa [haug])
    rwa [card_subcube, hs] at h1
  refine ⟨?_, h2, ?_, fun hc => ?_⟩
  · refine FaceRingLocalCohomology.le_depth_iff.2 fun σ hσ => ?_
    rw [haug] at hσ
    rcases Nat.lt_or_ge #σ 2 with h1 | h1
    · rcases σ.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · rw [card_empty, show PreAbstractSimplicialComplex.link (toComplex (cubeRips n r) hlow) ∅ =
          toComplex (cubeRips n r) hlow from SetLike.ext fun τ => by
            rw [PreAbstractSimplicialComplex.mem_link, union_empty]
            simp]
        exact isAcyclicBelow_two_of_reflTransGen
          ⟨singleton_nonempty _, singleton_mem_rips.2 (mem_univ (origin n))⟩
          fun v _ => reflTransGen_origin hr v
      · obtain rfl : σ = {v} := eq_singleton_iff_unique_mem.2 ⟨hv, fun x hx =>
          card_le_one.1 (by omega) x hx v hv⟩
        rw [card_singleton]
        refine isAcyclicBelow_one_of_mem (s := {flip {⟨0, by omega⟩} v}) ?_
        have h3 : hammingDist v (flip {⟨0, by omega⟩} v) = 1 := by
          rw [hammingDist_flip, card_singleton]
        rw [PreAbstractSimplicialComplex.mem_link]
        refine ⟨⟨singleton_nonempty _, singleton_mem_rips.2 (mem_univ _)⟩,
          disjoint_singleton.2 fun h4 => ?_, singleton_nonempty _ |>.mono subset_union_left, ?_⟩
        · rw [h4, hammingDist_self] at h3
          omega
        · rw [singleton_union, mem_cubeRips]
          simp [h3, hammingDist_comm _ v, hr]
    · rw [Nat.sub_eq_zero_of_le h1]
      exact fun _ j hj => absurd hj (Nat.not_lt_zero j)
  · have h3 : faceRingDepth k (cubeRips n r) hlow + faceRingProjDim k (cubeRips n r) hlow =
        (2 ^ n : ℕ) := by
      let _ := Point.order n
      have h4 := depth_quotient_add_projDim (k := k)
        (isMonomialIdeal_faceIdeal (toComplex (cubeRips n r) hlow)) faceIdeal_ne_top
      rwa [show Fintype.card (Point n) = 2 ^ n by simp [Point]] at h4
    have key : ∀ a b : ℕ∞, a + b = (2 ^ n : ℕ) → a ≤ (2 ^ r : ℕ) →
        ((2 ^ n - 2 ^ r : ℕ) : ℕ∞) ≤ b := by
      intro a b hab ha
      rw [ENat.natCast_sub, ← hab]
      exact tsub_le_iff_left.2 (by gcongr)
    exact key _ _ h3 h2
  · have hp : 0 < 2 ^ r := by positivity
    have h3 := (FaceRingLocalCohomology.faceDepth_eq_iff_isCohenMacaulay (k := k)
      (K := toComplex (cubeRips n r) hlow) (d := 2 ^ r - 1) (fun σ hσ => ?_)
      ⟨subcube s (origin n), ⟨card_pos.1 (by rw [card_subcube]; positivity), hmax.prop⟩, by
        rw [card_subcube, hs]; omega⟩).2
      (isCohenMacaulayOver_iff.1 (isCohenMacaulayOver_of_eq h hc k))
    · rwa [Nat.sub_add_cancel hp] at h3
    · obtain ⟨τ, hστ, hτ⟩ := (Set.toFinite (cubeRips n r)).exists_le_maximal hσ.2
      rw [Nat.sub_add_cancel hp, ← card_of_maximal h hc hτ]
      exact card_le_card hστ

end HypercubeRips
