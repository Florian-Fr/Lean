module

public import Mathlib.Data.Finset.Interval
public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere
public import TopComb.FaceNumbers.SimplicialSphere
public import TopComb.PolyhedralProducts.BettiNumbers
public import TopComb.PolyhedralProducts.Manifold
public import TopComb.Smith.Singular

/-!
# The Euler characteristic of real moment-angle complexes and the surfaces of polygons

Let `K` be a simplicial complex on a finite set `ι` with `n` elements. The real moment-angle complex
of `K` is a subcomplex of the cube `[-1, 1]^n`, and its Euler characteristic is
`∑_σ (-1)^{|σ|} 2^{n - |σ|}`, where `σ` runs over the empty set and the faces of `K`.

For the boundary of a polygon with `n ≥ 3` vertices, the real moment-angle complex is a closed
surface of Euler characteristic `2^{n - 2} (4 - n)`.

## Main statements

* `sum_finrank_homologyOfCard`: the alternating sum of the dimensions of the reduced homology groups
  is the alternating sum of the numbers of faces.
* `singularEulerChar_realMomentAngleComplex`: the Euler characteristic of the real moment-angle
  complex.
* `polygon`, `isCombinatorialSphere_polygon`, `nonempty_polygon_homeomorph_circle`: the boundary of
  a polygon with `m + 3` vertices as a simplicial complex; its polyhedron is a circle.
* `singularEulerChar_realMomentAngleComplex_polygon`,
  `nonempty_chartedSpace_realMomentAngleComplex_polygon`: the surface of a polygon.

## References

* H. S. M. Coxeter, *Regular skew polyhedra in three and four dimensions, and their topological
  analogues*, 1938.
* V. M. Buchstaber, T. E. Panov, *Toric Topology*, 2015.
-/

@[expose] public section

open Set CategoryTheory Module TopComb.SetChain TopComb.FaceRing PreAbstractSimplicialComplex
open TauCeti (bettiNumber bettiNumber_def)
open TopComb.Smith (singularEulerChar)

namespace TopComb.PolyhedralProducts

/-! ### Counting ranks -/

section Ranks

variable {α : Type*} [LinearOrder α] {k : Type*} [Field k] {S : Set (Finset α)}

/-- The rank of the boundary map on the chains with `j + 1` vertices. -/
theorem finrank_boundariesOfCard_add {j : ℕ} (hfin : (faces S (j + 1)).Finite) :
    finrank k (boundariesOfCard k S j) + finrank k (cyclesOfCard k S (j + 1)) =
      (faces S (j + 1)).ncard := by
  have := hfin.to_subtype
  have : Module.Finite k (Finsupp.supported k k (faces S (j + 1))) :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  rw [← finrank_supported (k := k)]
  exact finrank_map_add_finrank_inf_ker (Finsupp.supported k k (faces S (j + 1))) (bd k)

/-- **The Euler–Poincaré formula** for the reduced homology of a finite simplicial complex, which is
indexed by the numbers of vertices. -/
theorem sum_finrank_homologyOfCard (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hfin : S.Finite) {n : ℕ}
    (hn : ∀ s ∈ S, s.card ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * (finrank k (homologyOfCard k S j) : ℤ) =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * ((faces S j).ncard : ℤ) := by
  have hf (j : ℕ) : (faces S j).Finite := hfin.subset fun _ hs => hs.1
  have key (m : ℕ) :
      ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (finrank k (homologyOfCard k S j) : ℤ) =
        ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * ((faces S j).ncard : ℤ) -
          (-1) ^ m * (finrank k (boundariesOfCard k S m) : ℤ) := by
    induction m with
    | zero =>
      have h₁ := finrank_cyclesOfCard (k := k) hS hfin (n := 0) (by simp)
      have h₂ := finrank_homologyOfCard_add (k := k) hS (hf 0)
      simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul] at h₁ ⊢
      omega
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (m + 1)]
      have h₁ := finrank_boundariesOfCard_add (k := k) (hf (m + 1))
      have h₂ := finrank_homologyOfCard_add (k := k) hS (hf (m + 1))
      have h₁' : (finrank k (boundariesOfCard k S m) : ℤ) +
        finrank k (cyclesOfCard k S (m + 1)) = (faces S (m + 1)).ncard := mod_cast h₁
      have h₂' : (finrank k (homologyOfCard k S (m + 1)) : ℤ) +
        finrank k (boundariesOfCard k S (m + 1)) = finrank k (cyclesOfCard k S (m + 1)) :=
        mod_cast h₂
      rw [← h₁', ← h₂', pow_succ]
      ring
  have h₀ : finrank k (boundariesOfCard k S n) = 0 := by
    have h := finrank_boundariesOfCard_add (k := k) (hf (n + 1))
    have : faces S (n + 1) = ∅ := Set.eq_empty_of_forall_notMem fun s hs => by
      have := hn s hs.1
      rw [hs.2] at this
      omega
    rw [this, Set.ncard_empty] at h
    omega
  rw [key n, h₀, Nat.cast_zero, mul_zero, sub_zero]

open Classical in
omit [LinearOrder α] in
/-- An alternating sum of the numbers of faces as a sum over the faces. -/
theorem sum_ncard_faces [Fintype α] {n : ℕ} (hn : ∀ s ∈ S, s.card ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * ((faces S j).ncard : ℤ) =
      ∑ s : Finset α with s ∈ S, (-1 : ℤ) ^ s.card := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
    fun s hs => Finset.mem_range.mpr (Nat.lt_succ_of_le (hn s (Finset.mem_filter.mp hs).2))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : faces S j = ((Finset.univ.filter fun s : Finset α => s ∈ S).filter
      fun s => s.card = j : Finset (Finset α)) := by
    ext s
    exact ⟨fun h => Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, h.1⟩, h.2⟩), fun h =>
      have h' := Finset.mem_filter.mp (Finset.mem_coe.mp h)
      ⟨(Finset.mem_filter.mp h'.1).2, h'.2⟩⟩
  rw [h, Set.ncard_coe_finset, Finset.sum_congr rfl fun s hs => by
    rw [(Finset.mem_filter.mp hs).2], Finset.sum_const, nsmul_eq_mul, mul_comm]

end Ranks

/-! ### The real moment-angle complex -/

section Real

variable {ι : Type} [LinearOrder ι] [Fintype ι] (K : PreAbstractSimplicialComplex ι) (F : Type)
  [Field F]

/-- The Betti numbers of the real moment-angle complex vanish in the degrees greater than the number
of vertices. -/
theorem bettiNumber_realMomentAngleComplex_of_lt {i : ℕ} (hi : Fintype.card ι < i) :
    bettiNumber F (realMomentAngleComplex K) i = 0 := by
  rw [bettiNumber_realMomentAngleComplex]
  exact Finset.sum_eq_zero fun J _ => finrank_homologyOfCard_restrictFaces_of_lt K F
    ((Finset.card_le_univ J).trans_lt hi)

open Classical in
/-- **The Euler characteristic of the real moment-angle complex.** Let `K` be a simplicial complex
on a set with `n` elements. The Euler characteristic of the real moment-angle complex of `K` is the
sum of `(-1)^{|σ|} 2^{n - |σ|}` over the empty set and the faces `σ` of `K`. -/
theorem singularEulerChar_realMomentAngleComplex :
    singularEulerChar F (realMomentAngleComplex K) =
      ∑ σ : Finset ι with σ ∈ augFaces K, (-1 : ℤ) ^ σ.card * 2 ^ (Fintype.card ι - σ.card) := by
  have h₁ : singularEulerChar F (realMomentAngleComplex K) =
      ∑ i ∈ Finset.range (Fintype.card ι + 1),
        (-1 : ℤ) ^ i * (bettiNumber F (realMomentAngleComplex K) i : ℤ) := by
    refine (finsum_congr fun i => by rw [bettiNumber_def]).trans
      (finsum_eq_sum_of_support_subset
        (fun i => (-1 : ℤ) ^ i * (bettiNumber F (realMomentAngleComplex K) i : ℤ)) fun i hi => ?_)
    by_contra h
    refine hi ?_
    have h' : Fintype.card ι < i := by
      by_contra h''
      exact h (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
    change (-1 : ℤ) ^ i * (bettiNumber F (realMomentAngleComplex K) i : ℤ) = 0
    rw [bettiNumber_realMomentAngleComplex_of_lt K F h', Nat.cast_zero, mul_zero]
  have h₂ (J : Finset ι) : ∑ i ∈ Finset.range (Fintype.card ι + 1),
      (-1 : ℤ) ^ i * (finrank F (homologyOfCard F (restrictFaces K J) i) : ℤ) =
        ∑ σ : Finset ι with σ ∈ restrictFaces K J, (-1 : ℤ) ^ σ.card := by
    rw [sum_finrank_homologyOfCard restrictFaces_down (Set.toFinite _)
      fun s _ => Finset.card_le_univ s, sum_ncard_faces fun s _ => Finset.card_le_univ s]
  simp only [h₁, bettiNumber_realMomentAngleComplex, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun J _ => h₂ J]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : σ ∈ augFaces K
  · have h₃ : (Finset.univ.filter fun J : Finset ι => σ ∈ restrictFaces K J) =
        Finset.Icc σ Finset.univ := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
      exact ⟨fun h => ⟨h.2, Finset.subset_univ J⟩, fun h => ⟨hσ, h.1⟩⟩
    rw [← Finset.sum_filter, h₃, Finset.sum_const, Finset.card_Icc_finset (Finset.subset_univ σ),
      Finset.card_univ, ite_eq_left hσ, nsmul_eq_mul, mul_comm]
    push_cast
    rfl
  · rw [ite_eq_right hσ]
    exact Finset.sum_eq_zero fun J _ => ite_eq_right fun h => hσ h.1

end Real

/-! ### Polygons -/

section Polygon

/-- The edge of the polygon with the vertices `0, …, m + 2` from `j` to `j + 1`, modulo `m + 3`. -/
def polygonEdge (m : ℕ) (j : Fin (m + 3)) : Finset (Fin (m + 3)) := {j, j + 1}

/-- **The boundary of the polygon** with `m + 3` vertices as a simplicial complex. -/
def polygon (m : ℕ) : PreAbstractSimplicialComplex (Fin (m + 3)) := ofFacets (polygonEdge m)

variable {m : ℕ}

theorem mem_polygonEdge {i j : Fin (m + 3)} : i ∈ polygonEdge m j ↔ i = j ∨ i = j + 1 := by
  simp [polygonEdge]

theorem mem_polygonEdge_iff_val {i j : Fin (m + 3)} : i ∈ polygonEdge m j ↔
    (i : ℕ) = j ∨ (i : ℕ) = if (j : ℕ) = m + 2 then 0 else (j : ℕ) + 1 := by
  rw [mem_polygonEdge, Fin.ext_iff, Fin.ext_iff, Fin.val_add_one]
  exact or_congr_right (Eq.congr_right (if_congr (by rw [Fin.ext_iff, Fin.val_last]) rfl rfl))

theorem polygonEdge_succ_ne (j : Fin (m + 3)) : j ≠ j + 1 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_add_one] at this
  split_ifs at this with h'
  · rw [h', Fin.val_last] at this
    omega
  · omega

theorem card_polygonEdge (j : Fin (m + 3)) : (polygonEdge m j).card = 2 :=
  Finset.card_pair (polygonEdge_succ_ne j)

theorem polygonEdge_injective : Function.Injective (polygonEdge m) := by
  intro i j h
  have h₁ : i ∈ polygonEdge m j := h ▸ mem_polygonEdge.mpr (.inl rfl)
  have h₂ : j ∈ polygonEdge m i := h ▸ mem_polygonEdge.mpr (.inl rfl)
  rw [mem_polygonEdge_iff_val] at h₁ h₂
  refine Fin.ext ?_
  split_ifs at h₁ h₂ <;> omega

theorem mem_polygon {σ : Finset (Fin (m + 3))} :
    σ ∈ polygon m ↔ σ.Nonempty ∧ ∃ j, σ ⊆ polygonEdge m j := mem_ofFacets_iff

/-- The edges of the polygon in their cyclic order are a shelling. -/
theorem isShellingOrder_polygonEdge : IsShellingOrder 1 (polygonEdge m) := by
  refine isShellingOrder_iff_finset.mpr ⟨card_polygonEdge, fun i j hij => ?_⟩
  have hj := j.2
  have hij' : (i : ℕ) < j := hij
  by_cases hl : (j : ℕ) = m + 2 ∧ (i : ℕ) = 0
  · refine ⟨i, j, hij, mem_polygonEdge.mpr (.inl rfl), subset_rfl, ?_⟩
    ext x
    simp only [Finset.mem_inter, Finset.mem_erase, mem_polygonEdge_iff_val,
      ne_eq, Fin.ext_iff]
    split_ifs <;> omega
  · have hw : ((j + 1 : Fin (m + 3)) : ℕ) = if (j : ℕ) = m + 2 then 0 else (j : ℕ) + 1 := by
      rw [Fin.val_add_one]
      exact if_congr (by rw [Fin.ext_iff, Fin.val_last]) rfl rfl
    have hm : j + 1 ∈ polygonEdge m j := mem_polygonEdge.mpr (.inr rfl)
    generalize j + 1 = w at hw hm
    refine ⟨⟨j - 1, by omega⟩, w, Fin.lt_def.mpr (show (j : ℕ) - 1 < j by omega), hm, ?_, ?_⟩
    · intro x
      simp only [Finset.mem_inter, mem_polygonEdge_iff_val]
      split_ifs at hw ⊢ <;> omega
    · ext x
      simp only [Finset.mem_inter, Finset.mem_erase, mem_polygonEdge_iff_val, ne_eq, Fin.ext_iff]
      split_ifs at hw ⊢ <;> omega

/-- Every vertex of the polygon lies in exactly two edges. -/
theorem encard_incidentFacets_polygon {ρ : Finset (Fin (m + 3))} (hρ : (polygon m).IsRidge 1 ρ) :
    ((polygon m).incidentFacets 1 ρ).encard = 2 := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (isRidge_iff.mp hρ).2
  have h : (polygon m).incidentFacets 1 {v} = {polygonEdge m v, polygonEdge m (v - 1)} := by
    ext σ
    rw [mem_incidentFacets_iff, Finset.singleton_subset_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      obtain ⟨j, hj⟩ := (mem_polygon.mp h₁).2
      obtain rfl := Finset.eq_of_subset_of_card_le hj (by rw [card_polygonEdge, h₃])
      rcases mem_polygonEdge.mp h₂ with rfl | rfl
      · exact .inl rfl
      · exact .inr (by rw [add_sub_cancel_right])
    · have h₀ (j : Fin (m + 3)) : polygonEdge m j ∈ polygon m :=
        mem_polygon.mpr ⟨⟨j, mem_polygonEdge.mpr (.inl rfl)⟩, j, subset_rfl⟩
      rintro (rfl | rfl)
      · exact ⟨h₀ _, mem_polygonEdge.mpr (.inl rfl), card_polygonEdge _⟩
      · exact ⟨h₀ _, mem_polygonEdge.mpr (.inr (sub_add_cancel v 1).symm), card_polygonEdge _⟩
  rw [h, Set.encard_pair]
  intro h'
  have := polygonEdge_succ_ne (v - 1)
  rw [sub_add_cancel] at this
  exact this (polygonEdge_injective h').symm

/-- The boundary of a polygon is a combinatorial circle. -/
theorem isCombinatorialSphere_polygon (m : ℕ) : IsCombinatorialSphere (polygon m) 1 := by
  refine isShellingOrder_polygonEdge.isCombinatorialSphere_of_isClosedWeakPseudomanifold le_rfl
    (by omega) (isClosedWeakPseudomanifold_iff.mpr ⟨isWeakPseudomanifold_iff.mpr
      ⟨(isShellable_iff.mpr ⟨_, _, isShellingOrder_polygonEdge, rfl⟩).isPure,
        fun ρ hρ => (encard_incidentFacets_polygon hρ).le⟩,
      pseudomanifoldBoundary_eq_bot_iff.mpr fun ρ hρ => ?_⟩)
  have h := isBoundaryRidge_iff.mp hρ
  have h₂ := encard_incidentFacets_polygon h.1
  rw [show (polygon m).incidentFacets 1 ρ = (ofFacets (polygonEdge m)).incidentFacets 1 ρ from rfl,
    h.2] at h₂
  exact absurd h₂ (by decide)

/-- The polyhedron of the boundary of a polygon is a circle. -/
theorem nonempty_polygon_homeomorph_circle (m : ℕ) :
    Nonempty (Nerve.Poly (polygon m) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere (isCombinatorialSphere_polygon m)

/-- The real moment-angle complex of a polygon is a closed surface. -/
theorem nonempty_chartedSpace_realMomentAngleComplex_polygon (m : ℕ) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (realMomentAngleComplex (polygon m))) :=
  nonempty_chartedSpace_realMomentAngleComplex (nonempty_polygon_homeomorph_circle m).some

/-- The moment-angle complex of a polygon with `m + 3` vertices is a manifold of dimension
`m + 5`. -/
theorem nonempty_chartedSpace_momentAngleComplex_polygon (m : ℕ) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (m + 5))) (momentAngleComplex (polygon m))) := by
  have := nonempty_chartedSpace_momentAngleComplex (nonempty_polygon_homeomorph_circle m).some
  rwa [Fintype.card_fin] at this

open Classical in
/-- The empty set, the vertices and the edges of a polygon. -/
theorem filter_mem_augFaces_polygon :
    (Finset.univ.filter fun σ : Finset (Fin (m + 3)) => σ ∈ augFaces (polygon m)) =
      insert ∅ (Finset.univ.image (fun v : Fin (m + 3) => ({v} : Finset (Fin (m + 3)))) ∪
        Finset.univ.image (polygonEdge m)) := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union,
    Finset.mem_image]
  refine or_congr_right (mem_polygon.trans ⟨fun ⟨h₁, j, hj⟩ => ?_, ?_⟩)
  · have h₂ := Finset.card_le_card hj
    rw [card_polygonEdge] at h₂
    have h₃ := Finset.card_pos.mpr h₁
    obtain h | h : σ.card = 1 ∨ σ.card = 2 := by omega
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
      exact .inl ⟨v, rfl⟩
    · exact .inr ⟨j, (Finset.eq_of_subset_of_card_le hj (by rw [card_polygonEdge, h])).symm⟩
  · rintro (⟨v, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Finset.singleton_nonempty v, v,
        Finset.singleton_subset_iff.mpr (mem_polygonEdge.mpr (.inl rfl))⟩
    · exact ⟨⟨j, mem_polygonEdge.mpr (.inl rfl)⟩, j, subset_rfl⟩

/-- **The surface of a polygon** (H. S. M. Coxeter). The real moment-angle complex of a polygon with
`n = m + 3` vertices has the Euler characteristic `2^{n - 2} (4 - n) = 2^{m + 1} (1 - m)`. -/
theorem singularEulerChar_realMomentAngleComplex_polygon (F : Type) [Field F] (m : ℕ) :
    singularEulerChar F (realMomentAngleComplex (polygon m)) = 2 ^ (m + 1) * (1 - m) := by
  classical
  rw [singularEulerChar_realMomentAngleComplex, filter_mem_augFaces_polygon, Finset.sum_insert,
    Finset.sum_union, Finset.sum_image fun _ _ _ _ h => Finset.singleton_injective h,
    Finset.sum_image fun _ _ _ _ h => polygonEdge_injective h]
  · simp only [Finset.card_empty, Finset.card_singleton, card_polygonEdge, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show m + 3 - 1 = m + 2 from rfl,
      show m + 3 - 2 = m + 1 from rfl, Nat.sub_zero]
    push_cast
    ring
  · refine Finset.disjoint_left.mpr fun σ h₁ h₂ => ?_
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h₂
    have := congrArg Finset.card hj
    rw [card_polygonEdge, Finset.card_singleton] at this
    omega
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨v, -, hv⟩ := Finset.mem_image.mp h
      exact Finset.singleton_ne_empty v hv
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
      have := congrArg Finset.card hj
      rw [card_polygonEdge, Finset.card_empty] at this
      omega

end Polygon

end TopComb.PolyhedralProducts
