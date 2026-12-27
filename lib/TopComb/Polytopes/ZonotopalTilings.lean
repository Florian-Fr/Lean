module

public import TopComb.OrientedMatroid.ElementLifts
public import TopComb.Polytopes.ZonotopeCells
public import TopComb.Polytope.PolyhedralComplex
import TopComb.Polytopes.FacetInequalities

/-!
# Zonotopal tilings from lifts of oriented matroids

Let `v` be a finite family of vectors, and let `Z` be its zonotope with the center `z`. A set `𝒪` of
sign vectors is a *zonotopal tiling* of `Z` if the cells `zonotopeCell v z X`, `X ∈ 𝒪`, form a
polyhedral complex with the union `Z` such that inclusion of cells is the reversed conformal order
of the sign vectors.

## Main definitions

* `Polytopes.IsZonotopalTiling v z 𝒪`: the set `𝒪` of sign vectors is a zonotopal tiling.
* `Polytopes.IsZonotopalTiling.toComplex`: the polyhedral complex of the tiles.

## Main results

* `Polytopes.zonotopeCell_inter`: two cells of affine covectors of a lift that have a common point
  meet in the cell of the composition of the two sign vectors.
* `Polytopes.exists_mem_zonotopeCell`: the cells of the affine covectors of a lift cover the
  zonotope.
* `Polytopes.isZonotopalTiling_affineCovectors`: **the affine covectors of a lift by one element of
  the oriented matroid of `v` form a zonotopal tiling.** This is one half of the theorem of Bohne
  and Dress.

For the first statement, the difference of two families of coefficients of a common point is a
dependence of `v`, and its sign vector extends to a vector of the lift that is orthogonal to both
covectors. The covering is proved by induction on the number of summands. If the last coefficient
`t` of a point varies, then the other summands give a point in a smaller zonotope, which lies in a
cell of the smaller tiling. The parameters `t` for which this cell lies on the positive side of the
last element and those for which it lies on the negative side are closed sets, and both occur unless
an end of the interval already gives a cell. So they have a common point, and elimination of the
last element gives a cell in its zone.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 7.5.
* J. Bohne, *Eine kombinatorische Analyse zonotopaler Raumaufteilungen*, Dissertation, Bielefeld,
  1992.
* J. Richter-Gebert, G. M. Ziegler, *Zonotopal tilings and the Bohne–Dress theorem*, in: Jerusalem
  Combinatorics '93, Contemp. Math. 178 (1994), 211–232.
-/

@[expose] public section

open Set Module Convex TopComb.OrientedMatroid
open scoped TopComb.SignVector

namespace TopComb.Polytopes

variable {ι E : Type*} [Fintype ι]

section Coefficients

variable [AddCommGroup E] [Module ℝ E] {v : ι → E} {z : E} {X Y : ι → SignType}
  {L : OrientedMatroid (Option ι)}

private theorem mul_sign_nonneg {a : SignType} {r : ℝ} (h : 0 ≤ (a : ℝ) * r) :
    0 ≤ a * SignType.sign r := by
  rcases SignType.trichotomy a with rfl | rfl | rfl
  · rw [SignType.coe_neg_one, neg_one_mul, neg_nonneg] at h
    rw [neg_one_mul, ← Left.sign_neg]
    exact sign_nonneg_iff.2 (neg_nonneg.2 h)
  · rw [zero_mul]
  · rw [SignType.coe_one, one_mul] at h
    rw [one_mul]
    exact sign_nonneg_iff.2 h

private theorem coe_mul_sub_nonneg {a : SignType} {c d : ℝ} (hc : a ≠ 0 → c = a)
    (hd : -1 ≤ d ∧ d ≤ 1) : 0 ≤ (a : ℝ) * (c - d) := by
  rcases SignType.trichotomy a with rfl | rfl | rfl
  · rw [hc (by decide), SignType.coe_neg_one]
    linarith [hd.1]
  · simp
  · rw [hc (by decide), SignType.coe_one]
    linarith [hd.2]

private theorem nonpos_aux : ∀ a s : SignType, 0 ≤ a * -s → a * s ≤ 0 := by decide

/-- **Coefficients of a common point.** Let `X` and `Y` be affine covectors of a lift, and let `c`
and `d` be coefficients of the same point in the cells of `X` and `Y`, for the partial sums over
`S`. Then `c` and `d` agree at all elements of `S` where `X` or `Y` is not zero. -/
theorem coefficient_eq_of_sum_eq (hL : IsLift (ofVectors ℝ v) L) (hX : X ∈ L.affineCovectors)
    (hY : Y ∈ L.affineCovectors) {S : Finset ι} {c d : ι → ℝ}
    (hc : ∀ i ∈ S, -1 ≤ c i ∧ c i ≤ 1) (hd : ∀ i ∈ S, -1 ≤ d i ∧ d i ≤ 1)
    (hcX : ∀ i ∈ S, X i ≠ 0 → c i = X i) (hdY : ∀ i ∈ S, Y i ≠ 0 → d i = Y i)
    (h : ∑ i ∈ S, c i • v i = ∑ i ∈ S, d i • v i) {i : ι} (hi : i ∈ S)
    (hXY : X i ≠ 0 ∨ Y i ≠ 0) : c i = d i := by
  classical
  let u : ι → ℝ := fun i => if i ∈ S then c i - d i else 0
  have hu : (fun i => SignType.sign (u i)) ∈ (ofVectors ℝ v).vectors := by
    refine mem_vectors_ofVectors.2 ⟨u, ?_, fun _ => rfl⟩
    simp only [u, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, sub_smul,
      Finset.sum_sub_distrib, h, sub_self]
  have h1 := hL.mul_eq_zero hX hY hu (fun j => mul_sign_nonneg ?_) (fun j => nonpos_aux _ _ ?_) i
  · have h2 : SignType.sign (u i) = 0 := by
      rcases hXY with h' | h'
      · exact (mul_eq_zero.1 h1.1).resolve_left h'
      · exact (mul_eq_zero.1 h1.2).resolve_left h'
    have h3 := sign_eq_zero_iff.1 h2
    simp only [u, hi, ite_true] at h3
    linarith
  · by_cases hj : j ∈ S
    · simpa only [u, hj, ite_true] using coe_mul_sub_nonneg (hcX j hj) (hd j hj)
    · simp [u, hj]
  · rw [← Left.sign_neg]
    refine mul_sign_nonneg ?_
    by_cases hj : j ∈ S
    · simpa only [u, hj, ite_true, neg_sub] using coe_mul_sub_nonneg (hdY j hj) (hc j hj)
    · simp [u, hj]

/-- **The intersection of two tiles.** If the cells of two affine covectors of a lift have a common
point, then they meet in the cell of the composition of the two sign vectors. -/
theorem zonotopeCell_inter (hL : IsLift (ofVectors ℝ v) L) (hX : X ∈ L.affineCovectors)
    (hY : Y ∈ L.affineCovectors) (h : (zonotopeCell v z X ∩ zonotopeCell v z Y).Nonempty) :
    zonotopeCell v z X ∩ zonotopeCell v z Y = zonotopeCell v z (X ∘ₛ Y) ∧ X ≤ₛ Y ∘ₛ X := by
  have key : ∀ {c d : ι → ℝ}, (∀ i, -1 ≤ c i ∧ c i ≤ 1) → (∀ i, X i ≠ 0 → c i = X i) →
      (∀ i, -1 ≤ d i ∧ d i ≤ 1) → (∀ i, Y i ≠ 0 → d i = Y i) →
      z + ∑ i, c i • v i = z + ∑ i, d i • v i → ∀ i, X i ≠ 0 ∨ Y i ≠ 0 → c i = d i :=
    fun hc hcX hd hdY h i hi => coefficient_eq_of_sum_eq hL hX hY (S := Finset.univ)
      (fun i _ => hc i) (fun i _ => hd i) (fun i _ => hcX i) (fun i _ => hdY i)
      (add_left_cancel h) (Finset.mem_univ i) hi
  have hcoe : ∀ a b : SignType, (a : ℝ) = b → a = b := by
    intro a b hab
    rcases SignType.trichotomy a with rfl | rfl | rfl <;>
      rcases SignType.trichotomy b with rfl | rfl | rfl <;> first | rfl | (norm_num at hab)
  have hsep : ∀ i, X i ≠ 0 → Y i ≠ 0 → X i = Y i := by
    obtain ⟨x, ⟨c, hc, hcX, rfl⟩, d, hd, hdY, h⟩ := h
    exact fun i h1 h2 => hcoe _ _
      ((hcX i h1).symm.trans ((key hc hcX hd hdY h i (Or.inl h1)).trans (hdY i h2)))
  have hle : X ≤ₛ Y ∘ₛ X := fun i hi => by
    by_cases h' : Y i = 0
    · rw [SignVector.comp_of_eq_zero h']
    · rw [SignVector.comp_of_ne_zero h', hsep i hi h']
  have hle' : Y ≤ₛ X ∘ₛ Y := fun i hi => by
    by_cases h' : X i = 0
    · rw [SignVector.comp_of_eq_zero h']
    · rw [SignVector.comp_of_ne_zero h', hsep i h' hi]
  refine ⟨Subset.antisymm ?_ (subset_inter (zonotopeCell_anti v z fun i hi =>
    (SignVector.comp_of_ne_zero hi).symm) (zonotopeCell_anti v z hle')), hle⟩
  rintro x ⟨⟨c, hc, hcX, rfl⟩, d, hd, hdY, h⟩
  refine ⟨c, hc, fun i hi => ?_, rfl⟩
  by_cases h' : X i = 0
  · rw [SignVector.comp_of_eq_zero h'] at hi ⊢
    rw [key hc hcX hd hdY h i (Or.inr hi), hdY i hi]
  · rw [SignVector.comp_of_ne_zero h', hcX i h']

/-- **Inclusion of tiles** is the reversed conformal order of the sign vectors. -/
theorem zonotopeCell_subset_iff_of_isLift (hL : IsLift (ofVectors ℝ v) L)
    (hX : X ∈ L.affineCovectors) (hY : Y ∈ L.affineCovectors) :
    zonotopeCell v z Y ⊆ zonotopeCell v z X ↔ X ≤ₛ Y := by
  refine ⟨fun h i hi => ?_, zonotopeCell_anti v z⟩
  have h0 := center_mem_zonotopeCell v z Y
  obtain ⟨c, hc, hcX, hcY⟩ := h h0
  have h1 := coefficient_eq_of_sum_eq hL hX hY (S := Finset.univ) (d := fun i => (Y i : ℝ))
    (fun i _ => hc i) (fun i _ => coe_signType_mem _) (fun i _ => hcX i) (fun _ _ _ => rfl)
    (add_left_cancel hcY).symm (Finset.mem_univ i) (Or.inl hi)
  rw [hcX i hi] at h1
  revert h1
  rcases SignType.trichotomy (X i) with h' | h' | h' <;>
    rcases SignType.trichotomy (Y i) with h'' | h'' | h'' <;> rw [h', h''] <;> norm_num

/-- **The face of a linear form** on a cell: the points of the cell of `X` at which `φ` is largest
form the cell of the composition of `X` and the signs of the numbers `φ (v i)`. -/
theorem setOf_isMaxOn_cell (v : ι → E) (z : E) (X : ι → SignType) (φ : E →ₗ[ℝ] ℝ) :
    {x ∈ zonotopeCell v z X | ∀ y ∈ zonotopeCell v z X, φ y ≤ φ x} =
      zonotopeCell v z (X ∘ₛ signsOf v φ) := by
  -- the coefficients that are not fixed by `X` enter like those of a smaller zonotope
  let a : ι → ℝ := fun i => if X i = 0 then |φ (v i)| else X i * φ (v i)
  have hle : ∀ {c : ι → ℝ}, (∀ i, -1 ≤ c i ∧ c i ≤ 1) → (∀ i, X i ≠ 0 → c i = X i) →
      ∀ i ∈ Finset.univ, c i * φ (v i) ≤ a i := by
    intro c hc hcX i _
    by_cases hi : X i = 0
    · simp only [a, hi, ite_true]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 (hc i))
    · simp only [a, hi, ite_false, hcX i hi, le_refl]
  have heq : ∀ {c : ι → ℝ}, (∀ i, -1 ≤ c i ∧ c i ≤ 1) → (∀ i, X i ≠ 0 → c i = X i) →
      (φ (z + ∑ i, c i • v i) = φ z + ∑ i, a i ↔
        ∀ i, (X ∘ₛ signsOf v φ) i ≠ 0 → c i = (X ∘ₛ signsOf v φ) i) := by
    intro c hc hcX
    rw [apply_zonotope_point, add_right_inj, Finset.sum_eq_sum_iff_of_le (hle hc hcX)]
    refine forall_congr' fun i => ?_
    rw [← true_implies (_ ≠ 0 → _)]
    refine imp_congr (iff_true_intro (Finset.mem_univ i)) ?_
    by_cases hi : X i = 0
    · rw [SignVector.comp_of_eq_zero hi]
      simp only [a, hi, ite_true, signsOf, ne_eq, sign_eq_zero_iff]
      rcases lt_trichotomy (φ (v i)) 0 with h | h | h
      · rw [abs_of_neg h, sign_neg h, SignType.coe_neg_one]
        exact ⟨fun h' _ => mul_right_cancel₀ h.ne (h'.trans (neg_one_mul _).symm),
          fun h' => by rw [h' h.ne, neg_one_mul]⟩
      · simp [h]
      · rw [abs_of_pos h, sign_pos h, SignType.coe_one]
        exact ⟨fun h' _ => mul_right_cancel₀ h.ne' (h'.trans (one_mul _).symm),
          fun h' => by rw [h' h.ne', one_mul]⟩
    · rw [SignVector.comp_of_ne_zero hi]
      simp [a, hi, hcX i hi]
  have hle' : X ≤ₛ X ∘ₛ signsOf v φ := fun i hi => (SignVector.comp_of_ne_zero hi).symm
  have hbound : ∀ y ∈ zonotopeCell v z X, φ y ≤ φ z + ∑ i, a i := by
    rintro _ ⟨c, hc, hcX, rfl⟩
    rw [apply_zonotope_point]
    exact add_le_add_right (Finset.sum_le_sum (hle hc hcX)) _
  have hmax : ∀ y ∈ zonotopeCell v z (X ∘ₛ signsOf v φ), φ y = φ z + ∑ i, a i := by
    rintro _ ⟨c, hc, hcX, rfl⟩
    exact (heq hc fun i hi => (hcX i (hle' i hi ▸ hi)).trans (by rw [hle' i hi])).2 hcX
  ext x
  constructor
  · rintro ⟨hx, h⟩
    have h1 := h _ (zonotopeCell_anti v z hle' (center_mem_zonotopeCell v z _))
    rw [hmax _ (center_mem_zonotopeCell v z _)] at h1
    have h2 := le_antisymm (hbound x hx) h1
    obtain ⟨c, hc, hcX, rfl⟩ := hx
    exact ⟨c, hc, (heq hc hcX).1 h2, rfl⟩
  · exact fun hx => ⟨zonotopeCell_anti v z hle' hx, fun y hy => (hbound y hy).trans (hmax x hx).ge⟩

end Coefficients

section Tilings

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ι → E} {z : E} {X Y : ι → SignType}
  {L : OrientedMatroid (Option ι)} {𝒪 : Set (ι → SignType)}

/-- **Zonotopal tilings with sign vectors.** A set `𝒪` of sign vectors is a zonotopal tiling of the
zonotope of the vectors `v i` with the center `z` if the cells of its elements cover the zonotope
and form a polyhedral complex, and if inclusion of cells is the reversed conformal order (compare
G. M. Ziegler, *Lectures on Polytopes*, Definition 7.29 and Theorem 7.32). The sign vector of a tile
is zero at the elements to whose zone the tile belongs, and otherwise it tells the side of the zone.
-/
structure IsZonotopalTiling (v : ι → E) (z : E) (𝒪 : Set (ι → SignType)) : Prop where
  /-- The tiles cover the zonotope. -/
  covers : ⋃ X ∈ 𝒪, zonotopeCell v z X = zonotopeCell v z 0
  /-- The nonempty faces of tiles are tiles. -/
  exists_eq_of_isFace : ∀ X ∈ 𝒪, ∀ F, IsFace (zonotopeCell v z X) F → F.Nonempty →
    ∃ Y ∈ 𝒪, zonotopeCell v z Y = F
  /-- Two tiles meet in a common face. -/
  isFace_inter : ∀ X ∈ 𝒪, ∀ Y ∈ 𝒪, IsFace (zonotopeCell v z X)
    (zonotopeCell v z X ∩ zonotopeCell v z Y)
  /-- The sign vector of a tile conforms to the sign vectors of the tiles in it. -/
  conforms : ∀ X ∈ 𝒪, ∀ Y ∈ 𝒪, zonotopeCell v z Y ⊆ zonotopeCell v z X → X ≤ₛ Y

namespace IsZonotopalTiling

/-- Different sign vectors of a tiling have different tiles. -/
theorem injOn (h : IsZonotopalTiling v z 𝒪) : InjOn (zonotopeCell v z) 𝒪 := fun X hX Y hY hXY =>
  (h.conforms X hX Y hY hXY.ge).antisymm (h.conforms Y hY X hX hXY.le)

theorem subset_iff (h : IsZonotopalTiling v z 𝒪) (hX : X ∈ 𝒪) (hY : Y ∈ 𝒪) :
    zonotopeCell v z Y ⊆ zonotopeCell v z X ↔ X ≤ₛ Y :=
  ⟨h.conforms X hX Y hY, zonotopeCell_anti v z⟩

/-- The polyhedral complex of the tiles. -/
def toComplex (h : IsZonotopalTiling v z 𝒪) : GeometricPolyhedralComplex E where
  cells := zonotopeCell v z '' 𝒪
  nonempty := by
    rintro _ ⟨X, -, rfl⟩
    exact zonotopeCell_nonempty v z X
  isPolytope := by
    rintro _ ⟨X, -, rfl⟩
    exact isPolytope_zonotopeCell v z X
  mem_of_isFace := by
    rintro _ F ⟨X, hX, rfl⟩ hF hne
    exact h.exists_eq_of_isFace X hX F hF hne
  isFace_inter := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact h.isFace_inter X hX Y hY

@[simp] theorem cells_toComplex (h : IsZonotopalTiling v z 𝒪) :
    h.toComplex.cells = zonotopeCell v z '' 𝒪 := rfl

theorem sUnion_cells_toComplex (h : IsZonotopalTiling v z 𝒪) :
    ⋃₀ h.toComplex.cells = zonotopeCell v z 0 := by
  rw [cells_toComplex, sUnion_image, h.covers]

theorem finite_cells_toComplex (h : IsZonotopalTiling v z 𝒪) : h.toComplex.cells.Finite :=
  (toFinite 𝒪).image _

end IsZonotopalTiling

variable [FiniteDimensional ℝ E]

/-- If a point `q` of a polytope leaves the polytope in the direction `u`, then there is a linear
form that is largest on the polytope at `q` and positive at `u`. -/
theorem exists_isMaxOn_pos_of_notMem {P : Set E} (hP : IsPolytope P) {q u : E}
    (hq : q ∈ P) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hu : ∀ δ, 0 < δ → δ < δ₀ → q + δ • u ∉ P) :
    ∃ φ : E →ₗ[ℝ] ℝ, (∀ y ∈ P, φ y ≤ φ q) ∧ 0 < φ u := by
  obtain ⟨n, g, hg⟩ := TauCeti.isConvexPolyhedron_iff.1
    (isCompactPolyhedron_iff_nonempty_and_isPolytope.2 ⟨⟨q, hq⟩, hP⟩).isConvexPolyhedron
  have hlin : ∀ i x y, g i x = g i y + (g i).contLinear (x - y) := fun i x y => by
    have := (g i).contLinear_apply_vsub x y
    rw [vsub_eq_sub, vsub_eq_sub] at this
    linarith
  by_contra! hcon
  have h1 : ∀ i, ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), g i (q + δ • u) ≤ 0 := by
    intro i
    have hq' : g i q ≤ 0 := by
      rw [hg] at hq
      exact hq i
    have h2 : ∀ δ : ℝ, g i (q + δ • u) = g i q + δ * (g i).contLinear u := fun δ => by
      rw [hlin i _ q, add_sub_cancel_left, map_smul, smul_eq_mul]
    simp only [h2]
    rcases hq'.lt_or_eq with h3 | h3
    · have h4 : Filter.Tendsto (fun δ : ℝ => g i q + δ * (g i).contLinear u)
          (nhdsWithin 0 (Ioi 0)) (nhds (g i q + 0 * (g i).contLinear u)) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul, add_zero] at h4
      exact (h4.eventually (gt_mem_nhds h3)).mono fun _ h => h.le
    · have h4 := hcon (g i).contLinear.toLinearMap fun y hy => by
        have h5 := hlin i y q
        rw [hg] at hy
        rw [h3, map_sub] at h5
        have := hy i
        change (g i).contLinear y ≤ (g i).contLinear q
        linarith
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) => ?_
      rw [h3, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos hδ.le h4
  have h3 : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), δ < δ₀ :=
    nhdsWithin_le_nhds (gt_mem_nhds hδ₀)
  obtain ⟨δ, ⟨h4, h5⟩, h6⟩ := (((Filter.eventually_all.2 h1).and h3).and
    self_mem_nhdsWithin).exists
  refine hu δ h6 h5 ?_
  rw [hg]
  exact h4

/-! ### The tiles of a lift cover the zonotope -/

omit [FiniteDimensional ℝ E] in
private theorem sum_truncate [DecidableEq ι] (S : Finset ι) (c : ι → ℝ) :
    ∑ i, c i • (if i ∈ S then v i else 0) = ∑ i ∈ S, c i • v i := by
  simp only [smul_ite, smul_zero, Finset.sum_ite_mem, Finset.univ_inter]

omit [Fintype ι] in
/-- The elimination of an element `e` with opposite signs in two affine covectors: outside the
separation set the result is the composition. -/
private theorem exists_zero_of_opposite (hX : X ∈ L.affineCovectors) (hY : Y ∈ L.affineCovectors)
    {e : ι} (he : e ∈ SignVector.sep X Y) :
    ∃ W ∈ L.affineCovectors, W e = 0 ∧ ∀ i ∉ SignVector.sep X Y, W i = (X ∘ₛ Y) i := by
  obtain ⟨V, hV, hV0, hV1⟩ := L.elim (e := some e) hX hY he
  have h1 : V none = 1 := (hV1 none fun h =>
    absurd (show (1 : SignType) = -1 from h.2) (by decide)).trans rfl
  refine ⟨V ∘ some, ?_, hV0, fun i hi => hV1 (some i) hi⟩
  rwa [mem_affineCovectors, ← h1, withSign_comp_some]

/-- **The tiles of a lift cover the zonotope**, for all partial sums. -/
theorem exists_mem_partial (hL : IsLift (ofVectors ℝ v) L) (S : Finset ι) (c : ι → ℝ)
    (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) : ∃ X ∈ L.affineCovectors, ∃ d : ι → ℝ,
      (∀ i, -1 ≤ d i ∧ d i ≤ 1) ∧ (∀ i ∈ S, X i ≠ 0 → d i = X i) ∧
        ∑ i ∈ S, d i • v i = ∑ i ∈ S, c i • v i := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty =>
    obtain ⟨X, hX⟩ := hL.affineCovectors_nonempty
    exact ⟨X, hX, c, hc, fun i hi => absurd hi (Finset.notMem_empty i), rfl⟩
  | @insert e S he ih =>
    set p : E := ∑ i ∈ insert e S, c i • v i with hp
    let w : ι → E := fun i => if i ∈ S then v i else 0
    have hw : ∀ d : ι → ℝ, ∑ i, d i • w i = ∑ i ∈ S, d i • v i := sum_truncate S
    have hcont : Continuous fun t : ℝ => p - t • v e := by fun_prop
    -- the parameters whose point lies in a tile with the sign `s` at `e`
    let T : SignType → Set ℝ := fun s => Icc (-1) 1 ∩ ⋃ X ∈ {X | X ∈ L.affineCovectors ∧ X e = s},
      (fun t : ℝ => p - t • v e) ⁻¹' zonotopeCell w 0 (S.piecewise X 0)
    have hTmem : ∀ {s t}, t ∈ T s ↔ t ∈ Icc (-1 : ℝ) 1 ∧ ∃ X ∈ L.affineCovectors, X e = s ∧
        ∃ d : ι → ℝ, (∀ i, -1 ≤ d i ∧ d i ≤ 1) ∧ (∀ i ∈ S, X i ≠ 0 → d i = X i) ∧
          p - t • v e = ∑ i ∈ S, d i • v i := by
      intro s t
      simp only [T, mem_inter_iff, mem_iUnion, mem_preimage, exists_prop, zonotopeCell, hw,
        zero_add, and_assoc, mem_ofPred_eq]
      refine and_congr_right fun _ => exists_congr fun X => and_congr_right fun _ =>
        and_congr_right fun _ => exists_congr fun d => and_congr_right fun _ =>
          and_congr_left fun _ => forall_congr' fun i => ?_
      by_cases hi : i ∈ S <;> simp [hi]
    have hTcl : ∀ s, IsClosed (T s) := fun s => isClosed_Icc.inter <|
      (toFinite _).isClosed_biUnion fun X _ =>
        (isPolytope_zonotopeCell w 0 _).isCompact.isClosed.preimage hcont
    -- a parameter with the sign zero, or an end of the interval with its own sign, gives a tile
    have hdone : ∀ {s : SignType} {t : ℝ}, t ∈ T s → (s ≠ 0 → t = s) →
        ∃ X ∈ L.affineCovectors, ∃ d : ι → ℝ, (∀ i, -1 ≤ d i ∧ d i ≤ 1) ∧
          (∀ i ∈ insert e S, X i ≠ 0 → d i = X i) ∧ ∑ i ∈ insert e S, d i • v i = p := by
      intro s t ht hs
      obtain ⟨ht, X, hX, hXe, d, hd, hdX, h⟩ := hTmem.1 ht
      refine ⟨X, hX, Function.update d e t, fun i => ?_, fun i hi hXi => ?_, ?_⟩
      · rcases eq_or_ne i e with rfl | hi
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hi]
          exact hd i
      · rcases eq_or_ne i e with rfl | hie
        · rw [Function.update_self, hXe]
          exact hs (hXe ▸ hXi)
        · rw [Function.update_of_ne hie]
          exact hdX i ((Finset.mem_insert.1 hi).resolve_left hie) hXi
      · have h1 : ∑ i ∈ S, Function.update d e t i • v i = ∑ i ∈ S, d i • v i :=
          Finset.sum_congr rfl fun i hi => by
            rw [Function.update_of_ne fun h' : i = e => he (h' ▸ hi)]
        rw [Finset.sum_insert he, Function.update_self, h1, ← h, add_sub_cancel]
    by_contra hcon
    -- all parameters whose point lies in the zonotope of the smaller sum
    let R : Set ℝ := Icc (-1) 1 ∩ (fun t : ℝ => p - t • v e) ⁻¹' zonotopeCell w 0 0
    have hRmem : ∀ {t}, t ∈ R ↔ t ∈ Icc (-1 : ℝ) 1 ∧ ∃ d : ι → ℝ,
        (∀ i, -1 ≤ d i ∧ d i ≤ 1) ∧ p - t • v e = ∑ i ∈ S, d i • v i := by
      intro t
      simp [R, zonotopeCell, hw]
    have hRT : R ⊆ T 1 ∪ T (-1) := by
      intro t ht
      obtain ⟨ht, d, hd, h⟩ := hRmem.1 ht
      obtain ⟨X, hX, d', hd', hdX, h'⟩ := ih d hd
      have h1 : t ∈ T (X e) := hTmem.2 ⟨ht, X, hX, rfl, d', hd', hdX, h.trans h'.symm⟩
      rcases SignType.trichotomy (X e) with h2 | h2 | h2 <;> rw [h2] at h1
      · exact Or.inr h1
      · exact absurd (hdone h1 fun h => absurd rfl h) hcon
      · exact Or.inl h1
    have hTR : ∀ s, T s ⊆ R := fun s t ht => by
      obtain ⟨h1, X, -, -, d, hd, -, h⟩ := hTmem.1 ht
      exact hRmem.2 ⟨h1, d, hd, h⟩
    -- at an end of `R` the sign changes
    have hend : ∀ s : SignType, s ≠ 0 → ∀ t ∈ T s, (∀ t' ∈ R, (s : ℝ) * t' ≤ s * t) →
        t ∈ T (-s) := by
      intro s hs t ht hmax
      have hs1 : (s : ℝ) * s = 1 := by
        rcases SignType.trichotomy s with rfl | rfl | rfl
        · norm_num
        · exact absurd rfl hs
        · norm_num
      have hst : (s : ℝ) * t < 1 := by
        refine lt_of_le_of_ne ?_ fun h1 => hcon (hdone ht fun _ => ?_)
        · have h1 := (hTmem.1 ht).1
          rcases SignType.trichotomy s with rfl | rfl | rfl
          · rw [SignType.coe_neg_one]
            linarith [h1.1]
          · exact absurd rfl hs
          · rw [SignType.coe_one]
            linarith [h1.2]
        · calc t = (s * s) * t := by rw [hs1, one_mul]
            _ = s := by rw [mul_assoc, h1, mul_one]
      have hq : p - t • v e ∈ zonotopeCell w 0 0 := (hTR s ht).2
      obtain ⟨φ, hφ, hφ0⟩ := exists_isMaxOn_pos_of_notMem (isPolytope_zonotopeCell w 0 0) hq
        (δ₀ := 1 - s * t) (u := -((s : ℝ) • v e)) (by linarith) fun δ hδ hδ' hmem => by
          have h1 : t + δ * s ∈ R := by
            refine ⟨?_, ?_⟩
            · have h2 := (hTmem.1 ht).1
              rcases SignType.trichotomy s with rfl | rfl | rfl
              · rw [SignType.coe_neg_one] at hδ' ⊢
                exact ⟨by linarith, by linarith [h2.2]⟩
              · exact absurd rfl hs
              · rw [SignType.coe_one] at hδ' ⊢
                exact ⟨by linarith [h2.1], by linarith⟩
            · rw [mem_preimage]
              convert hmem using 1
              module
          have h2 := hmax _ h1
          rw [mul_add, mul_left_comm, hs1] at h2
          linarith
      obtain ⟨ht1, X, hX, hXe, d, hd, hdX, h⟩ := hTmem.1 ht
      have hsign : signsOf v φ e = -s := by
        rw [map_neg, map_smul, smul_eq_mul] at hφ0
        rcases SignType.trichotomy s with rfl | rfl | rfl
        · rw [SignType.coe_neg_one] at hφ0
          exact sign_pos (by linarith)
        · exact absurd rfl hs
        · rw [SignType.coe_one] at hφ0
          exact sign_neg (by linarith)
      refine hTmem.2 ⟨ht1, signsOf v φ ∘ₛ X, hL.comp_mem_left (signsOf_mem_covectors v φ) hX, ?_,
        d, hd, fun i hi hne => ?_, h⟩
      · rw [SignVector.comp_of_ne_zero, hsign]
        rw [hsign]
        exact fun h' => hs (by rw [← neg_neg s, h', neg_zero])
      · by_cases h1 : signsOf v φ i = 0
        · rw [SignVector.comp_of_eq_zero h1] at hne ⊢
          exact hdX i hi hne
        · rw [SignVector.comp_of_ne_zero h1]
          have h2 : p - t • v e = 0 + ∑ i, d i • w i := by rw [h, hw, zero_add]
          have h3 : 0 + ∑ i, d i • w i ∈ zonotopeCell w 0 (signsOf w φ) := by
            rw [← setOf_isMaxOn_zonotopeCell, ← h2]
            exact ⟨hq, hφ⟩
          have h4 := (mem_zonotopeCell_iff_of_mem_covectors (signsOf_mem_covectors w φ) hd).1 h3 i
          have h5 : signsOf w φ i = signsOf v φ i := by simp [signsOf, w, hi]
          rw [h5] at h4
          exact h4 h1
    -- both signs occur, so by connectedness they occur at a common parameter
    have hRc : IsCompact R := isCompact_Icc.inter_right
      ((isPolytope_zonotopeCell w 0 0).isCompact.isClosed.preimage hcont)
    have hRne : R.Nonempty := ⟨c e, hRmem.2 ⟨hc e, c, hc, by
      rw [hp, Finset.sum_insert he, add_sub_cancel_left]⟩⟩
    have hRconv : Convex ℝ R := by
      refine (convex_Icc _ _).inter fun a ha b hb x y hx hy hxy => ?_
      have h1 := (isPolytope_zonotopeCell w 0 0).convex ha hb hx hy hxy
      rw [mem_preimage]
      convert h1 using 1
      simp only [smul_eq_mul]
      calc p - (x * a + y * b) • v e = (x + y) • p - (x * a + y * b) • v e := by
            rw [hxy, one_smul]
        _ = x • (p - a • v e) + y • (p - b • v e) := by module
    obtain ⟨b, hb, hb'⟩ := hRc.exists_isMaxOn hRne continuousOn_id
    obtain ⟨a, ha, ha'⟩ := hRc.exists_isMinOn hRne continuousOn_id
    have h1 : (R ∩ T (-1)).Nonempty := ⟨b, hb, (hRT hb).elim (fun h => hend 1 (by decide) b h
      fun t ht => by simpa using hb' ht) id⟩
    have h2 : (R ∩ T 1).Nonempty := ⟨a, ha, (hRT ha).elim id fun h => by
      have h3 := hend (-1) (by decide) a h fun t ht => by simpa using ha' ht
      rwa [neg_neg] at h3⟩
    obtain ⟨t, htR, ht1, ht2⟩ := isPreconnected_closed_iff.1 hRconv.isPreconnected _ _
      (hTcl 1) (hTcl (-1)) hRT h2 h1
    obtain ⟨ht, X, hX, hXe, d, hd, hdX, h⟩ := hTmem.1 ht1
    obtain ⟨-, Y, hY, hYe, d', hd', hdY, h'⟩ := hTmem.1 ht2
    obtain ⟨W, hW, hWe, hW1⟩ := exists_zero_of_opposite hX hY (e := e)
      ⟨by rw [hXe]; decide, by rw [hXe, hYe, neg_neg]⟩
    have hdd : ∀ i ∈ S, X i ≠ 0 ∨ Y i ≠ 0 → d i = d' i := fun i hi h0 =>
      coefficient_eq_of_sum_eq hL hX hY (fun i _ => hd i) (fun i _ => hd' i) hdX hdY
        (h.symm.trans h') hi h0
    refine hcon (hdone (s := 0) (t := t) (hTmem.2 ⟨ht, W, hW, hWe, d, hd, fun i hi hne => ?_, h⟩)
      fun h => absurd rfl h)
    have hsep : i ∉ SignVector.sep X Y := by
      rintro ⟨h3, h4⟩
      have hY0 : Y i ≠ 0 := fun h5 => h3 (by rw [h4, h5, neg_zero])
      have h6 := hdd i hi (Or.inl h3)
      rw [hdX i hi h3, hdY i hi hY0, h4] at h6
      revert h6 hY0
      rcases SignType.trichotomy (Y i) with h7 | h7 | h7 <;> rw [h7] <;> norm_num
    rw [hW1 i hsep] at hne ⊢
    by_cases h3 : X i = 0
    · rw [SignVector.comp_of_eq_zero h3] at hne ⊢
      rw [hdd i hi (Or.inr hne), hdY i hi hne]
    · rw [SignVector.comp_of_ne_zero h3, hdX i hi h3]

/-- **The tiles of a lift cover the zonotope.** -/
theorem exists_mem_zonotopeCell (hL : IsLift (ofVectors ℝ v) L) {x : E}
    (hx : x ∈ zonotopeCell v z 0) : ∃ X ∈ L.affineCovectors, x ∈ zonotopeCell v z X := by
  obtain ⟨c, hc, -, rfl⟩ := hx
  obtain ⟨X, hX, d, hd, hdX, h⟩ := exists_mem_partial hL Finset.univ c hc
  exact ⟨X, hX, d, hd, fun i => hdX i (Finset.mem_univ i), by rw [h]⟩

/-- **Tilings from lifts** (Bohne, Dress). Let `L` be a lift by one element of the oriented matroid
of the vectors `v i`. Then the sign vectors `X` such that `(X, +)` is a covector of `L` form a
zonotopal tiling of the zonotope of the vectors (G. M. Ziegler, *Lectures on Polytopes*, one half of
Theorem 7.32). -/
theorem isZonotopalTiling_affineCovectors (hL : IsLift (ofVectors ℝ v) L) (z : E) :
    IsZonotopalTiling v z L.affineCovectors where
  covers := by
    refine Subset.antisymm (iUnion₂_subset fun X _ => zonotopeCell_subset_zonotope v z X)
      fun x hx => ?_
    obtain ⟨X, hX, h⟩ := exists_mem_zonotopeCell hL hx
    exact mem_iUnion₂.2 ⟨X, hX, h⟩
  exists_eq_of_isFace := by
    intro X hX F hF hne
    obtain ⟨φ, rfl⟩ := hF hne
    exact ⟨_, hL.comp_mem_right hX (signsOf_mem_covectors v φ.toLinearMap),
      (setOf_isMaxOn_cell v z X φ.toLinearMap).symm⟩
  isFace_inter := by
    intro X hX Y hY hne
    obtain ⟨h1, -⟩ := zonotopeCell_inter hL hX hY hne
    obtain ⟨W, hW, h2⟩ := hL.exists_comp_eq hX (comp_mem_affineCovectors hX hY) fun i hi =>
      (SignVector.comp_of_ne_zero hi).symm
    obtain ⟨φ, rfl⟩ := exists_signsOf_eq hW
    refine ⟨LinearMap.toContinuousLinearMap φ, ?_⟩
    rw [h1, ← h2]
    exact (setOf_isMaxOn_cell v z X φ).symm
  conforms := fun _ hX _ hY h => (zonotopeCell_subset_iff_of_isLift hL hX hY).1 h

end Tilings

end TopComb.Polytopes
