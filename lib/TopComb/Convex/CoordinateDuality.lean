module

public import TopComb.Arrangement.Zaslavsky.Basic
public import TopComb.Convex.VerticalDuality

/-!
# The duality between points and nonvertical hyperplanes in coordinates

In `ℝ^(d+1)` the last coordinate is the height, and the dual of the point `p = (p_0, …, p_d)` is the
hyperplane `x_d = p_0 x_0 + ⋯ + p_(d-1) x_(d-1) - p_d`. The statements for `E × ℝ` are in
`TopComb.Convex.VerticalDuality`; this module has them for `EuclideanSpace ℝ (Fin (d + 1))`, for the
plane `EuclideanSpace ℝ (Fin 2)`, and for the plane `ℝ × ℝ`.

* `TopComb.Vertical.dual p`, `TopComb.Vertical.mem_dual`: the dual hyperplane.
* `TopComb.Vertical.IsNonvertical h`: `h` is a hyperplane without vertical direction;
  `TopComb.Vertical.isNonvertical_iff_exists`: **these are the duals of the points**.
* `TopComb.Vertical.dualPoint h`, `TopComb.Vertical.dualEquiv`: the inverse map.
* `TopComb.Vertical.mem_iff_dualPoint_mem`, `TopComb.Vertical.isAbove_iff_dualPoint_isAbove`,
  `TopComb.Vertical.isBelow_iff_dualPoint_isBelow`: **the duality preserves incidences and the
  relations "above" and "below"**.
* `TopComb.Vertical.mem_dual_plane`, `TopComb.Vertical.isAbove_dual_plane`: in the plane the dual of
  the point `(a, b)` is the line `y = a x - b`. `TopComb.mem_graphDual_real`,
  `TopComb.isAbove_graphDual_real`: the same for `ℝ × ℝ`.
* `TopComb.Vertical.isNonvertical_plane_iff`: a line in the plane is nonvertical if and only if two
  different points of it have different first coordinates.
* `TopComb.hyperplane_heightForm`: the dual hyperplane as the zero set of an affine form, for the
  use in arrangements of hyperplanes.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Definition 5.1.4.
-/

@[expose] public section

noncomputable section

open Module Set RealInnerProductSpace

namespace TopComb

/-! ### Affine forms and the plane `ℝ × ℝ` -/

/-- The dual hyperplane of `p` is the zero set of the affine form `heightForm p`. -/
theorem hyperplane_heightForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E × ℝ) : AffineArrangement.hyperplane (heightForm p) = graphDual p := by
  ext q
  rw [AffineArrangement.mem_hyperplane, heightForm_apply, mem_graphDual_iff_heightOver]

private theorem inner_eq_mul (a b : ℝ) : ⟪a, b⟫ = a * b := by simp [mul_comm]

/-- In the plane `ℝ × ℝ` the dual of the point `(a, b)` is the line `y = a x - b`. -/
theorem mem_graphDual_real {p q : ℝ × ℝ} : q ∈ graphDual p ↔ q.2 = p.1 * q.1 - p.2 := by
  rw [mem_graphDual, inner_eq_mul]

theorem isAbove_graphDual_real {p q : ℝ × ℝ} :
    IsAbove q (graphDual p) ↔ p.1 * q.1 - p.2 < q.2 := by
  rw [isAbove_graphDual, inner_eq_mul]

theorem isBelow_graphDual_real {p q : ℝ × ℝ} :
    IsBelow q (graphDual p) ↔ q.2 < p.1 * q.1 - p.2 := by
  rw [isBelow_graphDual, inner_eq_mul]

namespace Vertical

variable {d : ℕ} {p q x : EuclideanSpace ℝ (Fin (d + 1))}
  {h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1)))}

/-! ### The dual hyperplane -/

/-- The dual hyperplane `x_d = p_0 x_0 + ⋯ + p_(d-1) x_(d-1) - p_d` of a point `p` of `ℝ^(d+1)`. -/
def dual (p : EuclideanSpace ℝ (Fin (d + 1))) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1))) where
  carrier := {x | x (Fin.last d) = ∑ i : Fin d, p i.castSucc * x i.castSucc - p (Fin.last d)}
  smul_vsub_vadd_mem' c x y z hx hy hz := by
    simp only [mem_ofPred_eq] at hx hy hz ⊢
    simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hx, hy,
      hz, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin d, p i.castSucc * (c * (x i.castSucc - y i.castSucc)) =
        c * (∑ i : Fin d, p i.castSucc * x i.castSucc) -
          c * ∑ i : Fin d, p i.castSucc * y i.castSucc := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    ring

theorem mem_dual :
    x ∈ dual p ↔ x (Fin.last d) = ∑ i : Fin d, p i.castSucc * x i.castSucc - p (Fin.last d) :=
  Iff.rfl

/-- The point `q` of `ℝ^(d+1)` lies **above** `h`: some point of `h` lies vertically below `q`. -/
def IsAbove (q : EuclideanSpace ℝ (Fin (d + 1)))
    (h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1)))) : Prop :=
  ∃ x ∈ h, (∀ i : Fin d, x i.castSucc = q i.castSucc) ∧ x (Fin.last d) < q (Fin.last d)

/-- The point `q` of `ℝ^(d+1)` lies **below** `h`: some point of `h` lies vertically above `q`. -/
def IsBelow (q : EuclideanSpace ℝ (Fin (d + 1)))
    (h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1)))) : Prop :=
  ∃ x ∈ h, (∀ i : Fin d, x i.castSucc = q i.castSucc) ∧ q (Fin.last d) < x (Fin.last d)

/-- A **nonvertical hyperplane** of `ℝ^(d+1)`: an affine subspace of dimension `d` that is not
parallel to the last coordinate axis. -/
def IsNonvertical (h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1)))) : Prop :=
  (h : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty ∧ finrank ℝ h.direction = d ∧
    EuclideanSpace.single (Fin.last d) (1 : ℝ) ∉ h.direction

/-! ### The identification with `ℝ^d × ℝ` -/

/-- The identification of `ℝ^(d+1)` with `ℝ^d × ℝ`: the last coordinate is split off. -/
def splitLast (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) × ℝ where
  toFun x := (WithLp.toLp 2 fun i => x i.castSucc, x (Fin.last d))
  invFun w := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) w.1 w.2)
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  right_inv w := by
    refine Prod.ext ?_ (by simp)
    ext i
    simp

theorem splitLast_apply (x : EuclideanSpace ℝ (Fin (d + 1))) :
    splitLast d x = (WithLp.toLp 2 fun i => x i.castSucc, x (Fin.last d)) := rfl

theorem splitLast_mem_graphDual : splitLast d x ∈ graphDual (splitLast d p) ↔ x ∈ dual p := by
  rw [mem_graphDual, mem_dual, splitLast_apply, splitLast_apply, PiLp.inner_apply]
  simp [mul_comm]

/-- The map of affine subspaces for `splitLast`. -/
private abbrev splitMap (h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1)))) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d) × ℝ) :=
  h.map (splitLast d).toLinearMap.toAffineMap

private theorem splitLast_mem_splitMap : splitLast d x ∈ splitMap h ↔ x ∈ h := by
  rw [AffineSubspace.mem_map]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rwa [← (splitLast d).injective hxy]
  · exact fun hx => ⟨x, hx, rfl⟩

private theorem splitMap_dual (p : EuclideanSpace ℝ (Fin (d + 1))) :
    splitMap (dual p) = graphDual (splitLast d p) := by
  ext w
  obtain ⟨x, rfl⟩ := (splitLast d).surjective w
  rw [splitLast_mem_splitMap, splitLast_mem_graphDual]

private theorem splitMap_injective : Function.Injective (splitMap (d := d)) := fun h g e => by
  ext x
  rw [← splitLast_mem_splitMap (h := h), ← splitLast_mem_splitMap (h := g), e]

private theorem isNonvertical_splitMap : TopComb.IsNonvertical (splitMap h) ↔ IsNonvertical h := by
  rw [isNonvertical_iff_finrank, IsNonvertical]
  have h1 : (splitMap h).direction = h.direction.map (splitLast d).toLinearMap :=
    AffineSubspace.map_direction _ _
  have h2 : ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) =
      splitLast d (EuclideanSpace.single (Fin.last d) (1 : ℝ)) := by
    refine Prod.ext ?_ (by simp [splitLast_apply])
    ext i
    simp [splitLast_apply, Fin.castSucc_ne_last]
  have h3 : ((splitMap h : AffineSubspace ℝ _) : Set (EuclideanSpace ℝ (Fin d) × ℝ)).Nonempty ↔
      (h : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty := by
    rw [AffineSubspace.coe_map, image_nonempty]
  rw [h1, h2, h3, LinearEquiv.finrank_map_eq, finrank_euclideanSpace_fin]
  refine and_congr_right fun _ => and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨v, hv, e⟩
    rwa [← (splitLast d).injective e]
  · exact fun hv => ⟨_, hv, rfl⟩

/-! ### Points and nonvertical hyperplanes -/

/-- **The nonvertical hyperplanes are the duals of the points.** -/
theorem isNonvertical_iff_exists : IsNonvertical h ↔ ∃ p, dual p = h := by
  rw [← isNonvertical_splitMap, TopComb.isNonvertical_iff_exists]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨p, rfl⟩ := (splitLast d).surjective w
    exact ⟨p, splitMap_injective ((splitMap_dual p).trans hw)⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, (splitMap_dual p).symm⟩

theorem isNonvertical_dual (p : EuclideanSpace ℝ (Fin (d + 1))) : IsNonvertical (dual p) :=
  isNonvertical_iff_exists.2 ⟨p, rfl⟩

/-- A point is determined by its dual hyperplane. -/
theorem dual_injective : Function.Injective (dual (d := d)) := fun p q e =>
  (splitLast d).injective (graphDual_injective (by rw [← splitMap_dual, ← splitMap_dual, e]))

@[simp] theorem dual_inj : dual p = dual q ↔ p = q := dual_injective.eq_iff

open scoped Classical in
/-- The dual point of a nonvertical hyperplane `x_d = p_0 x_0 + ⋯ + p_(d-1) x_(d-1) - p_d`: the
point `p`. The value is `0` for all other affine subspaces. -/
def dualPoint (h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1)))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  if H : ∃ p, dual p = h then H.choose else 0

/-- A point is the dual point of its dual hyperplane. -/
@[simp] theorem dualPoint_dual (p : EuclideanSpace ℝ (Fin (d + 1))) : dualPoint (dual p) = p := by
  have H : ∃ q, dual q = dual p := ⟨p, rfl⟩
  rw [dualPoint, dite_eq_left H]
  exact dual_injective H.choose_spec

/-- A nonvertical hyperplane is the dual hyperplane of its dual point. -/
@[simp] theorem dual_dualPoint (hh : IsNonvertical h) : dual (dualPoint h) = h := by
  obtain ⟨p, rfl⟩ := isNonvertical_iff_exists.1 hh
  rw [dualPoint_dual]

/-- **Points and nonvertical hyperplanes in duality** in `ℝ^(d+1)`. -/
def dualEquiv (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) ≃
    {h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1))) // IsNonvertical h} where
  toFun p := ⟨dual p, isNonvertical_dual p⟩
  invFun h := dualPoint h.1
  left_inv := dualPoint_dual
  right_inv h := Subtype.ext (dual_dualPoint h.2)

theorem dualPoint_injOn :
    InjOn dualPoint {h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1))) | IsNonvertical h} :=
  fun h hh g hg e => by rw [← dual_dualPoint hh, e, dual_dualPoint hg]

/-! ### Incidences, above and below -/

/-- **Incidence is symmetric.** -/
theorem mem_dual_comm : q ∈ dual p ↔ p ∈ dual q := by
  rw [mem_dual, mem_dual, Finset.sum_congr rfl fun i _ => mul_comm (p i.castSucc) (q i.castSucc)]
  constructor <;> intro h <;> linarith

private theorem splitLast_symm_mem_dual {y : ℝ} :
    WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => q i.castSucc) y) ∈ dual p ↔
      y = ∑ i : Fin d, p i.castSucc * q i.castSucc - p (Fin.last d) := by
  simp [mem_dual]

theorem isAbove_dual : IsAbove q (dual p) ↔
    ∑ i : Fin d, p i.castSucc * q i.castSucc - p (Fin.last d) < q (Fin.last d) := by
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    rw [mem_dual, Finset.sum_congr rfl fun i _ => by rw [h1 i]] at hx
    exact hx ▸ h2
  · exact fun h => ⟨_, (splitLast_symm_mem_dual (q := q)).2 rfl, by simp, by simpa using h⟩

theorem isBelow_dual : IsBelow q (dual p) ↔
    q (Fin.last d) < ∑ i : Fin d, p i.castSucc * q i.castSucc - p (Fin.last d) := by
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    rw [mem_dual, Finset.sum_congr rfl fun i _ => by rw [h1 i]] at hx
    exact hx ▸ h2
  · exact fun h => ⟨_, (splitLast_symm_mem_dual (q := q)).2 rfl, by simp, by simpa using h⟩

/-- **The point `q` lies above the dual hyperplane of `p` if and only if `p` lies above the dual
hyperplane of `q`.** -/
theorem isAbove_dual_comm : IsAbove q (dual p) ↔ IsAbove p (dual q) := by
  rw [isAbove_dual, isAbove_dual,
    Finset.sum_congr rfl fun i _ => mul_comm (p i.castSucc) (q i.castSucc)]
  constructor <;> intro h <;> linarith

theorem isBelow_dual_comm : IsBelow q (dual p) ↔ IsBelow p (dual q) := by
  rw [isBelow_dual, isBelow_dual,
    Finset.sum_congr rfl fun i _ => mul_comm (p i.castSucc) (q i.castSucc)]
  constructor <;> intro h <;> linarith

/-- **The duality preserves incidences.** -/
theorem mem_iff_dualPoint_mem (hh : IsNonvertical h) : p ∈ h ↔ dualPoint h ∈ dual p := by
  nth_rw 1 [← dual_dualPoint hh]
  exact mem_dual_comm

/-- **A point `p` lies above a nonvertical hyperplane `h` if and only if the dual point of `h` lies
above the dual hyperplane of `p`.** -/
theorem isAbove_iff_dualPoint_isAbove (hh : IsNonvertical h) :
    IsAbove p h ↔ IsAbove (dualPoint h) (dual p) := by
  nth_rw 1 [← dual_dualPoint hh]
  exact isAbove_dual_comm

/-- A point `p` lies below a nonvertical hyperplane `h` if and only if the dual point of `h` lies
below the dual hyperplane of `p`. -/
theorem isBelow_iff_dualPoint_isBelow (hh : IsNonvertical h) :
    IsBelow p h ↔ IsBelow (dualPoint h) (dual p) := by
  nth_rw 1 [← dual_dualPoint hh]
  exact isBelow_dual_comm

/-- Every point lies in exactly one of three positions to a nonvertical hyperplane; first part. -/
theorem IsNonvertical.trichotomy (hh : IsNonvertical h) (q : EuclideanSpace ℝ (Fin (d + 1))) :
    IsAbove q h ∨ q ∈ h ∨ IsBelow q h := by
  obtain ⟨p, rfl⟩ := isNonvertical_iff_exists.1 hh
  rw [isAbove_dual, isBelow_dual, mem_dual]
  rcases lt_trichotomy (q (Fin.last d))
    (∑ i : Fin d, p i.castSucc * q i.castSucc - p (Fin.last d)) with h1 | h1 | h1
  exacts [.inr (.inr h1), .inr (.inl h1), .inl h1]

/-- Every point lies in exactly one of three positions to a nonvertical hyperplane; second part. -/
theorem IsNonvertical.isBelow_iff (hh : IsNonvertical h) :
    IsBelow q h ↔ ¬IsAbove q h ∧ q ∉ h := by
  obtain ⟨p, rfl⟩ := isNonvertical_iff_exists.1 hh
  rw [isAbove_dual, isBelow_dual, mem_dual, not_lt, ← ne_eq, lt_iff_le_and_ne]

theorem IsNonvertical.isAbove_iff (hh : IsNonvertical h) :
    IsAbove q h ↔ ¬IsBelow q h ∧ q ∉ h := by
  obtain ⟨p, rfl⟩ := isNonvertical_iff_exists.1 hh
  rw [isAbove_dual, isBelow_dual, mem_dual, not_lt, ← ne_eq, lt_iff_le_and_ne, ne_comm]

/-- **Points lie on a common nonvertical hyperplane if and only if their dual hyperplanes have a
common point.** -/
theorem exists_isNonvertical_forall_mem_iff {ι : Type*} {p : ι → EuclideanSpace ℝ (Fin (d + 1))} :
    (∃ h, IsNonvertical h ∧ ∀ i, p i ∈ h) ↔ ∃ q, ∀ i, q ∈ dual (p i) := by
  constructor
  · rintro ⟨h, hh, hp⟩
    exact ⟨dualPoint h, fun i => (mem_iff_dualPoint_mem hh).1 (hp i)⟩
  · rintro ⟨q, hq⟩
    exact ⟨_, isNonvertical_dual q, fun i => mem_dual_comm.1 (hq i)⟩

/-! ### The plane -/

section Plane

variable {p q : EuclideanSpace ℝ (Fin 2)} {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}

/-- In the plane the dual of the point `(a, b)` is the line `y = a x - b`. -/
theorem mem_dual_plane : q ∈ dual (d := 1) p ↔ q 1 = p 0 * q 0 - p 1 := by
  rw [mem_dual]
  simp

theorem isAbove_dual_plane : IsAbove (d := 1) q (dual p) ↔ p 0 * q 0 - p 1 < q 1 := by
  rw [isAbove_dual]
  simp

theorem isBelow_dual_plane : IsBelow (d := 1) q (dual p) ↔ q 1 < p 0 * q 0 - p 1 := by
  rw [isBelow_dual]
  simp

/-- A line in the plane is nonvertical if and only if any two different points of it have different
first coordinates. -/
theorem isNonvertical_plane_iff (hℓ : finrank ℝ ℓ.direction = 1) :
    IsNonvertical (d := 1) ℓ ↔ ∀ x ∈ ℓ, ∀ y ∈ ℓ, x ≠ y → x 0 ≠ y 0 := by
  have hne : (ℓ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    rw [AffineSubspace.nonempty_iff_ne_bot]
    rintro rfl
    rw [AffineSubspace.direction_bot, finrank_bot] at hℓ
    exact zero_ne_one hℓ
  constructor
  · intro h x hx y hy hxy h0
    obtain ⟨p, rfl⟩ := isNonvertical_iff_exists.1 h
    refine hxy ?_
    ext i
    fin_cases i
    · exact h0
    · exact (mem_dual_plane.1 hx).trans (by rw [h0]; exact (mem_dual_plane.1 hy).symm)
  · intro h
    refine ⟨hne, hℓ, fun hv => ?_⟩
    obtain ⟨x, hx⟩ := hne
    refine h _ (AffineSubspace.vadd_mem_of_mem_direction hv hx) x hx (fun h1 => ?_) ?_
    · have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h1
      simp at h2
    · simp

end Plane

end Vertical

end TopComb
