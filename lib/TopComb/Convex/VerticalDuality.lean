module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The duality between points and nonvertical hyperplanes

Let `E` be a Euclidean space. In `E × ℝ` the last coordinate is the height. The dual of a point
`p = (a, b)` is the hyperplane `{(x, y) | y = ⟪a, x⟫ - b}`; these are the hyperplanes that are the
graph of a function on `E`.

The duality is described by the symmetric function `heightOver p q = q.2 + p.2 - ⟪p.1, q.1⟫`, the
signed vertical distance of the point `q` from the dual hyperplane of `p`.

* `TopComb.graphDual p`, `TopComb.mem_graphDual`: the dual hyperplane of a point.
* `TopComb.IsNonvertical h`: `h` meets every vertical line in exactly one point.
  `TopComb.isNonvertical_iff_exists`: **these are the duals of the points**, and
  `TopComb.isNonvertical_iff_finrank`: these are the affine subspaces of codimension one without
  vertical directions.
* `TopComb.graphDualPoint h`: the point with dual hyperplane `h`.
  `TopComb.graphDualPoint_graphDual`, `TopComb.graphDual_graphDualPoint`: the two maps are inverse
  to each other; `TopComb.graphDualEquiv` is the bijection.
* `TopComb.mem_iff_graphDualPoint_mem`: **incidences are preserved**.
* `TopComb.IsAbove q h`, `TopComb.IsBelow q h`: the point `q` lies above or below the set `h`.
  `TopComb.isAbove_iff_graphDualPoint_isAbove`: **a point `p` lies above `h` if and only if the dual
  point of `h` lies above the dual hyperplane of `p`**; the same for "below"
  (`TopComb.isBelow_iff_graphDualPoint_isBelow`). For points `p` and `q` in the form
  `TopComb.isAbove_graphDual_comm`, `TopComb.isBelow_graphDual_comm`,
  `TopComb.mem_graphDual_comm`.
* `TopComb.exists_isNonvertical_forall_mem_iff`: points lie on a common nonvertical hyperplane if
  and only if the dual hyperplanes have a common point.
* `TopComb.graphDual_parallel_iff`: the dual hyperplanes of `p` and `q` are parallel if and only if
  `p` and `q` lie on a vertical line.

The coordinates of `ℝ^(d+1)` and the plane are treated in `TopComb.Convex.CoordinateDuality`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 5.1.
-/

@[expose] public section

noncomputable section

open Module Set RealInnerProductSpace

namespace TopComb

/-! ### Above and below -/

section Above

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {h : AffineSubspace ℝ (E × ℝ)} {p q : E × ℝ}
  {y : ℝ}

/-- The point `q` of `E × ℝ` lies **above** `h`: some point of `h` lies vertically below `q`. -/
def IsAbove (q : E × ℝ) (h : AffineSubspace ℝ (E × ℝ)) : Prop := ∃ y < q.2, (q.1, y) ∈ h

/-- The point `q` of `E × ℝ` lies **below** `h`: some point of `h` lies vertically above `q`. -/
def IsBelow (q : E × ℝ) (h : AffineSubspace ℝ (E × ℝ)) : Prop := ∃ y > q.2, (q.1, y) ∈ h

/-- An affine subspace of `E × ℝ` is **nonvertical** if it meets each vertical line `{x} × ℝ` in
exactly one point, that is, if it is the graph of a function. For subspaces of codimension one this
means that there is no vertical direction, see `TopComb.isNonvertical_iff_finrank`. -/
def IsNonvertical (h : AffineSubspace ℝ (E × ℝ)) : Prop := ∀ x, ∃! y, (x, y) ∈ h

/-- Every point lies above, on, or below a nonvertical hyperplane. -/
theorem IsNonvertical.trichotomy (hh : IsNonvertical h) (q : E × ℝ) :
    IsAbove q h ∨ q ∈ h ∨ IsBelow q h := by
  obtain ⟨y, hy, -⟩ := hh q.1
  rcases lt_trichotomy y q.2 with h1 | h1 | h1
  · exact .inl ⟨y, h1, hy⟩
  · exact .inr (.inl (by rwa [h1] at hy))
  · exact .inr (.inr ⟨y, h1, hy⟩)

theorem IsNonvertical.notMem_of_isAbove (hh : IsNonvertical h) (hq : IsAbove q h) : q ∉ h :=
  fun hm => by
    obtain ⟨y, hy, hyh⟩ := hq
    exact hy.ne ((hh q.1).unique hyh hm)

theorem IsNonvertical.notMem_of_isBelow (hh : IsNonvertical h) (hq : IsBelow q h) : q ∉ h :=
  fun hm => by
    obtain ⟨y, hy, hyh⟩ := hq
    exact hy.ne' ((hh q.1).unique hyh hm)

theorem IsNonvertical.not_isBelow_of_isAbove (hh : IsNonvertical h) (hq : IsAbove q h) :
    ¬IsBelow q h := by
  rintro ⟨z, hz, hzh⟩
  obtain ⟨y, hy, hyh⟩ := hq
  exact (hy.trans hz).ne ((hh q.1).unique hyh hzh)

/-- A point that is neither on nor above a nonvertical hyperplane lies below it. -/
theorem IsNonvertical.isBelow_iff (hh : IsNonvertical h) :
    IsBelow q h ↔ ¬IsAbove q h ∧ q ∉ h := by
  refine ⟨fun hq => ⟨fun ha => hh.not_isBelow_of_isAbove ha hq, hh.notMem_of_isBelow hq⟩,
    fun ⟨h1, h2⟩ => ?_⟩
  rcases hh.trichotomy q with h3 | h3 | h3
  exacts [absurd h3 h1, absurd h3 h2, h3]

end Above

/-! ### The dual hyperplane of a point -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The signed vertical distance of `q` from the dual hyperplane `{(x, y) | y = ⟪a, x⟫ - b}` of
`p = (a, b)`. It is symmetric in `p` and `q`. -/
def heightOver (p q : E × ℝ) : ℝ := q.2 + p.2 - ⟪p.1, q.1⟫

theorem heightOver_comm (p q : E × ℝ) : heightOver p q = heightOver q p := by
  rw [heightOver, heightOver, real_inner_comm, add_comm p.2]

/-- The signed vertical distance from the dual hyperplane of `p` as an affine form. -/
def heightForm (p : E × ℝ) : E × ℝ →ᵃ[ℝ] ℝ :=
  (LinearMap.snd ℝ E ℝ - (innerₛₗ ℝ p.1).comp (LinearMap.fst ℝ E ℝ)).toAffineMap +
    AffineMap.const ℝ (E × ℝ) p.2

@[simp] theorem heightForm_apply (p q : E × ℝ) : heightForm p q = heightOver p q := by
  change q.2 - ⟪p.1, q.1⟫ + p.2 = q.2 + p.2 - ⟪p.1, q.1⟫
  ring

/-- The dual hyperplane `{(x, y) | y = ⟪a, x⟫ - b}` of the point `p = (a, b)` of `E × ℝ`. -/
def graphDual (p : E × ℝ) : AffineSubspace ℝ (E × ℝ) where
  carrier := {q | q.2 = ⟪p.1, q.1⟫ - p.2}
  smul_vsub_vadd_mem' c x y z hx hy hz := by
    simp only [mem_ofPred_eq] at hx hy hz ⊢
    simp only [vsub_eq_sub, vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Prod.fst_add,
      Prod.smul_fst, Prod.fst_sub, inner_add_right, inner_smul_right, inner_sub_right, hx, hy, hz,
      smul_eq_mul]
    ring

variable {p q r : E × ℝ} {h : AffineSubspace ℝ (E × ℝ)}

theorem mem_graphDual : q ∈ graphDual p ↔ q.2 = ⟪p.1, q.1⟫ - p.2 := Iff.rfl

theorem mem_graphDual_iff_heightOver : q ∈ graphDual p ↔ heightOver p q = 0 := by
  rw [mem_graphDual, heightOver]
  constructor <;> intro h <;> linarith

theorem isAbove_graphDual : IsAbove q (graphDual p) ↔ ⟪p.1, q.1⟫ - p.2 < q.2 := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact (mem_graphDual.1 h).symm.trans_lt hy
  · exact fun h => ⟨_, h, mem_graphDual.2 rfl⟩

theorem isBelow_graphDual : IsBelow q (graphDual p) ↔ q.2 < ⟪p.1, q.1⟫ - p.2 := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact lt_of_lt_of_eq hy (mem_graphDual.1 h)
  · exact fun h => ⟨_, h, mem_graphDual.2 rfl⟩

theorem isAbove_graphDual_iff_heightOver : IsAbove q (graphDual p) ↔ 0 < heightOver p q := by
  rw [isAbove_graphDual, heightOver]
  constructor <;> intro h <;> linarith

theorem isBelow_graphDual_iff_heightOver : IsBelow q (graphDual p) ↔ heightOver p q < 0 := by
  rw [isBelow_graphDual, heightOver]
  constructor <;> intro h <;> linarith

/-- **Incidence is symmetric**: `q` lies on the dual hyperplane of `p` if and only if `p` lies on
the dual hyperplane of `q`. -/
theorem mem_graphDual_comm : q ∈ graphDual p ↔ p ∈ graphDual q := by
  rw [mem_graphDual_iff_heightOver, mem_graphDual_iff_heightOver, heightOver_comm]

/-- **The point `q` lies above the dual hyperplane of `p` if and only if `p` lies above the dual
hyperplane of `q`.** -/
theorem isAbove_graphDual_comm : IsAbove q (graphDual p) ↔ IsAbove p (graphDual q) := by
  rw [isAbove_graphDual_iff_heightOver, isAbove_graphDual_iff_heightOver, heightOver_comm]

theorem isBelow_graphDual_comm : IsBelow q (graphDual p) ↔ IsBelow p (graphDual q) := by
  rw [isBelow_graphDual_iff_heightOver, isBelow_graphDual_iff_heightOver, heightOver_comm]

theorem isNonvertical_graphDual (p : E × ℝ) : IsNonvertical (graphDual p) := fun x =>
  ⟨⟪p.1, x⟫ - p.2, mem_graphDual.2 rfl, fun _ hy => mem_graphDual.1 hy⟩

theorem graphDual_nonempty (p : E × ℝ) : (graphDual p : Set (E × ℝ)).Nonempty :=
  ⟨(0, -p.2), mem_graphDual.2 (by simp)⟩

/-- A point is determined by its dual hyperplane. -/
theorem graphDual_injective : Function.Injective (graphDual (E := E)) := by
  intro p q h
  have h0 : p.2 = q.2 := by
    have h1 : ((0 : E), -p.2) ∈ graphDual q := h ▸ mem_graphDual.2 (by simp)
    simpa using mem_graphDual.1 h1
  refine Prod.ext (ext_inner_right ℝ fun x => ?_) h0
  have h1 : (x, ⟪p.1, x⟫ - p.2) ∈ graphDual q := h ▸ mem_graphDual.2 rfl
  have h2 := mem_graphDual.1 h1
  simp only at h2
  linarith

@[simp] theorem graphDual_inj : graphDual p = graphDual q ↔ p = q := graphDual_injective.eq_iff

/-- The directions of the dual hyperplane of `(a, b)` are the vectors `(v, ⟪a, v⟫)`. -/
theorem mem_direction_graphDual {v : E × ℝ} : v ∈ (graphDual p).direction ↔ v.2 = ⟪p.1, v.1⟫ := by
  have h0 : ((0 : E), -p.2) ∈ graphDual p := mem_graphDual.2 (by simp)
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v h0, mem_graphDual, vadd_eq_add, Prod.snd_add,
    Prod.fst_add, add_zero, sub_eq_add_neg]
  exact add_left_inj _

/-- **The dual hyperplanes of `p` and `q` are parallel if and only if `p` and `q` lie on a vertical
line.** -/
theorem graphDual_parallel_iff : (graphDual p).Parallel (graphDual q) ↔ p.1 = q.1 := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  have hne : ∀ r : E × ℝ, graphDual r ≠ ⊥ := fun r =>
    (AffineSubspace.nonempty_iff_ne_bot _).1 (graphDual_nonempty r)
  constructor
  · rintro ⟨h, -⟩
    refine ext_inner_right ℝ fun x => ?_
    have h1 : (x, ⟪p.1, x⟫) ∈ (graphDual q).direction := h ▸ mem_direction_graphDual.2 rfl
    exact mem_direction_graphDual.1 h1
  · intro h
    refine ⟨?_, by simp [hne]⟩
    ext v
    rw [mem_direction_graphDual, mem_direction_graphDual, h]

/-! ### The dual point of a nonvertical hyperplane -/

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem finrank_direction_graphDual (p : E × ℝ) :
    finrank ℝ (graphDual p).direction = finrank ℝ E := by
  let f : (graphDual p).direction →ₗ[ℝ] E :=
    (LinearMap.fst ℝ E ℝ).comp (graphDual p).direction.subtype
  refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective f ⟨fun v w h => ?_, fun x => ?_⟩)
  · have h1 : v.1.1 = w.1.1 := h
    refine Subtype.ext (Prod.ext h1 ?_)
    rw [mem_direction_graphDual.1 v.2, mem_direction_graphDual.1 w.2, h1]
  · exact ⟨⟨(x, ⟪p.1, x⟫), mem_direction_graphDual.2 rfl⟩, rfl⟩

/-- **The nonvertical hyperplanes are the affine subspaces of codimension one without vertical
directions.** -/
theorem isNonvertical_iff_finrank :
    IsNonvertical h ↔ (h : Set (E × ℝ)).Nonempty ∧ finrank ℝ h.direction = finrank ℝ E ∧
      ((0 : E), (1 : ℝ)) ∉ h.direction := by
  have hinj : ((0 : E), (1 : ℝ)) ∉ h.direction →
      Function.Injective ((LinearMap.fst ℝ E ℝ).comp h.direction.subtype) := by
    intro h1
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨x, y⟩, hv⟩ (rfl : x = 0)
    by_contra hy
    have hy' : y ≠ 0 := fun h0 => hy (by simp [h0])
    refine h1 ?_
    have := h.direction.smul_mem y⁻¹ hv
    simpa [hy'] using this
  constructor
  · intro hh
    obtain ⟨y0, hy0, -⟩ := hh 0
    have h1 : ((0 : E), (1 : ℝ)) ∉ h.direction := fun hv => by
      have h2 := AffineSubspace.vadd_mem_of_mem_direction hv hy0
      rw [vadd_eq_add, Prod.mk_add_mk, add_zero] at h2
      have := (hh 0).unique h2 hy0
      linarith
    refine ⟨⟨_, hy0⟩, LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ ⟨hinj h1, fun x => ?_⟩), h1⟩
    obtain ⟨y, hy, -⟩ := hh x
    exact ⟨⟨(x, y) - (0, y0), AffineSubspace.vsub_mem_direction hy hy0⟩, by simp⟩
  · rintro ⟨⟨p, hp⟩, hd, h1⟩ x
    have hsurj : Function.Surjective ((LinearMap.fst ℝ E ℝ).comp h.direction.subtype) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 (hinj h1)
    obtain ⟨⟨v, hv⟩, hvx⟩ := hsurj (x - p.1)
    have hvx' : v.1 = x - p.1 := hvx
    have h2 : (x, v.2 + p.2) ∈ h := by
      have h3 := AffineSubspace.vadd_mem_of_mem_direction hv hp
      have h4 : v +ᵥ p = (x, v.2 + p.2) := Prod.ext (by simp [hvx']) (by simp)
      rwa [h4] at h3
    refine ⟨_, h2, fun y hy => ?_⟩
    have h3 : (x, y) - (x, v.2 + p.2) ∈ h.direction := AffineSubspace.vsub_mem_direction hy h2
    have h4 := congrArg (fun w : h.direction => w.1.2)
      (hinj h1 (a₁ := ⟨_, h3⟩) (a₂ := 0) (by simp))
    simp only [Prod.mk_sub_mk, ZeroMemClass.coe_zero, Prod.snd_zero] at h4
    linarith

/-- **The nonvertical hyperplanes are the duals of the points.** -/
theorem isNonvertical_iff_exists : IsNonvertical h ↔ ∃ p, graphDual p = h := by
  refine ⟨fun hh => ?_, fun ⟨p, hp⟩ => hp ▸ isNonvertical_graphDual p⟩
  choose f hf hfu using hh
  have hf0 : ∀ c : ℝ, ∀ x y : E, f (c • (x - y)) = c * (f x - f y) + f 0 := fun c x y => by
    refine (hfu _ _ ?_).symm
    have h1 := h.smul_vsub_vadd_mem c (hf x) (hf y) (hf 0)
    simpa using h1
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun x => f x - f 0
      map_add' := fun x y => by
        have h1 := hf0 1 x (-y)
        have h2 := hf0 (-1) y 0
        simp only [one_smul, sub_neg_eq_add, sub_zero, neg_smul] at h1 h2
        rw [h1, h2]
        ring
      map_smul' := fun c x => by
        have h1 := hf0 c x 0
        rw [sub_zero] at h1
        rw [h1, RingHom.id_apply, smul_eq_mul]
        ring }
  refine ⟨((InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap L), -f 0), ?_⟩
  ext ⟨x, y⟩
  rw [mem_graphDual]
  have h1 : ⟪(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap L), x⟫ =
      f x - f 0 := by
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  simp only [h1, sub_neg_eq_add, sub_add_cancel]
  exact ⟨fun hy => hy ▸ hf x, fun hy => hfu x y hy⟩

open scoped Classical in
omit [FiniteDimensional ℝ E] in
/-- The dual point `(a, b)` of the nonvertical hyperplane `h = {(x, y) | y = ⟪a, x⟫ - b}`. The value
is `0` for all other affine subspaces. -/
def graphDualPoint (h : AffineSubspace ℝ (E × ℝ)) : E × ℝ :=
  if H : ∃ p, graphDual p = h then H.choose else 0

omit [FiniteDimensional ℝ E] in
/-- A point is the dual point of its dual hyperplane. -/
@[simp] theorem graphDualPoint_graphDual (p : E × ℝ) : graphDualPoint (graphDual p) = p := by
  have H : ∃ q, graphDual q = graphDual p := ⟨p, rfl⟩
  rw [graphDualPoint, dite_eq_left H]
  exact graphDual_injective H.choose_spec

/-- A nonvertical hyperplane is the dual hyperplane of its dual point. -/
@[simp] theorem graphDual_graphDualPoint (hh : IsNonvertical h) :
    graphDual (graphDualPoint h) = h := by
  obtain ⟨p, rfl⟩ := isNonvertical_iff_exists.1 hh
  rw [graphDualPoint_graphDual]

/-- **Points and nonvertical hyperplanes in duality**: `(a, b) ↦ {(x, y) | y = ⟪a, x⟫ - b}` is a
bijection of the points of `E × ℝ` with the nonvertical hyperplanes. -/
def graphDualEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    E × ℝ ≃ {h : AffineSubspace ℝ (E × ℝ) // IsNonvertical h} where
  toFun p := ⟨graphDual p, isNonvertical_graphDual p⟩
  invFun h := graphDualPoint h.1
  left_inv := graphDualPoint_graphDual
  right_inv h := Subtype.ext (graphDual_graphDualPoint h.2)

theorem graphDualPoint_injOn :
    InjOn graphDualPoint {h : AffineSubspace ℝ (E × ℝ) | IsNonvertical h} := fun h hh g hg e => by
  rw [← graphDual_graphDualPoint hh, e, graphDual_graphDualPoint hg]

/-- **The duality preserves incidences.** -/
theorem mem_iff_graphDualPoint_mem (hh : IsNonvertical h) :
    p ∈ h ↔ graphDualPoint h ∈ graphDual p := by
  nth_rw 1 [← graphDual_graphDualPoint hh]
  exact mem_graphDual_comm

/-- **A point `p` lies above a nonvertical hyperplane `h` if and only if the dual point of `h` lies
above the dual hyperplane of `p`.** -/
theorem isAbove_iff_graphDualPoint_isAbove (hh : IsNonvertical h) :
    IsAbove p h ↔ IsAbove (graphDualPoint h) (graphDual p) := by
  nth_rw 1 [← graphDual_graphDualPoint hh]
  exact isAbove_graphDual_comm

/-- A point `p` lies below a nonvertical hyperplane `h` if and only if the dual point of `h` lies
below the dual hyperplane of `p`. -/
theorem isBelow_iff_graphDualPoint_isBelow (hh : IsNonvertical h) :
    IsBelow p h ↔ IsBelow (graphDualPoint h) (graphDual p) := by
  nth_rw 1 [← graphDual_graphDualPoint hh]
  exact isBelow_graphDual_comm

/-- **Points lie on a common nonvertical hyperplane if and only if their dual hyperplanes have a
common point.** -/
theorem exists_isNonvertical_forall_mem_iff {ι : Type*} {p : ι → E × ℝ} :
    (∃ h, IsNonvertical h ∧ ∀ i, p i ∈ h) ↔ ∃ q, ∀ i, q ∈ graphDual (p i) := by
  constructor
  · rintro ⟨h, hh, hp⟩
    exact ⟨graphDualPoint h, fun i => (mem_iff_graphDualPoint_mem hh).1 (hp i)⟩
  · rintro ⟨q, hq⟩
    exact ⟨_, isNonvertical_graphDual q, fun i => mem_graphDual_comm.1 (hq i)⟩

end TopComb
