module

public import TopComb.Polytopes.PolytopeCoverings
public import TopComb.Polytopes.SchlegelDiagrams
public import TopComb.Polytopes.SimplexFaces

/-!
# Convex hulls of integral points in space

Finite sets of points with integer coordinates in three-dimensional space are treated by exact
arithmetic. For a family `c : Fin n → ℤ × ℤ × ℤ` and a finite set `V` of indices, `latticeHull c V`
is the convex hull of the points with indices in `V`, and `tripleDet c i j k l` is the determinant
of the four points with these indices.

* `TopComb.Polytopes.IsFacetTriple c V i j k`: a decidable condition; the plane through the points
  `i`, `j`, `k` of `V` supports the convex hull.
* `TopComb.Polytopes.exists_isFacetTriple`: **every facet of a three-dimensional hull is given by
  such a triple**, and `TopComb.Polytopes.IsFacetTriple.isFacet`: every such triple gives a facet.
* `TopComb.Polytopes.mem_latticeHull_iff`: the hull is described by the inequalities of these
  triples.
* `TopComb.Polytopes.isFace_latticeHull`: a face of the hull from an integral affine function.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

/-- The affine function `x ↦ a x₀ + b x₁ + c x₂ + d` on three-dimensional space. -/
noncomputable def spaceAffineMap (a b c d : ℝ) : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ :=
  (a • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap +
    b • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap +
    c • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap).toAffineMap +
      AffineMap.const ℝ _ d

@[simp] theorem spaceAffineMap_apply (a b c d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spaceAffineMap a b c d x = a * x 0 + b * x 1 + c * x 2 + d := rfl

/-- Every affine function on three-dimensional space has this form. -/
theorem exists_eq_spaceAffineMap (g : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ) :
    ∃ a b c d, g = spaceAffineMap a b c d := by
  refine ⟨g.linear (EuclideanSpace.single 0 1), g.linear (EuclideanSpace.single 1 1),
    g.linear (EuclideanSpace.single 2 1), g 0, ?_⟩
  ext x
  have h1 : g x = g.linear x + g 0 := by
    have := g.map_vadd 0 x
    simpa using this
  have h2 : x = x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ) +
      x 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  rw [h1, spaceAffineMap_apply]
  conv_lhs => rw [h2]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

variable {n : ℕ} (c : Fin n → ℤ × ℤ × ℤ)

/-- The point of three-dimensional space with the integer coordinates `c i`. -/
noncomputable def latticePoint (i : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  !₂[((c i).1 : ℝ), ((c i).2.1 : ℝ), ((c i).2.2 : ℝ)]

@[simp] theorem latticePoint_zero (i : Fin n) : latticePoint c i 0 = (c i).1 := rfl

@[simp] theorem latticePoint_one (i : Fin n) : latticePoint c i 1 = (c i).2.1 := rfl

@[simp] theorem latticePoint_two (i : Fin n) : latticePoint c i 2 = (c i).2.2 := rfl

theorem latticePoint_injective (hc : Function.Injective c) :
    Function.Injective (latticePoint c) := fun i j h => by
  have h0 : ((c i).1 : ℝ) = (c j).1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 : ((c i).2.1 : ℝ) = (c j).2.1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 : ((c i).2.2 : ℝ) = (c j).2.2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  exact hc (Prod.ext (by exact_mod_cast h0)
    (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)))

/-- The value of the affine function with the integral coefficients `σ` at the point `i`. -/
def latticeValue (σ : ℤ × ℤ × ℤ × ℤ) (i : Fin n) : ℤ :=
  σ.1 * (c i).1 + σ.2.1 * (c i).2.1 + σ.2.2.1 * (c i).2.2 + σ.2.2.2

theorem spaceAffineMap_latticePoint (σ : ℤ × ℤ × ℤ × ℤ) (i : Fin n) :
    spaceAffineMap σ.1 σ.2.1 σ.2.2.1 σ.2.2.2 (latticePoint c i) = (latticeValue c σ i : ℝ) := by
  rw [spaceAffineMap_apply, latticeValue]
  push_cast
  rfl

/-- **The convex hull of the points** with indices in `V`. -/
noncomputable def latticeHull (V : Finset (Fin n)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (latticePoint c '' (V : Set (Fin n)))

variable {c} {V W : Finset (Fin n)}

theorem isPolytope_latticeHull (V : Finset (Fin n)) : IsPolytope (latticeHull c V) := by
  classical
  refine ⟨V.image (latticePoint c), ?_⟩
  rw [Finset.coe_image, latticeHull]

theorem latticePoint_mem {i : Fin n} (h : i ∈ V) : latticePoint c i ∈ latticeHull c V :=
  subset_convexHull ℝ _ ⟨i, h, rfl⟩

theorem latticeHull_nonempty (h : V.Nonempty) : (latticeHull c V).Nonempty :=
  let ⟨_, hi⟩ := h
  ⟨_, latticePoint_mem hi⟩

theorem latticeHull_mono (h : V ⊆ W) : latticeHull c V ⊆ latticeHull c W :=
  convexHull_mono (image_mono (Finset.coe_subset.2 h))

theorem latticeHull_subset {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : Convex ℝ S)
    (h : ∀ i ∈ V, latticePoint c i ∈ S) : latticeHull c V ⊆ S := by
  refine convexHull_min ?_ hS
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

theorem nonneg_of_mem_latticeHull (g : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ)
    (h : ∀ i ∈ V, 0 ≤ g (latticePoint c i)) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ latticeHull c V) : 0 ≤ g x :=
  latticeHull_subset (S := g ⁻¹' Ici 0) ((convex_Ici (0 : ℝ)).affine_preimage g) h hx

theorem value_nonneg_of_mem (σ : ℤ × ℤ × ℤ × ℤ) (h : ∀ i ∈ V, 0 ≤ latticeValue c σ i)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ latticeHull c V) :
    0 ≤ spaceAffineMap σ.1 σ.2.1 σ.2.2.1 σ.2.2.2 x :=
  nonneg_of_mem_latticeHull _ (fun i hi => by
    rw [spaceAffineMap_latticePoint]
    exact_mod_cast h i hi) hx

/-- A point at which an integral affine function is negative does not lie in a hull on which it is
nonnegative. -/
theorem latticePoint_notMem (σ : ℤ × ℤ × ℤ × ℤ) (h : ∀ i ∈ V, 0 ≤ latticeValue c σ i) {j : Fin n}
    (hj : latticeValue c σ j < 0) : latticePoint c j ∉ latticeHull c V := fun hmem => by
  have h1 := value_nonneg_of_mem σ h hmem
  rw [spaceAffineMap_latticePoint] at h1
  have h2 : 0 ≤ latticeValue c σ j := by exact_mod_cast h1
  omega

/-- The zeros of an affine function that is nonnegative on the hull. -/
theorem setOf_mem_latticeHull_eq_zero (g : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ)
    (h : ∀ i ∈ V, 0 ≤ g (latticePoint c i)) (hW : ∀ i, i ∈ W ↔ i ∈ V ∧ g (latticePoint c i) = 0) :
    {x ∈ latticeHull c V | g x = 0} = latticeHull c W ∧
      IsFace (latticeHull c V) (latticeHull c W) := by
  have hF : IsFace (latticeHull c V) {x ∈ latticeHull c V | g x = 0} := by
    have := isFace_setOf_affineMap_eq_zero (P := latticeHull c V) (-g)
      fun x hx => neg_nonpos.2 (nonneg_of_mem_latticeHull g h hx)
    simpa using this
  have h1 : {x ∈ latticeHull c V | g x = 0} = latticeHull c W := by
    refine Subset.antisymm ?_ ?_
    · rw [hF.eq_convexHull_extremePoints (isPolytope_latticeHull V)]
      refine convexHull_mono fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := extremePoints_convexHull_subset hx.1
      exact ⟨i, (hW i).2 ⟨hi, hx.2.2⟩, rfl⟩
    · exact fun x hx => ⟨latticeHull_mono (fun i hi => ((hW i).1 hi).1) hx,
        latticeHull_subset (S := g ⁻¹' {0}) ((convex_singleton (0 : ℝ)).affine_preimage g)
          (fun i hi => ((hW i).1 hi).2) hx⟩
  exact ⟨h1, h1 ▸ hF⟩

/-- **A face of the hull**: the points of `V` at which an integral affine function that is
nonnegative on `V` vanishes. -/
theorem isFace_latticeHull (σ : ℤ × ℤ × ℤ × ℤ) (h : ∀ i ∈ V, 0 ≤ latticeValue c σ i)
    (hW : ∀ i, i ∈ W ↔ i ∈ V ∧ latticeValue c σ i = 0) :
    IsFace (latticeHull c V) (latticeHull c W) := by
  refine (setOf_mem_latticeHull_eq_zero (spaceAffineMap σ.1 σ.2.1 σ.2.2.1 σ.2.2.2)
    (fun i hi => ?_) fun i => ?_).2
  · rw [spaceAffineMap_latticePoint]
    exact_mod_cast h i hi
  · rw [hW, spaceAffineMap_latticePoint, Int.cast_eq_zero]

variable (c)

/-! ### Determinants of four points -/

/-- The coefficients of the plane through three of the points. -/
def planeThrough (i j k : Fin n) : ℤ × ℤ × ℤ × ℤ :=
  let u := c j - c i
  let v := c k - c i
  let a := u.2.1 * v.2.2 - u.2.2 * v.2.1
  let b := u.2.2 * v.1 - u.1 * v.2.2
  let d := u.1 * v.2.1 - u.2.1 * v.1
  (a, b, d, -(a * (c i).1 + b * (c i).2.1 + d * (c i).2.2))

/-- The determinant of four of the points. -/
def tripleDet (i j k l : Fin n) : ℤ := latticeValue c (planeThrough c i j k) l

/-- **A supporting triple**: the plane through the points `i`, `j`, `k` has all points of `V` on
one side, and not all of them on the plane. -/
def IsFacetTriple (V : Finset (Fin n)) (i j k : Fin n) : Prop :=
  (∀ l ∈ V, 0 ≤ tripleDet c i j k l) ∧ ∃ l ∈ V, 0 < tripleDet c i j k l

instance (V : Finset (Fin n)) (i j k : Fin n) : Decidable (IsFacetTriple c V i j k) := by
  unfold IsFacetTriple
  infer_instance

/-- The points of `V` in the plane through the points `i`, `j`, `k`. -/
def planeFilter (V : Finset (Fin n)) (i j k : Fin n) : Finset (Fin n) :=
  V.filter fun l => tripleDet c i j k l = 0

variable {c}

theorem mem_planeFilter {i j k l : Fin n} :
    l ∈ planeFilter c V i j k ↔ l ∈ V ∧ tripleDet c i j k l = 0 := Finset.mem_filter

theorem tripleDet_first (i j k : Fin n) : tripleDet c i j k i = 0 := by
  simp only [tripleDet, latticeValue, planeThrough]
  ring

theorem tripleDet_second (i j k : Fin n) : tripleDet c i j k j = 0 := by
  simp only [tripleDet, latticeValue, planeThrough, Prod.fst_sub, Prod.snd_sub]
  ring

theorem tripleDet_third (i j k : Fin n) : tripleDet c i j k k = 0 := by
  simp only [tripleDet, latticeValue, planeThrough, Prod.fst_sub, Prod.snd_sub]
  ring

theorem tripleDet_swap (i j k l : Fin n) : tripleDet c j i k l = -tripleDet c i j k l := by
  simp only [tripleDet, latticeValue, planeThrough, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Three points for which some determinant is not zero are affinely independent. -/
theorem affineIndependent_of_tripleDet_ne_zero {i j k l : Fin n} (h : tripleDet c i j k l ≠ 0) :
    AffineIndependent ℝ ![latticePoint c i, latticePoint c j, latticePoint c k] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hw'
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hw'
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hw'
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) hw'
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hw'
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply, Matrix.cons_val, latticePoint_zero, latticePoint_one, latticePoint_two]
    at h0 h1 h2 hw
  have hh : (tripleDet c i j k l : ℝ) ≠ 0 := by exact_mod_cast h
  simp only [tripleDet, latticeValue, planeThrough, Prod.fst_sub, Prod.snd_sub] at hh
  push_cast at hh
  generalize ((c i).1 : ℝ) = a1, ((c i).2.1 : ℝ) = a2, ((c i).2.2 : ℝ) = a3, ((c j).1 : ℝ) = b1,
    ((c j).2.1 : ℝ) = b2, ((c j).2.2 : ℝ) = b3, ((c k).1 : ℝ) = d1, ((c k).2.1 : ℝ) = d2,
    ((c k).2.2 : ℝ) = d3, ((c l).1 : ℝ) = e1, ((c l).2.1 : ℝ) = e2, ((c l).2.2 : ℝ) = e3
    at h0 h1 h2 hh
  have e2' : w 2 = 0 := by
    refine (mul_eq_zero.1 (?_ : w 2 * _ = 0)).resolve_right hh
    linear_combination -((b2 - a2) * (e3 - a3) - (b3 - a3) * (e2 - a2)) * (h0 - a1 * hw) -
      ((b3 - a3) * (e1 - a1) - (b1 - a1) * (e3 - a3)) * (h1 - a2 * hw) -
      ((b1 - a1) * (e2 - a2) - (b2 - a2) * (e1 - a1)) * (h2 - a3 * hw)
  have e1' : w 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : w 1 * _ = 0)).resolve_right hh
    linear_combination ((d2 - a2) * (e3 - a3) - (d3 - a3) * (e2 - a2)) * (h0 - a1 * hw) +
      ((d3 - a3) * (e1 - a1) - (d1 - a1) * (e3 - a3)) * (h1 - a2 * hw) +
      ((d1 - a1) * (e2 - a2) - (d2 - a2) * (e1 - a1)) * (h2 - a3 * hw)
  have e0 : w 0 = 0 := by linarith
  intro m
  fin_cases m
  · exact e0
  · exact e1'
  · exact e2'

/-- The affine function of the plane through three of the points. -/
noncomputable def planeMap (c : Fin n → ℤ × ℤ × ℤ) (i j k : Fin n) :
    EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ :=
  spaceAffineMap (planeThrough c i j k).1 (planeThrough c i j k).2.1 (planeThrough c i j k).2.2.1
    (planeThrough c i j k).2.2.2

theorem planeMap_latticePoint (i j k l : Fin n) :
    planeMap c i j k (latticePoint c l) = (tripleDet c i j k l : ℝ) :=
  spaceAffineMap_latticePoint c _ l

/-- An affine function that vanishes at three affinely independent points is a multiple of the
function of the plane through these points. -/
theorem exists_eq_smul_planeMap (g : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ) {i j k : Fin n}
    (hi : g (latticePoint c i) = 0) (hj : g (latticePoint c j) = 0) (hk : g (latticePoint c k) = 0)
    (h : AffineIndependent ℝ ![latticePoint c i, latticePoint c j, latticePoint c k]) :
    ∃ t : ℝ, ∀ x, g x = t * planeMap c i j k x := by
  obtain ⟨a, b, d, e, rfl⟩ := exists_eq_spaceAffineMap g
  have hinj := h.injective
  rw [affineIndependent_iff_of_fintype] at h
  simp only [spaceAffineMap_apply, latticePoint_zero, latticePoint_one, latticePoint_two]
    at hi hj hk
  have key : ¬ ((planeThrough c i j k).1 = 0 ∧ (planeThrough c i j k).2.1 = 0 ∧
      (planeThrough c i j k).2.2.1 = 0) := by
    rintro ⟨h1, h2, h3⟩
    simp only [planeThrough, Prod.fst_sub, Prod.snd_sub] at h1 h2 h3
    have h1' : (((c j).2.1 - (c i).2.1) * ((c k).2.2 - (c i).2.2) -
      ((c j).2.2 - (c i).2.2) * ((c k).2.1 - (c i).2.1) : ℝ) = 0 := by exact_mod_cast h1
    have h2' : (((c j).2.2 - (c i).2.2) * ((c k).1 - (c i).1) -
      ((c j).1 - (c i).1) * ((c k).2.2 - (c i).2.2) : ℝ) = 0 := by exact_mod_cast h2
    have h3' : (((c j).1 - (c i).1) * ((c k).2.1 - (c i).2.1) -
      ((c j).2.1 - (c i).2.1) * ((c k).1 - (c i).1) : ℝ) = 0 := by exact_mod_cast h3
    have h4 : latticePoint c k = latticePoint c i := by
      ext m
      refine sub_eq_zero.1 (h ![latticePoint c j m - latticePoint c k m,
        latticePoint c k m - latticePoint c i m, latticePoint c i m - latticePoint c j m]
        (by simp [Fin.sum_univ_three]) ?_ 1)
      rw [Finset.weightedVSub_eq_linear_combination _ (by simp [Fin.sum_univ_three])]
      ext l
      simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply, Matrix.cons_val]
      fin_cases m <;> fin_cases l <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, latticePoint_zero,
          latticePoint_one, latticePoint_two] <;>
        first
        | ring1
        | linear_combination h1'
        | linear_combination -h1'
        | linear_combination h2'
        | linear_combination -h2'
        | linear_combination h3'
        | linear_combination -h3'
    exact absurd (hinj (a₁ := 2) (a₂ := 0) h4) (by decide)
  have e3 : (planeThrough c i j k).2.2.2 = -((planeThrough c i j k).1 * (c i).1 +
      (planeThrough c i j k).2.1 * (c i).2.1 + (planeThrough c i j k).2.2.1 * (c i).2.2) := rfl
  have e4 : ((planeThrough c i j k).2.2.2 : ℝ) = -((planeThrough c i j k).1 * (c i).1 +
      (planeThrough c i j k).2.1 * (c i).2.1 + (planeThrough c i j k).2.2.1 * (c i).2.2) := by
    exact_mod_cast e3
  have hj' := sub_eq_zero.2 (hj.trans hi.symm)
  have hk' := sub_eq_zero.2 (hk.trans hi.symm)
  have r3 : a * (planeThrough c i j k).2.1 = b * (planeThrough c i j k).1 := by
    simp only [planeThrough, Prod.fst_sub, Prod.snd_sub]
    push_cast
    linear_combination ((c j).2.2 - (c i).2.2 : ℝ) * hk' - ((c k).2.2 - (c i).2.2 : ℝ) * hj'
  have r2 : a * (planeThrough c i j k).2.2.1 = d * (planeThrough c i j k).1 := by
    simp only [planeThrough, Prod.fst_sub, Prod.snd_sub]
    push_cast
    linear_combination -((c j).2.1 - (c i).2.1 : ℝ) * hk' + ((c k).2.1 - (c i).2.1 : ℝ) * hj'
  have r1 : b * (planeThrough c i j k).2.2.1 = d * (planeThrough c i j k).2.1 := by
    simp only [planeThrough, Prod.fst_sub, Prod.snd_sub]
    push_cast
    linear_combination ((c j).1 - (c i).1 : ℝ) * hk' - ((c k).1 - (c i).1 : ℝ) * hj'
  have key' : ¬ (((planeThrough c i j k).1 : ℝ) = 0 ∧ ((planeThrough c i j k).2.1 : ℝ) = 0 ∧
      ((planeThrough c i j k).2.2.1 : ℝ) = 0) := by exact_mod_cast key
  simp only [planeMap, spaceAffineMap_apply]
  rw [e4]
  generalize ((planeThrough c i j k).1 : ℝ) = n1, ((planeThrough c i j k).2.1 : ℝ) = n2,
    ((planeThrough c i j k).2.2.1 : ℝ) = n3 at r1 r2 r3 key'
  have he : e = -(a * (c i).1 + b * (c i).2.1 + d * (c i).2.2) := by linarith
  suffices ∃ t : ℝ, a = t * n1 ∧ b = t * n2 ∧ d = t * n3 by
    obtain ⟨t, h1, h2, h3⟩ := this
    refine ⟨t, fun x => ?_⟩
    rw [he, h1, h2, h3]
    ring
  by_cases h1 : n1 = 0
  · by_cases h2 : n2 = 0
    · have h3 : n3 ≠ 0 := fun h3 => key' ⟨h1, h2, h3⟩
      refine ⟨d / n3, ?_, ?_, (div_mul_cancel₀ _ h3).symm⟩ <;> field_simp <;> linarith
    · refine ⟨b / n2, ?_, (div_mul_cancel₀ _ h2).symm, ?_⟩ <;> field_simp <;> linarith
  · refine ⟨a / n1, (div_mul_cancel₀ _ h1).symm, ?_, ?_⟩ <;> field_simp <;> linarith

theorem planeMap_swap (i j k : Fin n) (x : EuclideanSpace ℝ (Fin 3)) :
    planeMap c j i k x = -planeMap c i j k x := by
  simp only [planeMap, spaceAffineMap_apply, planeThrough, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

/-! ### Facets -/

theorem affineDim_latticeHull_le (V : Finset (Fin n)) : affineDim (latticeHull c V) ≤ 3 := by
  have h := Submodule.finrank_le (vectorSpan ℝ (latticeHull c V))
  rwa [finrank_euclideanSpace, Fintype.card_fin] at h

namespace IsFacetTriple

variable {i j k : Fin n}

theorem eq_setOf (h : IsFacetTriple c V i j k) :
    {x ∈ latticeHull c V | planeMap c i j k x = 0} = latticeHull c (planeFilter c V i j k) ∧
      IsFace (latticeHull c V) (latticeHull c (planeFilter c V i j k)) := by
  refine setOf_mem_latticeHull_eq_zero _ (fun l hl => ?_) fun l => ?_
  · rw [planeMap_latticePoint]
    exact_mod_cast h.1 l hl
  · rw [mem_planeFilter, planeMap_latticePoint, Int.cast_eq_zero]

/-- The affine function of a supporting triple is nonnegative on the hull. -/
theorem nonneg (h : IsFacetTriple c V i j k) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ latticeHull c V) : 0 ≤ planeMap c i j k x :=
  nonneg_of_mem_latticeHull _ (fun l hl => by
    rw [planeMap_latticePoint]
    exact_mod_cast h.1 l hl) hx

private theorem two_le (h : IsFacetTriple c V i j k) (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V) :
    2 ≤ affineDim (latticeHull c (planeFilter c V i j k)) := by
  obtain ⟨l, -, hl⟩ := h.2
  have h1 := affineIndependent_of_tripleDet_ne_zero hl.ne'
  have h2 := h1.finrank_vectorSpan (n := 2) (by simp)
  rw [← h2]
  refine affineDim_mono (P := range _) ?_
  rintro _ ⟨m, rfl⟩
  fin_cases m
  · exact latticePoint_mem (mem_planeFilter.2 ⟨hi, tripleDet_first i j k⟩)
  · exact latticePoint_mem (mem_planeFilter.2 ⟨hj, tripleDet_second i j k⟩)
  · exact latticePoint_mem (mem_planeFilter.2 ⟨hk, tripleDet_third i j k⟩)

private theorem facet_ne (h : IsFacetTriple c V i j k) :
    latticeHull c (planeFilter c V i j k) ≠ latticeHull c V := by
  intro h1
  obtain ⟨l, hl, hl'⟩ := h.2
  have h2 := (h.eq_setOf.1.trans h1).symm.subset (latticePoint_mem hl)
  have h3 : planeMap c i j k (latticePoint c l) = 0 := h2.2
  rw [planeMap_latticePoint, Int.cast_eq_zero] at h3
  omega

theorem affineDim_eq (h : IsFacetTriple c V i j k) (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V) :
    affineDim (latticeHull c V) = 3 ∧
      affineDim (latticeHull c (planeFilter c V i j k)) = 2 := by
  have h1 := h.two_le hi hj hk
  have h2 := affineDim_lt_of_isFace_ne (isPolytope_latticeHull V).convex h.eq_setOf.2
    ⟨_, latticePoint_mem (mem_planeFilter.2 ⟨hi, tripleDet_first i j k⟩)⟩ h.facet_ne
  have h3 := affineDim_latticeHull_le (c := c) V
  omega

/-- **A supporting triple gives a facet.** -/
theorem isFacet (h : IsFacetTriple c V i j k) (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V) :
    IsFacet (latticeHull c V) (latticeHull c (planeFilter c V i j k)) := by
  obtain ⟨h1, h2⟩ := h.affineDim_eq hi hj hk
  exact ⟨h.eq_setOf.2, ⟨_, latticePoint_mem (mem_planeFilter.2 ⟨hi, tripleDet_first i j k⟩)⟩,
    h.facet_ne, by rw [h1, h2]⟩

end IsFacetTriple

/-- The affine function of a facet is a positive multiple of the function of a supporting triple. -/
theorem exists_isFacetTriple_smul (hV : affineDim (latticeHull c V) = 3)
    (g : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ) (hg : ∀ i ∈ V, 0 ≤ g (latticePoint c i))
    (hF : IsFacet (latticeHull c V) {x ∈ latticeHull c V | g x = 0}) :
    ∃ i ∈ V, ∃ j ∈ V, ∃ k ∈ V, IsFacetTriple c V i j k ∧
      ∃ t : ℝ, 0 < t ∧ ∀ x, g x = t * planeMap c i j k x := by
  classical
  let W := V.filter fun i => g (latticePoint c i) = 0
  obtain ⟨hW, -⟩ := setOf_mem_latticeHull_eq_zero (W := W) g hg fun i => Finset.mem_filter
  have hd : affineDim (latticeHull c W) = 2 := by
    have := hF.2.2.2
    rw [hW] at this
    omega
  obtain ⟨T, hTW, hspan, hT⟩ := exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin 3))
    (latticePoint c '' (W : Set (Fin n)))
  have hTfin : T.Finite := ((Finset.finite_toSet W).image _).subset hTW
  have := hTfin.fintype
  have hWne : (latticeHull c W).Nonempty := hW ▸ hF.2.1
  have hne : T.Nonempty := by
    rw [← affineSpan_nonempty ℝ, hspan, affineSpan_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact hWne
  have hcard : Fintype.card T = 3 := by
    have := hne.to_subtype
    have h1 := hT.finrank_vectorSpan_add_one
    rw [Subtype.range_coe, ← direction_affineSpan, hspan, ← affineSpan_convexHull,
      ← affineDim_eq_finrank_direction_affineSpan] at h1
    exact h1.symm.trans (congrArg (· + 1) hd)
  let e : Fin 3 ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  choose q hq hqe using fun m => hTW (e m).2
  have hqW : ∀ m, q m ∈ V ∧ g (latticePoint c (q m)) = 0 := fun m => Finset.mem_filter.1 (hq m)
  have hind : AffineIndependent ℝ ![latticePoint c (q 0), latticePoint c (q 1),
      latticePoint c (q 2)] := by
    have h1 : AffineIndependent ℝ fun m => ((e m : T) : EuclideanSpace ℝ (Fin 3)) :=
      hT.comp_embedding e.toEmbedding
    convert h1 using 1
    funext m
    fin_cases m
    · exact hqe 0
    · exact hqe 1
    · exact hqe 2
  obtain ⟨t, ht⟩ := exists_eq_smul_planeMap g (hqW 0).2 (hqW 1).2 (hqW 2).2 hind
  obtain ⟨l, hl, hgl⟩ : ∃ l ∈ V, 0 < g (latticePoint c l) := by
    by_contra! hcon
    refine hF.2.2.1 (Subset.antisymm hF.1.subset ?_)
    rw [hW]
    exact latticeHull_mono fun i hi => Finset.mem_filter.2 ⟨hi, (hcon i hi).antisymm (hg i hi)⟩
  have key : ∀ {i j k : Fin n} {t : ℝ}, 0 < t → (∀ x, g x = t * planeMap c i j k x) →
      IsFacetTriple c V i j k := by
    intro i j k t ht hgt
    have h1 : ∀ m, g (latticePoint c m) = t * (tripleDet c i j k m : ℝ) := fun m => by
      rw [hgt, planeMap_latticePoint]
    refine ⟨fun m hm => ?_, l, hl, ?_⟩
    · have h2 := hg m hm
      rw [h1] at h2
      exact_mod_cast (mul_nonneg_iff_of_pos_left ht).1 h2
    · rw [h1] at hgl
      exact_mod_cast (mul_pos_iff_of_pos_left ht).1 hgl
  rcases lt_trichotomy t 0 with h0 | h0 | h0
  · have h1 : ∀ x, g x = -t * planeMap c (q 1) (q 0) (q 2) x := fun x => by
      rw [ht, planeMap_swap]
      ring
    exact ⟨_, (hqW 1).1, _, (hqW 0).1, _, (hqW 2).1, key (neg_pos.2 h0) h1, -t, neg_pos.2 h0, h1⟩
  · rw [ht, h0, zero_mul] at hgl
    exact absurd hgl (lt_irrefl 0)
  · exact ⟨_, (hqW 0).1, _, (hqW 1).1, _, (hqW 2).1, key h0 ht, t, h0, ht⟩

/-- **Every facet of a three-dimensional hull is given by a supporting triple.** -/
theorem exists_isFacetTriple (hV : affineDim (latticeHull c V) = 3)
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsFacet (latticeHull c V) F) :
    ∃ i ∈ V, ∃ j ∈ V, ∃ k ∈ V, IsFacetTriple c V i j k ∧
      F = latticeHull c (planeFilter c V i j k) := by
  obtain ⟨g, hg, rfl⟩ := exists_affineMap_of_isFace hF.1
  have h1 : {x ∈ latticeHull c V | g x = 0} = {x ∈ latticeHull c V | (-g) x = 0} := by
    ext x
    simp
  rw [h1] at hF ⊢
  obtain ⟨i, hi, j, hj, k, hk, h, t, ht, hgt⟩ := exists_isFacetTriple_smul hV (-g)
    (fun i hi => neg_nonneg.2 (hg _ (latticePoint_mem hi))) hF
  refine ⟨i, hi, j, hj, k, hk, h, ?_⟩
  rw [← h.eq_setOf.1]
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, hgt, mul_eq_zero, or_iff_right ht.ne']
  exact Iff.rfl

/-- **The hull is described by the inequalities of the supporting triples.** -/
theorem mem_latticeHull_iff (hV : affineDim (latticeHull c V) = 3)
    {x : EuclideanSpace ℝ (Fin 3)} : x ∈ latticeHull c V ↔
      ∀ i ∈ V, ∀ j ∈ V, ∀ k ∈ V, IsFacetTriple c V i j k → 0 ≤ planeMap c i j k x := by
  refine ⟨fun hx i _ j _ k _ h => h.nonneg hx, fun hx => ?_⟩
  have hP := isPolytope_latticeHull (c := c) V
  have hne : (latticeHull c V).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h] at hV
    simp at hV
  have htop := (affineSpan_eq_top_iff hne).2 (hV.trans (by simp))
  have hint := hne.intrinsicInterior hP.convex
  rw [intrinsicInterior_eq_interior htop] at hint
  obtain ⟨l, d, h1, h2⟩ := exists_facet_inequalities_of_interior
    (isPolytope_iff_isConvexPolyhedron_and_isBounded.1 hP).1 hint
  rw [h2]
  intro H
  let g : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ := -(functionalSub (l H) (d H) : _ →ᴬ[ℝ] ℝ).toAffineMap
  have hg : ∀ x, g x = d H - l H x := fun x => neg_sub (l H x) (d H)
  have h3 : {x ∈ latticeHull c V | g x = 0} = H.1 := by
    rw [h1 H]
    ext z
    refine and_congr_right fun _ => ?_
    rw [hg, sub_eq_zero, eq_comm]
  obtain ⟨i, hi, j, hj, k, hk, h, t, ht, hgt⟩ := exists_isFacetTriple_smul hV g
    (fun i hi => by
      rw [hg, sub_nonneg]
      exact (h2.subset (latticePoint_mem hi)) H) (h3 ▸ H.2)
  have h4 := mul_nonneg ht.le (hx i hi j hj k hk h)
  rw [← hgt, hg, sub_nonneg] at h4
  exact h4

/-- The interior of the hull is described by the strict inequalities of the supporting triples. -/
theorem mem_interior_latticeHull (hV : affineDim (latticeHull c V) = 3)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ latticeHull c V)
    (h : ∀ i ∈ V, ∀ j ∈ V, ∀ k ∈ V, IsFacetTriple c V i j k → planeMap c i j k x ≠ 0) :
    x ∈ interior (latticeHull c V) := by
  have hP := isPolytope_latticeHull (c := c) V
  have htop := (affineSpan_eq_top_iff ⟨x, hx⟩).2 (hV.trans (by simp))
  by_contra hcon
  rw [← intrinsicInterior_eq_interior htop] at hcon
  have h1 : x ∈ intrinsicFrontier ℝ (latticeHull c V) := by
    rw [← closure_sdiff_intrinsicInterior, hP.isCompact.isClosed.closure_eq]
    exact ⟨hx, hcon⟩
  rw [intrinsicFrontier_eq_sUnion_facets hP] at h1
  obtain ⟨F, hF, hxF⟩ := h1
  obtain ⟨i, hi, j, hj, k, hk, h2, rfl⟩ := exists_isFacetTriple hV hF
  rw [← h2.eq_setOf.1] at hxF
  exact h i hi j hj k hk h2 hxF.2

/-- A supporting triple with its list `W` of points: the hull of `W` is a facet of dimension two. -/
theorem IsFacetTriple.isFacet_of_eq {i j k : Fin n} (h : IsFacetTriple c V i j k) (hi : i ∈ V)
    (hj : j ∈ V) (hk : k ∈ V) (hW : planeFilter c V i j k = W) :
    IsFacet (latticeHull c V) (latticeHull c W) ∧ affineDim (latticeHull c W) = 2 :=
  hW ▸ ⟨h.isFacet hi hj hk, (h.affineDim_eq hi hj hk).2⟩

/-- The hull of two different points has dimension one. -/
theorem affineDim_latticeHull_pair {i j : Fin n} (h : c i ≠ c j) :
    affineDim (latticeHull c {i, j}) = 1 := by
  rw [latticeHull, Finset.coe_pair, image_pair, convexHull_pair]
  refine affineDim_segment fun h' => h ?_
  have h0 : ((c i).1 : ℝ) = (c j).1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h'
  have h1 : ((c i).2.1 : ℝ) = (c j).2.1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h'
  have h2 : ((c i).2.2 : ℝ) = (c j).2.2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h'
  exact Prod.ext (by exact_mod_cast h0) (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))

/-- A three-dimensional hull of four points is a simplex. -/
theorem isSimplex_latticeHull (hV : affineDim (latticeHull c V) = 3) (hc : V.card ≤ 4) :
    IsSimplex (latticeHull c V) := by
  classical
  have hP := isPolytope_latticeHull (c := c) V
  have hne : (latticeHull c V).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h] at hV
    simp at hV
  refine (isSimplex_iff_ncard_extremePoints hP).2 (le_antisymm ?_
    (faceRank_le_ncard_extremePoints hP))
  rw [faceRank_of_nonempty hne, hV]
  have h1 : (latticeHull c V).extremePoints ℝ ⊆ (V.image (latticePoint c) : Finset _) := by
    rw [Finset.coe_image]
    exact extremePoints_convexHull_subset
  exact (Set.ncard_le_ncard h1).trans ((Set.ncard_coe_finset _).le.trans
    (Finset.card_image_le.trans hc))

end TopComb.Polytopes
