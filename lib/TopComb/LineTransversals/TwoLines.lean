module

public import TopComb.LineTransversals.Disks

/-!
# Four families of connected sets and two piercing lines

## Main results

* `exists_piercedByLines_two`: let `F₁, …, F₄` be families of compact connected sets in the plane
  such that any four sets, one from each family, have a line transversal. Then one of the families
  is pierced by two lines.
* `exists_piercedByLines_two_of_finite`: for finite families the sets need not be compact.
* `exists_piercedByLinesThrough_two`: for finite families one of the lines can be prescribed to
  contain a given point outside the convex hull of all the sets.
* `piercedByLines_two_of_hasPropertyT`: a family of compact connected sets with the property `T(4)`
  is pierced by two lines, a theorem of J. Eckhoff for convex sets.

The four regions of a point of the three-dimensional simplex are the open quadrants of two lines,
and no line meets all four. The results are those of Section 3 of D. McGinnis and S. Zerbib, *Line
transversals in families of connected sets the plane*, arXiv:2103.05565.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace TopComb.LineTransversals

open TopComb.FairDivision

/-- On the line `⟪u, p⟫ = b` the function of a chord is an affine function of a parameter. -/
theorem exists_forall_lineFun_sub_eq {d : ℕ} (c : Plane) (r φ : ℝ) (m : ℕ) (x : Fin (d + 1) → ℝ)
    (k : ℕ) {u : Plane} (hu : u ≠ 0) (b : ℝ) :
    ∃ α : ℝ, ∀ q q' : Plane, ⟪u, q⟫ = b → ⟪u, q'⟫ = b →
      lineFun c r φ m x k q' - lineFun c r φ m x k q =
        α * (u 0 * (q' 1 - q 1) - u 1 * (q' 0 - q 0)) := by
  have hu' : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    by_contra! h0
    refine hu ?_
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  set θ := (arcAngle φ x k + arcAngle φ x (k + m)) / 2 with hθ
  refine ⟨(Real.sin θ * u 0 - Real.cos θ * u 1) / (u 0 ^ 2 + u 1 ^ 2), fun q q' hq hq' => ?_⟩
  have h0 : u 0 * (q' 0 - q 0) + u 1 * (q' 1 - q 1) = 0 := by
    have h1 : ⟪u, q' - q⟫ = 0 := by rw [inner_sub_right, hq, hq', sub_self]
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using h1
  rw [lineFun, lineFun, chordFun_eq, chordFun_eq, ← hθ]
  field_simp
  linear_combination (Real.cos θ * u 0 + Real.sin θ * u 1) * h0

/-- No line meets sets in the four regions of a point of the simplex with four
vertices. -/
theorem not_hasLineTransversal_regions {c : Plane} {r φ : ℝ} {x : Fin (3 + 1) → ℝ}
    (hx : x ∈ simplex (Fin (3 + 1))) {S : Fin (3 + 1) → Set Plane}
    (hS : ∀ i, S i ⊆ region c r φ 2 x i) : ¬ HasLineTransversal (range S) := by
  rintro ⟨u, b, hu, h⟩
  choose p hp hpb using fun i => h (S i) (mem_range_self i)
  have hadd : ∀ k p, lineFun c r φ 2 x (k + 2) p = -lineFun c r φ 2 x k p := fun k p =>
    lineFun_add (by norm_num) c r φ hx k p
  have r₀ : 0 < lineFun c r φ 2 x 0 (p 0) ∧ lineFun c r φ 2 x 1 (p 0) < 0 := hS 0 (hp 0)
  have r₁ : 0 < lineFun c r φ 2 x 1 (p 1) ∧ lineFun c r φ 2 x (0 + 2) (p 1) < 0 := hS 1 (hp 1)
  have r₂ : 0 < lineFun c r φ 2 x (0 + 2) (p 2) ∧ lineFun c r φ 2 x (1 + 2) (p 2) < 0 :=
    hS 2 (hp 2)
  have r₃ : 0 < lineFun c r φ 2 x (1 + 2) (p 3) ∧ lineFun c r φ 2 x (0 + 2 + 2) (p 3) < 0 :=
    hS 3 (hp 3)
  simp only [hadd, neg_neg, neg_lt_zero, neg_pos] at r₁ r₂ r₃
  -- on the line each of the two functions is an affine function of one parameter
  obtain ⟨α, hα⟩ : ∃ α : ℝ, ∀ q q' : Plane, ⟪u, q⟫ = b → ⟪u, q'⟫ = b →
      lineFun c r φ 2 x 0 q' - lineFun c r φ 2 x 0 q = α * (u 0 * (q' 1 - q 1) -
        u 1 * (q' 0 - q 0)) := exists_forall_lineFun_sub_eq c r φ 2 x 0 hu b
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, ∀ q q' : Plane, ⟪u, q⟫ = b → ⟪u, q'⟫ = b →
      lineFun c r φ 2 x 1 q' - lineFun c r φ 2 x 1 q = β * (u 0 * (q' 1 - q 1) -
        u 1 * (q' 0 - q 0)) := exists_forall_lineFun_sub_eq c r φ 2 x 1 hu b
  have a₁ := hα _ _ (hpb 2) (hpb 0)
  have b₁ := hβ _ _ (hpb 2) (hpb 0)
  have a₂ := hα _ _ (hpb 3) (hpb 1)
  have b₂ := hβ _ _ (hpb 3) (hpb 1)
  set t₁ := u 0 * (p 0 1 - p 2 1) - u 1 * (p 0 0 - p 2 0)
  set t₂ := u 0 * (p 1 1 - p 3 1) - u 1 * (p 1 0 - p 3 0)
  have h1 : 0 < α * t₁ := by linarith
  have h2 : β * t₁ < 0 := by linarith
  have h3 : 0 < α * t₂ := by linarith
  have h4 : 0 < β * t₂ := by linarith
  have h5 : α * β * t₁ ^ 2 < 0 := by linarith [mul_neg_of_pos_of_neg h1 h2]
  have h6 : 0 < α * β * t₂ ^ 2 := by linarith [mul_pos h3 h4]
  exact lt_asymm (neg_of_mul_neg_left h5 (sq_nonneg t₁)) (pos_of_mul_pos_left h6 (sq_nonneg t₂))

/-- Finitely many tuples of sets with line transversals keep them if the sets are replaced by their
intersections with a suitable finite set. -/
theorem exists_finite_forall_hasLineTransversal_inter {ι : Type*} [Finite ι]
    {U : Set (ι → Set Plane)} (hU : U.Finite) (h : ∀ S ∈ U, HasLineTransversal (range S)) :
    ∃ T : Set Plane, T.Finite ∧ ∀ S ∈ U, HasLineTransversal (range fun i => S i ∩ T) := by
  choose! u c hu hS using h
  choose! p hp hpc using fun S hS' i => hS S hS' (S i) (mem_range_self i)
  refine ⟨⋃ S ∈ U, range (p S), hU.biUnion fun S _ => finite_range _,
    fun S hS' => ⟨u S, c S, hu S hS', ?_⟩⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨p S i, ⟨hp S hS' i, mem_biUnion hS' (mem_range_self i)⟩, hpc S hS' i⟩

/-- For four finite families of connected sets such that any four sets, one from each family, have a
line transversal, there is a finite set `T` such that one of the families is pierced by two lines,
one of which contains a point `q`, for every point `q` outside the convex hull of the points of `T`
in the sets of the families. -/
theorem exists_finite_forall_piercedByLinesThrough_two (F : Fin 4 → Set (Set Plane))
    (hfin : ∀ i, (F i).Finite) (hconn : ∀ i, ∀ S ∈ F i, IsConnected S)
    (h : ∀ S : Fin 4 → Set Plane, (∀ i, S i ∈ F i) → HasLineTransversal (range S)) :
    ∃ T : Set Plane, T.Finite ∧ ∀ q ∉ convexHull ℝ ((⋃ i, ⋃₀ F i) ∩ T),
      ∃ i, PiercedByLinesThrough q 2 (F i) := by
  obtain ⟨T₁, hT₁, h₁⟩ := exists_finite_forall_inter_nonempty (finite_iUnion hfin) fun S hS => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hS
    exact (hconn i S hi).nonempty
  obtain ⟨T₂, hT₂, h₂⟩ := exists_finite_forall_hasLineTransversal_inter (Finite.pi' hfin) h
  refine ⟨T₁ ∪ T₂, hT₁.union hT₂, fun q hq => ?_⟩
  rcases exists_piercedByLinesThrough_or_regions_inter (d := 3) (m := 2) (by norm_num) F hconn
    (hT₁.union hT₂) (fun i S hS => (h₁ S (mem_iUnion.2 ⟨i, hS⟩)).mono
      (inter_subset_inter_right S subset_union_left)) hq with h | ⟨c, r, φ, x, hx, τ, h⟩
  · exact h
  choose S hS hreg using h
  refine (not_hasLineTransversal_regions hx hreg ?_).elim
  obtain ⟨u, b, hu, h'⟩ := h₂ (fun j => S (τ.symm j)) fun j => by simpa using hS (τ.symm j)
  refine ⟨u, b, hu, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨p, hp, hpb⟩ := h' _ (mem_range_self (τ i))
  rw [τ.symm_apply_apply] at hp
  exact ⟨p, subset_convexHull ℝ _ (inter_subset_inter_right _ subset_union_right hp), hpb⟩

/-- Let `F₁, …, F₄` be finite families of connected sets in the plane such that any four sets, one
from each family, have a line transversal. For every point `q` outside the convex hull of the union
of all the sets, one of the families is pierced by two lines, one of which contains `q`. -/
theorem exists_piercedByLinesThrough_two (F : Fin 4 → Set (Set Plane))
    (hfin : ∀ i, (F i).Finite) (hconn : ∀ i, ∀ S ∈ F i, IsConnected S)
    (h : ∀ S : Fin 4 → Set Plane, (∀ i, S i ∈ F i) → HasLineTransversal (range S))
    {q : Plane} (hq : q ∉ convexHull ℝ (⋃ i, ⋃₀ F i)) :
    ∃ i, PiercedByLinesThrough q 2 (F i) := by
  obtain ⟨T, -, h⟩ := exists_finite_forall_piercedByLinesThrough_two F hfin hconn h
  exact h q fun h' => hq (convexHull_mono inter_subset_left h')

/-- Let `F₁, …, F₄` be finite families of connected sets in the plane, not necessarily compact, such
that any four sets, one from each family, have a line transversal. Then one of the families is
pierced by two lines. The last remark of arXiv:2103.05565, for four families. -/
theorem exists_piercedByLines_two_of_finite (F : Fin 4 → Set (Set Plane))
    (hfin : ∀ i, (F i).Finite) (hconn : ∀ i, ∀ S ∈ F i, IsConnected S)
    (h : ∀ S : Fin 4 → Set Plane, (∀ i, S i ∈ F i) → HasLineTransversal (range S)) :
    ∃ i, PiercedByLines 2 (F i) := by
  obtain ⟨T, hT, h⟩ := exists_finite_forall_piercedByLinesThrough_two F hfin hconn h
  obtain ⟨q, hq⟩ := exists_notMem_convexHull_of_finite
    (hT.subset (inter_subset_right (s := ⋃ i, ⋃₀ F i)))
  obtain ⟨i, hi⟩ := h q hq
  exact ⟨i, hi.piercedByLines⟩

/-- **Four families and two lines.** Let `F₁, …, F₄` be families of compact connected sets in the
plane such that any four sets, one from each family, have a line transversal. Then one of the
families is pierced by two lines. Theorem 3.1 of arXiv:2103.05565, a colorful
version of a theorem of J. Eckhoff. -/
theorem exists_piercedByLines_two (F : Fin 4 → Set (Set Plane))
    (hcpt : ∀ i, ∀ S ∈ F i, IsCompact S) (hconn : ∀ i, ∀ S ∈ F i, IsConnected S)
    (h : ∀ S : Fin 4 → Set Plane, (∀ i, S i ∈ F i) → HasLineTransversal (range S)) :
    ∃ i, PiercedByLines 2 (F i) :=
  exists_piercedByLines_of_finite_subfamilies hcpt fun G hGF hG =>
    exists_piercedByLines_two_of_finite G hG (fun i S hS => hconn i S (hGF i hS))
      fun S hS => h S fun i => hGF i (hS i)

/-- **Two lines for the property `T(4)`.** A family of compact connected sets in the plane in which
every four members have a line transversal is pierced by two lines. J. Eckhoff's theorem for convex
sets (1964), quoted in arXiv:2103.05565, Section 1. -/
theorem piercedByLines_two_of_hasPropertyT {F : Set (Set Plane)} (hcpt : ∀ S ∈ F, IsCompact S)
    (hconn : ∀ S ∈ F, IsConnected S) (h : HasPropertyT 4 F) : PiercedByLines 2 F := by
  obtain ⟨-, h⟩ := exists_piercedByLines_two (fun _ => F) (fun _ => hcpt) (fun _ => hconn)
    fun S hS => h _ (range_subset_iff.2 hS) (by
      rw [← image_univ]
      exact (encard_image_le S univ).trans (by simp))
  exact h

end TopComb.LineTransversals
