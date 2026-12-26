module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import TopComb.Arrangement.Zaslavsky.Basic

/-!
# The intersection poset of an affine arrangement

The intersection poset of an arrangement of affine hyperplanes consists of the nonempty
intersections of the hyperplanes, ordered by reversed inclusion. Its least element is the whole
space, the intersection of the empty family.

## Main definitions

* `AffineArrangement.IntersectionPoset f`: the intersection poset of a family of affine forms;
* `AffineArrangement.IntersectionPoset.charPoly X`: the characteristic polynomial of the restriction
  of the arrangement to `X`, by the hyperplanes that do not contain `X`.

## Main results

* `AffineArrangement.charPoly_eq_sum_mu`: **the characteristic polynomial is
  `∑ X, μ(⊥, X) t ^ dim X`**, with the Möbius function of the intersection poset, if no form is
  identically zero.
* `AffineArrangement.IntersectionPoset.charPoly_eq_sum_mu`: the same for the restrictions.
* `AffineArrangement.sum_charPoly_restriction`: the sum of the characteristic polynomials of all
  restrictions is `t ^ dim V`.

## References

* T. Zaslavsky, *Facing up to arrangements: face-count formulas for partitions of space by
  hyperplanes*, Mem. Amer. Math. Soc. 1 (1975), no. 154.
* H. Whitney, *A logical expansion in mathematics*, Bull. Amer. Math. Soc. 38 (1932), 572–579.
-/

@[expose] public section

open Module Polynomial

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **The intersection poset** of an affine arrangement: the nonempty intersections of the
hyperplanes, ordered by reversed inclusion. -/
structure IntersectionPoset (f : ι → V →ᵃ[K] K) where
  /-- The affine subspace that belongs to an element of the intersection poset. -/
  toAffineSubspace : AffineSubspace K V
  /-- The subspace is not empty. -/
  nonempty : (toAffineSubspace : Set V).Nonempty
  /-- The subspace is an intersection of hyperplanes. -/
  exists_flat_eq : ∃ s : Finset ι, flat f ⊤ s = toAffineSubspace

namespace IntersectionPoset

variable {f : ι → V →ᵃ[K] K}

@[ext] theorem ext {X Y : IntersectionPoset f} (h : X.1 = Y.1) : X = Y := by
  cases X
  cases Y
  congr

instance : PartialOrder (IntersectionPoset f) where
  le X Y := Y.1 ≤ X.1
  le_refl X := le_refl X.1
  le_trans _ _ _ h h' := le_trans (α := AffineSubspace K V) h' h
  le_antisymm _ _ h h' := ext (le_antisymm h' h)

/-- The order is the reversed inclusion. -/
theorem le_iff {X Y : IntersectionPoset f} : X ≤ Y ↔ Y.1 ≤ X.1 := Iff.rfl

instance : OrderBot (IntersectionPoset f) where
  bot := ⟨⊤, ⟨0, AffineSubspace.mem_top K V 0⟩, ∅, flat_empty⟩
  bot_le X := show X.1 ≤ ⊤ from le_top

/-- The least element is the whole space. -/
@[simp] theorem toAffineSubspace_bot : (⊥ : IntersectionPoset f).1 = ⊤ := rfl

instance [Finite ι] : Finite (IntersectionPoset f) := by
  have := Fintype.ofFinite ι
  have := (Set.finite_range fun s : Finset ι => flat f ⊤ s).to_subtype
  exact Finite.of_injective (β := Set.range fun s : Finset ι => flat f ⊤ s)
    (fun X => ⟨X.1, X.exists_flat_eq⟩) fun _ _ h => ext (congrArg Subtype.val h)

variable [Fintype ι]

open scoped Classical in
/-- The indices of the hyperplanes that do not contain `X`. -/
noncomputable def outer (X : IntersectionPoset f) : Finset ι :=
  Finset.univ.filter fun i => ¬X.1 ≤ hyperplane (f i)

theorem mem_outer {X : IntersectionPoset f} {i : ι} : i ∈ X.outer ↔ ¬X.1 ≤ hyperplane (f i) := by
  classical
  simp [outer]

/-- The characteristic polynomial of the restriction of the arrangement to an element `X` of the
intersection poset: the forms that do not vanish on `X` are restricted to `X`. -/
noncomputable def charPoly (X : IntersectionPoset f) : ℤ[X] := charPolyOn f X.1 X.outer

omit [Fintype ι] in
theorem flat_mem (X : IntersectionPoset f) (t : Finset ι) :
    ∃ s : Finset ι, flat f ⊤ s = flat f X.1 t := by
  classical
  obtain ⟨s, hs⟩ := X.exists_flat_eq
  exact ⟨s ∪ t, by rw [← hs, flat_flat]⟩

open scoped Classical in
/-- The intersection of an element of the intersection poset with hyperplanes; if this is empty, the
value is `⊥`. -/
noncomputable def interFlat (X : IntersectionPoset f) (t : Finset ι) : IntersectionPoset f :=
  if h : (flat f X.1 t : Set V).Nonempty then ⟨flat f X.1 t, h, X.flat_mem t⟩ else ⊥

omit [Fintype ι] in
theorem interFlat_of_nonempty {X : IntersectionPoset f} {t : Finset ι}
    (h : (flat f X.1 t : Set V).Nonempty) : (X.interFlat t).1 = flat f X.1 t := by
  rw [interFlat, dite_eq_left h]

/-- An element above `X` is equal to `X` if every hyperplane that contains it contains `X`. -/
theorem eq_of_forall {X Y : IntersectionPoset f} (h : X ≤ Y)
    (h' : ∀ i ∈ X.outer, ¬Y.1 ≤ hyperplane (f i)) : X = Y := by
  refine le_antisymm h (le_iff.2 fun x hx => ?_)
  obtain ⟨s, hs⟩ := Y.exists_flat_eq
  rw [← hs, mem_flat]
  refine ⟨AffineSubspace.mem_top K V x, fun i hi => ?_⟩
  by_contra h1
  refine h' i (mem_outer.2 fun h2 => h1 (mem_hyperplane.1 (h2 hx))) fun y hy => ?_
  rw [← hs, mem_flat] at hy
  exact mem_hyperplane.2 (hy.2 i hi)

variable [DecidableEq (IntersectionPoset f)] [LocallyFiniteOrder (IntersectionPoset f)]

open scoped Classical in
/-- **Whitney's theorem**: the value `μ(X, Y)` of the Möbius function of the intersection poset is
the sum of `(-1) ^ #t` over the sets `t` of hyperplanes that do not contain `X` and whose
intersection with `X` is `Y`. -/
theorem mu_eq_sum (X Y : IntersectionPoset f) : IncidenceAlgebra.mu ℤ X Y =
    ∑ t ∈ (X.outer.powerset.filter fun t => (flat f X.1 t : Set V).Nonempty) with
      X.interFlat t = Y, (-1) ^ t.card := by
  by_cases hXY : X ≤ Y
  swap
  · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hXY, Finset.sum_eq_zero]
    rintro t ht
    simp only [Finset.mem_filter] at ht
    refine absurd (le_iff.2 ?_) hXY
    rw [← ht.2, interFlat_of_nonempty ht.1.2]
    exact flat_le
  -- The sums over the elements between `X` and `Y` agree, so the values agree by induction.
  have key : ∑ Z ∈ Finset.Icc X Y,
      ∑ t ∈ (X.outer.powerset.filter fun t => (flat f X.1 t : Set V).Nonempty) with
        X.interFlat t = Z, (-1 : ℤ) ^ t.card = if X = Y then 1 else 0 := by
    have h1 : ∀ Z ∈ Finset.Icc X Y,
        ((X.outer.powerset.filter fun t => (flat f X.1 t : Set V).Nonempty).filter
          fun t => X.interFlat t = Z) =
        ((X.outer.filter fun i => Y.1 ≤ hyperplane (f i)).powerset.filter
          fun t => X.interFlat t = Z) := by
      intro Z hZ
      rw [Finset.mem_Icc] at hZ
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
      constructor
      · rintro ⟨⟨h2, h3⟩, h4⟩
        refine ⟨fun i hi => ⟨h2 hi, fun y hy => ?_⟩, h4⟩
        have h5 := hZ.2 hy
        rw [← h4, interFlat_of_nonempty h3, mem_flat] at h5
        exact mem_hyperplane.2 (h5.2 i hi)
      · rintro ⟨h2, h4⟩
        obtain ⟨y, hy⟩ := Y.nonempty
        exact ⟨⟨fun i hi => (h2 hi).1, y, mem_flat.2 ⟨hXY hy, fun i hi =>
          mem_hyperplane.1 ((h2 hi).2 hy)⟩⟩, h4⟩
    rw [Finset.sum_congr rfl fun Z hZ => Finset.sum_congr (h1 Z hZ) fun _ _ => rfl,
      Finset.sum_fiberwise_of_maps_to, Finset.sum_powerset_neg_one_pow_card]
    · congr 1
      rw [Finset.filter_eq_empty_iff, eq_iff_iff]
      refine ⟨fun h => eq_of_forall hXY h, ?_⟩
      rintro rfl i hi
      exact mem_outer.1 hi
    · intro t ht
      simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_filter] at ht
      obtain ⟨y, hy⟩ := Y.nonempty
      have h2 : ∀ y ∈ Y.1, y ∈ flat f X.1 t := fun y hy =>
        mem_flat.2 ⟨hXY hy, fun i hi => mem_hyperplane.1 ((ht hi).2 hy)⟩
      rw [Finset.mem_Icc, le_iff, le_iff, interFlat_of_nonempty ⟨y, h2 y hy⟩]
      exact ⟨flat_le, h2⟩
  have h2 := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) X Y
  rw [← key, Finset.Icc_eq_cons_Ico hXY, Finset.sum_cons, Finset.sum_cons,
    Finset.sum_congr rfl fun Z hZ => ?_] at h2
  · exact add_right_cancel h2
  · have : Z < Y := (Finset.mem_Ico.1 hZ).2
    exact mu_eq_sum X Z
termination_by (Finset.Icc X Y).card
decreasing_by
  exact Finset.card_lt_card (Finset.Icc_ssubset_Icc_right hXY le_rfl this)

/-- **The characteristic polynomial of the restriction** of an arrangement to an element `X` of the
intersection poset is `∑ Y, μ(X, Y) t ^ dim Y`. -/
theorem charPoly_eq_sum_mu [Fintype (IntersectionPoset f)] (X : IntersectionPoset f) :
    X.charPoly = ∑ Y, C (IncidenceAlgebra.mu ℤ X Y) * Polynomial.X ^ finrank K Y.1.direction := by
  classical
  simp only [mu_eq_sum, map_sum, Finset.sum_mul]
  rw [charPoly, charPolyOn, ← Finset.sum_filter,
    ← Finset.sum_fiberwise_of_maps_to (g := X.interFlat) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun t ht => ?_
  simp only [Finset.mem_filter] at ht
  rw [← ht.2, interFlat_of_nonempty ht.1.2]
  simp

end IntersectionPoset

variable [Fintype ι] {f : ι → V →ᵃ[K] K}

/-- If no form is identically zero, then all indices belong to `outer ⊥`. -/
theorem IntersectionPoset.outer_bot (hf : ∀ i, f i ≠ 0) :
    (⊥ : IntersectionPoset f).outer = Finset.univ := by
  refine Finset.eq_univ_iff_forall.2 fun i => mem_outer.2 fun h => hf i ?_
  ext x
  exact mem_hyperplane.1 (h (AffineSubspace.mem_top K V x))

theorem IntersectionPoset.charPoly_bot (hf : ∀ i, f i ≠ 0) :
    (⊥ : IntersectionPoset f).charPoly = AffineArrangement.charPoly f := by
  rw [IntersectionPoset.charPoly, outer_bot hf]
  rfl

/-- **The characteristic polynomial of an affine arrangement** is `∑ X, μ(⊥, X) t ^ dim X`, where
the sum is over the intersection poset and `μ` is its Möbius function. No form is allowed to be
identically zero. -/
theorem charPoly_eq_sum_mu [Fintype (IntersectionPoset f)] [DecidableEq (IntersectionPoset f)]
    [LocallyFiniteOrder (IntersectionPoset f)] (hf : ∀ i, f i ≠ 0) : charPoly f =
      ∑ Y, C (IncidenceAlgebra.mu ℤ (⊥ : IntersectionPoset f) Y) *
        X ^ finrank K Y.toAffineSubspace.direction := by
  rw [← IntersectionPoset.charPoly_bot hf, IntersectionPoset.charPoly_eq_sum_mu]

/-- The sum of the characteristic polynomials of all restrictions of an arrangement in `V` is
`t ^ dim V`. -/
theorem sum_charPoly_restriction [Fintype (IntersectionPoset f)] :
    ∑ X : IntersectionPoset f, X.charPoly = X ^ finrank K V := by
  classical
  let _ : LocallyFiniteOrder (IntersectionPoset f) := Fintype.toLocallyFiniteOrder
  simp only [IntersectionPoset.charPoly_eq_sum_mu]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum]
  have h : ∀ Y : IntersectionPoset f, ∑ X, IncidenceAlgebra.mu ℤ X Y = if ⊥ = Y then 1 else 0 := by
    intro Y
    rw [← IncidenceAlgebra.sum_Icc_mu_left]
    refine (Finset.sum_subset (Finset.subset_univ _) fun X _ hX => ?_).symm
    exact IncidenceAlgebra.apply_eq_zero_of_not_le
      (fun h => hX (Finset.mem_Icc.2 ⟨bot_le, h⟩)) _
  simp only [h, apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [IntersectionPoset.toAffineSubspace_bot, AffineSubspace.direction_top, finrank_top]

end TopComb.AffineArrangement
