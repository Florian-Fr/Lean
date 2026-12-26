module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination

/-!
# Affine hyperplane arrangements: flats and the characteristic polynomial

An affine arrangement in a finite-dimensional vector space `V` over a field `K` is given by a finite
family of affine forms `f i : V →ᵃ[K] K`; its hyperplanes are the sets `{x | f i x = 0}`. The family
may have repetitions, and a form may be constant; then its hyperplane is empty or the whole space.
So the restriction of an arrangement to a hyperplane is again an arrangement, with the same index
set.

All notions are relative to an affine subspace `E` and a finite set `s` of indices: the forms `f i`,
`i ∈ s`, are restricted to `E`. For the arrangement itself, `E = ⊤` and `s = Finset.univ`.

## Main definitions

* `AffineArrangement.hyperplane g`: the zero set of an affine form.
* `AffineArrangement.flat f E s`: the intersection of `E` with the hyperplanes of `f i`, `i ∈ s`.
* `AffineArrangement.charPolyOn f E s`: the characteristic polynomial in the form of Whitney's
  theorem, the sum of `(-1) ^ #t * X ^ dim (flat f E t)` over the sets `t ⊆ s` whose hyperplanes
  have a common point in `E`; `AffineArrangement.charPoly f` is the characteristic polynomial of
  the arrangement. See `TopComb.AffineArrangement.charPoly_eq_sum_mu` in the module
  `TopComb.Arrangement.Zaslavsky.IntersectionPoset` for the form with the Möbius function.

## Main results

* `AffineArrangement.charPolyOn_insert`: **deletion and restriction**.
* `AffineArrangement.finrank_direction_inf_hyperplane`: a hyperplane that meets `E` and does not
  contain `E` reduces the dimension by one.

## References

* T. Zaslavsky, *Facing up to arrangements: face-count formulas for partitions of space by
  hyperplanes*, Mem. Amer. Math. Soc. 1 (1975), no. 154.
* R. P. Stanley, *An introduction to hyperplane arrangements*, in: Geometric combinatorics, IAS/Park
  City Math. Ser. 13 (2007), 389–496.
-/

@[expose] public section

open Module Polynomial

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The hyperplane of an affine form `g`: the set of the zeros of `g`. If `g` is constant, this is
the empty set or the whole space. -/
def hyperplane (g : V →ᵃ[K] K) : AffineSubspace K V :=
  (AffineSubspace.mk' (0 : K) ⊥).comap g

@[simp] theorem mem_hyperplane {g : V →ᵃ[K] K} {x : V} : x ∈ hyperplane g ↔ g x = 0 := by
  rw [hyperplane, AffineSubspace.mem_comap, AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_sub,
    sub_zero]

/-- The intersection of `E` with the hyperplanes of the forms `f i`, `i ∈ s`. -/
def flat (f : ι → V →ᵃ[K] K) (E : AffineSubspace K V) (s : Finset ι) : AffineSubspace K V :=
  E ⊓ ⨅ i ∈ s, hyperplane (f i)

variable {f : ι → V →ᵃ[K] K} {E : AffineSubspace K V} {s t : Finset ι} {x v : V} {i : ι}

@[simp] theorem mem_flat : x ∈ flat f E s ↔ x ∈ E ∧ ∀ i ∈ s, f i x = 0 := by
  rw [flat, AffineSubspace.mem_inf_iff]
  simp only [AffineSubspace.mem_iInf_iff, mem_hyperplane]

theorem flat_empty : flat f E ∅ = E := by
  ext x
  simp

theorem flat_le : flat f E s ≤ E := inf_le_left

theorem flat_insert [DecidableEq ι] :
    flat f E (insert i s) = flat f (E ⊓ hyperplane (f i)) s := by
  ext x
  rw [mem_flat, mem_flat, AffineSubspace.mem_inf_iff, mem_hyperplane, Finset.forall_mem_insert,
    and_assoc]

theorem flat_flat [DecidableEq ι] : flat f (flat f E s) t = flat f E (s ∪ t) := by
  ext x
  simp only [mem_flat, Finset.mem_union, or_imp, forall_and, and_assoc]

theorem flat_anti (h : s ⊆ t) : flat f E t ≤ flat f E s := fun _ hx =>
  mem_flat.2 ⟨(mem_flat.1 hx).1, fun i hi => (mem_flat.1 hx).2 i (h hi)⟩

/-- An affine form is determined on a line by its linear part. -/
theorem map_add_smul (g : V →ᵃ[K] K) (x v : V) (c : K) : g (x + c • v) = g x + c * g.linear v := by
  rw [add_comm x, ← vadd_eq_add, g.map_vadd, map_smul, smul_eq_mul, vadd_eq_add, add_comm]

theorem linear_sub (g : V →ᵃ[K] K) (x y : V) : g.linear (x - y) = g x - g y :=
  g.linear_apply_vsub x y

/-- The directions of a flat that is not empty are the common zeros of the linear parts of the
forms. -/
theorem mem_direction_flat (hx : x ∈ flat f E s) :
    v ∈ (flat f E s).direction ↔ v ∈ E.direction ∧ ∀ i ∈ s, (f i).linear v = 0 := by
  have hx' := mem_flat.1 hx
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v hx, mem_flat,
    AffineSubspace.vadd_mem_iff_mem_direction v hx'.1]
  refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
  rw [(f i).map_vadd, hx'.2 i hi, vadd_eq_add, add_zero]

theorem mem_direction_inf_hyperplane {g : V →ᵃ[K] K} (hx : x ∈ E ⊓ hyperplane g) :
    v ∈ (E ⊓ hyperplane g).direction ↔ v ∈ E.direction ∧ g.linear v = 0 := by
  obtain ⟨hE, hg⟩ := (AffineSubspace.mem_inf_iff _ _ _).1 hx
  rw [mem_hyperplane] at hg
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v hx, AffineSubspace.mem_inf_iff,
    AffineSubspace.vadd_mem_iff_mem_direction v hE, mem_hyperplane, g.map_vadd, hg, vadd_eq_add,
    add_zero]

/-- A form that has a zero on `E` and is not zero on all of `E` is not constant on `E`. -/
theorem exists_linear_ne_zero {g : V →ᵃ[K] K} (hx : x ∈ E ⊓ hyperplane g) (h : ¬E ≤ hyperplane g) :
    ∃ v ∈ E.direction, g.linear v ≠ 0 := by
  obtain ⟨y, hy, hgy⟩ := IsConcreteLE.not_le_iff_exists.1 h
  obtain ⟨hE, hg⟩ := (AffineSubspace.mem_inf_iff _ _ _).1 hx
  refine ⟨y - x, AffineSubspace.vsub_mem_direction hy hE, ?_⟩
  rw [mem_hyperplane] at hg hgy
  rwa [linear_sub, hg, sub_zero]

/-- A linear form that is not zero on a subspace cuts out a subspace of dimension one less. -/
theorem finrank_add_one_of_linear {W W' : Submodule K V} [FiniteDimensional K W] (l : V →ₗ[K] K)
    (h : ∀ v, v ∈ W' ↔ v ∈ W ∧ l v = 0) (hl : ∃ v ∈ W, l v ≠ 0) :
    finrank K W' + 1 = finrank K W := by
  have h1 : W' = (LinearMap.ker (l.domRestrict W)).map W.subtype := by
    ext v
    simp [h, and_comm]
  obtain ⟨v, hv, hlv⟩ := hl
  rw [h1, Submodule.finrank_map_subtype_eq]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero (f := l.domRestrict W)
    fun h0 => hlv (LinearMap.congr_fun h0 (⟨v, hv⟩ : W))

/-- A hyperplane that meets `E` and does not contain `E` reduces the dimension by one. -/
theorem finrank_direction_inf_hyperplane [FiniteDimensional K V] {g : V →ᵃ[K] K}
    (hx : x ∈ E ⊓ hyperplane g) (h : ¬E ≤ hyperplane g) :
    finrank K (E ⊓ hyperplane g).direction + 1 = finrank K E.direction :=
  finrank_add_one_of_linear g.linear (fun _ => mem_direction_inf_hyperplane hx)
    (exists_linear_ne_zero hx h)

/-! ### The characteristic polynomial -/

open scoped Classical in
/-- **The characteristic polynomial** of the arrangement of the forms `f i`, `i ∈ s`, in the affine
subspace `E`, in Whitney's form: the sum of `(-1) ^ #t * X ^ dim (flat f E t)` over the subsets `t`
of `s` for which `flat f E t` is not empty. -/
noncomputable def charPolyOn (f : ι → V →ᵃ[K] K) (E : AffineSubspace K V) (s : Finset ι) : ℤ[X] :=
  ∑ t ∈ s.powerset,
    if (flat f E t : Set V).Nonempty then
      (-1) ^ t.card * X ^ finrank K (flat f E t).direction else 0

/-- **The characteristic polynomial of an affine arrangement**, given by a finite family of affine
forms. -/
noncomputable def charPoly [Fintype ι] (f : ι → V →ᵃ[K] K) : ℤ[X] := charPolyOn f ⊤ Finset.univ

theorem charPolyOn_empty (hE : (E : Set V).Nonempty) :
    charPolyOn f E ∅ = X ^ finrank K E.direction := by
  rw [charPolyOn, Finset.powerset_empty, Finset.sum_singleton, flat_empty, ite_eq_left hE,
    Finset.card_empty, pow_zero, one_mul]

theorem charPolyOn_bot : charPolyOn f ⊥ s = 0 := by
  refine Finset.sum_eq_zero fun t _ => ite_eq_right ?_
  rintro ⟨x, hx⟩
  exact AffineSubspace.notMem_bot K V x (flat_le hx)

/-- **Deletion and restriction for the characteristic polynomial**: `χ(𝒜) = χ(𝒜') - χ(𝒜'')`, where
`𝒜'` is the arrangement without the hyperplane `H` of `f i`, and `𝒜''` is its restriction to `H`. -/
theorem charPolyOn_insert [DecidableEq ι] (hi : i ∉ s) :
    charPolyOn f E (insert i s) = charPolyOn f E s - charPolyOn f (E ⊓ hyperplane (f i)) s := by
  classical
  rw [charPolyOn, Finset.sum_powerset_insert hi, charPolyOn, charPolyOn, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [flat_insert, Finset.card_insert_of_notMem fun h => hi (Finset.mem_powerset.1 ht h)]
  split_ifs
  · ring
  · rw [neg_zero]

/-- A hyperplane that does not meet `E` does not change the characteristic polynomial. -/
theorem charPolyOn_insert_of_disjoint [DecidableEq ι] (hi : i ∉ s)
    (h : E ⊓ hyperplane (f i) = ⊥) : charPolyOn f E (insert i s) = charPolyOn f E s := by
  rw [charPolyOn_insert hi, h, charPolyOn_bot, sub_zero]

/-- If one of the forms vanishes on `E`, then the characteristic polynomial is zero. -/
theorem charPolyOn_eq_zero (hi : i ∈ s) (h : E ≤ hyperplane (f i)) : charPolyOn f E s = 0 := by
  classical
  rw [← Finset.insert_erase hi, charPolyOn_insert (Finset.notMem_erase i s), inf_eq_left.2 h,
    sub_self]

end TopComb.AffineArrangement
