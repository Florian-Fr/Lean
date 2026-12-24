module

public import Mathlib.Data.List.Permutation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# The boundary operator of an exterior algebra with generators

Let `E` be the exterior algebra over a commutative ring `R` with the generators `e_g`, `g ∈ G`, that
is, the exterior algebra of the free module on `G`.

* `TopComb.wedgeList R l`: the product `e_{g₁} ∧ ⋯ ∧ e_{g_t}` for a list `l = [g₁, …, g_t]`.
* `TopComb.exteriorBoundary R G`: the linear map `∂ : E → E` with
  `∂(e_{g₁} ∧ ⋯ ∧ e_{g_t}) = ∑ i, (-1)^i e_{g₁} ∧ ⋯ ∧ ê_{gᵢ} ∧ ⋯ ∧ e_{g_t}`
  (`TopComb.exteriorBoundary_wedgeList`). It is the contraction with the linear form that has the
  value `1` on all generators.
* `∂` is a graded derivation (`TopComb.exteriorBoundary_mul`) of degree `-1`
  (`TopComb.exteriorBoundary_mem`), and `∂ ∘ ∂ = 0`
  (`TopComb.exteriorBoundary_exteriorBoundary`).
* `TopComb.mul_exteriorBoundary_cons`:
  `e_{g₁} ∧ ∂(e_{g₁} ∧ ⋯ ∧ e_{g_t}) = e_{g₁} ∧ ⋯ ∧ e_{g_t}`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 9.4, p. 147.
* P. Orlik, H. Terao, *Arrangements of hyperplanes*, Springer, 1992, Section 3.1.
-/

@[expose] public section

open ExteriorAlgebra

namespace TopComb

variable (R : Type*) [CommRing R] {G : Type*}

/-- The product `e_{g₁} ∧ ⋯ ∧ e_{g_t}` of the generators given by a list `[g₁, …, g_t]`, in the
exterior algebra of the free module on `G`. -/
noncomputable def wedgeList (l : List G) : ExteriorAlgebra R (G →₀ R) :=
  (l.map fun g => ι R (Finsupp.single g 1)).prod

/-- The product for the empty list is `1`. -/
@[simp] theorem wedgeList_nil : wedgeList R ([] : List G) = 1 := rfl

/-- The product for a list with the first element `g` is `e_g` times the product for the rest. -/
theorem wedgeList_cons (g : G) (l : List G) :
    wedgeList R (g :: l) = ι R (Finsupp.single g 1) * wedgeList R l := by
  simp [wedgeList]

/-- The product for a concatenation of lists is the product of the two products. -/
theorem wedgeList_append (l l' : List G) :
    wedgeList R (l ++ l') = wedgeList R l * wedgeList R l' := by
  simp [wedgeList]

/-- The product for a list of length `t` belongs to the exterior power of degree `t`. -/
theorem wedgeList_mem (l : List G) : wedgeList R l ∈ ⋀[R]^l.length (G →₀ R) := by
  have : wedgeList R l = ιMulti R l.length fun i => Finsupp.single (l.get i) (1 : R) := by
    rw [ιMulti_apply, wedgeList]
    exact congrArg List.prod (List.ext_get (by simp) fun n h₁ h₂ => by simp)
  rw [this]
  exact ιMulti_range R l.length ⟨_, rfl⟩

/-- A permutation of the factors changes a product of generators at most by the sign. -/
theorem wedgeList_perm {l l' : List G} (h : l.Perm l') :
    wedgeList R l = wedgeList R l' ∨ wedgeList R l = -wedgeList R l' := by
  induction h with
  | nil => exact .inl rfl
  | cons g _ ih =>
    rcases ih with h | h
    · exact .inl (by rw [wedgeList_cons, wedgeList_cons, h])
    · exact .inr (by rw [wedgeList_cons, wedgeList_cons, h, mul_neg])
  | swap a b l =>
    refine .inr ?_
    rw [wedgeList_cons, wedgeList_cons, wedgeList_cons, wedgeList_cons, ← mul_assoc, ← mul_assoc,
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := R) (Finsupp.single b (1 : R))
        (Finsupp.single a 1)), neg_mul]
  | trans _ _ h₁ h₂ =>
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp [h₁, h₂]

/-- A product of generators with a repetition vanishes. -/
theorem wedgeList_eq_zero {l : List G} (h : ¬ l.Nodup) : wedgeList R l = 0 := by
  classical
  obtain ⟨g, hg⟩ : ∃ g, List.Duplicate g l := by
    by_contra! hn
    exact h (List.nodup_iff_forall_not_duplicate.2 hn)
  obtain ⟨l', hl⟩ := (List.duplicate_iff_sublist.1 hg).exists_perm_append
  have : wedgeList R ([g, g] ++ l') = 0 := by
    rw [List.cons_append, List.cons_append, List.nil_append, wedgeList_cons, wedgeList_cons,
      ← mul_assoc, ι_sq_zero, zero_mul]
  rcases wedgeList_perm R hl with h | h
  · exact h.trans this
  · rw [h, this, neg_zero]

/-- The products of generators span the exterior algebra. -/
theorem span_range_wedgeList :
    Submodule.span R (Set.range (wedgeList R (G := G))) = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl⟩)
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | ι_mul x m hx =>
    have hm : ∀ (m : G →₀ R) (y) (_ : y ∈ Submodule.span R (Set.range (wedgeList R (G := G)))),
        ι R m * y ∈ Submodule.span R (Set.range (wedgeList R (G := G))) := by
      intro m y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨l, rfl⟩ := hy
        induction m using Finsupp.induction_linear with
        | zero => rw [map_zero, zero_mul]; exact zero_mem _
        | add p q hp hq => rw [map_add, add_mul]; exact add_mem hp hq
        | single g r =>
          rw [← Finsupp.smul_single_one, map_smul, smul_mul_assoc, ← wedgeList_cons]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      | zero => rw [mul_zero]; exact zero_mem _
      | add p q _ _ hp hq => rw [mul_add]; exact add_mem hp hq
      | smul r p _ hp => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hp
    exact hm m x (hx trivial)

variable (G)

/-- **The boundary operator** `∂` of the exterior algebra with the generators `G`: the contraction
with the linear form that has the value `1` on all generators. On products of generators it is the
alternating sum of the products in which one factor is omitted (`exteriorBoundary_wedgeList`). -/
noncomputable def exteriorBoundary :
    ExteriorAlgebra R (G →₀ R) →ₗ[R] ExteriorAlgebra R (G →₀ R) :=
  CliffordAlgebra.contractLeft (Finsupp.linearCombination R fun _ => (1 : R))

variable {G}

/-- The boundary of `1` is zero. -/
@[simp] theorem exteriorBoundary_one : exteriorBoundary R G 1 = 0 :=
  CliffordAlgebra.contractLeft_one ..

/-- The boundary of a product with a first factor of degree `1`: `∂(m a) = ε(m) a - m ∂a`, where
`ε(m)` is the sum of the coefficients of `m`. -/
theorem exteriorBoundary_ι_mul (m : G →₀ R) (a : ExteriorAlgebra R (G →₀ R)) :
    exteriorBoundary R G (ι R m * a) =
      Finsupp.linearCombination R (fun _ => (1 : R)) m • a - ι R m * exteriorBoundary R G a :=
  CliffordAlgebra.contractLeft_ι_mul ..

/-- The boundary of the product for a list with the first element `g`: `∂(e_g a) = a - e_g ∂a`. -/
theorem exteriorBoundary_wedgeList_cons (g : G) (l : List G) :
    exteriorBoundary R G (wedgeList R (g :: l)) =
      wedgeList R l - ι R (Finsupp.single g 1) * exteriorBoundary R G (wedgeList R l) := by
  rw [wedgeList_cons, exteriorBoundary_ι_mul]
  simp

/-- **The formula for the boundary operator**: `∂(e_{g₁} ∧ ⋯ ∧ e_{g_t})` is the alternating sum of
the products in which one factor is omitted. -/
theorem exteriorBoundary_wedgeList (l : List G) :
    exteriorBoundary R G (wedgeList R l) =
      ∑ i ∈ Finset.range l.length, (-1 : ℤ) ^ i • wedgeList R (l.eraseIdx i) := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [exteriorBoundary_wedgeList_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.eraseIdx_cons_succ, wedgeList_cons, List.eraseIdx_zero, List.tail_cons,
      pow_zero, one_smul, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib,
      Finset.mul_sum, mul_smul_comm]
    abel

/-- The boundary operator is the only linear map with the formula `exteriorBoundary_wedgeList`. -/
theorem eq_exteriorBoundary {f : ExteriorAlgebra R (G →₀ R) →ₗ[R] ExteriorAlgebra R (G →₀ R)}
    (hf : ∀ l : List G, f (wedgeList R l) =
      ∑ i ∈ Finset.range l.length, (-1 : ℤ) ^ i • wedgeList R (l.eraseIdx i)) :
    f = exteriorBoundary R G :=
  LinearMap.ext_on_range (span_range_wedgeList R) fun l =>
    (hf l).trans (exteriorBoundary_wedgeList R l).symm

/-- **`∂ ∘ ∂ = 0`.** -/
@[simp] theorem exteriorBoundary_exteriorBoundary (a : ExteriorAlgebra R (G →₀ R)) :
    exteriorBoundary R G (exteriorBoundary R G a) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft ..

/-- **`e_{g₁} ∧ ∂(e_{g₁} ∧ ⋯ ∧ e_{g_t}) = e_{g₁} ∧ ⋯ ∧ e_{g_t}`.** -/
theorem mul_exteriorBoundary_cons (g : G) (l : List G) :
    ι R (Finsupp.single g 1) * exteriorBoundary R G (wedgeList R (g :: l)) =
      wedgeList R (g :: l) := by
  rw [exteriorBoundary_wedgeList_cons, mul_sub, ← mul_assoc, ι_sq_zero, zero_mul, sub_zero,
    wedgeList_cons]

/-- **The boundary operator is a derivation** with signs: `∂(a b) = ∂(a) b + a' ∂(b)`, where
`a' = (-1)^n a` for `a` of degree `n` (`exteriorBoundary_mul_of_mem`). -/
theorem exteriorBoundary_mul (a b : ExteriorAlgebra R (G →₀ R)) :
    exteriorBoundary R G (a * b) =
      exteriorBoundary R G a * b + CliffordAlgebra.involute a * exteriorBoundary R G b := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r => rw [← Algebra.smul_def, map_smul, AlgHom.commutes, ← Algebra.smul_def,
      Algebra.algebraMap_eq_smul_one, map_smul, exteriorBoundary_one, smul_zero, zero_mul, zero_add]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, map_add, add_mul, add_mul]; abel
  | ι_mul x m hx =>
    rw [mul_assoc]
    erw [exteriorBoundary_ι_mul R m (x * b), exteriorBoundary_ι_mul R m x]
    rw [hx, map_mul, CliffordAlgebra.involute_ι]
    have h : ∀ y : ExteriorAlgebra R (G →₀ R),
      -(CliffordAlgebra.ι (0 : QuadraticForm R (G →₀ R)) m) * y = -(ι R m * y) := neg_mul _
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_assoc]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, h, neg_mul]
    simp only [mul_assoc]
    abel

/-- The grade involution of an exterior algebra is the multiplication by `(-1) ^ n` in degree `n`.
-/
theorem involute_of_mem {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
    {a : ExteriorAlgebra R M} (ha : a ∈ ⋀[R]^n M) :
    CliffordAlgebra.involute a = (-1 : ℤ) ^ n • a := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [AlgHom.commutes]
  | add x y n _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | mem_mul m hm n x _ hx =>
    obtain ⟨m, rfl⟩ := hm
    rw [map_mul, hx, pow_succ, mul_neg, mul_one, neg_smul, mul_smul_comm]
    erw [CliffordAlgebra.involute_ι]
    rw [neg_mul, smul_neg]

/-- **The boundary operator is a derivation**: `∂(a b) = ∂(a) b + (-1)^n a ∂(b)` for `a` of
degree `n`. -/
theorem exteriorBoundary_mul_of_mem {n : ℕ} {a : ExteriorAlgebra R (G →₀ R)}
    (ha : a ∈ ⋀[R]^n (G →₀ R)) (b : ExteriorAlgebra R (G →₀ R)) :
    exteriorBoundary R G (a * b) =
      exteriorBoundary R G a * b + (-1 : ℤ) ^ n • (a * exteriorBoundary R G b) := by
  rw [exteriorBoundary_mul, involute_of_mem R ha, smul_mul_assoc]

/-- The boundary operator lowers the degree by one. -/
theorem exteriorBoundary_mem {n : ℕ} {a : ExteriorAlgebra R (G →₀ R)}
    (ha : a ∈ ⋀[R]^(n + 1) (G →₀ R)) : exteriorBoundary R G a ∈ ⋀[R]^n (G →₀ R) := by
  induction n generalizing a with
  | zero =>
    change a ∈ (LinearMap.range (ι R : (G →₀ R) →ₗ[R] _)) ^ (0 + 1) at ha
    rw [zero_add, pow_one] at ha
    obtain ⟨m, rfl⟩ := ha
    rw [← mul_one (ι R m), exteriorBoundary_ι_mul, exteriorBoundary_one, mul_zero, sub_zero,
      show ⋀[R]^0 (G →₀ R) = 1 from pow_zero _]
    exact Submodule.mem_one.2 ⟨_, Algebra.algebraMap_eq_smul_one _⟩
  | succ n ih =>
    change a ∈ (LinearMap.range (ι R : (G →₀ R) →ₗ[R] _)) ^ (n + 1 + 1) at ha
    rw [pow_succ'] at ha
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem m hm x hx =>
      obtain ⟨m, rfl⟩ := hm
      rw [exteriorBoundary_ι_mul]
      refine sub_mem (Submodule.smul_mem _ _ hx) ?_
      rw [show ⋀[R]^(n + 1) (G →₀ R) = _ from pow_succ' _ _]
      exact Submodule.mul_mem_mul ⟨m, rfl⟩ (ih hx)
    | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy

/-- A right factor of degree one can be moved to the left; the other factor changes at most by a
sign in every degree. -/
theorem mul_ι_eq (m : G →₀ R) (a : ExteriorAlgebra R (G →₀ R)) :
    a * ι R m = ι R m * CliffordAlgebra.involute a := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes _ _
  | add x y hx hy => rw [add_mul, hx, hy, map_add, mul_add]
  | ι_mul x m' hx =>
    have h : (ι R m' * ι R m : ExteriorAlgebra R (G →₀ R)) = -(ι R m * ι R m') :=
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap m' m)
    calc ι R m' * x * ι R m = ι R m' * ι R m * CliffordAlgebra.involute x := by
          rw [mul_assoc, hx, mul_assoc]
      _ = ι R m * (-ι R m' * CliffordAlgebra.involute x) := by
          rw [h, neg_mul, neg_mul, mul_neg, mul_assoc]
      _ = _ := by rw [map_mul]; exact congrArg (fun y => _ * (y * _))
                    (CliffordAlgebra.involute_ι m').symm

end TopComb
