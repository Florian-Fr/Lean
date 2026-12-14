module

public import TopComb.Index.Products.Ramos
public import TopComb.MassPartition.MomentCurve.Classify

/-!
# A moment-curve reference map for products of spheres

For distinct parameters `a j`, the `j`-th coordinate of the reference map is the product,
over the factors in its character, of evaluation at `a j` of the coefficient polynomial
of that sphere factor. Its zeros in the product of upper hemispheres correspond to the
choices counted by `TopComb.choiceCount`. This is the reference-map computation for the
degree invariant of Chan, Chen, Frick and Hull, arXiv:1902.00935, Section 2.

The polynomial and prescribed-root constructions reuse the moment-curve library.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open TopComb.MassPartition

namespace TopComb.Products.RamosReference

variable {k N : ℕ}

/-- The product of moment-curve evaluations, with the prescribed sign characters. -/
def referenceMap (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k)) (a : Fin N → ℝ)
    (x : ∀ i, Examples.Sphere (n i)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun j => ∏ i ∈ χ j, (refPoly (n i) 0 (x i)).eval (a j)

theorem continuous_referenceMap (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (a : Fin N → ℝ) : Continuous (referenceMap n χ a) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  exact continuous_finsetProd _ fun i _ =>
    (continuous_eval_refPoly (a j)).comp (continuous_subtype_val.comp (continuous_apply i))

theorem referenceMap_flip (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (a : Fin N → ℝ) (x : ∀ i, Examples.Sphere (n i)) (i : Fin k) (j : Fin N) :
    referenceMap n χ a (Function.update x i (-x i)) j =
      (if i ∈ χ j then -1 else 1) * referenceMap n χ a x j := by
  classical
  have hval : ∀ l, (refPoly (n l) 0 (Function.update x i (-x i) l)).eval (a j) =
      (if l = i then -1 else 1) * (refPoly (n l) 0 (x l)).eval (a j) := by
    intro l
    by_cases hli : l = i
    · subst l
      simp [refPoly_neg]
    · simp [hli]
  change (∏ l ∈ χ j, (refPoly (n l) 0 (Function.update x i (-x i) l)).eval (a j)) =
    (if i ∈ χ j then -1 else 1) * ∏ l ∈ χ j, (refPoly (n l) 0 (x l)).eval (a j)
  simp_rw [hval, prod_mul_distrib]
  simp

/-- A polynomial of a sphere point is nonzero, including in dimension zero. -/
theorem sphere_refPoly_ne_zero {d : ℕ} (x : Examples.Sphere d) : refPoly d 0 x ≠ 0 := by
  apply refPoly_ne_zero
  rw [uNorm_eq_one (norm_eq_of_mem_sphere x) (fun i => Fin.elim0 i)]
  exact one_ne_zero

/-- There are at most `deg P` distinct sampled roots of a nonzero polynomial. -/
theorem card_sample_roots_le (a : Fin N → ℝ) (ha : Function.Injective a)
    (P : ℝ[X]) (hP : P ≠ 0) :
    #{j | P.eval (a j) = 0} ≤ P.natDegree := by
  classical
  set S := (univ : Finset (Fin N)).filter fun j => P.eval (a j) = 0
  have hsub : S.image a ⊆ P.roots.toFinset := by
    rintro _ hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
    exact (mem_filter.mp hj).2
  calc
    S.card = (S.image a).card := (card_image_of_injective _ ha).symm
    _ ≤ P.roots.toFinset.card := card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' _

/-- At a zero, each equation has one vanishing factor, and each sphere factor receives
exactly its dimension many equations. The full incidence is unique. -/
theorem exists_choice_of_polynomial_zeros (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) (a : Fin N → ℝ) (ha : Function.Injective a)
    (hN : N = ∑ i, n i) (P : Fin k → ℝ[X]) (hP : ∀ i, P i ≠ 0)
    (hd : ∀ i, (P i).natDegree ≤ n i)
    (hz : ∀ j, ∏ i ∈ χ j, (P i).eval (a j) = 0) :
    ∃ c : Fin N → Fin k, (∀ j, c j ∈ χ j) ∧
      (∀ i, #{j | c j = i} = n i) ∧
      ∀ i j, (P i).eval (a j) = 0 ↔ c j = i := by
  classical
  have hex : ∀ j, ∃ i ∈ χ j, (P i).eval (a j) = 0 := fun j =>
    prod_eq_zero_iff.mp (hz j)
  choose c hc hzero using hex
  let S : Fin k → Finset (Fin N) := fun i => univ.filter fun j => (P i).eval (a j) = 0
  let T : Fin k → Finset (Fin N) := fun i => univ.filter fun j => c j = i
  have hsub : ∀ i, T i ⊆ S i := by
    intro i j hj
    simp only [T, mem_filter, mem_univ, true_and] at hj
    simp only [S, mem_filter, mem_univ, true_and]
    simpa [← hj] using hzero j
  have hle : ∀ i, (T i).card ≤ n i := fun i =>
    (card_le_card (hsub i)).trans ((card_sample_roots_le a ha _ (hP i)).trans (hd i))
  have hcard : ∀ i, (T i).card = n i := by
    intro i
    by_contra he
    have hlt : ∑ l, (T l).card < ∑ l, n l :=
      sum_lt_sum (fun l _ => hle l) ⟨i, mem_univ _, lt_of_le_of_ne (hle i) he⟩
    have hs : ∑ l, (T l).card = N := TopComb.sum_card_fiber c
    omega
  refine ⟨c, hc, hcard, fun i j => ?_⟩
  have he : T i = S i := eq_of_subset_of_card_le (hsub i) (by
    rw [hcard]
    exact (card_sample_roots_le a ha _ (hP i)).trans (hd i))
  have hm := congrArg (fun A : Finset (Fin N) => j ∈ A) he
  simpa only [S, T, mem_filter, mem_univ, true_and] using (eq_iff_iff.mp hm).symm

/-- The sampled roots of a polynomial determine it up to its leading coefficient when
their number reaches the degree bound. -/
theorem polynomial_eq_leadingCoeff_mul_rootPoly (a : Fin N → ℝ)
    (ha : Function.Injective a) (P : ℝ[X]) (hP : P ≠ 0) (S : Finset (Fin N))
    (hS : ∀ j ∈ S, P.eval (a j) = 0) (hd : P.natDegree ≤ S.card) :
    P = C P.leadingCoeff * rootPoly (S.image a) := by
  classical
  have hroots : P.roots = (S.image a).val :=
    roots_eq_of_natDegree_le_card_of_ne_zero (by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
      exact hS j hj) (by rw [card_image_of_injective _ ha]; exact hd) hP
  have hcard : P.roots.card = P.natDegree := by
    have hh := card_roots' P
    rw [hroots, card_val, card_image_of_injective _ ha] at hh ⊢
    exact le_antisymm hh hd
  have hset : P.roots.toFinset = S.image a := by
    rw [hroots]
    exact Finset.val_toFinset _
  have hnodup : P.roots.toFinset.card = P.roots.card := by
    rw [hset, hroots, card_val]
  exact (eq_C_mul_rootPoly hcard hnodup).trans (by rw [hset])

/-- A finite choice with the prescribed character membership and fiber cardinalities. -/
abbrev Choices (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k)) :=
  {c : Fin N → Fin k // (∀ j, c j ∈ χ j) ∧ ∀ i, #{j | c j = i} = n i}

theorem card_choices (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k)) :
    Fintype.card (Choices n χ) = TopComb.choiceCount n χ := by
  classical
  exact Fintype.card_subtype _

/-- The root parameters allocated to a sphere factor. -/
def choiceRoots (a : Fin N → ℝ) (c : Fin N → Fin k) (i : Fin k) : Finset ℝ :=
  (univ.filter fun j => c j = i).image a

theorem mem_choiceRoots_iff (a : Fin N → ℝ) (ha : Function.Injective a)
    (c : Fin N → Fin k) (i : Fin k) (j : Fin N) :
    a j ∈ choiceRoots a c i ↔ c j = i := by
  classical
  simp only [choiceRoots, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨l, hl, he⟩
    rwa [ha he] at hl
  · intro hj
    exact ⟨j, hj, rfl⟩

theorem card_choiceRoots (a : Fin N → ℝ) (ha : Function.Injective a)
    (c : Fin N → Fin k) (i : Fin k) :
    (choiceRoots a c i).card = #{j | c j = i} := by
  classical
  exact card_image_of_injective _ ha

/-- The unit coefficient vector of a monic polynomial with prescribed distinct roots. -/
def rootSphere {d : ℕ} (A : Finset ℝ) (hA : A.card ≤ d) : Examples.Sphere d :=
  ⟨(coefNorm d (rootPoly A))⁻¹ • embedPoly d 0 (rootPoly A), by
    have hpos := coefNorm_pos (rootPoly_ne_zero A)
      (show (rootPoly A).natDegree ≤ d by rw [natDegree_rootPoly]; exact hA)
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_embedPoly, Real.norm_eq_abs,
      abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩

theorem refPoly_rootSphere {d : ℕ} (A : Finset ℝ) (hA : A.card ≤ d) :
    refPoly d 0 (rootSphere A hA) = C (coefNorm d (rootPoly A))⁻¹ * rootPoly A := by
  change refPoly d 0 ((coefNorm d (rootPoly A))⁻¹ • embedPoly d 0 (rootPoly A)) = _
  rw [← embedPoly_C_mul, refPoly_embedPoly]
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_rootPoly]; exact hA)

theorem rootSphere_eval_eq_zero_iff {d : ℕ} (A : Finset ℝ) (hA : A.card ≤ d) (t : ℝ) :
    (refPoly d 0 (rootSphere A hA)).eval t = 0 ↔ t ∈ A := by
  have hpos := coefNorm_pos (rootPoly_ne_zero A)
    (show (rootPoly A).natDegree ≤ d by rw [natDegree_rootPoly]; exact hA)
  rw [refPoly_rootSphere, eval_mul, eval_C, mul_eq_zero, inv_eq_zero]
  simp only [hpos.ne', false_or, eval_rootPoly_eq_zero_iff]

theorem rootSphere_last_pos {d : ℕ} (A : Finset ℝ) (hA : A.card = d) :
    0 < (rootSphere A hA.le : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) := by
  have hpos := coefNorm_pos (rootPoly_ne_zero A)
    (show (rootPoly A).natDegree ≤ d by rw [natDegree_rootPoly, hA])
  change 0 < ((coefNorm d (rootPoly A))⁻¹ • embedPoly d 0 (rootPoly A)) (Fin.last d)
  have hcoeff : (rootPoly A).coeff d = 1 := by
    rw [← hA, ← natDegree_rootPoly, coeff_natDegree, (rootPoly_monic A).leadingCoeff]
  simpa [PiLp.smul_apply, embedPoly, hcoeff] using inv_pos.mpr hpos

/-- A unit polynomial coefficient vector in the closed upper hemisphere is uniquely
determined by a maximal set of sampled roots. Its last coordinate is necessarily positive. -/
theorem sphere_eq_rootSphere {d : ℕ} (a : Fin N → ℝ) (ha : Function.Injective a)
    (x : Examples.Sphere d) (hx : 0 ≤ (x : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d))
    (S : Finset (Fin N)) (hS : S.card = d)
    (hz : ∀ j ∈ S, (refPoly d 0 x).eval (a j) = 0) :
    x = rootSphere (S.image a) (by rw [card_image_of_injective _ ha, hS]) := by
  classical
  let P := refPoly d 0 x
  let Q := rootPoly (S.image a)
  have hQdeg : Q.natDegree = d := by
    rw [natDegree_rootPoly, card_image_of_injective _ ha, hS]
  have hP := polynomial_eq_leadingCoeff_mul_rootPoly a ha P (sphere_refPoly_ne_zero x) S hz
    (by rw [hS]; exact natDegree_refPoly_le _)
  have hxvec : (x : EuclideanSpace ℝ (Fin (d + 1))) =
      P.leadingCoeff • embedPoly d 0 Q := by
    calc
      (x : EuclideanSpace ℝ (Fin (d + 1))) = embedPoly d 0 P :=
        eq_embedPoly_refPoly (fun i => Fin.elim0 i)
      _ = _ := by
        conv_lhs => rw [hP]
        rw [embedPoly_C_mul]
  have hQcoeff : Q.coeff d = 1 := by
    rw [← hQdeg, coeff_natDegree]
    exact (rootPoly_monic _).leadingCoeff
  have hlast : (x : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) = P.leadingCoeff := by
    rw [hxvec]
    simp [PiLp.smul_apply, embedPoly, hQcoeff]
  have hlead : 0 < P.leadingCoeff := lt_of_le_of_ne (hlast ▸ hx)
    (leadingCoeff_ne_zero.mpr (sphere_refPoly_ne_zero x)).symm
  have hnorm : P.leadingCoeff * coefNorm d Q = 1 := by
    have h := congrArg norm hxvec
    rw [norm_eq_of_mem_sphere x, norm_smul, Real.norm_eq_abs, abs_of_pos hlead,
      norm_embedPoly] at h
    exact h.symm
  have hcoef := coefNorm_pos (rootPoly_ne_zero (S.image a)) hQdeg.le
  have he : P.leadingCoeff = (coefNorm d Q)⁻¹ := by
    apply (mul_right_cancel₀ hcoef.ne')
    rw [hnorm, inv_mul_cancel₀ hcoef.ne']
  apply Subtype.ext
  exact hxvec.trans (by rw [he]; rfl)

/-- The reference zero associated to an allocation of equations to factors. -/
def choicePoint (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k)) (a : Fin N → ℝ)
    (ha : Function.Injective a) (c : Choices n χ) : ∀ i, Examples.Sphere (n i) :=
  fun i => rootSphere (choiceRoots a c i) (by
    rw [card_choiceRoots a ha, c.property.2])

theorem choicePoint_eval_eq_zero_iff (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (a : Fin N → ℝ) (ha : Function.Injective a) (c : Choices n χ) (i : Fin k) (j : Fin N) :
    (refPoly (n i) 0 (choicePoint n χ a ha c i)).eval (a j) = 0 ↔ c.val j = i := by
  rw [choicePoint, rootSphere_eval_eq_zero_iff, mem_choiceRoots_iff a ha]

theorem referenceMap_choicePoint (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (a : Fin N → ℝ) (ha : Function.Injective a) (c : Choices n χ) :
    referenceMap n χ a (choicePoint n χ a ha c) = 0 := by
  ext j
  exact prod_eq_zero (c.property.1 j)
    ((choicePoint_eval_eq_zero_iff n χ a ha c (c.val j) j).mpr rfl)

theorem choicePoint_last_pos (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (a : Fin N → ℝ) (ha : Function.Injective a) (c : Choices n χ) (i : Fin k) :
    0 < (choicePoint n χ a ha c i : EuclideanSpace ℝ (Fin (n i + 1))) (Fin.last (n i)) :=
  rootSphere_last_pos _ (by rw [card_choiceRoots a ha, c.property.2])

theorem choicePoint_injective (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (a : Fin N → ℝ) (ha : Function.Injective a) :
    Function.Injective (choicePoint n χ a ha) := by
  intro c d he
  apply Subtype.ext
  funext j
  have hz := (choicePoint_eval_eq_zero_iff n χ a ha c (c.val j) j).mpr rfl
  rw [he] at hz
  exact ((choicePoint_eval_eq_zero_iff n χ a ha d (c.val j) j).mp hz).symm

/-- Every reference zero in the product of closed upper hemispheres is the point of a
unique allocation. -/
theorem exists_choicePoint_of_zero (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (a : Fin N → ℝ) (ha : Function.Injective a) (hN : N = ∑ i, n i)
    (x : ∀ i, Examples.Sphere (n i))
    (hx : ∀ i, 0 ≤ (x i : EuclideanSpace ℝ (Fin (n i + 1))) (Fin.last (n i)))
    (hz : referenceMap n χ a x = 0) :
    ∃ c : Choices n χ, choicePoint n χ a ha c = x := by
  classical
  obtain ⟨c, hc, hcard, hinc⟩ := exists_choice_of_polynomial_zeros n χ a ha hN
    (fun i => refPoly (n i) 0 (x i)) (fun i => sphere_refPoly_ne_zero (x i))
    (fun i => natDegree_refPoly_le _) (fun j => congrFun (congrArg WithLp.ofLp hz) j)
  refine ⟨⟨c, hc, hcard⟩, funext fun i => ?_⟩
  symm
  exact sphere_eq_rootSphere a ha (x i) (hx i) _ (hcard i)
    (fun j hj => (hinc i j).mpr (mem_filter.mp hj).2)

/-- The zeros of the reference map in the closed upper hemispheres. -/
def referenceZeros (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k)) (a : Fin N → ℝ) :
    Set (∀ i, Examples.Sphere (n i)) :=
  {x | (∀ i, 0 ≤ (x i : EuclideanSpace ℝ (Fin (n i + 1))) (Fin.last (n i))) ∧
    referenceMap n χ a x = 0}

theorem referenceZeros_eq_range (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (a : Fin N → ℝ) (ha : Function.Injective a) (hN : N = ∑ i, n i) :
    referenceZeros n χ a = Set.range (choicePoint n χ a ha) := by
  ext x
  constructor
  · intro hx
    exact exists_choicePoint_of_zero n χ a ha hN x hx.1 hx.2
  · rintro ⟨c, rfl⟩
    exact ⟨fun i => (choicePoint_last_pos n χ a ha c i).le,
      referenceMap_choicePoint n χ a ha c⟩

theorem finite_referenceZeros (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (a : Fin N → ℝ) (ha : Function.Injective a) (hN : N = ∑ i, n i) :
    (referenceZeros n χ a).Finite := by
  classical
  rw [referenceZeros_eq_range n χ a ha hN]
  exact Set.finite_range _

/-- The moment-curve reference map has exactly `choiceCount n χ` zeros in the product
of upper hemispheres (arXiv:1902.00935, Section 2). -/
theorem ncard_referenceZeros (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (a : Fin N → ℝ) (ha : Function.Injective a) (hN : N = ∑ i, n i) :
    (referenceZeros n χ a).ncard = TopComb.choiceCount n χ := by
  classical
  rw [referenceZeros_eq_range n χ a ha hN,
    Set.ncard_range_of_injective (choicePoint_injective n χ a ha), Nat.card_eq_fintype_card,
    card_choices]

/-- No reference zero lies on an equator; all closed-hemisphere zeros lie in its interior. -/
theorem last_pos_of_reference_zero (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (a : Fin N → ℝ) (ha : Function.Injective a) (hN : N = ∑ i, n i)
    (x : ∀ i, Examples.Sphere (n i)) (hx : x ∈ referenceZeros n χ a) (i : Fin k) :
    0 < (x i : EuclideanSpace ℝ (Fin (n i + 1))) (Fin.last (n i)) := by
  obtain ⟨c, rfl⟩ := exists_choicePoint_of_zero n χ a ha hN x hx.1 hx.2
  exact choicePoint_last_pos n χ a ha c i

end TopComb.Products.RamosReference
