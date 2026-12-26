module

public import Mathlib.Combinatorics.Matroid.Circuit
public import TopComb.MatroidGeometry.BergmanFan
public import TopComb.Polytopes.Graph
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-!
# Matroid polytopes

The polytope of a family `𝓑` of subsets of a finite set `α` is the convex hull of the indicator
vectors of the members of `𝓑` in `α → ℝ` (`TopComb.MatroidGeometry.familyPolytope`). The matroid
polytope of a matroid `M` is the polytope of the family of its bases
(`TopComb.MatroidGeometry.matroidPolytope`).

* `TopComb.MatroidGeometry.extremePoints_familyPolytope`: the vertices are the indicator vectors of
  the members of `𝓑`.
* `TopComb.MatroidGeometry.exists_symmetric_exchange`: the symmetric exchange property of the bases
  of a matroid.
* `TopComb.MatroidGeometry.isFace_segment_matroidPolytope_iff`: the vertices of two bases `A ≠ B`
  are adjacent if and only if `B` is obtained from `A` by the exchange of one element.
* `TopComb.MatroidGeometry.exists_matroid_iff_edges`: **the theorem of Gelfand, Goresky, MacPherson
  and Serganova**: a nonempty family of subsets of `α` is the family of the bases of a matroid if
  and only if every edge of its polytope is parallel to a difference of two standard unit vectors.
* `TopComb.MatroidGeometry.exists_matroid_of_isFace`: the nonempty faces of a matroid polytope are
  matroid polytopes.
* `TopComb.MatroidGeometry.exists_matroid_isMaxWeightBase`: the bases of maximal weight are the
  bases of a matroid, the initial matroid of the weight vector.
* `TopComb.MatroidGeometry.matroidPolytope_eq`,
  `TopComb.MatroidGeometry.matroidPolytope_eq_of_isFlat`: **the theorem of Edmonds**: the
  description of the matroid polytope by the rank inequalities; the inequalities of the flats
  suffice.
* `TopComb.MatroidGeometry.familyPolytope_indep_eq`: the description of the polytope of the
  independent sets.

## References

* J. Edmonds, *Submodular functions, matroids, and certain polyhedra*, 1970.
* I. M. Gelfand, R. M. Goresky, R. D. MacPherson and V. V. Serganova, *Combinatorial geometries,
  convex polyhedra, and Schubert cells*, 1987.
-/

@[expose] public section

open Set Matroid Convex
open TopComb.Polytopes

namespace TopComb.MatroidGeometry

variable {α : Type*} {M : Matroid α} {A B S : Set α} {e f : α}

/-! ### Symmetric exchange -/

/-- **Symmetric exchange**: for bases `A` and `B` and `e ∈ A \ B` there is an element `f ∈ B \ A`
such that `A - e + f` and `B - f + e` are bases. -/
theorem exists_symmetric_exchange (hA : M.IsBase A) (hB : M.IsBase B) (he : e ∈ A \ B) :
    ∃ f ∈ B \ A, M.IsBase (insert f (A \ {e})) ∧ M.IsBase (insert e (B \ {f})) := by
  have heE := hA.subset_ground he.1
  have hC := hB.fundCircuit_isCircuit heE he.2
  obtain ⟨f, hf, hfe⟩ := (hC.isCocircuit_inter_nontrivial (fundCocircuit_isCocircuit he.1 hA)
    ⟨e, M.mem_fundCircuit e B, M.mem_fundCocircuit e A⟩).exists_ne e
  have hfB : f ∈ B := (mem_insert_iff.1 (M.fundCircuit_subset_insert e B hf.1)).resolve_left hfe
  have hfA := (mem_insert_iff.1 (M.fundCocircuit_subset_insert_compl e A hf.2)).resolve_left hfe
  refine ⟨f, ⟨hfB, hfA.2⟩, ?_, ?_⟩
  · rw [insert_sdiff_singleton_comm hfe]
    refine hA.exchange_isBase_of_indep' he.1 hfA.2 ?_
    exact (hA.indep.mem_fundCircuit_iff (by rw [hA.closure_eq]; exact hfA.1) hfA.2).1
      (hA.mem_fundCocircuit_iff_mem_fundCircuit.1 hf.2)
  · rw [insert_sdiff_singleton_comm hfe.symm]
    refine hB.exchange_isBase_of_indep' hfB he.2 ?_
    exact (hB.indep.mem_fundCircuit_iff (by rwa [hB.closure_eq]) he.2).1 hf.1

/-! ### The polytope of a family of sets -/

/-- The indicator vector of a set. -/
noncomputable def setVec (S : Set α) : α → ℝ := S.indicator 1

theorem setVec_of_mem (h : e ∈ S) : setVec S e = 1 := by simp [setVec, h]

theorem setVec_of_notMem (h : e ∉ S) : setVec S e = 0 := by simp [setVec, h]

theorem setVec_nonneg (S : Set α) (e : α) : 0 ≤ setVec S e :=
  indicator_nonneg (fun _ _ => zero_le_one) e

theorem setVec_le_one (S : Set α) (e : α) : setVec S e ≤ 1 :=
  indicator_le_self' (fun _ _ => zero_le_one) e

theorem setVec_injective : Function.Injective (setVec : Set α → α → ℝ) := fun S T h => by
  ext e
  have := congrFun h e
  by_cases hS : e ∈ S <;> by_cases hT : e ∈ T <;>
    simp_all [setVec_of_mem, setVec_of_notMem]

/-- **The polytope of a family of sets**: the convex hull of the indicator vectors. -/
noncomputable def familyPolytope (𝓑 : Set (Set α)) : Set (α → ℝ) := convexHull ℝ (setVec '' 𝓑)

/-- **The matroid polytope**: the convex hull of the indicator vectors of the bases. -/
noncomputable def matroidPolytope (M : Matroid α) : Set (α → ℝ) := familyPolytope {B | M.IsBase B}

variable {𝓑 : Set (Set α)}

theorem setVec_mem_familyPolytope (hB : B ∈ 𝓑) : setVec B ∈ familyPolytope 𝓑 :=
  subset_convexHull ℝ _ (mem_image_of_mem _ hB)

theorem familyPolytope_subset {T : Set (α → ℝ)} (hT : Convex ℝ T) (h : ∀ B ∈ 𝓑, setVec B ∈ T) :
    familyPolytope 𝓑 ⊆ T :=
  convexHull_min (image_subset_iff.2 h) hT

theorem familyPolytope_subset_Icc (𝓑 : Set (Set α)) : familyPolytope 𝓑 ⊆ Icc 0 1 :=
  familyPolytope_subset (convex_Icc 0 1) fun B _ => ⟨setVec_nonneg B, setVec_le_one B⟩

/-- The indicator vectors are vertices of the cube. -/
theorem setVec_mem_extremePoints_Icc (S : Set α) :
    setVec S ∈ (Icc (0 : α → ℝ) 1).extremePoints ℝ := by
  refine ⟨⟨setVec_nonneg S, setVec_le_one S⟩, ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, hab, h⟩
  funext e
  have h1 : a * x e + b * y e = setVec S e := congrFun h e
  have h2 := hx.1 e
  have h3 := hx.2 e
  have h4 := hy.1 e
  have h5 := hy.2 e
  simp only [Pi.zero_apply, Pi.one_apply] at h2 h3 h4 h5
  by_cases he : e ∈ S
  · rw [setVec_of_mem he] at h1 ⊢
    nlinarith
  · rw [setVec_of_notMem he] at h1 ⊢
    nlinarith

/-- **The vertices of the polytope of a family of sets** are the indicator vectors of its members.
-/
theorem extremePoints_familyPolytope (𝓑 : Set (Set α)) :
    (familyPolytope 𝓑).extremePoints ℝ = setVec '' 𝓑 := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨B, hB, rfl⟩
  exact inter_extremePoints_subset_extremePoints_of_subset (familyPolytope_subset_Icc 𝓑)
    ⟨setVec_mem_familyPolytope hB, setVec_mem_extremePoints_Icc B⟩

/-- **The vertices of the matroid polytope** are the indicator vectors of the bases. -/
theorem extremePoints_matroidPolytope (M : Matroid α) :
    (matroidPolytope M).extremePoints ℝ = setVec '' {B | M.IsBase B} :=
  extremePoints_familyPolytope _

theorem isPolytope_familyPolytope [Finite α] (𝓑 : Set (Set α)) : IsPolytope (familyPolytope 𝓑) := by
  classical
  exact ⟨((toFinite 𝓑).image setVec).toFinset, by rw [Finite.coe_toFinset]; rfl⟩

theorem isPolytope_matroidPolytope [Finite α] (M : Matroid α) : IsPolytope (matroidPolytope M) :=
  isPolytope_familyPolytope _

/-! ### Weights as linear functionals -/

section Weight

variable [Fintype α]

/-- The linear functional with the coefficients `w`. -/
noncomputable def weightFunctional (w : α → ℝ) : (α → ℝ) →ₗ[ℝ] ℝ := ∑ e, w e • LinearMap.proj e

theorem weightFunctional_apply (w x : α → ℝ) : weightFunctional w x = ∑ e, w e * x e := by
  simp [weightFunctional]

theorem weightFunctional_setVec (w : α → ℝ) (S : Set α) :
    weightFunctional w (setVec S) = setWeight w S := by
  rw [weightFunctional_apply, setWeight]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ S
  · rw [setVec_of_mem he, indicator_of_mem he, mul_one]
  · rw [setVec_of_notMem he, indicator_of_notMem he, mul_zero]

/-- A linear functional is bounded on the polytope by its values on the members of the family. -/
theorem weightFunctional_le {w : α → ℝ} {m : ℝ} (h : ∀ B ∈ 𝓑, setWeight w B ≤ m) {x : α → ℝ}
    (hx : x ∈ familyPolytope 𝓑) : weightFunctional w x ≤ m := by
  refine familyPolytope_subset (T := {x | weightFunctional w x ≤ m}) ?_ (fun B hB => ?_) hx
  · exact convex_halfSpace_le (weightFunctional w).isLinear m
  · change weightFunctional w (setVec B) ≤ m
    rw [weightFunctional_setVec]
    exact h B hB

end Weight

/-! ### Edges -/

theorem setVec_insert_sdiff_singleton [DecidableEq α] (he : e ∈ A) (hf : f ∉ A) :
    setVec (insert f (A \ {e})) - setVec A = Pi.single f 1 - Pi.single e 1 := by
  funext a
  have hef : e ≠ f := fun h => hf (h ▸ he)
  by_cases h1 : a = f
  · subst h1
    simp [setVec, hf, hef.symm]
  · by_cases h2 : a = e
    · subst h2
      simp [setVec, he, h1]
    · by_cases h3 : a ∈ A <;> simp [setVec, h1, h2, h3]

/-- If the difference of two indicator vectors is parallel to a difference of two standard unit
vectors, then the sets differ by the exchange of one element. -/
theorem exists_exchange_of_parallel [DecidableEq α] (hAB : A ≠ B) {c : ℝ}
    (h : setVec B - setVec A = c • (Pi.single f 1 - Pi.single e 1)) :
    ∃ i ∈ A, ∃ j ∉ A, B = insert j (A \ {i}) := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_eq_zero] at h
    exact hAB (setVec_injective h).symm
  have hef : e ≠ f := by
    rintro rfl
    rw [sub_self, smul_zero, sub_eq_zero] at h
    exact hAB (setVec_injective h).symm
  have happ : ∀ a, setVec B a - setVec A a =
      c * ((if a = f then 1 else 0) - if a = e then 1 else 0) := fun a => by
    have := congrFun h a
    simpa [Pi.single_apply] using this
  have hother : ∀ a, a ≠ e → a ≠ f → (a ∈ A ↔ a ∈ B) := fun a h1 h2 => by
    have := happ a
    rw [ite_eq_right h1, ite_eq_right h2, sub_zero, mul_zero] at this
    by_cases hA : a ∈ A <;> by_cases hB : a ∈ B <;>
      simp_all [setVec_of_mem, setVec_of_notMem]
  have hf' := happ f
  have he' := happ e
  rw [ite_eq_left rfl, ite_eq_right hef.symm, sub_zero, mul_one] at hf'
  rw [ite_eq_left rfl, ite_eq_right hef, zero_sub, mul_neg, mul_one] at he'
  have key : ∀ i j, i ≠ j → (∀ a, a ≠ i → a ≠ j → (a ∈ A ↔ a ∈ B)) → i ∈ A → j ∉ A → i ∉ B → j ∈ B →
      ∃ i ∈ A, ∃ j ∉ A, B = insert j (A \ {i}) := by
    intro i j hij hab hi hj hi' hj'
    refine ⟨i, hi, j, hj, ?_⟩
    ext a
    by_cases h1 : a = i
    · subst h1
      simp [hi', hij]
    · by_cases h2 : a = j
      · subst h2
        simp [hj']
      · simp [h1, h2, hab a h1 h2]
  by_cases h1 : e ∈ A <;> by_cases h2 : e ∈ B <;> by_cases h3 : f ∈ A <;> by_cases h4 : f ∈ B <;>
    simp only [h1, h2, h3, h4, setVec_of_mem, setVec_of_notMem, not_false_eq_true] at he' hf'
  all_goals first
    | exact key e f hef hother h1 h3 h2 h4
    | exact key f e hef.symm (fun a ha hb => hother a hb ha) h3 h1 h4 h2
    | exact absurd (by linarith) hc

theorem sum_eq_of_mem_familyPolytope [Fintype α] {r : ℕ} (h𝓑 : ∀ B ∈ 𝓑, B.ncard = r) {x : α → ℝ}
    (hx : x ∈ familyPolytope 𝓑) : ∑ a, x a = r := by
  have h1 := weightFunctional_le (w := 1) (m := r) (fun B hB => by
    rw [setWeight, sum_indicator_one, h𝓑 B hB]) hx
  have h2 := weightFunctional_le (w := -1) (m := -r) (fun B hB => by
    rw [setWeight, indicator_neg']
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    rw [sum_indicator_one, h𝓑 B hB]) hx
  simp only [weightFunctional_apply, Pi.one_apply, Pi.neg_apply, one_mul, neg_mul,
    Finset.sum_neg_distrib] at h1 h2
  linarith

/-- If two members of a family of sets with the same finite number of elements differ by the
exchange of one element, then the segment between their vertices is a face. -/
theorem isFace_segment_of_exchange [Finite α] {r : ℕ} (h𝓑 : ∀ B ∈ 𝓑, B.ncard = r) (hA : A ∈ 𝓑)
    (he : e ∈ A) (hf : f ∉ A) (hB : insert f (A \ {e}) ∈ 𝓑) :
    IsFace (familyPolytope 𝓑) (segment ℝ (setVec A) (setVec (insert f (A \ {e})))) := by
  classical
  have := Fintype.ofFinite α
  have hef : e ≠ f := fun h => hf (h ▸ he)
  let w : α → ℝ := fun a => if a = e ∨ a = f then 0 else if a ∈ A then 1 else -1
  have hterm : ∀ x ∈ familyPolytope 𝓑, ∀ a, w a * x a ≤ w a * setVec A a := fun x hx a => by
    have h0 := (familyPolytope_subset_Icc 𝓑 hx).1 a
    have h1 := (familyPolytope_subset_Icc 𝓑 hx).2 a
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
    by_cases h : a = e ∨ a = f
    · simp [w, h]
    · by_cases haA : a ∈ A
      · simpa [w, h, haA, setVec_of_mem haA] using h1
      · simpa [w, h, haA, setVec_of_notMem haA] using h0
  have hmax : ∀ x ∈ familyPolytope 𝓑, weightFunctional w x ≤ weightFunctional w (setVec A) :=
    fun x hx => by
      rw [weightFunctional_apply, weightFunctional_apply]
      exact Finset.sum_le_sum fun a _ => hterm x hx a
  have hAP := setVec_mem_familyPolytope hA
  have hBP := setVec_mem_familyPolytope hB
  have hdiff := setVec_insert_sdiff_singleton he hf
  have hconv : Convex ℝ (familyPolytope 𝓑) := convex_convexHull ℝ _
  refine fun _ => ⟨(weightFunctional w).toContinuousLinearMap, ?_⟩
  change _ = {x ∈ familyPolytope 𝓑 | ∀ y ∈ familyPolytope 𝓑,
    weightFunctional w y ≤ weightFunctional w x}
  refine Subset.antisymm (fun x hx => ⟨hconv.segment_subset hAP hBP hx, fun y hy => ?_⟩) ?_
  · rw [segment_eq_image'] at hx
    obtain ⟨t, -, rfl⟩ := hx
    refine (hmax y hy).trans (le_of_eq ?_)
    change _ = weightFunctional w (setVec A + t • (setVec (insert f (A \ {e})) - setVec A))
    rw [hdiff, map_add, map_smul, map_sub]
    simp [weightFunctional_apply, Pi.single_apply, w]
  · rintro x ⟨hx, hmaxx⟩
    have heq : ∀ a, w a * x a = w a * setVec A a := fun a => by
      have h1 := le_antisymm (hmax x hx) (hmaxx _ hAP)
      rw [weightFunctional_apply, weightFunctional_apply] at h1
      exact (Finset.sum_eq_sum_iff_of_le fun a _ => hterm x hx a).1 h1 a (Finset.mem_univ a)
    have hother : ∀ a, a ≠ e → a ≠ f → x a = setVec A a := fun a h1 h2 => by
      refine mul_left_cancel₀ (a := w a) ?_ (heq a)
      by_cases haA : a ∈ A <;> simp [w, h1, h2, haA]
    have hsum : (x e - setVec A e) + (x f - setVec A f) = 0 := by
      rw [← Finset.sum_eq_add (s := Finset.univ) (f := fun a => x a - setVec A a) e f hef
        (fun a _ h => sub_eq_zero.2 (hother a h.1 h.2)) (by simp) (by simp),
        Finset.sum_sub_distrib, sum_eq_of_mem_familyPolytope h𝓑 hx,
        sum_eq_of_mem_familyPolytope h𝓑 hAP, sub_self]
    rw [setVec_of_mem he, setVec_of_notMem hf] at hsum
    rw [segment_eq_image']
    refine ⟨x f, ⟨(familyPolytope_subset_Icc 𝓑 hx).1 f, (familyPolytope_subset_Icc 𝓑 hx).2 f⟩, ?_⟩
    funext a
    change setVec A a + x f * (setVec (insert f (A \ {e})) - setVec A) a = x a
    rw [hdiff, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
    by_cases h1 : a = e
    · subst h1
      rw [ite_eq_right hef, ite_eq_left rfl, setVec_of_mem he]
      linarith
    · by_cases h2 : a = f
      · subst h2
        rw [ite_eq_left rfl, ite_eq_right h1, setVec_of_notMem hf]
        ring
      · rw [ite_eq_right h1, ite_eq_right h2, hother a h1 h2]
        ring

/-- An edge of the matroid polytope joins the vertices of two bases that differ by the exchange of
one element. -/
theorem exists_exchange_of_isFace_segment (hA : M.IsBase A) (hB : M.IsBase B) (hAB : A ≠ B)
    (h : IsExtreme ℝ (matroidPolytope M) (segment ℝ (setVec A) (setVec B))) :
    ∃ e ∈ A, ∃ f ∉ A, B = insert f (A \ {e}) := by
  classical
  obtain ⟨e, heA, heB⟩ : ∃ e ∈ A, e ∉ B := by
    by_contra! hcon
    exact hAB (hA.eq_of_subset_isBase hB hcon)
  obtain ⟨f, ⟨hfB, hfA⟩, h1, h2⟩ := exists_symmetric_exchange hA hB ⟨heA, heB⟩
  refine ⟨e, heA, f, hfA, ?_⟩
  have hmid : setVec A + setVec B = setVec (insert f (A \ {e})) + setVec (insert e (B \ {f})) := by
    have h3 := setVec_insert_sdiff_singleton heA hfA
    have h4 := setVec_insert_sdiff_singleton hfB heB
    rw [sub_eq_iff_eq_add] at h3 h4
    rw [h3, h4]
    abel
  have hP1 : setVec (insert f (A \ {e})) ∈ matroidPolytope M := setVec_mem_familyPolytope h1
  have hP2 : setVec (insert e (B \ {f})) ∈ matroidPolytope M := setVec_mem_familyPolytope h2
  have hseg : setVec (insert f (A \ {e})) ∈ segment ℝ (setVec A) (setVec B) := by
    refine h.left_mem_of_mem_openSegment hP1 hP2
      (z := (2⁻¹ : ℝ) • setVec A + (2⁻¹ : ℝ) • setVec B)
      ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
      ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [← smul_add, ← smul_add, hmid]
  have hsub : segment ℝ (setVec A) (setVec B) ⊆ Icc 0 1 :=
    (convex_Icc 0 1).segment_subset (setVec_mem_extremePoints_Icc A).1
      (setVec_mem_extremePoints_Icc B).1
  have hext := inter_extremePoints_subset_extremePoints_of_subset hsub
    ⟨hseg, setVec_mem_extremePoints_Icc _⟩
  rw [← convexHull_pair] at hext
  rcases extremePoints_convexHull_subset hext with h3 | h3
  · have := setVec_injective h3
    exact absurd (this ▸ mem_insert f _) hfA
  · exact (setVec_injective h3).symm

/-- **The edges of the matroid polytope**: the vertices of two bases `A ≠ B` are adjacent if and
only if `B` is obtained from `A` by the exchange of one element. -/
theorem isFace_segment_matroidPolytope_iff [Finite α] (hA : M.IsBase A) (hB : M.IsBase B)
    (hAB : A ≠ B) :
    IsFace (matroidPolytope M) (segment ℝ (setVec A) (setVec B)) ↔
      ∃ e ∈ A, ∃ f ∉ A, B = insert f (A \ {e}) := by
  constructor
  · intro h
    exact exists_exchange_of_isFace_segment hA hB hAB (IsExposed.isExtreme h)
  · rintro ⟨e, he, f, hf, rfl⟩
    exact isFace_segment_of_exchange (𝓑 := {B | M.IsBase B}) (r := A.ncard)
      (fun D hD => IsBase.ncard_eq_ncard_of_isBase hD hA) hA he hf hB

/-! ### The theorem of Gelfand, Goresky, MacPherson and Serganova -/

/-- A nonempty family of subsets such that adjacent vertices of its polytope differ by the exchange
of one element is the family of the bases of a matroid. -/
theorem exists_matroid_of_edges [Finite α] (h0 : 𝓑.Nonempty)
    (h : ∀ A ∈ 𝓑, ∀ B ∈ 𝓑, A ≠ B → IsFace (familyPolytope 𝓑) (segment ℝ (setVec A) (setVec B)) →
      ∃ e ∈ A, ∃ f ∉ A, B = insert f (A \ {e})) :
    ∃ M : Matroid α, M.E = univ ∧ ∀ B, M.IsBase B ↔ B ∈ 𝓑 := by
  classical
  have := Fintype.ofFinite α
  refine ⟨Matroid.ofIsBaseOfFinite (E := univ) finite_univ (· ∈ 𝓑) h0 ?_ fun _ _ => subset_univ _,
    rfl, fun B => Iff.rfl⟩
  rintro A B hA hB i ⟨hiA, hiB⟩
  by_contra! hcon
  let c : α → ℝ := fun k => if k = i ∨ (k ∉ A ∧ insert k (A \ {i}) ∈ 𝓑) then -1 else 0
  have hci : c i = -1 := by simp [c]
  have hcA : ∀ k ∈ A, k ≠ i → c k = 0 := fun k hk hki => by simp [c, hk, hki]
  have hc0 : ∀ k, c k ≤ 0 := fun k => by
    simp only [c]
    split <;> norm_num
  have hwA : setWeight c A = -1 := by
    rw [setWeight, Finset.sum_eq_single i, indicator_of_mem hiA, hci]
    · intro k _ hki
      by_cases hk : k ∈ A
      · rw [indicator_of_mem hk, hcA k hk hki]
      · exact indicator_of_notMem hk _
    · simp
  have hwB : setWeight c B = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ B
    · rw [indicator_of_mem hk]
      have hki : k ≠ i := fun h => hiB (h ▸ hk)
      by_cases hkA : k ∈ A
      · exact hcA k hkA hki
      · simp [c, hki, hkA, hcon k ⟨hk, hkA⟩]
    · exact indicator_of_notMem hk _
  have hext : setVec A ∈ (familyPolytope 𝓑).extremePoints ℝ := by
    rw [extremePoints_familyPolytope]
    exact mem_image_of_mem _ hA
  obtain ⟨x, ⟨hx, hne, hface⟩, hlt⟩ := exists_adj_lt (isPolytope_familyPolytope 𝓑) hext
    (weightFunctional c) (setVec_mem_familyPolytope hB) (by
      rw [weightFunctional_setVec, weightFunctional_setVec, hwA, hwB]
      norm_num)
  rw [extremePoints_familyPolytope] at hx
  obtain ⟨D, hD, rfl⟩ := hx
  obtain ⟨e, he, f, hf, rfl⟩ := h A hA D hD (fun h => hne (by rw [h])) hface
  rw [weightFunctional_setVec, weightFunctional_setVec, setWeight_insert_sdiff_singleton hf he, hwA]
    at hlt
  by_cases hei : e = i
  · subst hei
    have : c f = -1 := by simp [c, hf, hD]
    linarith
  · linarith [hcA e he hei, hc0 f]

/-- **The theorem of Gelfand, Goresky, MacPherson and Serganova**: a family of subsets of a finite
set is the family of the bases of a matroid if and only if it is nonempty and every edge of its
polytope is parallel to a difference of two standard unit vectors. -/
theorem exists_matroid_iff_edges [Finite α] [DecidableEq α] :
    (∃ M : Matroid α, M.E = univ ∧ ∀ B, M.IsBase B ↔ B ∈ 𝓑) ↔ 𝓑.Nonempty ∧
      ∀ A ∈ 𝓑, ∀ B ∈ 𝓑, A ≠ B → IsFace (familyPolytope 𝓑) (segment ℝ (setVec A) (setVec B)) →
        ∃ e f, ∃ c : ℝ, setVec B - setVec A = c • (Pi.single f 1 - Pi.single e 1) := by
  constructor
  · rintro ⟨M, -, hM⟩
    have h𝓑 : {B | M.IsBase B} = 𝓑 := Set.ext hM
    subst h𝓑
    refine ⟨M.exists_isBase, fun A hA B hB hAB h => ?_⟩
    obtain ⟨e, he, f, hf, rfl⟩ := (isFace_segment_matroidPolytope_iff hA hB hAB).1 h
    exact ⟨e, f, 1, by rw [one_smul, setVec_insert_sdiff_singleton he hf]⟩
  · rintro ⟨h0, h⟩
    refine exists_matroid_of_edges h0 fun A hA B hB hAB hF => ?_
    obtain ⟨e, f, c, hc⟩ := h A hA B hB hAB hF
    exact exists_exchange_of_parallel hAB hc

/-! ### Faces -/

/-- **The nonempty faces of a matroid polytope are matroid polytopes**: the bases whose vertices lie
in the face are the bases of a matroid. -/
theorem exists_matroid_of_isFace [Finite α] {F : Set (α → ℝ)} (hF : IsFace (matroidPolytope M) F)
    (hne : F.Nonempty) :
    ∃ N : Matroid α, N.E = univ ∧ (∀ B, N.IsBase B ↔ M.IsBase B ∧ setVec B ∈ F) ∧
      F = matroidPolytope N := by
  have := Fintype.ofFinite α
  have hP := isPolytope_matroidPolytope M
  have hF' : F = familyPolytope {B | M.IsBase B ∧ setVec B ∈ F} := by
    conv_lhs => rw [(hP.of_isFace hF).convexHull_extremePoints]
    rw [familyPolytope]
    congr 1
    ext x
    rw [mem_extremePoints_face hF, extremePoints_matroidPolytope]
    constructor
    · rintro ⟨⟨B, hB, rfl⟩, hx⟩
      exact ⟨B, ⟨hB, hx⟩, rfl⟩
    · rintro ⟨B, ⟨hB, hx⟩, rfl⟩
      exact ⟨⟨B, hB, rfl⟩, hx⟩
  have hne' : {B | M.IsBase B ∧ setVec B ∈ F}.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, familyPolytope, image_empty, convexHull_empty] at hF'
    exact hne.ne_empty hF'
  obtain ⟨N, hN, hNB⟩ := exists_matroid_of_edges hne' fun A hA B hB hAB h => by
    rw [← hF'] at h
    exact (isFace_segment_matroidPolytope_iff hA.1 hB.1 hAB).1 (hF.trans hP h)
  refine ⟨N, hN, hNB, hF'.trans ?_⟩
  rw [matroidPolytope, show {B | N.IsBase B} = _ from Set.ext hNB]

/-- **The initial matroid**: the bases of maximal weight with respect to `w` are the bases of a
matroid. -/
theorem exists_matroid_isMaxWeightBase [Fintype α] (M : Matroid α) (w : α → ℝ) :
    ∃ N : Matroid α, N.E = univ ∧ (∀ B, N.IsBase B ↔ IsMaxWeightBase M w B) ∧
      matroidPolytope N = {x ∈ matroidPolytope M | ∀ y ∈ matroidPolytope M, ∑ a, w a * y a ≤
        ∑ a, w a * x a} := by
  set F := {x ∈ matroidPolytope M | ∀ y ∈ matroidPolytope M,
    ∑ a, w a * y a ≤ ∑ a, w a * x a} with hFdef
  have hF : IsFace (matroidPolytope M) F := fun _ => by
    refine ⟨(weightFunctional w).toContinuousLinearMap, ?_⟩
    simp only [hFdef, ← weightFunctional_apply]
    rfl
  have hmem : ∀ B, M.IsBase B ∧ setVec B ∈ F ↔ IsMaxWeightBase M w B := fun B => by
    simp only [hFdef, ← weightFunctional_apply, mem_ofPred_eq, weightFunctional_setVec]
    constructor
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, fun B' hB' => weightFunctional_setVec w B' ▸ h2 _ (setVec_mem_familyPolytope hB')⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, setVec_mem_familyPolytope h1, fun y hy => weightFunctional_le h2 hy⟩
  obtain ⟨B, hB⟩ := exists_isMaxWeightBase M w
  obtain ⟨N, hN, hNB, hNF⟩ := exists_matroid_of_isFace hF ⟨_, ((hmem B).2 hB).2⟩
  exact ⟨N, hN, fun B => (hNB B).trans (hmem B), hNF.symm⟩

/-! ### The theorem of Edmonds -/

section Edmonds

variable [Fintype α]

theorem setWeight_eq_weightFunctional (x : α → ℝ) (S : Set α) :
    setWeight x S = weightFunctional (setVec S) x := by
  rw [← weightFunctional_setVec, weightFunctional_apply, weightFunctional_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem setWeight_setVec (S B : Set α) : setWeight (setVec S) B = (B ∩ S).ncard := by
  rw [setWeight, setVec, indicator_indicator, sum_indicator_one]

/-- Summation by parts: if the sums of `z` over all sets `{a | t ≤ w a}` are nonnegative and `w` is
nonnegative, then `∑ w a * z a` is nonnegative. -/
theorem sum_mul_nonneg_of_superlevel (z : α → ℝ) (n : ℕ) : ∀ w : α → ℝ, (∀ a, 0 ≤ w a) →
    {a | 0 < w a}.ncard = n → (∀ t, 0 ≤ setWeight z {a | t ≤ w a}) → 0 ≤ ∑ a, w a * z a := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw hn h
    rcases {a | 0 < w a}.eq_empty_or_nonempty with h0 | hne
    · refine (Finset.sum_eq_zero fun a _ => ?_).ge
      have : w a = 0 := le_antisymm (not_lt.1 fun h' => (h0 ▸ h' : a ∈ (∅ : Set α))) (hw a)
      rw [this, zero_mul]
    obtain ⟨b, hb, hmin⟩ := (toFinite {a | 0 < w a}).exists_minimalFor w _ hne
    replace hmin : ∀ a, 0 < w a → w b ≤ w a := fun a ha => (le_total _ _).elim id fun h => hmin ha h
    replace hb : 0 < w b := hb
    let w' : α → ℝ := fun a => if 0 < w a then w a - w b else 0
    have hw' : ∀ a, 0 ≤ w' a := fun a => by
      simp only [w']
      split
      · linarith [hmin a ‹_›]
      · exact le_rfl
    have hlt : {a | 0 < w' a} ⊂ {a | 0 < w a} := by
      refine ⟨fun a ha => ?_, fun h' => ?_⟩
      · by_contra hcon
        have : w' a = 0 := ite_eq_right hcon
        exact absurd ha (by simp [this])
      · have : 0 < w' b := h' hb
        simp [w'] at this
    have h1 := ih _ (hn ▸ ncard_lt_ncard hlt (toFinite _)) w' hw' rfl fun t => by
      rcases le_or_gt t 0 with ht | ht
      · have := h 0
        rwa [show {a | 0 ≤ w a} = {a | t ≤ w' a} from
          (eq_univ_of_forall hw).trans (eq_univ_of_forall fun a => ht.trans (hw' a)).symm] at this
      · have := h (t + w b)
        rwa [show {a | t + w b ≤ w a} = {a | t ≤ w' a} from by
          ext a
          simp only [mem_ofPred_eq, w']
          split
          · constructor <;> intro <;> linarith
          · constructor <;> intro <;> linarith] at this
    have h2 : ∑ a, w a * z a = w b * setWeight z {a | w b ≤ w a} + ∑ a, w' a * z a := by
      rw [setWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : 0 < w a
      · have h3 : a ∈ {a | w b ≤ w a} := hmin a ha
        rw [indicator_of_mem h3]
        simp only [w', ite_eq_left ha]
        ring
      · have h3 : a ∉ {a | w b ≤ w a} := fun h' => ha (hb.trans_le h')
        rw [indicator_of_notMem h3]
        simp only [w', ite_eq_right ha]
        rw [le_antisymm (not_lt.1 ha) (hw a)]
        ring
    rw [h2]
    exact add_nonneg (mul_nonneg hb.le (h _)) h1

/-- The greedy bound: if `x` satisfies the rank inequalities and `w` is nonnegative, then the value
of `w` on `x` is at most the maximal weight of a base. -/
theorem IsMaxWeightBase.sum_mul_le {w x : α → ℝ} (hB : IsMaxWeightBase M w B) (hw : ∀ a, 0 ≤ w a)
    (hx : ∀ S, setWeight x S ≤ (M.eRk S).toNat) : ∑ a, w a * x a ≤ setWeight w B := by
  have h1 := sum_mul_nonneg_of_superlevel (setVec B - x) _ w hw rfl fun t => by
    have h2 : (M.eRk {a | t ≤ w a}).toNat = (B ∩ {a | t ≤ w a}).ncard := by
      have h3 : superlevel M w t = {a | t ≤ w a} ∩ M.E := by
        ext a
        exact and_comm
      have h4 := (hB.isBasis_superlevel t).encard_eq_eRk
      rw [h3, M.eRk_inter_ground, ← inter_assoc, inter_eq_left.2
        (inter_subset_left.trans hB.isBase.subset_ground)] at h4
      rw [← h4]
      rfl
    rw [setWeight_eq_weightFunctional, map_sub, ← setWeight_eq_weightFunctional,
      ← setWeight_eq_weightFunctional, setWeight_setVec, inter_comm, ← h2, sub_nonneg]
    exact hx _
  rw [← weightFunctional_setVec, weightFunctional_apply, ← sub_nonneg, ← Finset.sum_sub_distrib]
  simpa only [Pi.sub_apply, mul_sub] using h1

theorem isClosed_familyPolytope (𝓑 : Set (Set α)) : IsClosed (familyPolytope 𝓑) :=
  (isPolytope_familyPolytope 𝓑).isCompact.isClosed

/-- A point outside of the polytope of a family is separated from it by a weight vector. -/
theorem exists_weight_of_notMem {x : α → ℝ} (hx : x ∉ familyPolytope 𝓑) :
    ∃ w : α → ℝ, ∀ B ∈ 𝓑, setWeight w B < ∑ a, w a * x a := by
  classical
  obtain ⟨l, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (isClosed_familyPolytope 𝓑) hx
  have hl : ∀ y, l y = weightFunctional (fun a => l (Pi.single a 1)) y := fun y => by
    rw [weightFunctional_apply]
    conv_lhs => rw [← Finset.univ_sum_single y, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  refine ⟨fun a => l (Pi.single a 1), fun B hB => ?_⟩
  rw [← weightFunctional_apply, ← weightFunctional_setVec, ← hl, ← hl]
  exact (h1 _ (setVec_mem_familyPolytope hB)).trans h2

/-- **The theorem of Edmonds on the matroid polytope**: the matroid polytope is the set of the
nonnegative vectors `x` with coordinate sum `r(M)` such that the sum of the coordinates in every set
`S` is at most the rank of `S`. -/
theorem matroidPolytope_eq (M : Matroid α) :
    matroidPolytope M = {x | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = (M.eRank.toNat : ℝ) ∧
      ∀ S, setWeight x S ≤ (M.eRk S).toNat} := by
  have hcard : ∀ B ∈ {B | M.IsBase B}, B.ncard = M.eRank.toNat := fun B hB => by
    rw [← (show M.IsBase B from hB).encard_eq_eRank]
    rfl
  refine Subset.antisymm (fun x hx => ⟨(familyPolytope_subset_Icc _ hx).1,
    sum_eq_of_mem_familyPolytope hcard hx, fun S => ?_⟩) ?_
  · rw [setWeight_eq_weightFunctional]
    refine weightFunctional_le (fun B hB => ?_) hx
    rw [setWeight_setVec]
    exact Nat.cast_le.2 (ncard_inter_le_toNat_eRk hB.indep S)
  · rintro x ⟨-, h1, h2⟩
    by_contra hx
    obtain ⟨w, hw⟩ := exists_weight_of_notMem hx
    let c := ∑ a, |w a|
    obtain ⟨B, hB⟩ := exists_isMaxWeightBase M fun a => w a + c
    have h3 := hB.sum_mul_le (fun a => by
      have := Finset.single_le_sum (f := fun a => |w a|) (fun b _ => abs_nonneg (w b))
        (Finset.mem_univ a)
      linarith [neg_abs_le (w a)]) h2
    have h4 : setWeight (fun a => w a + c) B = setWeight w B + c * M.eRank.toNat := by
      rw [← hcard B hB.isBase, ← sum_indicator_one, setWeight, setWeight, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ B <;> simp [ha]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h4] at h3
    linarith [hw B hB.isBase]

/-- **The inequalities of the flats suffice** in the theorem of Edmonds. -/
theorem matroidPolytope_eq_of_isFlat (hE : M.E = univ) :
    matroidPolytope M = {x | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = (M.eRank.toNat : ℝ) ∧
      ∀ F, M.IsFlat F → setWeight x F ≤ (M.eRk F).toNat} := by
  rw [matroidPolytope_eq]
  refine Subset.antisymm (fun x hx => ⟨hx.1, hx.2.1, fun F _ => hx.2.2 F⟩) fun x hx =>
    ⟨hx.1, hx.2.1, fun S => ?_⟩
  have h1 := hx.2.2 _ (M.isFlat_closure S)
  rw [M.eRk_closure_eq] at h1
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) h1
  exact indicator_le_indicator_of_subset (M.subset_closure S (hE ▸ subset_univ S)) hx.1 a

/-- **The theorem of Edmonds on the polytope of the independent sets**: it is the set of the
nonnegative vectors such that the sum of the coordinates in every set `S` is at most the rank of
`S`. -/
theorem familyPolytope_indep_eq (M : Matroid α) :
    familyPolytope {I | M.Indep I} =
      {x | (∀ a, 0 ≤ x a) ∧ ∀ S, setWeight x S ≤ (M.eRk S).toNat} := by
  refine Subset.antisymm (fun x hx => ⟨(familyPolytope_subset_Icc _ hx).1, fun S => ?_⟩) ?_
  · rw [setWeight_eq_weightFunctional]
    refine weightFunctional_le (fun I hI => ?_) hx
    rw [setWeight_setVec]
    exact Nat.cast_le.2 (ncard_inter_le_toNat_eRk hI S)
  · rintro x ⟨h1, h2⟩
    by_contra hx
    obtain ⟨w, hw⟩ := exists_weight_of_notMem hx
    obtain ⟨B, hB⟩ := exists_isMaxWeightBase M fun a => max (w a) 0
    have h3 := hB.sum_mul_le (fun a => le_max_right _ _) h2
    have h4 : setWeight (fun a => max (w a) 0) B = setWeight w (B ∩ {a | 0 < w a}) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ B
      · by_cases ha' : 0 < w a
        · rw [indicator_of_mem ha, indicator_of_mem (show a ∈ B ∩ {a | 0 < w a} from ⟨ha, ha'⟩),
            max_eq_left ha'.le]
        · rw [indicator_of_mem ha, indicator_of_notMem fun h : a ∈ B ∩ {a | 0 < w a} => ha' h.2,
            max_eq_right (not_lt.1 ha')]
      · rw [indicator_of_notMem ha, indicator_of_notMem fun h : a ∈ B ∩ {a | 0 < w a} => ha h.1]
    have h5 : ∑ a, w a * x a ≤ ∑ a, max (w a) 0 * x a :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (h1 a)
    linarith [hw _ (hB.isBase.indep.subset (inter_subset_left (t := {a | 0 < w a})))]

end Edmonds

end TopComb.MatroidGeometry
