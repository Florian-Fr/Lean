module

public import TopComb.Unknot.ExpansionTools

@[expose] public section

/-!
# Staircase refinement of a prism collapse

A prism `{(x, t) | x ∈ Δᵏ, a x ≤ t ≤ b x}` is the union of the `k + 1` simplices of its staircase
triangulation, `σⱼ = {U_{j+1} ≤ t ≤ U_j}`, where `U_j` is the affine function equal to `a` at the
vertices `eᵢ`, `i < j`, and to `b` at the others. So `U_0 = b`, `U_{k+1} = a` on the simplex, and
`U_j - U_{j+1} = (b - a)(e_j) · x_j` vanishes on the facet `x_j = 0`.

Collapsing `σ_0, σ_1, …, σ_k` in turn from the top is a chain of prism collapses with the same
affine map `φ`, each with a **degenerate facet** (`a = b` there): the simplex-type collapses that
the corner absorption model covers (`TopComb.AbsorbModelCornerStmt`).

## Main results

* `TopComb.stairU`: the staircase heights `U_j`.
* `TopComb.stairPrism_succ_union`: `T_j = T_{j+1} ∪ σ_j`, where `T_j = prism a U_j`.
* `TopComb.stair_inter_eq`: `σ_j ∩ (T_{j+1} ∪ prismKept a b) = prismKept U_{j+1} U_j`.
* `TopComb.isCompactPolyhedron_prism`.
-/

noncomputable section

open Set Finset

namespace TopComb

variable {k : ℕ}

/-- The vertex `eᵢ` of the model simplex. -/
abbrev simplexVertex (i : Fin (k + 1)) : Fin (k + 1) → ℝ := Pi.single i 1

/-- The staircase height `U_j`: equal to `a` at the vertices `eᵢ` with `i < j`, and to `b` at the
others (a linear function on `ℝ^(k+1)`, affine on the simplex). -/
def stairU (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) (j : ℕ) : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ :=
  (∑ i : Fin (k + 1), (if (i : ℕ) < j then a (simplexVertex i) else b (simplexVertex i)) •
    (LinearMap.proj i : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ)).toAffineMap

theorem stairU_apply (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) (j : ℕ) (x : Fin (k + 1) → ℝ) :
    stairU a b j x = ∑ i : Fin (k + 1),
      (if (i : ℕ) < j then a (simplexVertex i) else b (simplexVertex i)) * x i := by
  simp only [stairU, LinearMap.coe_toAffineMap]
  rw [LinearMap.sum_apply]
  rfl

/-- An affine function on the simplex is the combination of its vertex values. -/
theorem affine_eq_sum_vertex (f : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) {x : Fin (k + 1) → ℝ}
    (hx : ∑ i, x i = 1) : f x = ∑ i : Fin (k + 1), f (simplexVertex i) * x i := by
  have hxe : x = ∑ i, x i • simplexVertex i := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have key := TopComb.RegNbhd.affine_sum_smul
    (⟨f, f.continuous_of_finiteDimensional⟩ : (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ) Finset.univ x
    (fun i => simplexVertex i) hx
  rw [← hxe] at key
  change f x = _ at key
  rw [key]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]; rfl

variable {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ}

theorem simplexVertex_mem (i : Fin (k + 1)) : simplexVertex i ∈ modelSimplex k :=
  ⟨fun j => by by_cases h : j = i <;> simp [h], by simp⟩

/-- `U_j - a` in vertex coordinates. -/
theorem stairU_sub_left (j : ℕ) {x : Fin (k + 1) → ℝ} (hx : ∑ i, x i = 1) :
    stairU a b j x - a x = ∑ i : Fin (k + 1),
      (if (i : ℕ) < j then 0 else b (simplexVertex i) - a (simplexVertex i)) * x i := by
  rw [stairU_apply, affine_eq_sum_vertex a hx, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

/-- `b - U_j` in vertex coordinates. -/
theorem stairU_sub_right (j : ℕ) {x : Fin (k + 1) → ℝ} (hx : ∑ i, x i = 1) :
    b x - stairU a b j x = ∑ i : Fin (k + 1),
      (if (i : ℕ) < j then b (simplexVertex i) - a (simplexVertex i) else 0) * x i := by
  rw [stairU_apply, affine_eq_sum_vertex b hx, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

/-- `U_j - U_{j+1} = (b - a)(e_j) x_j`. -/
theorem stairU_sub_succ (j : Fin (k + 1)) (x : Fin (k + 1) → ℝ) :
    stairU a b j x - stairU a b (j + 1) x =
      (b (simplexVertex j) - a (simplexVertex j)) * x j := by
  rw [stairU_apply, stairU_apply, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp only [lt_self_iff_false, ite_false, Nat.lt_succ_self, ite_true]; ring
  · intro i _ hij
    have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    by_cases h1 : (i : ℕ) < j
    · rw [ite_eq_left h1, ite_eq_left (by omega)]; ring
    · rw [ite_eq_right h1, ite_eq_right (by omega)]; ring
  · simp

section Heights

variable (hab : ∀ x ∈ modelSimplex k, a x ≤ b x)
include hab

theorem vertex_le (i : Fin (k + 1)) : 0 ≤ b (simplexVertex i) - a (simplexVertex i) :=
  sub_nonneg.2 (hab _ (simplexVertex_mem i))

theorem le_stairU (j : ℕ) {x : Fin (k + 1) → ℝ} (hx : x ∈ modelSimplex k) :
    a x ≤ stairU a b j x := by
  have := stairU_sub_left (a := a) (b := b) j hx.2
  have h0 : 0 ≤ ∑ i : Fin (k + 1),
      (if (i : ℕ) < j then 0 else b (simplexVertex i) - a (simplexVertex i)) * x i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by split_ifs; exacts [le_rfl, vertex_le hab i])
      (hx.1 i)
  linarith

theorem stairU_le (j : ℕ) {x : Fin (k + 1) → ℝ} (hx : x ∈ modelSimplex k) :
    stairU a b j x ≤ b x := by
  have := stairU_sub_right (a := a) (b := b) j hx.2
  have h0 : 0 ≤ ∑ i : Fin (k + 1),
      (if (i : ℕ) < j then b (simplexVertex i) - a (simplexVertex i) else 0) * x i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by split_ifs; exacts [vertex_le hab i, le_rfl])
      (hx.1 i)
  linarith

theorem stairU_succ_le (j : ℕ) {x : Fin (k + 1) → ℝ} (hx : x ∈ modelSimplex k) :
    stairU a b (j + 1) x ≤ stairU a b j x := by
  rw [stairU_apply, stairU_apply]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hx.1 i)
  by_cases h1 : (i : ℕ) < j
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : (i : ℕ) < j + 1
    · rw [ite_eq_left h2]; linarith [vertex_le hab i]
    · rw [ite_eq_right h2]

omit hab in
theorem stairU_zero {x : Fin (k + 1) → ℝ} (hx : ∑ i, x i = 1) : stairU a b 0 x = b x := by
  rw [stairU_apply, affine_eq_sum_vertex b hx]
  simp

omit hab in
theorem stairU_last {x : Fin (k + 1) → ℝ} (hx : ∑ i, x i = 1) :
    stairU a b (k + 1) x = a x := by
  rw [stairU_apply, affine_eq_sum_vertex a hx]
  exact Finset.sum_congr rfl fun i _ => by rw [ite_eq_left i.2]

end Heights

theorem stairPrism_zero : prism a (stairU a b 0) = prism a b := by
  ext p
  simp only [mem_prism]
  constructor <;> rintro ⟨hx, h1, h2⟩ <;> refine ⟨hx, h1, ?_⟩
  · rwa [← stairU_zero hx.2]
  · rwa [stairU_zero hx.2]

theorem stairPrism_last_subset (hab : ∀ x ∈ modelSimplex k, a x ≤ b x) :
    prism a (stairU a b (k + 1)) ⊆ prismKept a b := by
  rintro p ⟨hx, h1, h2⟩
  rw [stairU_last hx.2] at h2
  exact ⟨⟨hx, h1, h2.trans (hab _ hx)⟩, Or.inl (le_antisymm h2 h1)⟩

/-- The model prism is a compact polyhedron (a cell). -/
theorem isCompactPolyhedron_prism (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) :
    IsCompactPolyhedron (prism a b) := by
  let fst : ((Fin (k + 1) → ℝ) × ℝ) →ᴬ[ℝ] (Fin (k + 1) → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ ℝ).toContinuousAffineMap
  let snd : ((Fin (k + 1) → ℝ) × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.snd ℝ _ ℝ).toContinuousAffineMap
  let ac : (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ := ⟨a, a.continuous_of_finiteDimensional⟩
  let bc : (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ := ⟨b, b.continuous_of_finiteDimensional⟩
  let sm : ((Fin (k + 1) → ℝ) × ℝ) →ᴬ[ℝ] ℝ :=
    ((∑ i, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)).toContinuousAffineMap
  let one : ((Fin (k + 1) → ℝ) × ℝ) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ _ 1
  let xi : Fin (k + 1) → ((Fin (k + 1) → ℝ) × ℝ) →ᴬ[ℝ] ℝ := fun i =>
    -((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)).toContinuousAffineMap
  have hsm : ∀ p : (Fin (k + 1) → ℝ) × ℝ, sm p = ∑ i, p.1 i := fun p => by simp [sm]
  have heq : prism a b = {p | ∀ i, xi i p ≤ 0} ∩ {p | (sm - one) p ≤ 0} ∩
      {p | (one - sm) p ≤ 0} ∩ {p | (ac.comp fst - snd) p ≤ 0} ∩
      {p | (snd - bc.comp fst) p ≤ 0} := by
    ext p
    simp only [mem_prism, modelSimplex, mem_inter_iff, mem_ofPred_eq, xi,
      ContinuousAffineMap.neg_apply, ContinuousAffineMap.sub_apply, hsm, one, ac, bc, fst, snd,
      ContinuousAffineMap.coe_const, Function.const_apply, ContinuousAffineMap.comp_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, sub_nonpos, neg_nonpos]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨⟨h1, h2.le⟩, h2.ge⟩, h3⟩, h4⟩
    · rintro ⟨⟨⟨⟨h1, h2⟩, h2'⟩, h3⟩, h4⟩
      exact ⟨⟨h1, le_antisymm h2 h2'⟩, h3, h4⟩
  refine IsConvexCell.isCompactPolyhedron ⟨?_, isCompact_prism a b⟩
  rw [heq]
  exact ((((TauCeti.isConvexPolyhedron_setOf_forall xi).inter
    (TauCeti.isConvexPolyhedron_setOf_le _)).inter (TauCeti.isConvexPolyhedron_setOf_le _)).inter
    (TauCeti.isConvexPolyhedron_setOf_le _)).inter (TauCeti.isConvexPolyhedron_setOf_le _)

section Sets

variable (hab : ∀ x ∈ modelSimplex k, a x ≤ b x)
include hab

theorem stairPrism_subset (j : ℕ) : prism a (stairU a b j) ⊆ prism a b :=
  fun _ ⟨hx, h1, h2⟩ => ⟨hx, h1, h2.trans (stairU_le hab j hx)⟩

theorem stairCell_subset (j : ℕ) :
    prism (stairU a b (j + 1)) (stairU a b j) ⊆ prism a (stairU a b j) :=
  fun _ ⟨hx, h1, h2⟩ => ⟨hx, (le_stairU hab (j + 1) hx).trans h1, h2⟩

/-- `T_j = T_{j+1} ∪ σ_j`. -/
theorem stairPrism_succ_union (j : ℕ) :
    prism a (stairU a b j) =
      prism a (stairU a b (j + 1)) ∪ prism (stairU a b (j + 1)) (stairU a b j) := by
  ext p
  constructor
  · rintro ⟨hx, h1, h2⟩
    by_cases h : p.2 ≤ stairU a b (j + 1) p.1
    · exact Or.inl ⟨hx, h1, h⟩
    · exact Or.inr ⟨hx, (not_le.1 h).le, h2⟩
  · rintro (⟨hx, h1, h2⟩ | h)
    · exact ⟨hx, h1, h2.trans (stairU_succ_le hab j hx)⟩
    · exact stairCell_subset hab j h

/-- `σ_j ∩ (T_{j+1} ∪ prismKept a b) = prismKept U_{j+1} U_j`. -/
theorem stair_inter_eq (j : ℕ) :
    prism (stairU a b (j + 1)) (stairU a b j) ∩
        (prism a (stairU a b (j + 1)) ∪ prismKept a b) =
      prismKept (stairU a b (j + 1)) (stairU a b j) := by
  ext p
  constructor
  · rintro ⟨hp, h | ⟨-, h | h⟩⟩
    · exact ⟨hp, Or.inl (le_antisymm h.2.2 hp.2.1)⟩
    · refine ⟨hp, Or.inl ?_⟩
      have := le_stairU hab (j + 1) hp.1
      exact le_antisymm (by linarith [hp.2.1]) hp.2.1
    · exact ⟨hp, Or.inr h⟩
  · rintro ⟨hp, h | h⟩
    · exact ⟨hp, Or.inl ⟨hp.1, (le_stairU hab (j + 1) hp.1).trans hp.2.1, h.le⟩⟩
    · exact ⟨hp, Or.inr ⟨stairPrism_subset hab j (stairCell_subset hab j hp), Or.inr h⟩⟩

/-- A staircase cell is an admissible prism with the degenerate facet `j`, if `a < b` at the
vertex `e_j`. -/
theorem stair_admissible (j : Fin (k + 1))
    (hj : a (simplexVertex j) < b (simplexVertex j)) :
    PrismAdmissible (stairU a b (j + 1)) (stairU a b j) ∧
      ∀ x ∈ modelSimplex k, x j = 0 → stairU a b (j + 1) x = stairU a b j x := by
  refine ⟨⟨fun x hx => stairU_succ_le hab j hx, fun x _ hpos => ?_⟩, fun x _ h0 => ?_⟩
  · have := stairU_sub_succ (a := a) (b := b) j x
    have : 0 < (b (simplexVertex j) - a (simplexVertex j)) * x j :=
      mul_pos (sub_pos.2 hj) (hpos j)
    linarith
  · have := stairU_sub_succ (a := a) (b := b) j x
    rw [h0, mul_zero] at this
    linarith

/-- If `a = b` at the vertex `e_j`, the staircase cell is flat: it lies in `T_{j+1}`. -/
theorem stairCell_subset_of_eq (j : Fin (k + 1))
    (hj : ¬ a (simplexVertex j) < b (simplexVertex j)) :
    prism (stairU a b (j + 1)) (stairU a b j) ⊆ prism a (stairU a b (j + 1)) := by
  rintro p ⟨hx, h1, h2⟩
  have := stairU_sub_succ (a := a) (b := b) j p.1
  have h0 : b (simplexVertex j) - a (simplexVertex j) = 0 :=
    le_antisymm (by linarith) (vertex_le hab j)
  rw [h0, zero_mul] at this
  exact ⟨hx, (le_stairU hab (j + 1) hx).trans h1, by linarith⟩

end Sets

end TopComb
