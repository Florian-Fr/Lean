module

public import TopComb.Polytopes.Joins

/-!
# Joins of a finite family of convex sets

Let `F i`, `i ∈ ι`, be convex sets in a real vector space `E`. Their join is modelled in the space
`JoinSpace ι E = (ℝ × E)^ι`: the copy of a point `x` in the slot `i` is the vector `joinIncl i x`
with the entry `(1, x)` in the slot `i` and zero elsewhere, and `joinHull F` is the convex hull of
the copies of the sets `F i` in their slots. A point `t₁ x₁ ⊕ ⋯ ⊕ t_r x_r` of the join is the vector
`joinPoint t x` with the entries `(t i, t i • x i)`.

* `TopComb.PolytopeTverberg.mem_joinHull_iff`: a vector `z` lies in the join if and only if the
  numbers `t i = (z i).1` are nonnegative with sum `1` and the vector part of the slot `i` lies in
  `t i • F i`; in particular `t i = 0` if `F i` is empty.
* `TopComb.PolytopeTverberg.isFace_joinHull_iff`: **the faces of the join are the joins of faces**.
  The faces are determined by the join (`joinHull_injective`), and `joinHull_inter` describes
  intersections.
* `TopComb.PolytopeTverberg.joinProj`: the map `t₁ x₁ ⊕ ⋯ ⊕ t_r x_r ↦ t₁ x₁ + ⋯ + t_r x_r`, and
  `joinProj_image_joinHull`: the image of the join of the sets `F i` is the convex hull of their
  union.

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483, Section 2.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.PolytopeTverberg

variable {ι E : Type*} [Fintype ι]

/-- **The space of the join**: vectors with an entry `(t, v) ∈ ℝ × E` for every slot. -/
abbrev JoinSpace (ι E : Type*) : Type _ := ι → ℝ × E

section Module

variable [AddCommGroup E] [Module ℝ E]

/-- **The point `t₁ x₁ ⊕ ⋯ ⊕ t_r x_r` of the join.** -/
def joinPoint (t : ι → ℝ) (x : ι → E) : JoinSpace ι E := fun i => (t i, t i • x i)

omit [Fintype ι] in
@[simp] theorem joinPoint_apply (t : ι → ℝ) (x : ι → E) (i : ι) :
    joinPoint t x i = (t i, t i • x i) := rfl

variable (ι E) in
/-- **The projection of the join**, `t₁ x₁ ⊕ ⋯ ⊕ t_r x_r ↦ t₁ x₁ + ⋯ + t_r x_r`. -/
def joinProj : JoinSpace ι E →ₗ[ℝ] E := ∑ i, LinearMap.snd ℝ ℝ E ∘ₗ LinearMap.proj i

@[simp] theorem joinProj_apply (z : JoinSpace ι E) : joinProj ι E z = ∑ i, (z i).2 := by
  simp [joinProj]

variable [DecidableEq ι]

omit [Fintype ι] in
/-- **The copy of `E` in the slot `i`**, `x ↦ (0, …, (1, x), …, 0)`. -/
def joinIncl (i : ι) : E →ᵃ[ℝ] JoinSpace ι E :=
  (LinearMap.single ℝ (fun _ : ι => ℝ × E) i ∘ₗ LinearMap.inr ℝ ℝ E).toAffineMap +
    AffineMap.const ℝ E (Pi.single i ((1 : ℝ), (0 : E)) : JoinSpace ι E)

omit [Fintype ι] in
theorem joinIncl_apply (i : ι) (x : E) : joinIncl i x = Pi.single i ((1 : ℝ), x) := by
  change (Pi.single i ((0 : ℝ), x) + Pi.single i ((1 : ℝ), (0 : E)) : JoinSpace ι E) = _
  rw [← Pi.single_add]
  simp

omit [Fintype ι] in
@[simp] theorem joinIncl_apply_same (i : ι) (x : E) : joinIncl i x i = ((1 : ℝ), x) := by
  simp [joinIncl_apply]

omit [Fintype ι] in
theorem joinIncl_apply_of_ne {i j : ι} (h : j ≠ i) (x : E) : joinIncl i x j = 0 := by
  simp [joinIncl_apply, h]

omit [Fintype ι] in
theorem joinIncl_injective (i : ι) : Function.Injective (joinIncl (E := E) i) := fun x y h => by
  simpa using congrFun h i

/-- A point of the join is a combination of copies of points. -/
theorem joinPoint_eq_sum (t : ι → ℝ) (x : ι → E) :
    joinPoint t x = ∑ i, t i • joinIncl i (x i) := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [joinIncl_apply_of_ne hij.symm]
  · simp

theorem joinProj_joinIncl (i : ι) (x : E) : joinProj ι E (joinIncl i x) = x := by
  rw [joinProj_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [joinIncl_apply_of_ne hji]
  · simp

/-- **The join `F₁ * ⋯ * F_r`** of a finite family of sets: the convex hull of the copies of the
sets in their slots. -/
def joinHull (F : ι → Set E) : Set (JoinSpace ι E) := convexHull ℝ (⋃ i, joinIncl i '' F i)

omit [Fintype ι] in
theorem convex_joinHull (F : ι → Set E) : Convex ℝ (joinHull F) := convex_convexHull ℝ _

omit [Fintype ι] in
theorem joinIncl_mem_joinHull {F : ι → Set E} {i : ι} {x : E} (hx : x ∈ F i) :
    joinIncl i x ∈ joinHull F :=
  subset_convexHull ℝ _ (mem_iUnion.2 ⟨i, x, hx, rfl⟩)

omit [Fintype ι] in
theorem joinHull_mono {F G : ι → Set E} (h : ∀ i, F i ⊆ G i) : joinHull F ⊆ joinHull G :=
  convexHull_mono (iUnion_mono fun i => image_mono (h i))

/-- The points `t₁ x₁ ⊕ ⋯ ⊕ t_r x_r` with `x i ∈ F i` whenever `t i ≠ 0` lie in the join. -/
theorem joinPoint_mem_joinHull {F : ι → Set E} {t : ι → ℝ} {x : ι → E} (ht : ∀ i, 0 ≤ t i)
    (hsum : ∑ i, t i = 1) (hx : ∀ i, t i ≠ 0 → x i ∈ F i) : joinPoint t x ∈ joinHull F := by
  classical
  rw [joinPoint_eq_sum, ← Finset.sum_filter_of_ne (p := fun i => t i ≠ 0)
    fun i _ h h0 => h (by rw [h0, zero_smul])]
  refine (convex_joinHull F).sum_mem (fun i _ => ht i) ?_
    fun i hi => joinIncl_mem_joinHull (hx i (Finset.mem_filter.1 hi).2)
  rw [Finset.sum_filter_of_ne fun i _ h => h, hsum]

/-- **The points of the join** of convex sets: `z = t₁ x₁ ⊕ ⋯ ⊕ t_r x_r` with nonnegative `t i` of
sum `1` and `x i ∈ F i` whenever `t i ≠ 0`. Here `t i` is the first entry of the slot `i`, the
second entry is `0` if `t i = 0`, and otherwise `x i` is the second entry divided by `t i`. -/
theorem mem_joinHull_iff {F : ι → Set E} (hF : ∀ i, Convex ℝ (F i)) {z : JoinSpace ι E} :
    z ∈ joinHull F ↔ ∑ i, (z i).1 = 1 ∧ ∀ i, 0 ≤ (z i).1 ∧ ((z i).1 = 0 → (z i).2 = 0) ∧
      ((z i).1 ≠ 0 → (z i).1⁻¹ • (z i).2 ∈ F i) := by
  constructor
  · intro hz
    refine convexHull_min (t := {z : JoinSpace ι E | ∑ i, (z i).1 = 1 ∧ ∀ i, 0 ≤ (z i).1 ∧
      ((z i).1 = 0 → (z i).2 = 0) ∧ ((z i).1 ≠ 0 → (z i).1⁻¹ • (z i).2 ∈ F i)}) ?_ ?_ hz
    · refine iUnion_subset fun i => ?_
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, fun j => ?_⟩
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [joinIncl_apply_of_ne hji]
        · simp
      · by_cases hji : j = i
        · subst hji
          simp [hx]
        · simp [joinIncl_apply_of_ne hji]
    · rintro y ⟨hy, hy'⟩ w ⟨hw, hw'⟩ a b ha hb hab
      refine ⟨?_, fun i => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, hy, hw, mul_one, hab]
      · obtain ⟨h1, h2, h3⟩ := hy' i
        obtain ⟨h4, h5, h6⟩ := hw' i
        simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
          Prod.snd_add, Prod.smul_snd]
        have h7 := mul_nonneg ha h1
        have h8 := mul_nonneg hb h4
        have key1 : a * (y i).1 = 0 → a • (y i).2 = 0 := fun h => by
          rcases mul_eq_zero.1 h with h | h
          · rw [h, zero_smul]
          · rw [h2 h, smul_zero]
        have key2 : b * (w i).1 = 0 → b • (w i).2 = 0 := fun h => by
          rcases mul_eq_zero.1 h with h | h
          · rw [h, zero_smul]
          · rw [h5 h, smul_zero]
        have key3 : a * (y i).1 ≠ 0 → (a * (y i).1)⁻¹ • a • (y i).2 ∈ F i := fun h => by
          rw [smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ (left_ne_zero_of_mul h), one_mul]
          exact h3 (right_ne_zero_of_mul h)
        have key4 : b * (w i).1 ≠ 0 → (b * (w i).1)⁻¹ • b • (w i).2 ∈ F i := fun h => by
          rw [smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ (left_ne_zero_of_mul h), one_mul]
          exact h6 (right_ne_zero_of_mul h)
        refine ⟨add_nonneg h7 h8, fun h => ?_, fun h => ?_⟩
        · obtain ⟨h9, h10⟩ := (add_eq_zero_iff_of_nonneg h7 h8).1 h
          rw [key1 h9, key2 h10, add_zero]
        · by_cases h9 : a * (y i).1 = 0
          · rw [h9, key1 h9, zero_add, zero_add]
            exact key4 fun h10 => h (by rw [h9, h10, add_zero])
          by_cases h10 : b * (w i).1 = 0
          · rw [h10, key2 h10, add_zero, add_zero]
            exact key3 h9
          have h11 := hF i (key3 h9) (key4 h10)
            (div_nonneg h7 (add_nonneg h7 h8)) (div_nonneg h8 (add_nonneg h7 h8))
            (by rw [← add_div, div_self h])
          rwa [div_eq_inv_mul, div_eq_inv_mul, mul_smul _ (a * (y i).1),
            mul_smul _ (b * (w i).1), smul_inv_smul₀ h9, smul_inv_smul₀ h10, ← smul_add] at h11
  · rintro ⟨h1, h2⟩
    have h3 : z = joinPoint (fun i => (z i).1) fun i => (z i).1⁻¹ • (z i).2 := by
      funext i
      refine Prod.ext rfl ?_
      rw [joinPoint_apply]
      by_cases h0 : (z i).1 = 0
      · rw [(h2 i).2.1 h0, h0, zero_smul]
      · rw [smul_inv_smul₀ h0]
    rw [h3]
    exact joinPoint_mem_joinHull (fun i => (h2 i).1) h1 fun i hi => (h2 i).2.2 hi

/-- The points of the join of convex sets, in the form `t₁ x₁ ⊕ ⋯ ⊕ t_r x_r`. -/
theorem mem_joinHull_iff_exists {F : ι → Set E} (hF : ∀ i, Convex ℝ (F i)) {z : JoinSpace ι E} :
    z ∈ joinHull F ↔ ∃ (t : ι → ℝ) (x : ι → E), (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧
      (∀ i, t i ≠ 0 → x i ∈ F i) ∧ z = joinPoint t x := by
  constructor
  · intro hz
    obtain ⟨h1, h2⟩ := (mem_joinHull_iff hF).1 hz
    refine ⟨fun i => (z i).1, fun i => (z i).1⁻¹ • (z i).2, fun i => (h2 i).1, h1,
      fun i hi => (h2 i).2.2 hi, funext fun i => Prod.ext rfl ?_⟩
    rw [joinPoint_apply]
    by_cases h0 : (z i).1 = 0
    · rw [(h2 i).2.1 h0, h0, zero_smul]
    · rw [smul_inv_smul₀ h0]
  · rintro ⟨t, x, ht, hs, hx, rfl⟩
    exact joinPoint_mem_joinHull ht hs hx

/-- The join determines the sets. -/
theorem joinIncl_mem_joinHull_iff {F : ι → Set E} (hF : ∀ i, Convex ℝ (F i)) {i : ι} {x : E} :
    joinIncl i x ∈ joinHull F ↔ x ∈ F i := by
  refine ⟨fun h => ?_, joinIncl_mem_joinHull⟩
  simpa using (((mem_joinHull_iff hF).1 h).2 i).2.2 (by simp)

theorem joinHull_subset_joinHull_iff {F G : ι → Set E} (hG : ∀ i, Convex ℝ (G i)) :
    joinHull F ⊆ joinHull G ↔ ∀ i, F i ⊆ G i :=
  ⟨fun h _ _ hx => (joinIncl_mem_joinHull_iff hG).1 (h (joinIncl_mem_joinHull hx)), joinHull_mono⟩

/-- **The join of convex sets determines the sets.** -/
theorem joinHull_injective {F G : ι → Set E} (hF : ∀ i, Convex ℝ (F i))
    (hG : ∀ i, Convex ℝ (G i)) (h : joinHull F = joinHull G) : F = G :=
  funext fun i => ((joinHull_subset_joinHull_iff hG).1 h.subset i).antisymm
    ((joinHull_subset_joinHull_iff hF).1 h.superset i)

/-- **The intersection of two joins** of convex sets is the join of the intersections. -/
theorem joinHull_inter {F G : ι → Set E} (hF : ∀ i, Convex ℝ (F i)) (hG : ∀ i, Convex ℝ (G i)) :
    joinHull F ∩ joinHull G = joinHull fun i => F i ∩ G i := by
  ext z
  rw [mem_inter_iff, mem_joinHull_iff hF, mem_joinHull_iff hG,
    mem_joinHull_iff fun i => (hF i).inter (hG i)]
  constructor
  · rintro ⟨⟨h1, h2⟩, -, h3⟩
    exact ⟨h1, fun i => ⟨(h2 i).1, (h2 i).2.1, fun h => ⟨(h2 i).2.2 h, (h3 i).2.2 h⟩⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun i => ⟨(h2 i).1, (h2 i).2.1, fun h => ((h2 i).2.2 h).1⟩⟩,
      h1, fun i => ⟨(h2 i).1, (h2 i).2.1, fun h => ((h2 i).2.2 h).2⟩⟩

omit [Fintype ι] in
@[simp] theorem joinHull_eq_empty_iff {F : ι → Set E} : joinHull F = ∅ ↔ ∀ i, F i = ∅ := by
  simp [joinHull]

omit [Fintype ι] in
theorem joinHull_nonempty_iff {F : ι → Set E} : (joinHull F).Nonempty ↔ ∃ i, (F i).Nonempty := by
  simp [nonempty_iff_ne_empty]

/-- **The projection of a join** is the convex hull of the union of the sets. -/
theorem joinProj_image_joinHull (F : ι → Set E) :
    joinProj ι E '' joinHull F = convexHull ℝ (⋃ i, F i) := by
  rw [joinHull, LinearMap.image_convexHull, image_iUnion]
  simp only [image_image, joinProj_joinIncl, image_id']

/-- The join of polytopes is a polytope. -/
theorem isPolytope_joinHull {F : ι → Set E} (hF : ∀ i, IsPolytope (F i)) :
    IsPolytope (joinHull F) := by
  classical
  choose S hS using hF
  refine ⟨Finset.univ.biUnion fun i => (S i).image (joinIncl i), ?_⟩
  refine Subset.antisymm (convexHull_mono fun z hz => ?_)
    (convexHull_min ?_ (convex_convexHull ℝ _))
  · simp only [Finset.coe_biUnion, Finset.coe_image, mem_iUnion] at hz
    obtain ⟨i, -, x, hx, rfl⟩ := hz
    exact mem_iUnion.2 ⟨i, x, hS i ▸ subset_convexHull ℝ _ hx, rfl⟩
  · refine iUnion_subset fun i => ?_
    rw [← hS i, AffineMap.image_convexHull]
    refine convexHull_mono ?_
    simp only [Finset.coe_biUnion, Finset.coe_image]
    exact subset_biUnion_of_mem (u := fun i => joinIncl i '' (S i : Set E)) (Finset.mem_univ i)

end Module

/-! ### The faces of a join -/

section Faces

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]

omit [Fintype ι] in
theorem continuous_joinIncl (i : ι) : Continuous (joinIncl (E := E) i) := by
  simp only [funext (joinIncl_apply (E := E) i)]
  exact (continuous_single i).comp (by fun_prop)

/-- The join of faces is a face of the join. -/
theorem isFace_joinHull {P F : ι → Set E} (h : ∀ i, IsFace (P i) (F i)) :
    IsFace (joinHull P) (joinHull F) := by
  choose l c hl hF using fun i => isFace_iff_exists_functional.1 (h i)
  let L : StrongDual ℝ (JoinSpace ι E) := ∑ i, ((l i).comp (ContinuousLinearMap.snd ℝ ℝ E) -
    c i • ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.proj i)
  have hL : ∀ i x, L (joinIncl i x) = l i x - c i := fun i x => by
    simp only [L, _root_.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [joinIncl_apply_of_ne hji]
    · simp
  have hle : ∀ z ∈ ⋃ i, joinIncl i '' P i, L z ≤ 0 := fun z hz => by
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hz
    rw [hL]
    exact sub_nonpos.2 (hl i x hx)
  refine isFace_iff_exists_functional.2 ⟨L, 0, convexHull_le_of_forall_le hle, ?_⟩
  rw [joinHull, joinHull, sep_convexHull_eq hle]
  congr 1
  ext z
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨i, x, hx, rfl⟩
    rw [hF i] at hx
    exact ⟨⟨i, x, hx.1, rfl⟩, by rw [hL, hx.2, sub_self]⟩
  · rintro ⟨⟨i, x, hx, rfl⟩, h0⟩
    rw [hL, sub_eq_zero] at h0
    exact ⟨i, x, by rw [hF i]; exact ⟨hx, h0⟩, rfl⟩

/-- **The faces of a join are the joins of faces** (Section 2 of arXiv:2609.12483 uses this for the
join of copies of a polytope). The empty set and the sets themselves count as faces. -/
theorem isFace_joinHull_iff {P : ι → Set E} {G : Set (JoinSpace ι E)} :
    IsFace (joinHull P) G ↔ ∃ F : ι → Set E, (∀ i, IsFace (P i) (F i)) ∧ G = joinHull F := by
  refine ⟨fun hG => ?_, fun ⟨F, hF, hG⟩ => hG ▸ isFace_joinHull hF⟩
  obtain ⟨l, c, hl, rfl⟩ := isFace_iff_exists_functional.1 hG
  have hsub := subset_convexHull ℝ (⋃ i, joinIncl i '' P i)
  refine ⟨fun i => {x ∈ P i | l (joinIncl i x) = c}, fun i => ?_, ?_⟩
  · have h1 := isFace_setOf_eq_zero (P := P i)
      ⟨l.toLinearMap.toAffineMap.comp (joinIncl i) - AffineMap.const ℝ E c,
        (l.continuous.comp (continuous_joinIncl i)).sub continuous_const⟩
      fun x hx => sub_nonpos.2 (hl _ (joinIncl_mem_joinHull hx))
    convert h1 using 1
    ext x
    exact and_congr_right fun _ => sub_eq_zero.symm
  · rw [joinHull, sep_convexHull_eq fun x hx => hl x (hsub hx), joinHull]
    congr 1
    ext z
    simp only [mem_iUnion, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨i, x, hx, rfl⟩, h0⟩
      exact ⟨i, x, ⟨hx, h0⟩, rfl⟩
    · rintro ⟨i, x, ⟨hx, h0⟩, rfl⟩
      exact ⟨⟨i, x, hx, rfl⟩, h0⟩

theorem isFace_joinHull_joinHull_iff {P F : ι → Set E} (hP : ∀ i, Convex ℝ (P i))
    (hF : ∀ i, Convex ℝ (F i)) :
    IsFace (joinHull P) (joinHull F) ↔ ∀ i, IsFace (P i) (F i) := by
  refine ⟨fun h => ?_, isFace_joinHull⟩
  obtain ⟨F', hF', he⟩ := isFace_joinHull_iff.1 h
  rwa [joinHull_injective hF (fun i => (hF' i).convex (hP i)) he]

/-- **The face lattice of the join is the product of the face lattices.** -/
def joinHullFaceOrderIso {P : ι → Set E} (hP : ∀ i, Convex ℝ (P i)) :
    (∀ i, FaceLattice (P i)) ≃o FaceLattice (joinHull P) where
  toFun F := ⟨joinHull fun i => (F i).1, isFace_joinHull fun i => (F i).2⟩
  invFun G := fun i => ⟨{x ∈ P i | joinIncl i x ∈ G.1}, by
    obtain ⟨F, hF, hG⟩ := isFace_joinHull_iff.1 G.2
    convert hF i using 1
    ext x
    rw [hG, mem_ofPred_eq, joinIncl_mem_joinHull_iff fun i => (hF i).convex (hP i)]
    exact and_iff_right_of_imp fun hx => (hF i).subset hx⟩
  left_inv F := funext fun i => Subtype.ext (by
    ext x
    change x ∈ P i ∧ joinIncl i x ∈ joinHull (fun i => (F i).1) ↔ x ∈ (F i).1
    rw [joinIncl_mem_joinHull_iff fun i => (F i).2.convex (hP i)]
    exact and_iff_right_of_imp fun hx => (F i).2.subset hx)
  right_inv G := Subtype.ext (by
    obtain ⟨F, hF, hG⟩ := isFace_joinHull_iff.1 G.2
    change joinHull (fun i => {x ∈ P i | joinIncl i x ∈ G.1}) = G.1
    rw [hG]
    congr 1
    funext i
    ext x
    rw [mem_ofPred_eq, joinIncl_mem_joinHull_iff fun i => (hF i).convex (hP i)]
    exact and_iff_right_of_imp fun hx => (hF i).subset hx)
  map_rel_iff' {F G} := joinHull_subset_joinHull_iff fun i => (G i).2.convex (hP i)

@[simp] theorem coe_joinHullFaceOrderIso {P : ι → Set E} (hP : ∀ i, Convex ℝ (P i))
    (F : ∀ i, FaceLattice (P i)) :
    (joinHullFaceOrderIso hP F).1 = joinHull fun i => (F i).1 := rfl

end Faces

end TopComb.PolytopeTverberg
