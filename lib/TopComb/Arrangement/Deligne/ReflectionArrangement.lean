module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import TopComb.Arrangement.Deligne.SimplicialArrangement

/-!
# Reflection arrangements are simplicial

Let `α i` be finitely many vectors in a real inner product space such that the reflection at the
hyperplane orthogonal to `α i` maps every `α j` to a multiple of some `α k`. Then the arrangement of
the hyperplanes orthogonal to the vectors `α i` is simplicial. This applies to the arrangement of
the hyperplanes of all reflections in a finite group of isometries, that is, to the arrangements of
the finite Coxeter groups.

For a region choose the signs of the normal vectors such that they have a positive inner product
with the points of the region. The normal vectors of a minimal set that generates all these vectors
with nonnegative coefficients have pairwise nonpositive inner products, since otherwise the
reflection of one of them would make another one superfluous. Vectors in an open half space with
pairwise nonpositive inner products are linearly independent.

## Main results

* `AffineArrangement.isSimplicial_of_reflection_closed`: the statement for families of vectors that
  are closed under reflections up to factors;
* `AffineArrangement.isSimplicial_reflectionGroup`: **the arrangement of the hyperplanes of the
  reflections in a group of isometries is simplicial if it is finite.**

## References

* N. Bourbaki, *Groupes et algèbres de Lie, Chapitres IV–VI*, Hermann, 1968, Chapter V.
* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace TopComb.AffineArrangement

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Vectors in an open half space with pairwise nonpositive inner products are linearly
independent.** The statement is given for the coefficients of a vanishing linear combination. -/
theorem eq_zero_of_sum_smul_eq_zero_of_inner_nonpos {s : Finset ι} {b : ι → V} {x : V}
    (hx : ∀ i ∈ s, 0 < ⟪b i, x⟫) (hb : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪b i, b j⟫ ≤ 0) {g : ι → ℝ}
    (hg : ∑ i ∈ s, g i • b i = 0) : ∀ i ∈ s, g i = 0 := by
  have h1 : ∑ i ∈ s, (g i)⁺ • b i = ∑ i ∈ s, (g i)⁻ • b i := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hg]
    exact Finset.sum_congr rfl fun i _ => by rw [← sub_smul, posPart_sub_negPart]
  have h2 : ∑ i ∈ s, (g i)⁺ • b i = 0 := by
    rw [← real_inner_self_nonpos]
    have h3 : ⟪∑ i ∈ s, (g i)⁺ • b i, ∑ i ∈ s, (g i)⁺ • b i⟫ =
        ∑ i ∈ s, ∑ j ∈ s, (g i)⁺ * (g j)⁻ * ⟪b i, b j⟫ := by
      refine (congrArg (fun v => ⟪∑ i ∈ s, (g i)⁺ • b i, v⟫) h1).trans ?_
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
    rw [h3]
    refine Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => ?_
    rcases eq_or_ne i j with rfl | hij
    · rcases le_total 0 (g i) with h4 | h4 <;> simp [h4]
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (posPart_nonneg _) (negPart_nonneg _))
        (hb i hi j hj hij)
  have key : ∀ f : ι → ℝ, (∀ i, 0 ≤ f i) → ∑ i ∈ s, f i • b i = 0 → ∀ i ∈ s, f i = 0 := by
    intro f hf h3 i hi
    have h4 := congrArg (fun v => ⟪v, x⟫) h3
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h4
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (hf j) (hx j hj).le] at h4
    exact (mul_eq_zero.1 (h4 i hi)).resolve_right (hx i hi).ne'
  intro i hi
  rw [← posPart_sub_negPart (g i), key _ (fun i => posPart_nonneg _) h2 i hi,
    key _ (fun i => negPart_nonneg _) (h1.symm.trans h2) i hi, sub_zero]

/-- A family of vectors `b i` with positive inner products with `x` that is closed under the
reflections up to factors has a subfamily that generates all `b i` with nonnegative coefficients
and has pairwise nonpositive inner products. -/
theorem exists_simple_system [Fintype ι] {b : ι → V} {x : V} (hx : ∀ i, 0 < ⟪b i, x⟫)
    (h : ∀ i j, ∃ k, ∃ c : ℝ, b j - (2 * ⟪b i, b j⟫ / ⟪b i, b i⟫) • b i = c • b k) :
    ∃ J : Finset ι, (∀ i ∈ J, ∀ j ∈ J, i ≠ j → ⟪b i, b j⟫ ≤ 0) ∧
      ∀ i, ∃ c : ι → ℝ, (∀ j, 0 ≤ c j) ∧ (∀ j ∉ J, c j = 0) ∧ b i = ∑ j, c j • b j := by
  classical
  let P : Finset ι → Prop := fun J =>
    ∀ i, ∃ c : ι → ℝ, (∀ j, 0 ≤ c j) ∧ (∀ j ∉ J, c j = 0) ∧ b i = ∑ j, c j • b j
  have hP : P Finset.univ := fun i => ⟨Pi.single i 1, fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h], by simp, by simp [Pi.single_apply]⟩
  obtain ⟨J, hJ, hmin⟩ := (Set.toFinite {J | P J}).exists_minimal ⟨_, hP⟩
  refine ⟨J, ?_, hJ⟩
  -- no element of `J` can be removed
  have key : ∀ j ∈ J, ∀ u : ℝ, 0 < u → ∀ c : ι → ℝ, (∀ k, 0 ≤ c k) → (∀ k ∉ J, c k = 0) → c j = 0 →
      u • b j ≠ ∑ k, c k • b k := by
    intro j hj u hu c hc hcJ hcj he
    refine (Finset.erase_ssubset hj).not_ge (hmin (y := J.erase j) (fun i => ?_)
      (Finset.erase_subset _ _))
    obtain ⟨d, hd, hdJ, hi⟩ := hJ i
    refine ⟨fun k => (if k = j then 0 else d k) + d j * u⁻¹ * c k, fun k => ?_, fun k hk => ?_, ?_⟩
    · have := hd k
      have := hd j
      have := hc k
      dsimp only
      split_ifs <;> positivity
    · by_cases h1 : k = j
      · subst h1
        simp [hcj]
      · have h2 : k ∉ J := fun h2 => hk (Finset.mem_erase.2 ⟨h1, h2⟩)
        simp [h1, hdJ k h2, hcJ k h2]
    · have h3 : b j = ∑ k, (u⁻¹ * c k) • b k := by
        simp only [mul_smul, ← Finset.smul_sum, ← he, inv_smul_smul₀ hu.ne']
      simp only [add_smul, Finset.sum_add_distrib, mul_assoc]
      simp only [mul_smul (d j), ← Finset.smul_sum, ← h3]
      rw [hi, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_comm]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ite_eq_left rfl, zero_smul, zero_add]
      exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
  have key' : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ u s : ℝ, 0 < s → ∀ e : ι → ℝ, (∀ k, 0 ≤ e k) →
      (∀ k ∉ J, e k = 0) → u • b j ≠ s • b i + ∑ k, e k • b k := by
    intro i hi j hj hij u s hs e he heJ h1
    have h2 : (u - e j) • b j = s • b i + ∑ k ∈ Finset.univ.erase j, e k • b k := by
      rw [sub_smul, h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      abel
    rcases le_or_gt (u - e j) 0 with h3 | h3
    · have h4 := congrArg (fun v => ⟪v, x⟫) h2
      simp only [inner_add_left, sum_inner, real_inner_smul_left] at h4
      have h5 := mul_nonpos_of_nonpos_of_nonneg h3 (hx j).le
      have h6 : 0 ≤ ∑ k ∈ Finset.univ.erase j, e k * ⟪b k, x⟫ :=
        Finset.sum_nonneg fun k _ => mul_nonneg (he k) (hx k).le
      have h7 := mul_pos hs (hx i)
      linarith
    · refine key j hj _ h3 (fun k => (if k = i then s else 0) + if k = j then 0 else e k)
        (fun k => ?_) (fun k hk => ?_) ?_ ?_
      · have := he k
        split_ifs <;> positivity
      · have h4 : k ≠ i := fun h => hk (h ▸ hi)
        simp [h4, heJ k hk]
      · simp [hij.symm]
      · rw [h2]
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl, zero_add]
        exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
  intro i hi j hj hij
  by_contra! hpos
  obtain ⟨k, c, hk⟩ := h i j
  have hii : 0 < ⟪b i, b i⟫ := real_inner_self_pos.2 fun h0 => by
    have := hx i
    rw [h0, inner_zero_left] at this
    exact lt_irrefl _ this
  set t := 2 * ⟪b i, b j⟫ / ⟪b i, b i⟫
  have ht : 0 < t := by positivity
  obtain ⟨d, hd, hdJ, hdk⟩ := hJ k
  rcases le_total 0 c with hc | hc
  · refine key' i hi j hj hij 1 t ht (fun m => c * d m) (fun m => mul_nonneg hc (hd m))
      (fun m hm => by simp [hdJ m hm]) ?_
    simp only [mul_smul, ← Finset.smul_sum, ← hdk, ← hk]
    simp
  · refine key' j hj i hi hij.symm t 1 one_pos (fun m => -c * d m)
      (fun m => mul_nonneg (neg_nonneg.2 hc) (hd m)) (fun m hm => by simp [hdJ m hm]) ?_
    have h1 : ∑ m, (-c * d m) • b m = -(c • b k) := by
      rw [hdk, Finset.smul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [neg_mul, neg_smul, mul_smul]
    rw [h1, ← hk]
    simp

/-- **Reflection arrangements are simplicial.** If the reflections at the hyperplanes orthogonal to
the finitely many vectors `α i` map every `α j` to a multiple of some `α k`, then the arrangement of
these hyperplanes is simplicial. -/
theorem isSimplicial_of_reflection_closed [Finite ι] {α : ι → V}
    (h : ∀ i j, ∃ k, ∃ c : ℝ, α j - (2 * ⟪α i, α j⟫ / ⟪α i, α i⟫) • α i = c • α k) :
    IsSimplicial fun i => innerₛₗ ℝ (α i) := by
  classical
  have := Fintype.ofFinite ι
  intro x hx
  replace hx : ∀ i, ⟪α i, x⟫ ≠ 0 := hx
  let s : ι → ℝ := fun i => SignType.sign ⟪α i, x⟫
  have hs : ∀ i, s i * s i = 1 := fun i => by
    rcases lt_or_gt_of_ne (hx i) with h1 | h1 <;> simp [s, h1]
  have hs0 : ∀ i, s i ≠ 0 := fun i h0 => by simpa [h0] using hs i
  let b : ι → V := fun i => s i • α i
  have hb : ∀ i, 0 < ⟪b i, x⟫ := fun i => by
    simp only [b, s, real_inner_smul_left]
    rcases lt_or_gt_of_ne (hx i) with h1 | h1 <;> simp [h1]
  obtain ⟨J, hJ, hgen⟩ := exists_simple_system hb fun i j => by
    obtain ⟨k, c, hk⟩ := h i j
    refine ⟨k, s j * c * s k, ?_⟩
    have h1 : (s j * c * s k) • b k = s j • (c • α k) := by
      simp only [b, smul_smul]
      rw [show s j * c * s k * s k = s j * c * (s k * s k) by ring, hs, mul_one]
    rw [h1, ← hk]
    simp only [b, real_inner_smul_left, real_inner_smul_right, smul_sub, smul_smul]
    congr 2
    rw [show s i * (s i * ⟪α i, α i⟫) = (s i * s i) * ⟪α i, α i⟫ by ring, hs, one_mul]
    rw [show 2 * (s j * (s i * ⟪α i, α j⟫)) / ⟪α i, α i⟫ * s i =
      (s i * s i) * (s j * (2 * ⟪α i, α j⟫ / ⟪α i, α i⟫)) by ring, hs, one_mul]
  refine ⟨J, ?_, fun y hy i => ?_⟩
  · rw [linearIndepOn_finset_iff]
    intro f hf i hi
    have h1 : ∑ i ∈ J, f i • α i = 0 := by
      refine ext_inner_right ℝ fun v => ?_
      have h2 := LinearMap.congr_fun hf v
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, innerₛₗ_apply_apply, smul_eq_mul,
        LinearMap.zero_apply] at h2
      simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using h2
    have h2 := eq_zero_of_sum_smul_eq_zero_of_inner_nonpos (fun i _ => hb i) hJ
      (g := fun i => f i * s i) (by
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_assoc, hs, mul_one]) i hi
    exact (mul_eq_zero.1 h2).resolve_right (hs0 i)
  · have hiff : ∀ i, SignType.sign ⟪α i, y⟫ = SignType.sign ⟪α i, x⟫ ↔ 0 < ⟪b i, y⟫ := fun i => by
      rw [sign_eq_iff_pos_mul (sign_ne_zero.2 (hx i)), real_inner_smul_left]
    refine (hiff i).2 ?_
    obtain ⟨c, hc, hcJ, hci⟩ := hgen i
    have h1 : ∀ v, ⟪b i, v⟫ = ∑ j, c j * ⟪b j, v⟫ := fun v => by
      rw [hci, sum_inner]
      exact Finset.sum_congr rfl fun j _ => real_inner_smul_left _ _ _
    have hyJ : ∀ j, c j ≠ 0 → 0 < ⟪b j, y⟫ := fun j hj =>
      (hiff j).1 (hy j (by_contra fun h => hj (hcJ j h)))
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra! h0
      have h2 := hb i
      rw [h1] at h2
      simp [h0] at h2
    rw [h1]
    refine Finset.sum_pos' (fun k _ => ?_) ⟨j, Finset.mem_univ j,
      mul_pos ((hc j).lt_of_ne' hj) (hyJ j hj)⟩
    rcases eq_or_ne (c k) 0 with h0 | h0
    · simp [h0]
    · exact mul_nonneg (hc k) (hyJ k h0).le

/-- **The arrangement of a finite reflection group is simplicial.** Let `G` be a group of isometries
and let `α i` be finitely many vectors such that the reflections in `G` are the reflections
at the hyperplanes orthogonal to the vectors `α i`. Then the arrangement of these hyperplanes is
simplicial. -/
theorem isSimplicial_reflectionGroup [Finite ι] (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {α : ι → V}
    (hα : ∀ i, (Submodule.span ℝ {α i})ᗮ.reflection ∈ G)
    (hG : ∀ v : V, (Submodule.span ℝ {v})ᗮ.reflection ∈ G → ∃ i, ∃ c : ℝ, v = c • α i) :
    IsSimplicial fun i => innerₛₗ ℝ (α i) := by
  refine isSimplicial_of_reflection_closed fun i j => hG _ ?_
  let f := (Submodule.span ℝ {α i})ᗮ.reflection
  have h1 : α j - (2 * ⟪α i, α j⟫ / ⟪α i, α i⟫) • α i = f (α j) := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      real_inner_self_eq_norm_sq]
    simp only [RCLike.ofReal_real_eq_id, id, two_smul, neg_sub, ← add_smul]
    congr 2
    ring
  have h2 : (Submodule.span ℝ {f (α j)})ᗮ =
      (Submodule.span ℝ {α j})ᗮ.map (f.toLinearEquiv : V →ₗ[ℝ] V) := by
    rw [Submodule.map_orthogonal_equiv, Submodule.map_span, image_singleton]
    rfl
  have h3 : (Submodule.span ℝ {f (α j)})ᗮ.reflection =
      f * (Submodule.span ℝ {α j})ᗮ.reflection * f⁻¹ := by
    simp only [h2]
    exact Submodule.reflection_map _ _
  rw [h1, h3]
  exact G.mul_mem (G.mul_mem (hα i) (hα j)) (G.inv_mem (hα i))

end TopComb.AffineArrangement
