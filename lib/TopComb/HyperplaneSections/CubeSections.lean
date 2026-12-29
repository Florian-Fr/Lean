module

public import Mathlib.Data.ZMod.Basic
public import TopComb.HyperplaneSections.CubeGraph
public import TopComb.HyperplaneSections.StackedSections

/-!
# Zero coefficients, parity and doubling for sections of the cube

* `TopComb.HyperplaneSections.cubeFace I`: the face of the cube `[0, 1]^d` on which the coordinates
  in `I` vanish.
* `TopComb.HyperplaneSections.ncard_section_eq_two_pow_mul`: **zero coefficients**. If the
  coefficients of `l` at the `i` elements of `I` are zero, then the section of the cube by a
  hyperplane `l = c` has `2 ^ i` times as many vertices as the section of `cubeFace I`.
* `TopComb.HyperplaneSections.ncard_vertices_eq_two_pow_mul`: the same factor for the vertices of
  the cube on the hyperplane and on both sides of it.
* `TopComb.HyperplaneSections.even_ncard_extremePoints_section`: **parity**. If all vertices of a
  polytope have even degrees, then a section by a hyperplane that contains no vertex of the polytope
  has an even number of vertices.
* `TopComb.HyperplaneSections.even_ncard_section_cube`: the cubes of even dimension.
* `TopComb.HyperplaneSections.two_mul_mem_sectionVertexNumbers_cube`: **doubling**. If a section of
  the `d`-cube has `k` vertices, then a section of the `(d + 1)`-cube has `2 k` vertices.

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Propositions 5.1, 5.2 and 5.3.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.HyperplaneSections

variable {d : ℕ} {l : (Fin d → ℝ) →ₗ[ℝ] ℝ} {c : ℝ} {S T I J : Finset (Fin d)}

/-! ### The vertices of the cube as sets -/

/-- The vertex of the cube with entries one at the elements of `S`. -/
private def pt (S : Finset (Fin d)) : Fin d → ℝ := boolPoint fun i => decide (i ∈ S)

private theorem pt_apply (S : Finset (Fin d)) (i : Fin d) : pt S i = if i ∈ S then 1 else 0 := by
  simp [pt, boolPoint]

private theorem pt_injective : Function.Injective (pt (d := d)) := fun S T h => by
  ext i
  simpa using congrFun (boolPoint_injective h) i

private theorem range_pt : range (pt (d := d)) = (Icc (0 : Fin d → ℝ) 1).extremePoints ℝ := by
  rw [extremePoints_Icc_zero_one]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨S, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨Finset.univ.filter fun i => v i = true, by simp [pt]⟩

private theorem isFace_segment_pt_iff : IsFace (Icc (0 : Fin d → ℝ) 1) (segment ℝ (pt S) (pt T)) ↔
    S = T ∨ ∃ i, T = symmDiff S {i} := by
  by_cases h : S = T
  · subst h
    rw [segment_same, isFace_singleton_iff (isPolytope_Icc_zero_one d), ← range_pt]
    simp
  · have h1 : (fun i => decide (i ∈ S)) ≠ fun i => decide (i ∈ T) := fun h1 => h
      (pt_injective (congrArg boolPoint h1))
    rw [pt, pt, isFace_segment_boolPoint_iff h1, or_iff_right h]
    refine exists_congr fun i => ?_
    constructor
    · intro h2
      ext j
      have h3 := congrFun h2 j
      by_cases hj : j = i
      · subst hj
        rw [flipAt_same] at h3
        by_cases h4 : j ∈ S <;> simp_all [Finset.mem_symmDiff]
      · rw [flipAt_of_ne _ hj] at h3
        simp_all [Finset.mem_symmDiff]
    · rintro rfl
      funext j
      by_cases hj : j = i
      · subst hj
        rw [flipAt_same]
        by_cases h4 : j ∈ S <;> simp [Finset.mem_symmDiff, h4]
      · rw [flipAt_of_ne _ hj]
        simp [Finset.mem_symmDiff, hj]

private theorem apply_pt (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (S : Finset (Fin d)) :
    l (pt S) = ∑ i ∈ S, l (Pi.single i 1) := by
  have h : pt S = ∑ i ∈ S, Pi.single i (1 : ℝ) := by
    funext j
    rw [pt_apply, Finset.sum_apply]
    simp [Pi.single_apply]
  rw [h, map_sum]

private theorem apply_pt_union (hI : ∀ i ∈ I, l (Pi.single i 1) = 0) (hS : Disjoint S I)
    (hJ : J ⊆ I) : l (pt (S ∪ J)) = l (pt S) := by
  rw [apply_pt, apply_pt, Finset.sum_union (hS.mono_right hJ),
    Finset.sum_eq_zero fun i hi => hI i (hJ hi), add_zero]

/-! ### Zero coefficients -/

/-- The face of the cube on which the coordinates in `I` vanish: a cube of dimension `d - |I|`. -/
def cubeFace (I : Finset (Fin d)) : Set (Fin d → ℝ) :=
  {x ∈ Icc (0 : Fin d → ℝ) 1 | ∀ i ∈ I, x i = 0}

theorem isFace_cubeFace (I : Finset (Fin d)) : IsFace (Icc (0 : Fin d → ℝ) 1) (cubeFace I) := by
  refine isFace_iff_exists_functional.2
    ⟨-∑ i ∈ I, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i, 0, fun x hx => ?_, ?_⟩
  · simpa using Finset.sum_nonneg fun i _ => hx.1 i
  · ext x
    refine and_congr_right fun hx => ?_
    have h := Finset.sum_eq_zero_iff_of_nonneg (s := I) (f := x) fun i _ => hx.1 i
    simpa using h.symm

private theorem pt_mem_cubeFace_iff : pt S ∈ cubeFace I ↔ Disjoint S I := by
  have h : pt S ∈ Icc (0 : Fin d → ℝ) 1 := (range_pt.subset ⟨S, rfl⟩).1
  rw [cubeFace, mem_ofPred_eq, and_iff_right h, Finset.disjoint_right]
  simp [pt_apply]

private theorem extremePoints_cubeFace :
    (cubeFace I).extremePoints ℝ = pt '' {S | Disjoint S I} := by
  ext x
  rw [mem_extremePoints_face (isFace_cubeFace I), ← range_pt]
  constructor
  · rintro ⟨⟨S, rfl⟩, h⟩
    exact ⟨S, pt_mem_cubeFace_iff.1 h, rfl⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨⟨S, rfl⟩, pt_mem_cubeFace_iff.2 hS⟩

private theorem ncard_eq_of_bijOn {α : Type*} {A : Set α} {B : Set (α × Finset (Fin d))}
    {A₀ : Set α} (φ : α × Finset (Fin d) → α) (hB : B = A₀ ×ˢ {J | J ⊆ I}) (h : BijOn φ B A) :
    A.ncard = 2 ^ I.card * A₀.ncard := by
  have h1 : {J : Finset (Fin d) | J ⊆ I} = (I.powerset : Set (Finset (Fin d))) := by
    ext J
    simp
  rw [← h.image_eq, h.injOn.ncard_image, hB, ncard_prod, h1, ncard_coe_finset, Finset.card_powerset,
    mul_comm]

private theorem union_inj {S' J' : Finset (Fin d)} (h1 : Disjoint S I) (h2 : Disjoint S' I)
    (hJ : J ⊆ I) (hJ' : J' ⊆ I) (h : S ∪ J = S' ∪ J') : S = S' ∧ J = J' := by
  have key (i : Fin d) : (i ∈ S ↔ i ∈ S') ∧ (i ∈ J ↔ i ∈ J') := by
    have h3 : i ∈ S ∪ J ↔ i ∈ S' ∪ J' := by rw [h]
    have h4 : i ∈ J → i ∈ I := fun h => hJ h
    have h5 : i ∈ J' → i ∈ I := fun h => hJ' h
    have h6 : i ∈ S → i ∉ I := fun h => Finset.disjoint_left.1 h1 h
    have h7 : i ∈ S' → i ∉ I := fun h => Finset.disjoint_left.1 h2 h
    simp only [Finset.mem_union] at h3
    tauto
  exact ⟨Finset.ext fun i => (key i).1, Finset.ext fun i => (key i).2⟩

/-- **Zero coefficients, vertices** (arXiv:2412.12419, Proposition 5.1). Let the coefficients of `l`
at the elements of `I` be zero. For every condition `r` on the values of `l`, for example `· = c`,
`· < c` or `c < ·`, the number of the vertices of the cube with `r (l v)` is `2 ^ |I|` times the
number of these vertices of the face `cubeFace I`. -/
theorem ncard_vertices_eq_two_pow_mul (hI : ∀ i ∈ I, l (Pi.single i 1) = 0) (r : ℝ → Prop) :
    {v ∈ (Icc (0 : Fin d → ℝ) 1).extremePoints ℝ | r (l v)}.ncard =
      2 ^ I.card * {v ∈ (cubeFace I).extremePoints ℝ | r (l v)}.ncard := by
  have h1 : {v ∈ (Icc (0 : Fin d → ℝ) 1).extremePoints ℝ | r (l v)} =
      pt '' {S | r (l (pt S))} := by
    ext x
    rw [← range_pt]
    constructor
    · rintro ⟨⟨S, rfl⟩, h⟩
      exact ⟨S, h, rfl⟩
    · rintro ⟨S, h, rfl⟩
      exact ⟨⟨S, rfl⟩, h⟩
  have h2 : {v ∈ (cubeFace I).extremePoints ℝ | r (l v)} =
      pt '' {S | Disjoint S I ∧ r (l (pt S))} := by
    ext x
    rw [extremePoints_cubeFace]
    constructor
    · rintro ⟨⟨S, hS, rfl⟩, h⟩
      exact ⟨S, ⟨hS, h⟩, rfl⟩
    · rintro ⟨S, h, rfl⟩
      exact ⟨⟨S, h.1, rfl⟩, h.2⟩
  rw [h1, h2, ncard_image_of_injective _ pt_injective, ncard_image_of_injective _ pt_injective]
  refine ncard_eq_of_bijOn (fun p => p.1 ∪ p.2) rfl ⟨?_, ?_, ?_⟩
  · rintro ⟨S, J⟩ ⟨⟨hS, h⟩, hJ⟩
    exact (congrArg r (apply_pt_union hI hS hJ)).mpr h
  · rintro ⟨S, J⟩ ⟨⟨hS, -⟩, hJ⟩ ⟨S', J'⟩ ⟨⟨hS', -⟩, hJ'⟩ h
    exact Prod.ext (union_inj hS hS' hJ hJ' h).1 (union_inj hS hS' hJ hJ' h).2
  · intro S hS
    have h3 : S \ I ∪ S ∩ I = S := Finset.sdiff_union_inter S I
    refine ⟨(S \ I, S ∩ I), ⟨⟨Finset.sdiff_disjoint, ?_⟩, Finset.inter_subset_right⟩, h3⟩
    have h4 := apply_pt_union hI (S := S \ I) Finset.sdiff_disjoint
      (Finset.inter_subset_right (s₁ := S))
    rw [h3] at h4
    exact (congrArg r h4).mp hS

private def setCrossings (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) :
    Set (Finset (Fin d) × Finset (Fin d)) :=
  {p | (p.1 = p.2 ∨ ∃ i, p.2 = symmDiff p.1 {i}) ∧
    (p.1 = p.2 ∧ l (pt p.1) = c ∨ l (pt p.1) < c ∧ c < l (pt p.2))}

/-- **Zero coefficients, sections** (arXiv:2412.12419, Proposition 5.1). Let the coefficients of `l`
at the elements of `I` be zero. Then the section of the cube by the hyperplane `l = c` has
`2 ^ |I|` times as many vertices as the section of the face `cubeFace I`. -/
theorem ncard_section_eq_two_pow_mul (hI : ∀ i ∈ I, l (Pi.single i 1) = 0) (c : ℝ) :
    ({x ∈ Icc (0 : Fin d → ℝ) 1 | l x = c}.extremePoints ℝ).ncard =
      2 ^ I.card * ({x ∈ cubeFace I | l x = c}.extremePoints ℝ).ncard := by
  have hP := isPolytope_Icc_zero_one d
  have hF := isFace_cubeFace I
  rw [ncard_extremePoints_section hP, ncard_extremePoints_section (hP.of_isFace hF),
    ← ncard_crossings hP, ← ncard_crossings (hP.of_isFace hF)]
  have hinj := (pt_injective (d := d)).prodMap (pt_injective (d := d))
  have h1 : crossings (Icc (0 : Fin d → ℝ) 1) l c = Prod.map pt pt '' setCrossings l c := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨hu, hv, hf, h⟩
      obtain ⟨S, rfl⟩ := range_pt.symm.subset hu
      obtain ⟨T, rfl⟩ := range_pt.symm.subset hv
      exact ⟨(S, T), ⟨isFace_segment_pt_iff.1 hf, by simpa only [pt_injective.eq_iff] using h⟩, rfl⟩
    · rintro ⟨⟨S, T⟩, ⟨hf, h⟩, h1⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact ⟨range_pt.subset ⟨S, rfl⟩, range_pt.subset ⟨T, rfl⟩, isFace_segment_pt_iff.2 hf,
        by simpa only [pt_injective.eq_iff] using h⟩
  have h2 : crossings (cubeFace I) l c = Prod.map pt pt ''
      {p ∈ setCrossings l c | Disjoint p.1 I ∧ Disjoint p.2 I} := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨hu, hv, hf, h⟩
      obtain ⟨S, hS, rfl⟩ := extremePoints_cubeFace.subset hu
      obtain ⟨T, hT, rfl⟩ := extremePoints_cubeFace.subset hv
      exact ⟨(S, T), ⟨⟨isFace_segment_pt_iff.1 (hF.trans hP hf),
        by simpa only [pt_injective.eq_iff] using h⟩, hS, hT⟩, rfl⟩
    · rintro ⟨⟨S, T⟩, ⟨⟨hf, h⟩, hS, hT⟩, h1⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      refine ⟨extremePoints_cubeFace.symm.subset ⟨S, hS, rfl⟩,
        extremePoints_cubeFace.symm.subset ⟨T, hT, rfl⟩,
        isFace_of_subset (isFace_segment_pt_iff.2 hf) hF ?_,
        by simpa only [pt_injective.eq_iff] using h⟩
      exact (hF.convex hP.convex).segment_subset (pt_mem_cubeFace_iff.2 hS)
        (pt_mem_cubeFace_iff.2 hT)
  rw [h1, h2, ncard_image_of_injective _ hinj, ncard_image_of_injective _ hinj]
  refine ncard_eq_of_bijOn (fun p => (p.1.1 ∪ p.2, p.1.2 ∪ p.2)) rfl ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨S, T⟩, J⟩ ⟨⟨⟨hf, h⟩, hS, hT⟩, hJ⟩
    refine ⟨hf.imp (fun h : S = T => congrArg (· ∪ J) h) ?_, ?_⟩
    · rintro ⟨i, hi⟩
      simp only at hi hS hT
      by_cases hiJ : i ∈ I
      · -- the coefficient at `i` is zero, hence the set `T` would contain `i`
        refine absurd ?_ (Finset.disjoint_right.1 hT hiJ)
        rw [hi, Finset.mem_symmDiff]
        exact Or.inr ⟨Finset.mem_singleton_self i, Finset.disjoint_right.1 hS hiJ⟩
      · refine ⟨i, ?_⟩
        ext j
        rw [hi]
        by_cases hj : j = i
        · subst hj
          have : j ∉ J := fun h => hiJ (hJ h)
          simp [Finset.mem_symmDiff, this]
        · simp [Finset.mem_symmDiff, hj]
    · simp only [apply_pt_union hI hS hJ, apply_pt_union hI hT hJ]
      exact h.imp_left fun h => ⟨congrArg (· ∪ J) h.1, h.2⟩
  · rintro ⟨⟨S, T⟩, J⟩ ⟨⟨-, hS, hT⟩, hJ⟩ ⟨⟨S', T'⟩, J'⟩ ⟨⟨-, hS', hT'⟩, hJ'⟩ h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h
    exact Prod.ext (Prod.ext (union_inj hS hS' hJ hJ' h3).1 (union_inj hT hT' hJ hJ' h4).1)
      (union_inj hS hS' hJ hJ' h3).2
  · rintro ⟨S, T⟩ ⟨hf, h⟩
    simp only at hf h
    have h3 (S : Finset (Fin d)) : S \ I ∪ S ∩ I = S := Finset.sdiff_union_inter S I
    have h4 (S : Finset (Fin d)) : l (pt (S \ I)) = l (pt S) := by
      have h4 := apply_pt_union hI (S := S \ I) Finset.sdiff_disjoint
        (Finset.inter_subset_right (s₁ := S))
      rwa [h3, eq_comm] at h4
    -- the edge does not have a direction in `I`
    have h5 : T ∩ I = S ∩ I ∧ (S \ I = T \ I ∨ ∃ i, T \ I = symmDiff (S \ I) {i}) := by
      rcases hf with rfl | ⟨i, rfl⟩
      · exact ⟨rfl, Or.inl rfl⟩
      · by_cases hi : i ∈ I
        · have h6 : symmDiff S {i} \ I = S \ I := by
            ext j
            by_cases hj : j = i
            · subst hj; simp [hi]
            · simp [Finset.mem_symmDiff, hj]
          have h7 : l (pt (symmDiff S {i})) = l (pt S) := by rw [← h4, h6, h4]
          rw [h7] at h
          rcases h with ⟨h, -⟩ | h
          · rw [← h]
            exact ⟨rfl, Or.inl rfl⟩
          · exact absurd h.1 h.2.not_gt
        · refine ⟨?_, Or.inr ⟨i, ?_⟩⟩ <;> ext j <;> by_cases hj : j = i
          · subst hj; simp [hi]
          · simp [Finset.mem_symmDiff, hj]
          · subst hj; simp [Finset.mem_symmDiff, hi]
          · simp [Finset.mem_symmDiff, hj]
    refine ⟨((S \ I, T \ I), S ∩ I), ⟨⟨⟨h5.2, ?_⟩, Finset.sdiff_disjoint, Finset.sdiff_disjoint⟩,
      Finset.inter_subset_right⟩, ?_⟩
    · simp only [h4]
      exact h.imp_left fun h => ⟨congrArg (· \ I) h.1, h.2⟩
    · refine Prod.ext (h3 S) ?_
      simp only
      rw [← h5.1, h3]

/-! ### Parity -/

/-- If all degrees of a graph are even and no vertex has the value `c`, then the cut number is
even. -/
theorem even_cutNumber {V : Type*} [Finite V] {G : SimpleGraph V} {f : V → ℝ} {c : ℝ}
    (hdeg : ∀ v, Even (G.neighborSet v).ncard) (hc : ∀ v, f v ≠ c) : Even (cutNumber G f c) := by
  classical
  have := Fintype.ofFinite V
  have h1 : {v | f v = c} = ∅ := by
    ext v
    simp [hc v]
  let A : Finset (V × V) := {p | G.Adj p.1 p.2 ∧ f p.1 < c}
  let B : Finset (V × V) := {p | G.Adj p.1 p.2 ∧ f p.1 < c ∧ c < f p.2}
  let C : Finset (V × V) := {p | G.Adj p.1 p.2 ∧ f p.1 < c ∧ f p.2 < c}
  have hB : cutNumber G f c = B.card := by
    rw [cutNumber, h1, ncard_empty, zero_add, ← ncard_coe_finset]
    congr 1
    ext p
    simp [B]
  have hAB : A.card = B.card + C.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      have := hc p.2
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h2, h3⟩
        exact (lt_or_gt_of_ne this).symm.imp (fun h => ⟨h2, h3, h⟩) fun h => ⟨h2, h3, h⟩
      · rintro (h | h) <;> exact ⟨h.1, h.2.1⟩
    · rw [Finset.disjoint_left]
      intro p h2 h3
      simp only [B, C, Finset.mem_filter] at h2 h3
      exact lt_asymm h2.2.2.2 h3.2.2.2
  have hC : Even C.card := by
    rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p hp _ h => ?_)
      (fun p hp => ?_) fun p _ => Prod.swap_swap p
    · rw [Nat.cast_one]
      exact CharTwo.add_self_eq_zero 1
    · simp only [C, Finset.mem_filter] at hp
      exact hp.2.1.ne (congrArg Prod.snd h)
    · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1.symm, hp.2.2, hp.2.1⟩
  have hA : Even A.card := by
    have h2 : A.card = ∑ v with f v < c, (G.neighborSet v).ncard := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (t := {v | f v < c}) fun p hp => by simpa [A] using (Finset.mem_filter.1 hp).2.2]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← ncard_coe_finset, ← ncard_image_of_injective (G.neighborSet v) (f := fun w => (v, w))
        fun a b h => (Prod.mk.inj h).2]
      congr 1
      ext ⟨a, b⟩
      have hv : f v < c := by simpa using hv
      constructor
      · intro h
        simp only [A, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_ofPred_eq] at h
        obtain ⟨h, rfl⟩ := h
        exact ⟨b, h.1, rfl⟩
      · rintro ⟨w, hw, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        simpa [A] using ⟨hw, hv⟩
    rw [h2]
    exact Finset.even_sum _ fun v _ => hdeg v
  rw [hB]
  rw [hAB] at hA
  exact (Nat.even_add.1 hA).2 hC

/-- **Parity of sections.** If all vertices of a polytope have even degrees, then a section by a
hyperplane that contains no vertex of the polytope has an even number of vertices. -/
theorem even_ncard_extremePoints_section {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P)
    (hdeg : ∀ v, Even ((graph P).neighborSet v).ncard) {l : E →ₗ[ℝ] ℝ} {c : ℝ}
    (hc : ∀ v ∈ P.extremePoints ℝ, l v ≠ c) :
    Even ({x ∈ P | l x = c}.extremePoints ℝ).ncard := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  rw [ncard_extremePoints_section hP]
  exact even_cutNumber hdeg fun v => hc v v.2

/-- The degrees of the graph of the `d`-cube are `d`. -/
theorem ncard_neighborSet_cube (v : (Icc (0 : Fin d → ℝ) 1).extremePoints ℝ) :
    ((graph (Icc (0 : Fin d → ℝ) 1)).neighborSet v).ncard = d := by
  obtain ⟨u, rfl⟩ := (cubeIso d).surjective v
  have h1 : (graph (Icc (0 : Fin d → ℝ) 1)).neighborSet (cubeIso d u) =
      (cubeIso d ∘ flipAt u) '' univ := by
    ext w
    obtain ⟨w, rfl⟩ := (cubeIso d).surjective w
    rw [SimpleGraph.mem_neighborSet, (cubeIso d).map_adj_iff, boolCube_adj]
    simp only [image_univ, mem_range, Function.comp_apply, (cubeIso d).injective.eq_iff]
    exact exists_congr fun i => eq_comm
  rw [h1, ncard_image_of_injective _ ((cubeIso d).injective.comp (flipAt_injective u)), ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Even dimensions** (arXiv:2412.12419, Proposition 5.2). If `d` is even and the hyperplane
`l = c` contains no vertex of the `d`-cube, then the section has an even number of vertices. -/
theorem even_ncard_section_cube (hd : Even d) (hc : ∀ v : Fin d → Bool, l (boolPoint v) ≠ c) :
    Even ({x ∈ Icc (0 : Fin d → ℝ) 1 | l x = c}.extremePoints ℝ).ncard := by
  refine even_ncard_extremePoints_section (isPolytope_Icc_zero_one d) (fun v => ?_) fun v hv => ?_
  · rwa [ncard_neighborSet_cube]
  · obtain ⟨u, rfl⟩ := extremePoints_Icc_zero_one.subset hv
    exact hc u

/-! ### Doubling -/

/-- **Doubling** (arXiv:2412.12419, Proposition 5.3). If a section of the `d`-cube by a hyperplane
has `k` vertices, then a section of the `(d + 1)`-cube by a hyperplane has `2 k` vertices. -/
theorem two_mul_mem_sectionVertexNumbers_cube {k : ℕ}
    (h : k ∈ sectionVertexNumbers (Icc (0 : Fin d → ℝ) 1)) :
    2 * k ∈ sectionVertexNumbers (Icc (0 : Fin (d + 1) → ℝ) 1) := by
  obtain ⟨hk, L, t, hd, hL, ⟨a, ha, ha0⟩, -, -, h⟩ := mem_sectionVertexNumbers_cube_iff.1 h
  refine mem_sectionVertexNumbers_cube_of_eq (L := 0 :: L) (t := t) (by simp [hd])
    ⟨a, List.mem_cons_of_mem 0 ha, ha0⟩ (by omega) ?_
  have h1 : (fun s : ℝ => decide (s < t) && decide (t < s + 0)) = fun _ => false := by
    funext s
    simpa using fun h : s < t => h.le
  rw [cubeCut_cons le_rfl hL, sub_zero, h1, sumCount_false, h]
  ring

end TopComb.HyperplaneSections
