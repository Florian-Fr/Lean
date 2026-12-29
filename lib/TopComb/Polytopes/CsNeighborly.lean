module

public import TopComb.Convex.AbsoluteValueSums
public import TopComb.OrientedMatroid.VectorConfigurations
public import TopComb.Polytopes.SymmetricHulls

/-!
# Neighborly centrally symmetric polytopes

A polytope `P` with `P = -P` is *`k`-neighborly* as a centrally symmetric polytope if every
set of `k` vertices, no two of which are antipodes, is the vertex set of a face (`IsCsNeighborly`).

* `TopComb.Polytopes.isCsNeighborly_csHull_iff`: **the criterion by linear dependences**. For
  `m` vectors `v i` and `1 ≤ k ≤ m` the convex hull `csHull v` of the points `± v i` has `2 m`
  vertices and is `k`-neighborly if and only if `∑ i ∈ I, |x i| < 1/2 ∑ i, |x i|` for all linear
  dependences `x ≠ 0` of `v` and all sets `I` of `k` indices (`IsSpread`). This is Lemma 3.1 of N.
  Linial and I. Novik, *How neighborly can a centrally symmetric polytope be?*, in terms of the
  space of the linear dependences.

If the points `s i • v i`, `i ∈ I`, for signs `s i`, are the vertices of a face, then a linear
functional has the value `1` on them and values of absolute value less than `1` on the other points
`v j`; evaluation on a dependence gives the inequality. Conversely, the inequality gives such a
functional by `TopComb.exists_abs_lt_one_eq_sum`.

## References

* J. Pfeifle, *An explicit construction for neighborly centrally symmetric polytopes*,
  arXiv:math/0606748.
-/

@[expose] public section

open Set Convex Module TopComb.VectorConfiguration

namespace TopComb.Polytopes

/-! ### Neighborly centrally symmetric polytopes -/

/-- A centrally symmetric polytope `P = -P` is **`k`-neighborly** if every set of `k` of its
vertices, no two of which are antipodes, is the vertex set of a face of `P`. -/
def IsCsNeighborly {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P : Set E)
    (k : ℕ) : Prop :=
  ∀ S : Finset E, (S : Set E) ⊆ P.extremePoints ℝ → (∀ x ∈ S, -x ∉ S) → S.card = k →
    ∃ F, IsFace P F ∧ F.extremePoints ℝ = S

section Spread

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The condition that no set of `k` coordinates is dominant on `U`: for all `x ≠ 0` in `U` the sum
of any `k` of the absolute values `|x i|` is less than one half of the sum of all of them. -/
def IsSpread (U : Submodule ℝ (ι → ℝ)) (k : ℕ) : Prop :=
  ∀ x ∈ U, x ≠ 0 → ∀ I : Finset ι, I.card = k → ∑ i ∈ I, |x i| < (∑ i, |x i|) / 2

/-- The condition for `k` implies the condition for all smaller numbers. -/
theorem IsSpread.mono {U : Submodule ℝ (ι → ℝ)} {j k : ℕ} (h : IsSpread U k) (hjk : j ≤ k)
    (hk : k ≤ Fintype.card ι) : IsSpread U j := by
  intro x hx hx0 I hI
  obtain ⟨I', hII', -, hI'⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ I)
    (hI.trans_le hjk) hk
  exact (Finset.sum_le_sum_of_subset_of_nonneg hII' fun i _ _ => abs_nonneg _).trans_lt
    (h x hx hx0 I' hI')

/-- The condition in terms of the coordinates outside of the set. -/
theorem sum_abs_lt_half_iff [DecidableEq ι] (x : ι → ℝ) (I : Finset ι) :
    ∑ i ∈ I, |x i| < (∑ i, |x i|) / 2 ↔ ∑ i ∈ I, |x i| < ∑ i ∈ Iᶜ, |x i| := by
  rw [← Finset.sum_add_sum_compl I]
  constructor <;> intro h <;> linarith

/-- **The condition on dominant sets by points of the cube.** The space `U` has no dominant sets of
`k` coordinates if and only if for every vector `e` with `k` entries `± 1` and all other entries `0`
there is a point `z` in the open cube `(-1/2, 1/2)ᵐ` for which `z - e` is orthogonal to `U`. -/
theorem isSpread_iff_exists_dotProduct_eq {U : Submodule ℝ (ι → ℝ)} {k : ℕ} :
    IsSpread U k ↔ ∀ e : ι → ℝ, (∀ i, e i = 0 ∨ e i = 1 ∨ e i = -1) →
      (Finset.univ.filter fun i => e i ≠ 0).card = k →
        ∃ z : ι → ℝ, (∀ i, |z i| < 1 / 2) ∧ ∀ x ∈ U, z ⬝ᵥ x = e ⬝ᵥ x := by
  classical
  constructor
  · intro h e he hek
    set I := Finset.univ.filter fun i => e i ≠ 0
    obtain ⟨g, hg, hφ⟩ := exists_abs_lt_one_eq_sum (X := U) (a := coordinates U)
      (φ := (2 : ℝ) • ∑ i, e i • coordinates U i) (by
        intro x hx
        have h1 := h x x.2 (fun h0 => hx (Subtype.ext h0)) I hek
        have h2 : ∑ i, e i * (x : ι → ℝ) i ≤ ∑ i ∈ I, |(x : ι → ℝ) i| := by
          rw [← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by
            rw [not_not.1 fun hne => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩), zero_mul]]
          refine Finset.sum_le_sum fun i _ => ?_
          rcases he i with h | h | h <;> rw [h]
          · rw [zero_mul]; exact abs_nonneg _
          · rw [one_mul]; exact le_abs_self _
          · rw [neg_one_mul]; exact neg_le_abs _
        simp only [LinearMap.smul_apply, LinearMap.sum_apply, coordinates_apply, smul_eq_mul]
        linarith)
    refine ⟨fun i => g i / 2, fun i => ?_, fun x hx => ?_⟩
    · rw [abs_div, abs_two]
      linarith [hg i]
    · have h1 := LinearMap.congr_fun hφ ⟨x, hx⟩
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, coordinates_apply, smul_eq_mul] at h1
      have h2 : (fun i => g i / 2) ⬝ᵥ x = (∑ i, g i * x i) / 2 := by
        rw [dotProduct, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2, ← h1, dotProduct]
      ring
  · intro h x hx hx0 I hI
    let e : ι → ℝ := fun i => if i ∈ I then (if 0 ≤ x i then 1 else -1) else 0
    obtain ⟨z, hz, hzx⟩ := h e (fun i => by simp only [e]; split_ifs <;> simp) (by
      rw [← hI]
      congr 1
      ext i
      rw [Finset.mem_filter]
      simp only [e]
      split_ifs <;> simp_all)
    have hex : e ⬝ᵥ x = ∑ i ∈ I, |x i| := by
      rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by
        simp only [e, ite_eq_right hi, zero_mul]]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [e, ite_eq_left hi]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.1 h0)]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    have hle : ∀ i, z i * x i ≤ |z i| * |x i| := fun i => by
      rw [← abs_mul]
      exact le_abs_self _
    rw [← hex, ← hzx x hx, dotProduct, Finset.sum_div]
    refine Finset.sum_lt_sum (fun i _ => (hle i).trans ?_) ⟨i, Finset.mem_univ i,
      (hle i).trans_lt ?_⟩
    · rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left (hz i).le (abs_nonneg _)
    · rw [div_eq_mul_one_div, mul_comm]
      exact mul_lt_mul_of_pos_left (hz i) (abs_pos.2 hi)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem IsSpread.comp_equiv {v : ι → E} {k : ℕ} (h : IsSpread (dependences ℝ v) k) (σ : κ ≃ ι) :
    IsSpread (dependences ℝ (v ∘ σ)) k := by
  intro x hx hx0 I hI
  have h1 := h (x ∘ σ.symm) ?_ (fun h0 => hx0 ?_) (I.map σ.toEmbedding)
    (by rw [Finset.card_map, hI])
  · rw [Finset.sum_map] at h1
    simpa [σ.symm.sum_comp fun i => |x i|] using h1
  · rw [mem_dependences] at hx ⊢
    rw [← hx, ← σ.sum_comp]
    simp
  · funext i
    simpa using congrFun h0 (σ i)

/-- The condition for the linear dependences does not depend on the numbering of the vectors. -/
theorem isSpread_dependences_comp_equiv {v : ι → E} (σ : κ ≃ ι) {k : ℕ} :
    IsSpread (dependences ℝ (v ∘ σ)) k ↔ IsSpread (dependences ℝ v) k := by
  refine ⟨fun h => ?_, fun h => h.comp_equiv σ⟩
  have := h.comp_equiv σ.symm
  rwa [Function.comp_assoc, σ.self_comp_symm, Function.comp_id] at this

end Spread

section Criterion

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ι → E} {k : ℕ}

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- If the linear dependences of `v` are spread, then every choice of signs on a set of `k` indices
is the restriction of a linear functional that has values of absolute value less than `1` on the
other vectors. -/
theorem exists_functional_of_isSpread (h : IsSpread (dependences ℝ v) k) {I : Finset ι}
    (hI : I.card = k) {s : ι → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ∃ f : E →ₗ[ℝ] ℝ, (∀ i ∈ I, f (v i) = s i) ∧ ∀ i ∉ I, |f (v i)| < 1 := by
  classical
  let U := dependences ℝ v
  let a : ι → Dual ℝ U := fun i => if i ∈ I then 0 else coordinates U i
  let φ : Dual ℝ U := -∑ i ∈ I, s i • coordinates U i
  have habs : ∀ i, |s i| = 1 := fun i => by rcases hs i with h | h <;> simp [h]
  obtain ⟨g, hg, hφ⟩ := exists_abs_lt_one_eq_sum (a := a) (φ := φ) (by
    intro x hx
    have h1 := h x x.2 (fun h0 => hx (Subtype.ext h0)) I hI
    rw [sum_abs_lt_half_iff] at h1
    have h2 : ∑ i, |a i x| = ∑ i ∈ Iᶜ, |(x : ι → ℝ) i| := by
      rw [← Finset.sum_add_sum_compl I, Finset.sum_eq_zero, zero_add]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_compl] at hi
        simp only [a, ite_eq_right hi, coordinates_apply]
      · intro i hi
        simp only [a, ite_eq_left hi, LinearMap.zero_apply, abs_zero]
    rw [h2]
    refine lt_of_le_of_lt ?_ h1
    simp only [φ, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      coordinates_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← one_mul |(x : ι → ℝ) i|, ← habs i, ← abs_mul, ← abs_neg]
    exact le_abs_self _)
  let c : ι → ℝ := fun i => if i ∈ I then s i else g i
  have hc : c ∈ values ℝ v := by
    rw [← perp_dependences, mem_perp]
    intro x hx
    have h1 := LinearMap.congr_fun hφ ⟨x, hx⟩
    simp only [φ, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      coordinates_apply, smul_eq_mul] at h1
    rw [← Finset.sum_add_sum_compl I] at h1
    rw [dotProduct, ← Finset.sum_add_sum_compl I]
    have h2 : ∑ i ∈ I, c i * x i = ∑ i ∈ I, s i * x i :=
      Finset.sum_congr rfl fun i hi => by simp only [c, ite_eq_left hi]
    have h3 : ∑ i ∈ Iᶜ, c i * x i = ∑ i ∈ Iᶜ, g i * a i ⟨x, hx⟩ :=
      Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_compl] at hi
        simp only [c, a, ite_eq_right hi, coordinates_apply]
    have h4 : ∑ i ∈ I, g i * a i ⟨x, hx⟩ = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp only [a, ite_eq_left hi, LinearMap.zero_apply, mul_zero]
    rw [h2, h3]
    linarith
  obtain ⟨f, hf⟩ := mem_values.1 hc
  refine ⟨f, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hf]
    exact ite_eq_left hi
  · rw [hf]
    simp only [c, ite_eq_right hi]
    exact hg i

/-- If the linear dependences of `v` are spread for some `k ≥ 1`, then the points `± v i` are
distinct and all of them are vertices of `csHull v`. -/
theorem extremePoints_csHull_of_isSpread (hk : 1 ≤ k) (hkι : k ≤ Fintype.card ι)
    (h : IsSpread (dependences ℝ v) k) :
    (csHull v).extremePoints ℝ = range (Sum.elim v (-v)) ∧
      Function.Injective (Sum.elim v (-v)) := by
  classical
  have h1 := h.mono hk hkι
  have hf : ∀ i, ∃ f : E →ₗ[ℝ] ℝ, f (v i) = 1 ∧ ∀ j ≠ i, |f (v j)| < 1 := fun i => by
    obtain ⟨f, hf, hf'⟩ := exists_functional_of_isSpread h1 (Finset.card_singleton i)
      (s := fun _ => 1) fun _ => Or.inl rfl
    exact ⟨f, hf i (Finset.mem_singleton_self i), fun j hj => hf' j (by simpa using hj)⟩
  have hP := isPolytope_csHull v
  have hv : ∀ i, v i ∈ (csHull v).extremePoints ℝ := fun i => by
    obtain ⟨f, hf, hf'⟩ := hf i
    have := isFace_csHull (Finset.singleton_nonempty i) (s := fun _ => 1) (fun _ => Or.inl rfl) f
      (by simpa using hf) (fun j hj => hf' j (by simpa using hj))
    rw [Finset.coe_singleton, image_singleton, one_smul, convexHull_singleton] at this
    exact (isFace_singleton_iff hP).1 this
  refine ⟨(extremePoints_csHull_subset v).antisymm ?_, ?_⟩
  · rintro _ ⟨i | i, rfl⟩
    · exact hv i
    · exact neg_mem_extremePoints (neg_csHull v) (hv i)
  · have key : ∀ i j, (v i = v j → i = j) ∧ v i ≠ -v j := by
      intro i j
      obtain ⟨f, hf, hf'⟩ := hf i
      constructor
      · intro hij
        by_contra hne
        have := hf' j (Ne.symm hne)
        rw [← hij, hf, abs_one] at this
        exact lt_irrefl _ this
      · intro hij
        have h2 := congrArg f hij
        rw [map_neg, hf] at h2
        by_cases hne : j = i
        · rw [hne, hf] at h2
          norm_num at h2
        · have := (abs_lt.1 (hf' j hne)).1
          linarith
    rintro (i | i) (j | j) hij
    · exact congrArg Sum.inl ((key i j).1 hij)
    · exact absurd hij (key i j).2
    · exact absurd hij.symm (key j i).2
    · exact congrArg Sum.inr ((key i j).1 (neg_injective hij))

theorem ncard_extremePoints_csHull_of_isSpread (hk : 1 ≤ k) (hkι : k ≤ Fintype.card ι)
    (h : IsSpread (dependences ℝ v) k) :
    ((csHull v).extremePoints ℝ).ncard = 2 * Fintype.card ι := by
  obtain ⟨h1, h2⟩ := extremePoints_csHull_of_isSpread hk hkι h
  rw [h1, ← image_univ, ncard_image_of_injective _ h2, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sum, two_mul]

/-- If the linear dependences of `v` are spread, then `csHull v` is `k`-neighborly. -/
theorem isCsNeighborly_csHull_of_isSpread (hkι : k ≤ Fintype.card ι)
    (h : IsSpread (dependences ℝ v) k) : IsCsNeighborly (csHull v) k := by
  classical
  intro S hS hSneg hSk
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Finset.card_eq_zero] at hSk
    exact ⟨∅, isFace_empty _, by simp [hSk]⟩
  obtain ⟨h1, h2⟩ := extremePoints_csHull_of_isSpread hk hkι h
  let s : ι → ℝ := fun i => if v i ∈ S then 1 else -1
  let I : Finset ι := Finset.univ.filter fun i => v i ∈ S ∨ -v i ∈ S
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i => by
    by_cases h : v i ∈ S
    · exact Or.inl (ite_eq_left h)
    · exact Or.inr (ite_eq_right h)
  have hmem : ∀ i ∈ I, s i • v i ∈ S := fun i hi => by
    by_cases h : v i ∈ S
    · simpa only [s, ite_eq_left h, one_smul] using h
    · simpa only [s, ite_eq_right h, neg_smul, one_smul] using
        (Finset.mem_filter.1 hi).2.resolve_left h
  have himage : S = I.image fun i => s i • v i := by
    refine subset_antisymm (fun x hx => ?_) (Finset.image_subset_iff.2 hmem)
    have hx' := hS hx
    rw [h1] at hx'
    obtain ⟨i | i, rfl⟩ := hx'
    · have hx : v i ∈ S := hx
      exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, Or.inl hx⟩, by
        simp only [s, ite_eq_left hx, one_smul]; rfl⟩
    · have hx : -v i ∈ S := hx
      have hx' : v i ∉ S := fun h => hSneg _ h hx
      exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, Or.inr hx⟩, by
        simp only [s, ite_eq_right hx', neg_smul, one_smul]; rfl⟩
  have hinj : InjOn (fun i => s i • v i) I := by
    intro i _ j _ hij
    have hneg : ∀ i, -v i = Sum.elim v (-v) (Sum.inr i) := fun _ => rfl
    have hpos : ∀ i, v i = Sum.elim v (-v) (Sum.inl i) := fun _ => rfl
    dsimp only at hij
    rcases hs i with h3 | h3 <;> rcases hs j with h4 | h4 <;>
      rw [h3, h4] at hij <;> simp only [neg_smul, one_smul] at hij
    · exact Sum.inl_injective (h2 (by rw [← hpos, ← hpos, hij]))
    · exact absurd (h2 (by rw [← hpos, ← hneg, hij])) (by simp : (Sum.inl i : ι ⊕ ι) ≠ Sum.inr j)
    · exact absurd (h2 (by rw [← hpos, ← hneg, hij])) (by simp : (Sum.inr i : ι ⊕ ι) ≠ Sum.inl j)
    · exact Sum.inr_injective (h2 (by rw [← hneg, ← hneg, hij]))
  have hI : I.card = k := by rw [← hSk, himage, Finset.card_image_of_injOn hinj]
  obtain ⟨f, hf, hf'⟩ := exists_functional_of_isSpread h hI hs
  have hface := isFace_csHull (Finset.card_pos.1 (hI ▸ hk)) hs f hf hf'
  rw [← Finset.coe_image, ← himage] at hface
  refine ⟨_, hface, ?_⟩
  rw [hface.extremePoints_eq]
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ⟨hS hx, subset_convexHull ℝ _ hx⟩
  exact PolytopeTverberg.mem_of_mem_convexHull hx.1 (convex_convexHull ℝ _)
    (hS.trans extremePoints_subset) hx.2

omit [FiniteDimensional ℝ E] in
/-- **The linear dependences of a `k`-neighborly polytope are spread.** -/
theorem isSpread_of_isCsNeighborly (hk : 1 ≤ k)
    (hcard : ((csHull v).extremePoints ℝ).ncard = 2 * Fintype.card ι)
    (h : IsCsNeighborly (csHull v) k) : IsSpread (dependences ℝ v) k := by
  classical
  obtain ⟨h1, h2⟩ := extremePoints_csHull_of_ncard hcard
  intro x hx hx0 I hI
  let s : ι → ℝ := fun i => if 0 ≤ x i then 1 else -1
  let t : ι → ι ⊕ ι := fun i => if 0 ≤ x i then Sum.inl i else Sum.inr i
  have hst : ∀ i, s i • v i = Sum.elim v (-v) (t i) := fun i => by
    by_cases h : 0 ≤ x i <;> simp [s, t, h]
  have hsx : ∀ i, s i * x i = |x i| := fun i => by
    by_cases h : 0 ≤ x i
    · simp [s, h, abs_of_nonneg h]
    · simp [s, h, abs_of_neg (not_le.1 h)]
  have hss : ∀ i, s i * s i = 1 := fun i => by
    by_cases h : 0 ≤ x i <;> simp [s, h]
  have htinj : ∀ i j, t i = t j → i = j := fun i j hij => by
    by_cases hi : 0 ≤ x i <;> by_cases hj : 0 ≤ x j <;> simp [t, hi, hj] at hij <;> exact hij
  have hnegt : ∀ i j, -(s i • v i) ≠ s j • v j := by
    intro i j hij
    have h3 : -(s i • v i) = Sum.elim v (-v) (t i).swap := by
      by_cases h : 0 ≤ x i <;> simp [s, t, h]
    rw [h3, hst] at hij
    have h4 := h2 hij
    have h5 : i = j := by
      by_cases hi : 0 ≤ x i <;> by_cases hj : 0 ≤ x j <;> simp [t, hi, hj] at h4 <;> exact h4
    subst h5
    by_cases hi : 0 ≤ x i <;> simp [t, hi] at h4
  let S : Finset E := I.image fun i => s i • v i
  have hSk : S.card = k := by
    rw [← hI]
    refine Finset.card_image_of_injective _ fun i j hij => htinj i j (h2 ?_)
    rw [← hst, ← hst]
    exact hij
  obtain ⟨F, hF, hFS⟩ := h S (by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      rw [h1]
      exact ⟨t i, (hst i).symm⟩) (by
      intro y hy hy'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hy'
      exact hnegt i j hj.symm) hSk
  have hmemF : ∀ {y}, y ∈ (csHull v).extremePoints ℝ → (y ∈ F ↔ y ∈ S) := fun {y} hy => by
    rw [← Finset.mem_coe, ← hFS, hF.extremePoints_eq]
    exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
  have hsv : ∀ i, s i • v i ∈ (csHull v).extremePoints ℝ := fun i => by
    rw [h1, hst]
    exact ⟨_, rfl⟩
  have hsv' : ∀ i, -(s i • v i) ∈ (csHull v).extremePoints ℝ := fun i =>
    neg_mem_extremePoints (neg_csHull v) (hsv i)
  have hI0 : I.Nonempty := Finset.card_pos.1 (hI ▸ hk)
  have hSI : ∀ {i}, i ∈ I → s i • v i ∈ S := fun hi => Finset.mem_image_of_mem _ hi
  obtain ⟨i₀, hi₀⟩ := hI0
  obtain ⟨l, hl⟩ := hF ⟨_, (hmemF (hsv i₀)).2 (hSI hi₀)⟩
  set M := l (s i₀ • v i₀) with hM
  have hle : ∀ y ∈ csHull v, l y ≤ M := by
    have := (hmemF (hsv i₀)).2 (hSI hi₀)
    rw [hl] at this
    exact this.2
  have hlt : ∀ y ∈ (csHull v).extremePoints ℝ, y ∉ S → l y < M := by
    intro y hy hyS
    refine lt_of_le_of_ne (hle y hy.1) fun hyM => hyS ((hmemF hy).1 ?_)
    rw [hl]
    exact ⟨hy.1, fun z hz => (hle z hz).trans hyM.ge⟩
  have heq : ∀ i ∈ I, l (v i) = M * s i := by
    intro i hi
    have h3 := (hmemF (hsv i)).2 (hSI hi)
    rw [hl] at h3
    have h4 : l (s i • v i) = M := le_antisymm (hle _ (hsv i).1) (h3.2 _ (hsv i₀).1)
    rw [map_smul, smul_eq_mul] at h4
    rw [← h4, mul_comm, ← mul_assoc, hss, one_mul]
  have hM0 : 0 < M := by
    have h3 := hlt _ (hsv' i₀) fun hmem => by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
      exact hnegt i₀ j hj.symm
    rw [map_neg, ← hM] at h3
    linarith
  have hnot : ∀ i ∉ I, |l (v i)| < M := by
    intro i hi
    have h3 : ∀ j ∈ I, i ≠ j := fun j hj hij => hi (hij ▸ hj)
    have h4 := hlt _ (hsv i) fun hmem => by
      obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 hmem
      rw [hst, hst] at hij
      exact h3 j hj (htinj _ _ (h2 hij)).symm
    have h5 := hlt _ (hsv' i) fun hmem => by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
      exact hnegt i j hj.symm
    have h6 : |l (s i • v i)| < M := by
      rw [map_neg] at h5
      exact abs_lt.2 ⟨by linarith, h4⟩
    have h7 : |s i| = 1 := by
      by_cases h : 0 ≤ x i <;> simp [s, h]
    rwa [map_smul, smul_eq_mul, abs_mul, h7, one_mul] at h6
  -- evaluation of the functional on the dependence
  have hsum : M * ∑ i ∈ I, |x i| + ∑ i ∈ Iᶜ, x i * l (v i) = 0 := by
    have h3 := congrArg l (mem_dependences.1 hx)
    rw [map_sum, map_zero, ← Finset.sum_add_sum_compl I] at h3
    rw [← h3, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_smul, smul_eq_mul, heq i hi, ← hsx]
      ring
    · exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  rw [sum_abs_lt_half_iff]
  refine lt_of_mul_lt_mul_left (a := M) ?_ hM0.le
  have h3 : ∀ i ∈ Iᶜ, -(x i * l (v i)) ≤ M * |x i| := fun i hi => by
    rw [Finset.mem_compl] at hi
    calc -(x i * l (v i)) ≤ |x i * l (v i)| := neg_le_abs _
      _ = |l (v i)| * |x i| := by rw [abs_mul, mul_comm]
      _ ≤ M * |x i| := mul_le_mul_of_nonneg_right (hnot i hi).le (abs_nonneg _)
  have h4 : M * ∑ i ∈ I, |x i| = ∑ i ∈ Iᶜ, -(x i * l (v i)) := by
    rw [Finset.sum_neg_distrib]
    linarith
  by_cases hzero : ∀ i ∈ Iᶜ, x i = 0
  · exfalso
    have h5 : ∑ i ∈ I, |x i| = 0 := by
      rw [Finset.sum_eq_zero (s := Iᶜ) fun i hi => by rw [hzero i hi, zero_mul, neg_zero]] at h4
      exact (mul_eq_zero.1 h4).resolve_left hM0.ne'
    refine hx0 (funext fun i => ?_)
    by_cases hi : i ∈ I
    · exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).1 h5 i hi)
    · exact hzero i (Finset.mem_compl.2 hi)
  · push Not at hzero
    obtain ⟨i, hi, hi0⟩ := hzero
    rw [h4, Finset.mul_sum]
    refine Finset.sum_lt_sum h3 ⟨i, hi, ?_⟩
    calc -(x i * l (v i)) ≤ |x i * l (v i)| := neg_le_abs _
      _ = |l (v i)| * |x i| := by rw [abs_mul, mul_comm]
      _ < M * |x i| :=
        mul_lt_mul_of_pos_right (hnot i (Finset.mem_compl.1 hi)) (abs_pos.2 hi0)

/-- **The criterion by linear dependences.** Let `v` be a family of `m` vectors, and let
`1 ≤ k ≤ m`. The polytope `csHull v` has `2 m` vertices and is `k`-neighborly as a centrally
symmetric polytope if and only if every sum of `k` of the numbers `|x i|` is less than
`1/2 ∑ i, |x i|`, for every linear dependence `x ≠ 0` of `v`. This is the form of Lemma 2 of
arXiv:math/0606748 (Lemma 3.1 of Linial and Novik) without the choice of a transform. -/
theorem isCsNeighborly_csHull_iff (hk : 1 ≤ k) (hkι : k ≤ Fintype.card ι) :
    ((csHull v).extremePoints ℝ).ncard = 2 * Fintype.card ι ∧ IsCsNeighborly (csHull v) k ↔
      IsSpread (dependences ℝ v) k :=
  ⟨fun h => isSpread_of_isCsNeighborly hk h.1 h.2, fun h =>
    ⟨ncard_extremePoints_csHull_of_isSpread hk hkι h, isCsNeighborly_csHull_of_isSpread hkι h⟩⟩

end Criterion

end TopComb.Polytopes
