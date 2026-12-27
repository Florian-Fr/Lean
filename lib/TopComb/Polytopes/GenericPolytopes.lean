module

public import TopComb.Polytopes.PolarPairing
public import TopComb.Polytopes.ProductFaces
public import TopComb.Polytopes.SimplicialForms

/-!
# Generic points and generic inequalities

* `TopComb.Polytopes.isSimplicial_convexHull_of_generic`: **the convex hull of a finite set of more
  than `d` points in a space of dimension `d` is a simplicial polytope of dimension `d` if no
  hyperplane contains more than `d` of the points**.
* `TopComb.Polytopes.isSimple_of_generic`: **a bounded set given by finitely many linear
  inequalities is a simple polytope if no point satisfies more than `d` of them with equality**;
  `affineDim_of_generic`: its dimension is `d` if it is nonempty.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 0.4.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Points -/

/-- A set of points that does not span the space lies in a hyperplane. -/
theorem exists_functional_eq_of_affineSpan_ne_top {S : Set E} (hne : S.Nonempty)
    (h : affineSpan ℝ S ≠ ⊤) : ∃ l : StrongDual ℝ E, l ≠ 0 ∧ ∃ c, ∀ x ∈ S, l x = c := by
  obtain ⟨p, hp⟩ := hne
  have h1 : vectorSpan ℝ S ≠ ⊤ := fun h' => h
    ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p, subset_affineSpan ℝ S hp⟩).1
      ((direction_affineSpan ℝ S).trans h'))
  obtain ⟨f, hf, hfS⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h1)
  refine ⟨f.toContinuousLinearMap, fun h0 => hf (LinearMap.ext fun x => ?_), f p, fun x hx => ?_⟩
  · exact DFunLike.congr_fun h0 x
  · have h2 := hfS (vsub_mem_vectorSpan ℝ hx hp)
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at h2
    exact h2

variable {S : Finset E}

/-- The convex hull of generic points has full dimension. -/
theorem affineDim_convexHull_of_generic (hS : Module.finrank ℝ E < S.card)
    (h : ∀ (l : StrongDual ℝ E) (c : ℝ), l ≠ 0 →
      {x | x ∈ S ∧ l x = c}.ncard ≤ Module.finrank ℝ E) :
    affineDim (convexHull ℝ (S : Set E)) = Module.finrank ℝ E := by
  have hne : (S : Set E).Nonempty := Finset.coe_nonempty.2 (Finset.card_pos.1 (by omega))
  rw [Polytope.affineDim_convexHull, affineDim_eq_finrank_direction_affineSpan]
  have h1 : affineSpan ℝ (S : Set E) = ⊤ := by
    by_contra h'
    obtain ⟨l, hl, c, hc⟩ := exists_functional_eq_of_affineSpan_ne_top hne h'
    have h2 : {x | x ∈ S ∧ l x = c} = S := by
      ext x
      exact and_iff_left_of_imp fun hx => hc x hx
    have h3 := h l c hl
    rw [h2, ncard_coe_finset] at h3
    omega
  rw [h1, AffineSubspace.direction_top, finrank_top]

/-- **The convex hull of points in general position is simplicial** (G. M. Ziegler, *Lectures on
Polytopes*, Example 0.4). Here `S` has more than `d = dim E` points, and no hyperplane contains more
than `d` of them. -/
theorem isSimplicial_convexHull_of_generic (hS : Module.finrank ℝ E < S.card)
    (h : ∀ (l : StrongDual ℝ E) (c : ℝ), l ≠ 0 →
      {x | x ∈ S ∧ l x = c}.ncard ≤ Module.finrank ℝ E) :
    IsSimplicial (convexHull ℝ (S : Set E)) := by
  have hP : IsPolytope (convexHull ℝ (S : Set E)) := ⟨S, rfl⟩
  have hd := affineDim_convexHull_of_generic hS h
  have htfae := (isSimplicial_tfae hP).out 1 2
  refine htfae.2 fun H hH => ?_
  obtain ⟨l, c, hl, rfl⟩ := exists_functional_of_isFace hH.1 hH.2.1
  have hl0 : l ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy⟩ := hH.2.1
    exact hH.2.2.1 (Subset.antisymm (sep_subset _ _) fun x hx => ⟨hx, hy.2⟩)
  have hHp := hP.of_isFace hH.1
  rw [isSimplex_iff_ncard_extremePoints hHp]
  refine le_antisymm ?_ (faceRank_le_ncard_extremePoints hHp)
  rw [faceRank_of_nonempty hH.2.1, hH.2.2.2, hd]
  have hfin : {x | x ∈ S ∧ l x = c}.Finite := S.finite_toSet.subset fun x hx => hx.1
  refine le_trans (ncard_le_ncard ?_ hfin) (h l c hl0)
  rw [sep_convexHull_eq fun x hx => hl x (subset_convexHull ℝ _ hx)]
  exact extremePoints_convexHull_subset

/-! ### Inequalities -/

variable {ι : Type*} [Finite ι] {l : ι → StrongDual ℝ E} {c : ι → ℝ}

omit [FiniteDimensional ℝ E] in
/-- After a small step in a direction `u` the inequalities that were strict stay strict. -/
theorem exists_pos_add_smul_mem {x : E} (hx : ∀ i, l i x ≤ c i) (u : E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, l i x = c i ∧ l i (x + ε • u) = c i + ε * l i u ∨
      l i (x + ε • u) < c i := by
  have h1 : ∀ i, ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      l i x = c i ∧ l i (x + ε • u) = c i + ε * l i u ∨ l i (x + ε • u) < c i := by
    intro i
    rcases (hx i).eq_or_lt with h | h
    · exact Filter.Eventually.of_forall fun ε => Or.inl ⟨h, by simp [h]⟩
    · have h2 : ContinuousAt (fun ε : ℝ => l i (x + ε • u)) 0 := by fun_prop
      have h3 : ∀ᶠ ε : ℝ in nhds 0, l i (x + ε • u) < c i :=
        h2.eventually_lt continuousAt_const (by simpa using h)
      exact (h3.filter_mono nhdsWithin_le_nhds).mono fun _ => Or.inr
  obtain ⟨ε, h2, h3⟩ := ((Filter.eventually_all.2 h1).and self_mem_nhdsWithin).exists
  exact ⟨ε, h3, h2⟩

omit [FiniteDimensional ℝ E] in
/-- At a vertex of a set given by inequalities, the only vector on which all tight functionals
vanish is `0`. -/
theorem eq_zero_of_mem_extremePoints {v u : E} (hv : v ∈ {x | ∀ i, l i x ≤ c i}.extremePoints ℝ)
    (hu : ∀ i, l i v = c i → l i u = 0) : u = 0 := by
  have key : ∀ u : E, (∀ i, l i v = c i → l i u = 0) → ∃ ε : ℝ, 0 < ε ∧
      ∀ i, l i (v + ε • u) ≤ c i := fun u hu => by
    obtain ⟨ε, hε, h⟩ := exists_pos_add_smul_mem hv.1 u
    refine ⟨ε, hε, fun i => ?_⟩
    rcases h i with ⟨h1, h2⟩ | h1
    · rw [h2, hu i h1, mul_zero, add_zero]
    · exact h1.le
  obtain ⟨ε, hε, h1⟩ := key u hu
  obtain ⟨δ, hδ, h2⟩ := key (-u) fun i hi => by rw [map_neg, hu i hi, neg_zero]
  have h3 : v ∈ openSegment ℝ (v + ε • u) (v + δ • -u) := by
    refine ⟨δ / (ε + δ), ε / (ε + δ), by positivity, by positivity, by
      rw [← add_div, add_comm δ ε, div_self (by positivity)], ?_⟩
    have h4 : ε + δ ≠ 0 := by positivity
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_neg, add_add_add_comm, ← add_smul,
      ← add_div, add_comm δ ε, div_self h4, one_smul,
      show δ / (ε + δ) * ε = ε / (ε + δ) * δ by ring, add_neg_cancel, add_zero]
  have h5 := (mem_extremePoints_iff_left.1 hv).2 _ h1 _ h2 h3
  rw [add_eq_left, smul_eq_zero] at h5
  exact h5.resolve_left hε.ne'

/-- At a vertex of a set given by generic inequalities the tight functionals take prescribed
values at some vector. -/
theorem exists_forall_eq_neg_one {v : E} (hv : v ∈ {x | ∀ i, l i x ≤ c i}.extremePoints ℝ)
    (h : {i | l i v = c i}.ncard ≤ Module.finrank ℝ E) :
    ∃ w : E, ∀ i, l i v = c i → l i w = -1 := by
  have := Fintype.ofFinite {i | l i v = c i}
  let f : E →ₗ[ℝ] ({i | l i v = c i} → ℝ) := LinearMap.pi fun i => (l i).toLinearMap
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    exact fun u hu => eq_zero_of_mem_extremePoints hv fun i hi => congrFun hu ⟨i, hi⟩
  have h1 : Module.finrank ℝ ({i | l i v = c i} → ℝ) = {i | l i v = c i}.ncard := by
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have h2 : Module.finrank ℝ E = Module.finrank ℝ ({i | l i v = c i} → ℝ) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) (h1.trans_le h)
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h2).1 hinj
    fun _ => -1
  exact ⟨w, fun i hi => congrFun hw ⟨i, hi⟩⟩

/-- A nonempty bounded set given by generic inequalities has an interior point. -/
theorem exists_forall_lt_of_generic (hb : Bornology.IsBounded {x | ∀ i, l i x ≤ c i})
    (hne : {x | ∀ i, l i x ≤ c i}.Nonempty)
    (h : ∀ x, {i | l i x = c i}.ncard ≤ Module.finrank ℝ E) : ∃ p, ∀ i, l i p < c i := by
  obtain ⟨v, hv, -⟩ := exists_extremePoint_mem (isPolytope_setOf_forall_le l c hb)
    (isFace_self _) hne
  obtain ⟨w, hw⟩ := exists_forall_eq_neg_one hv (h v)
  obtain ⟨ε, hε, h1⟩ := exists_pos_add_smul_mem hv.1 w
  refine ⟨v + ε • w, fun i => ?_⟩
  rcases h1 i with ⟨h2, h3⟩ | h2
  · rw [h3, hw i h2]
    linarith
  · exact h2

/-- **A nonempty bounded set given by generic inequalities has full dimension.** -/
theorem affineDim_of_generic (hb : Bornology.IsBounded {x | ∀ i, l i x ≤ c i})
    (hne : {x | ∀ i, l i x ≤ c i}.Nonempty)
    (h : ∀ x, {i | l i x = c i}.ncard ≤ Module.finrank ℝ E) :
    affineDim {x | ∀ i, l i x ≤ c i} = Module.finrank ℝ E := by
  obtain ⟨p, hp⟩ := exists_forall_lt_of_generic hb hne h
  refine affineDim_eq_finrank ⟨p, mem_interior.2 ⟨{x | ∀ i, l i x < c i},
    fun x hx i => (hx i).le, ?_, hp⟩⟩
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (l i).continuous continuous_const

/-- **A bounded set given by generic inequalities is a simple polytope** (G. M. Ziegler, *Lectures
on Polytopes*, Example 0.4). Here no point satisfies more than `d = dim E` of the inequalities with
equality. -/
theorem isSimple_of_generic (hb : Bornology.IsBounded {x | ∀ i, l i x ≤ c i})
    (h : ∀ x, {i | l i x = c i}.ncard ≤ Module.finrank ℝ E) :
    IsSimple {x | ∀ i, l i x ≤ c i} := by
  have hP := isPolytope_setOf_forall_le l c hb
  rw [isSimple_iff_ncard_facets_vertex hP]
  intro v hv
  refine le_antisymm ?_ (affineDim_le_ncard_facets_vertex hP hv)
  rw [affineDim_of_generic hb ⟨v, hv.1⟩ h]
  refine le_trans ?_ (h v)
  have h1 : {H | IsFacet {x | ∀ i, l i x ≤ c i} H ∧ v ∈ H} ⊆
      (fun i => {x ∈ {x | ∀ i, l i x ≤ c i} | functionalSub (l i) (c i) x = 0}) ''
        {i | l i v = c i} := by
    rintro H ⟨hH, hvH⟩
    obtain ⟨i, rfl⟩ := exists_inequality_of_isFacet (A := ⊤)
      (g := fun i => functionalSub (l i) (c i))
      (by ext x; simp) hH
    exact ⟨i, by simpa [sub_eq_zero] using hvH.2, rfl⟩
  exact (ncard_le_ncard h1 (toFinite _)).trans (ncard_image_le (toFinite _))

end TopComb.Polytopes
