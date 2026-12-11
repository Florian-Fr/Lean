module

public import TopComb.Unknot.ConeCollapse
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# A simplex collapses onto any of its points

`collapses_convexHull_point`: if `c : Fin (k+1) → E` is affinely independent and `x` lies in
`conv c`, then `conv c ↘ {x}` (used in the last step of Zeeman's Lemma 20, "collapse the base
onto the foot of the arc").

**Proof.** Write `x = ∑ xᵢ cᵢ`. A finite set `T` of indices is *good* if it is nonempty and misses
some `i` with `xᵢ > 0`. For good `T`, the cone `C_T = conv (x, c '' T)` is a simplex. It collapses
from its face `conv (c '' T)` onto `K_T`, the union of its facets through `x`
(`isCollapseCell_coneVerts`). The cones cover `conv c`: in barycentric coordinates
`y = λ x + μ`, with `λ` maximal. Their free parts are disjoint from the other cones of no larger
size. So `collapses_iUnion_cells` removes them in order of decreasing `|T|`.
-/

noncomputable section

open Set Finset

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A cone vertex family `x, q₀, …, q_m` collapses from the face `conv q` onto the facets
through `x`. -/
theorem isCollapseCell_coneVerts [FiniteDimensional ℝ E] {m : ℕ} {x : E} {q : Fin (m + 1) → E}
    (hd : AffineIndependent ℝ (coneVerts x q)) :
    IsCollapseCell (convexHull ℝ (insert x (range q)))
      (⋃ j, convexHull ℝ (insert x (q '' ((Finset.univ.erase j : Finset (Fin (m + 1))) :
        Set (Fin (m + 1)))))) := by
  have h := isCollapseCell_simplex hd
  rwa [range_coneVerts, simplexKept_coneVerts] at h

variable {k : ℕ}

theorem simplexBaryMap_add (p : Fin (k + 1) → E) (u v : Fin (k + 1) → ℝ) :
    simplexBaryMap p (u + v) = simplexBaryMap p u + simplexBaryMap p v := by
  simp only [simplexBaryMap_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem simplexBaryMap_smul (p : Fin (k + 1) → E) (a : ℝ) (u : Fin (k + 1) → ℝ) :
    simplexBaryMap p (a • u) = a • simplexBaryMap p u := by
  simp only [simplexBaryMap_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

section Point

variable {c : Fin (k + 1) → E} {xc : Fin (k + 1) → ℝ}

/-- Points with coordinates `λ xc + μ`, `μ ≥ 0` supported on `T`, lie in the cone over `c '' T`. -/
theorem mem_cone_of_coords (T : Finset (Fin (k + 1))) {a : ℝ}
    {μ : Fin (k + 1) → ℝ} (ha : 0 ≤ a) (hμ : ∀ i, 0 ≤ μ i) (hμT : ∀ i ∉ T, μ i = 0)
    (hsum : a + ∑ i, μ i = 1) :
    simplexBaryMap c (a • xc + μ) ∈ convexHull ℝ (insert (simplexBaryMap c xc) (c '' (T : Set (Fin (k + 1))))) := by
  rcases (Finset.sum_nonneg fun i _ => hμ i : 0 ≤ ∑ i, μ i).eq_or_lt with h0 | hpos
  · -- `μ = 0`, the point is `x`
    have hμ0 : μ = 0 := by
      funext i
      exact le_antisymm ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hμ j).1 h0.symm i
        (Finset.mem_univ i)).le (hμ i)
    have ha1 : a = 1 := by linarith
    subst hμ0
    rw [ha1, one_smul, add_zero]
    exact subset_convexHull ℝ _ (Set.mem_insert _ _)
  · set s := ∑ i, μ i
    have hTne : T.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : ∀ i, μ i = 0 := fun i => hμT i (by simp [h])
      simp [s, this] at hpos
    have hne : (c '' (T : Set (Fin (k + 1)))).Nonempty := (hTne.coe_sort.elim fun j => ⟨_, j, j.2, rfl⟩)
    rw [convexHull_insert hne, mem_convexJoin]
    refine ⟨simplexBaryMap c xc, Set.mem_singleton _, simplexBaryMap c (s⁻¹ • μ), ?_, ?_⟩
    · rw [convexHull_image_eq]
      refine ⟨s⁻¹ • μ, ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩, rfl⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.2 hpos.le) (hμ i)
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact inv_mul_cancel₀ hpos.ne'
      · simp [hμT i hi]
    · refine ⟨a, s, ha, hpos.le, hsum, ?_⟩
      rw [simplexBaryMap_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, simplexBaryMap_add, simplexBaryMap_smul]

/-- Conversely, points of the cone over `c '' T` (for nonempty `T`) have such coordinates. -/
theorem exists_coords_of_mem_cone {T : Finset (Fin (k + 1))}
    (hT : T.Nonempty) {y : E}
    (hy : y ∈ convexHull ℝ (insert (simplexBaryMap c xc) (c '' (T : Set (Fin (k + 1)))))) :
    ∃ a μ, 0 ≤ a ∧ (∀ i, 0 ≤ μ i) ∧ (∀ i ∉ T, μ i = 0) ∧ a + ∑ i, μ i = 1 ∧
      y = simplexBaryMap c (a • xc + μ) := by
  have hne : (c '' (T : Set (Fin (k + 1)))).Nonempty := (hT.coe_sort.elim fun j => ⟨_, j, j.2, rfl⟩)
  rw [convexHull_insert hne, mem_convexJoin] at hy
  obtain ⟨_, rfl, z, hz, a, b, ha, hb, hab, rfl⟩ := hy
  rw [convexHull_image_eq] at hz
  obtain ⟨w, ⟨⟨hw0, hw1⟩, hwT⟩, rfl⟩ := hz
  refine ⟨a, b • w, ha, fun i => mul_nonneg hb (hw0 i), fun i hi => by simp [hwT i hi], ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw1, mul_one, hab]
  · rw [simplexBaryMap_add, simplexBaryMap_smul, simplexBaryMap_smul]

end Point

/-- **A simplex collapses onto any of its points.** -/
theorem collapses_convexHull_point [FiniteDimensional ℝ E] {c : Fin (k + 1) → E}
    (hc : AffineIndependent ℝ c) {x : E} (hx : x ∈ convexHull ℝ (range c)) :
    Collapses (convexHull ℝ (range c)) {x} := by
  classical
  rw [← simplexBaryMap_image_modelSimplex] at hx
  obtain ⟨xc, hxc, rfl⟩ := hx
  set x := simplexBaryMap c xc
  -- good index sets
  let Good : Finset (Fin (k + 1)) → Prop := fun T => T.Nonempty ∧ ∃ i ∉ T, 0 < xc i
  let G := {T : Finset (Fin (k + 1)) // Good T}
  let C : G → Set E := fun T => convexHull ℝ (insert x (c '' (T.1 : Set (Fin (k + 1)))))
  let K : G → Set E := fun T =>
    ⋃ j ∈ T.1, convexHull ℝ (insert x (c '' ((T.1.erase j : Finset _) : Set (Fin (k + 1)))))
  -- the cells are collapse cells
  have hC : ∀ T : G, IsCollapseCell (C T) (K T) := by
    rintro ⟨T, hTne, i₀, hi₀T, hi₀⟩
    obtain ⟨m, hm⟩ : ∃ m, T.card = m + 1 := ⟨T.card - 1, by have := hTne.card_pos; omega⟩
    let emb := T.orderEmbOfFin hm
    let q : Fin (m + 1) → E := c ∘ emb
    have hrange : range q = c '' (T : Set (Fin (k + 1))) := by
      rw [Set.range_comp, range_orderEmbOfFin]
    have himage : ∀ j, q '' ((Finset.univ.erase j : Finset (Fin (m + 1))) : Set (Fin (m + 1))) =
        c '' ((T.erase (emb j) : Finset _) : Set (Fin (k + 1))) := by
      intro j
      ext y
      simp only [Set.mem_image, Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
        Set.mem_singleton_iff, true_and, Finset.mem_coe, q, Function.comp_apply]
      constructor
      · rintro ⟨l, hl, rfl⟩
        exact ⟨emb l, ⟨Finset.orderEmbOfFin_mem T hm l, fun h => hl (emb.injective h)⟩, rfl⟩
      · rintro ⟨i, ⟨hiT, hij⟩, rfl⟩
        have : i ∈ range emb := by rw [range_orderEmbOfFin]; exact hiT
        obtain ⟨l, rfl⟩ := this
        exact ⟨l, fun h => hij (by rw [h]), rfl⟩
    -- independence of the cone vertices
    have hd : AffineIndependent ℝ (coneVerts x q) := by
      refine AffineIndependent.affineIndependent_of_notMem_span (i := 0) ?_ ?_
      · have hq : AffineIndependent ℝ q := hc.comp_embedding emb.toEmbedding
        let ψ : {y : Fin (m + 2) // y ≠ 0} ↪ Fin (m + 1) :=
          ⟨fun y => y.1.pred y.2, fun a b h => Subtype.ext (Fin.pred_inj.1 h)⟩
        have : (fun y : {y : Fin (m + 2) // y ≠ 0} => coneVerts x q y) = q ∘ ψ := by
          funext y
          simp only [Function.comp_apply, ψ]
          conv_lhs => rw [← Fin.succ_pred y.1 y.2]
          rfl
        rw [this]
        exact hq.comp_embedding ψ
      · intro hspan
        have himg : coneVerts x q '' {y | y ≠ 0} = c '' (T : Set (Fin (k + 1))) := by
          rw [← hrange]
          ext z
          constructor
          · rintro ⟨y, hy, rfl⟩
            rw [← Fin.succ_pred y hy]
            exact ⟨_, rfl⟩
          · rintro ⟨l, rfl⟩
            exact ⟨l.succ, Fin.succ_ne_zero l, rfl⟩
        have hxeq : x = Finset.univ.affineCombination ℝ c xc := simplexBaryMap_eq_affineCombination c hxc.2
        rw [himg, show coneVerts x q 0 = x from rfl, hxeq] at hspan
        have := hc.eq_zero_of_affineCombination_mem_affineSpan (by simpa using hxc.2) hspan
          (Finset.mem_univ i₀) (by simpa using hi₀T)
        exact hi₀.ne' this
    have h := isCollapseCell_coneVerts hd
    rw [hrange] at h
    convert h using 1
    ext y
    simp only [K, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j, hj, hy⟩
      have : j ∈ range emb := by rw [range_orderEmbOfFin]; exact hj
      obtain ⟨l, rfl⟩ := this
      exact ⟨l, by rwa [himage l]⟩
    · rintro ⟨l, hy⟩
      exact ⟨emb l, Finset.orderEmbOfFin_mem T hm l, by rwa [himage l] at hy⟩
  have hfin : Finite G := Subtype.finite
  -- coordinates of points of a cone
  have hcoords := fun (T : G) {y : E} (hy : y ∈ C T) =>
    exists_coords_of_mem_cone (c := c) T.2.1 hy
  have hmodel : ∀ a (μ : Fin (k + 1) → ℝ), 0 ≤ a → (∀ i, 0 ≤ μ i) → a + ∑ i, μ i = 1 →
      a • xc + μ ∈ modelSimplex k := by
    intro a μ ha hμ hs
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hxc.1 i)) (hμ i), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hxc.2, mul_one, hs]
  -- a free point has all `μ` coordinates on `T` positive
  have hfreepos : ∀ (T : G) {y : E} (a : ℝ) (μ : Fin (k + 1) → ℝ), 0 ≤ a → (∀ i, 0 ≤ μ i) →
      (∀ i ∉ T.1, μ i = 0) → a + ∑ i, μ i = 1 → y = simplexBaryMap c (a • xc + μ) → y ∉ K T →
      ∀ j ∈ T.1, 0 < μ j := by
    intro T y a μ ha hμ hμT hs hy hyK j hj
    refine lt_of_le_of_ne (hμ j) fun hj0 => hyK (mem_iUnion₂.2 ⟨j, hj, ?_⟩)
    rw [hy]
    refine mem_cone_of_coords _ ha hμ (fun i hi => ?_) hs
    by_cases hij : i = j
    · rw [hij, ← hj0]
    · exact hμT i fun hiT => hi (Finset.mem_erase.2 ⟨hij, hiT⟩)
  have h := collapses_iUnion_cells C K (fun T => T.1.card) hC (Y := {x}) isClosed_singleton ?_ ?_ ?_
  · convert h using 1
    -- the cones and `{x}` cover the simplex
    apply Set.Subset.antisymm
    · rw [← simplexBaryMap_image_modelSimplex]
      rintro _ ⟨yc, hyc, rfl⟩
      let P := Finset.univ.filter fun i => 0 < xc i
      have hPne : P.Nonempty := by
        by_contra hP
        rw [Finset.not_nonempty_iff_eq_empty] at hP
        have : ∀ i, xc i = 0 := fun i => le_antisymm (by
          by_contra hlt
          have : i ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_not_ge hlt⟩
          simp [hP] at this) (hxc.1 i)
        have h2 := hxc.2
        simp only [this, Finset.sum_const_zero] at h2
        exact zero_ne_one h2
      obtain ⟨i₀, hi₀P, hi₀min⟩ := P.exists_min_image (fun i => yc i / xc i) hPne
      have hi₀ : 0 < xc i₀ := (Finset.mem_filter.1 hi₀P).2
      set a := yc i₀ / xc i₀
      have ha : 0 ≤ a := div_nonneg (hyc.1 i₀) hi₀.le
      let μ : Fin (k + 1) → ℝ := yc - a • xc
      have hμ : ∀ i, 0 ≤ μ i := by
        intro i
        simp only [μ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
        by_cases hi : 0 < xc i
        · have := hi₀min i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
          rwa [le_div_iff₀ hi] at this
        · rw [le_antisymm (not_lt.1 hi) (hxc.1 i), mul_zero]
          exact hyc.1 i
      have hμi₀ : μ i₀ = 0 := by
        simp only [μ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a, div_mul_cancel₀ _ hi₀.ne',
          sub_self]
      have hsum : a + ∑ i, μ i = 1 := by
        simp only [μ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hxc.2, hyc.2, mul_one]
        ring
      have hyeq : yc = a • xc + μ := by
        funext i
        simp [μ]
      let T := Finset.univ.filter fun i => μ i ≠ 0
      by_cases hT : T.Nonempty
      · have hgood : Good T := ⟨hT, i₀, by simp [T, hμi₀], hi₀⟩
        refine Or.inr (mem_iUnion.2 ⟨⟨T, hgood⟩, ?_⟩)
        rw [hyeq]
        exact mem_cone_of_coords T ha hμ (fun i hi => by
          by_contra h
          exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) hsum
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        have hμ0 : μ = 0 := by
          funext i
          by_contra h
          have : i ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
          simp [hT] at this
        have ha1 : a = 1 := by simpa [hμ0] using hsum
        left
        rw [hyeq, hμ0, ha1, one_smul, add_zero]
        rfl
    · refine union_subset ?_ (iUnion_subset fun T => ?_)
      · rw [Set.singleton_subset_iff, ← simplexBaryMap_image_modelSimplex]
        exact ⟨xc, hxc, rfl⟩
      · refine convexHull_min (insert_subset_iff.2 ⟨?_, ?_⟩) (convex_convexHull ℝ _)
        · rw [← simplexBaryMap_image_modelSimplex]
          exact ⟨xc, hxc, rfl⟩
        · rintro _ ⟨i, -, rfl⟩
          exact subset_convexHull ℝ _ ⟨i, rfl⟩
  · -- (h1) kept parts
    rintro T y hy
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
    by_cases hne : (T.1.erase j).Nonempty
    · have hgood : Good (T.1.erase j) :=
        ⟨hne, T.2.2.choose, fun h => T.2.2.choose_spec.1 (Finset.mem_of_mem_erase h),
          T.2.2.choose_spec.2⟩
      refine Or.inr (mem_iUnion₂.2 ⟨⟨T.1.erase j, hgood⟩, ?_, hyj⟩)
      exact Finset.card_erase_lt_of_mem hj
    · left
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.coe_empty, Set.image_empty, insert_empty_eq, convexHull_singleton] at hyj
      exact hyj
  · -- (h2) free parts miss the other cones of no larger size
    rintro T T' hne hcard
    refine Set.eq_empty_iff_forall_notMem.2 fun y ⟨⟨hyC, hyK⟩, hyC'⟩ => ?_
    obtain ⟨a, μ, ha, hμ, hμT, hs, hy⟩ := hcoords T hyC
    obtain ⟨a', μ', ha', hμ', hμT', hs', hy'⟩ := hcoords T' hyC'
    have hpos := hfreepos T a μ ha hμ hμT hs hy hyK
    have heq : a • xc + μ = a' • xc + μ' :=
      injOn_simplexBaryMap hc (hmodel a μ ha hμ hs) (hmodel a' μ' ha' hμ' hs') (hy.symm.trans hy')
    -- an index of `T` outside `T'`
    obtain ⟨j, hjT, hjT'⟩ : ∃ j ∈ T.1, j ∉ T'.1 := by
      by_contra h
      push Not at h
      have hsub : T.1 ⊆ T'.1 := fun j hj => h j hj
      exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard).symm)
    obtain ⟨i, hiT, hi⟩ := T.2.2
    have hi_eq := congrFun heq i
    have hj_eq := congrFun heq j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hμT i hiT, hμT' j hjT', add_zero]
      at hi_eq hj_eq
    have haa' : a' ≤ a := by nlinarith [hμ' i]
    have : μ j ≤ 0 := by nlinarith [hxc.1 j]
    exact absurd (hpos j hjT) (not_lt.2 this)
  · -- (h3) free parts miss `{x}`
    rintro T
    refine Set.eq_empty_iff_forall_notMem.2 fun y ⟨⟨_, hyK⟩, hyx⟩ => hyK ?_
    rw [Set.mem_singleton_iff.1 hyx]
    obtain ⟨j, hj⟩ := T.2.1
    exact mem_iUnion₂.2 ⟨j, hj, subset_convexHull ℝ _ (Set.mem_insert _ _)⟩

end TopComb
