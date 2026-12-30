module

public import TopComb.GNumbers.JoinBoundaries
public import TopComb.Polytopes.GaleConvexPosition
public import TopComb.Polytopes.InteriorPoints
public import TopComb.Polytopes.Joins

/-!
# Simplicial polytopes whose boundary is a join of boundaries of simplices

* `TopComb.GNumbers.IsNaturalEmbedding L P p`: the map `p` identifies the complex `L` with the
  boundary complex of the simplicial polytope `P`. This is the natural embedding of `L` in Section 2
  of arXiv:2604.16905.
* `TopComb.GNumbers.IsNaturalEmbedding.exists_facet_functional`: for a natural embedding of
  `joinBoundary a b c` and one vertex in each of the three blocks there is an affine functional that
  is positive at these three vertices and zero at all other vertices.
* `TopComb.GNumbers.isNaturalEmbedding_of_functionals`: the converse: if there are such functionals
  and the sum of the points of each block is zero, then the points are the vertices of a simplicial
  polytope with boundary complex `joinBoundary a b c`.
* `TopComb.GNumbers.joinVertex d a b c`: the points
  `e_1, …, e_{a-1}, -∑ e_i; e_a, …, e_{a+b-2}, -∑ e_i; e_{a+b-1}, …, e_d, -∑ e_i` of `ℝ^d`, where
  `d = (a - 1) + (b - 1) + (c - 1)` and each sum is over the unit vectors of its block.
* `TopComb.GNumbers.isNaturalEmbedding_joinVertex`: **these points are the vertices of a simplicial
  polytope with boundary complex `joinBoundary a b c`**, and
  `TopComb.GNumbers.zero_mem_interior_joinPolytope`: the origin is an interior point.

For `a = b = 2 m + 1` and `c = 3` this is the realization in the proof of Corollary 6.11 of
arXiv:2604.16905.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Polytope TopComb.Polytopes Convex Finset

namespace TopComb.GNumbers

/-! ### Natural embeddings -/

section Natural

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Natural embeddings.** The map `p` is a bijection from the vertices of the complex `L` to the
vertices of the simplicial polytope `P`, and a set is a face of `L` if and only if its image is a
face of the boundary complex of `P`. -/
structure IsNaturalEmbedding (L : PreAbstractSimplicialComplex ι) (P : Set E) (p : ι → E) :
    Prop where
  isPolytope : IsPolytope P
  isSimplicial : IsSimplicial P
  injective : Function.Injective p
  range_eq : Set.range p = P.extremePoints ℝ
  mem_iff : ∀ σ : Finset ι, σ ∈ L ↔ σ.map ⟨p, injective⟩ ∈ boundaryComplex P

end Natural

/-! ### Facet functionals -/

section Functionals

variable {a b c : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set with one vertex in each of the three blocks. -/
def joinTransversal (t : Fin a × Fin b × Fin c) : Finset (Fin a ⊕ Fin b ⊕ Fin c) :=
  {.inl t.1, .inr (.inl t.2.1), .inr (.inr t.2.2)}

/-- The complements of the transversals are faces, and no other element can be added. -/
theorem compl_joinTransversal_mem (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hn : 4 ≤ a + b + c) (t : Fin a × Fin b × Fin c) :
    (joinTransversal t)ᶜ ∈ joinBoundary a b c := by
  rw [mem_joinBoundary ha hb hc]
  refine ⟨?_, ⟨t.1, ?_⟩, ⟨t.2.1, ?_⟩, ⟨t.2.2, ?_⟩⟩
  · rw [← card_pos, card_compl]
    have h1 : (joinTransversal t).card ≤ 3 := card_le_three
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  all_goals rw [notMem_compl]; simp [joinTransversal]

theorem insert_compl_joinTransversal_notMem (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (t : Fin a × Fin b × Fin c) {v : Fin a ⊕ Fin b ⊕ Fin c} (hv : v ∈ joinTransversal t) :
    insert v (joinTransversal t)ᶜ ∉ joinBoundary a b c := by
  rw [mem_joinBoundary ha hb hc]
  rintro ⟨-, ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
  simp only [joinTransversal, mem_insert, mem_singleton, mem_compl, not_or] at hv hx hy hz
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨hz1, hz2⟩ := hz
  rcases hv with rfl | rfl | rfl <;> simp_all

/-- **Facet functionals.** For a natural embedding of the join and one vertex in each block there is
an affine functional that is positive at the three vertices and zero at all other vertices. -/
theorem IsNaturalEmbedding.exists_facet_functional (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hn : 4 ≤ a + b + c) {P : Set E} {p : Fin a ⊕ Fin b ⊕ Fin c → E}
    (h : IsNaturalEmbedding (joinBoundary a b c) P p) (t : Fin a × Fin b × Fin c) :
    ∃ (l : StrongDual ℝ E) (r : ℝ), (∀ v ∈ joinTransversal t, 0 < l (p v) + r) ∧
      ∀ v ∉ joinTransversal t, l (p v) + r = 0 := by
  have hv (v) : p v ∈ P := extremePoints_subset (h.range_eq.le (Set.mem_range_self v))
  obtain ⟨-, -, G, hG, hGP, hsub⟩ := mem_boundaryComplex.mp
    ((h.mem_iff _).mp (compl_joinTransversal_mem ha hb hc hn t))
  have hsub' : ∀ v ∉ joinTransversal t, p v ∈ G := fun v hv => hsub (by
    rw [mem_coe, mem_map]
    exact ⟨v, mem_compl.mpr hv, rfl⟩)
  obtain ⟨l, r, hl, hGl⟩ := isFace_iff_exists_functional.mp hG
  refine ⟨-l, r, fun v hvt => ?_, fun v hvt => ?_⟩
  · have h1 : l (p v) ≠ r := fun h1 => insert_compl_joinTransversal_notMem ha hb hc t hvt
      ((h.mem_iff _).mpr (mem_boundaryComplex.mpr
        ⟨(insert_nonempty _ _).map, ?_, G, hG, hGP, ?_⟩))
    · have := lt_of_le_of_ne (hl _ (hv v)) h1
      rw [neg_apply]
      linarith
    · rw [coe_map, ← h.range_eq]
      exact Set.image_subset_range _ _
    · rw [coe_map]
      rintro _ ⟨w, hw, rfl⟩
      rcases mem_insert.mp (mem_coe.mp hw) with rfl | hw
      · exact hGl ▸ ⟨hv w, h1⟩
      · exact hsub' w (mem_compl.mp hw)
  · have h1 := hsub' v hvt
    rw [hGl] at h1
    rw [neg_apply, h1.2]
    ring

theorem exists_joinTransversal (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    {v w : Fin a ⊕ Fin b ⊕ Fin c} (hvw : v ≠ w) :
    ∃ t : Fin a × Fin b × Fin c, w ∈ joinTransversal t ∧ v ∉ joinTransversal t := by
  have hex {n : ℕ} (hn : 2 ≤ n) (x : Fin n) : ∃ x', x' ≠ x := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    exact exists_ne x
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin a, ∀ x, v = .inl x → x₀ ≠ x := by
    rcases v with x | v
    · obtain ⟨x', hx'⟩ := hex ha x
      exact ⟨x', fun y hy => by rwa [← Sum.inl.inj hy]⟩
    · exact ⟨⟨0, by omega⟩, fun y hy => by simp at hy⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin b, ∀ y, v = .inr (.inl y) → y₀ ≠ y := by
    rcases v with x | y | z
    · exact ⟨⟨0, by omega⟩, fun y hy => by simp at hy⟩
    · obtain ⟨y', hy'⟩ := hex hb y
      exact ⟨y', fun w hw => by rwa [← Sum.inl.inj (Sum.inr.inj hw)]⟩
    · exact ⟨⟨0, by omega⟩, fun y hy => by simp at hy⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Fin c, ∀ z, v = .inr (.inr z) → z₀ ≠ z := by
    rcases v with x | y | z
    · exact ⟨⟨0, by omega⟩, fun y hy => by simp at hy⟩
    · exact ⟨⟨0, by omega⟩, fun y hy => by simp at hy⟩
    · obtain ⟨z', hz'⟩ := hex hc z
      exact ⟨z', fun w hw => by rwa [← Sum.inr.inj (Sum.inr.inj hw)]⟩
  have key (x y z) (h1 : v ≠ .inl x) (h2 : v ≠ .inr (.inl y)) (h3 : v ≠ .inr (.inr z)) :
      v ∉ joinTransversal (x, y, z) := by simp [joinTransversal, h1, h2, h3]
  have h1 : v ≠ .inl x₀ := fun h => hx₀ _ h rfl
  have h2 : v ≠ .inr (.inl y₀) := fun h => hy₀ _ h rfl
  have h3 : v ≠ .inr (.inr z₀) := fun h => hz₀ _ h rfl
  rcases w with x | y | z
  · exact ⟨(x, y₀, z₀), by simp [joinTransversal], key _ _ _ hvw h2 h3⟩
  · exact ⟨(x₀, y, z₀), by simp [joinTransversal], key _ _ _ h1 hvw h3⟩
  · exact ⟨(x₀, y₀, z), by simp [joinTransversal], key _ _ _ h1 h2 hvw⟩

variable [FiniteDimensional ℝ E]

/-- **Polytopes from facet functionals.** Let `p` be a map from the vertices of the join such that
the sum of the points of each block is zero, and for one vertex in each block there is an affine
functional that is positive at these three points and zero at the others. Then `p` is a natural
embedding of the join, for the convex hull of the points. -/
theorem isNaturalEmbedding_of_functionals (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    {p : Fin a ⊕ Fin b ⊕ Fin c → E}
    (hp : ∀ t : Fin a × Fin b × Fin c, ∃ (l : StrongDual ℝ E) (r : ℝ),
      (∀ v ∈ joinTransversal t, 0 < l (p v) + r) ∧ ∀ v ∉ joinTransversal t, l (p v) + r = 0)
    (h1 : ∑ x, p (.inl x) = 0) (h2 : ∑ y, p (.inr (.inl y)) = 0)
    (h3 : ∑ z, p (.inr (.inr z)) = 0) :
    IsNaturalEmbedding (joinBoundary a b c) (convexHull ℝ (Set.range p)) p := by
  choose l r hpos hzero using hp
  have hnonneg (t) (v) : 0 ≤ l t (p v) + r t := by
    by_cases hv : v ∈ joinTransversal t
    · exact (hpos t v hv).le
    · exact (hzero t v hv).ge
  -- the points are in convex position
  have hconv : ConvexIndependent ℝ p := by
    intro s v hv
    by_contra hvs
    have : Nonempty (Fin a × Fin b × Fin c) :=
      ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩
    choose! τ hτ1 hτ2 using fun w (hw : v ≠ w) => exists_joinTransversal ha hb hc hw
    let f : E → ℝ := fun x => ∑ w ∈ univ.erase v, (l (τ w) x + r (τ w))
    have hf : ConvexOn ℝ Set.univ fun x => -f x := by
      refine ⟨convex_univ, fun x _ y _ s t _ _ hst => le_of_eq ?_⟩
      simp only [f, map_add, map_smul, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      linear_combination (∑ w ∈ univ.erase v, r (τ w)) * hst
    have hsub : p '' s ⊆ {x ∈ Set.univ | -f x < 0} := by
      rintro _ ⟨w, hw, rfl⟩
      have hwv : v ≠ w := fun h => hvs (h ▸ hw)
      refine ⟨Set.mem_univ _, neg_lt_zero.mpr ?_⟩
      exact Finset.sum_pos' (fun u _ => hnonneg _ _)
        ⟨w, mem_erase.mpr ⟨hwv.symm, mem_univ _⟩, hpos _ _ (hτ1 w hwv)⟩
    have h4 := (convexHull_min hsub (hf.convex_lt 0) hv).2
    have h5 : f (p v) = 0 := Finset.sum_eq_zero fun w hw =>
      hzero _ _ (hτ2 w (ne_of_mem_erase hw).symm)
    rw [h5, neg_zero] at h4
    exact lt_irrefl _ h4
  obtain ⟨hinj, hext⟩ := convexIndependent_iff_extremePoints.mp hconv
  have hP : IsPolytope (convexHull ℝ (Set.range p)) := isPolytope_convexHull_range p
  have hmem (v) : p v ∈ convexHull ℝ (Set.range p) := subset_convexHull ℝ _ ⟨v, rfl⟩
  -- a proper face contains no block
  have hface {G : Set E} (hG : IsFace (convexHull ℝ (Set.range p)) G)
      (hGP : G ≠ convexHull ℝ (Set.range p)) :
      ∃ t : Fin a × Fin b × Fin c, ∀ v ∈ joinTransversal t, p v ∉ G := by
    obtain ⟨m, M, hm, hGm⟩ := isFace_iff_exists_functional.mp hG
    have hcontra (hM : M = 0) : False := by
      have hblock {n : ℕ} (q : Fin n → E) (hq : ∀ x, q x ∈ convexHull ℝ (Set.range p))
          (hs : ∑ x, q x = 0) (x : Fin n) : m (q x) = 0 := by
        have h4 : ∑ x, m (q x) = 0 := by rw [← map_sum, hs, map_zero]
        exact (Finset.sum_eq_zero_iff_of_nonpos fun x _ => hM ▸ hm _ (hq x)).mp h4 x (mem_univ x)
      refine hGP ?_
      rw [hGm]
      refine Set.Subset.antisymm (Set.sep_subset _ _) fun x hx => ⟨hx, ?_⟩
      rw [hM]
      refine convexHull_min (t := {x | m x = 0}) ?_
        (convex_hyperplane m.toLinearMap.isLinear 0) hx
      rintro _ ⟨x | y | z, rfl⟩
      · exact hblock (fun x => p (.inl x)) (fun x => hmem _) h1 x
      · exact hblock (fun y => p (.inr (.inl y))) (fun x => hmem _) h2 y
      · exact hblock (fun z => p (.inr (.inr z))) (fun x => hmem _) h3 z
    have hex {n : ℕ} (hn : 2 ≤ n) (q : Fin n → E) (hq : ∀ x, q x ∈ convexHull ℝ (Set.range p))
        (hs : ∑ x, q x = 0) : ∃ x, q x ∉ G := by
      by_contra! h4
      have h5 : ∑ x, m (q x) = 0 := by rw [← map_sum, hs, map_zero]
      have h6 (x) : m (q x) = M := (hGm ▸ h4 x : q x ∈ {x ∈ _ | m x = M}).2
      simp only [h6, sum_const, card_univ, Fintype.card_fin, smul_eq_zero] at h5
      exact hcontra (h5.resolve_left (by omega))
    obtain ⟨x, hx⟩ := hex ha _ (fun x => hmem (.inl x)) h1
    obtain ⟨y, hy⟩ := hex hb _ (fun y => hmem (.inr (.inl y))) h2
    obtain ⟨z, hz⟩ := hex hc _ (fun z => hmem (.inr (.inr z))) h3
    refine ⟨(x, y, z), fun v hv => ?_⟩
    simp only [joinTransversal, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  refine ⟨hP, fun G hG hGP => ?_, hinj, hext.symm, fun σ => ?_⟩
  · -- the vertices of a proper face are affinely independent
    obtain ⟨t, ht⟩ := hface hG hGP
    rw [affineIndependent_iff]
    rintro s w hw0 hw1 ⟨e, he, heG⟩ hes
    obtain ⟨v, rfl⟩ := hext.le he
    obtain ⟨t', hv, ht'⟩ : ∃ t' : Fin a × Fin b × Fin c, v ∈ joinTransversal t' ∧
        ∀ v' ∈ joinTransversal t', p v' ∈ G → v' = v := by
      obtain ⟨x, y, z⟩ := t
      have hx : p (.inl x) ∉ G := ht _ (by simp [joinTransversal])
      have hy : p (.inr (.inl y)) ∉ G := ht _ (by simp [joinTransversal])
      have hz : p (.inr (.inr z)) ∉ G := ht _ (by simp [joinTransversal])
      rcases v with x' | y' | z'
      · refine ⟨(x', y, z), by simp [joinTransversal], fun v' hv' hG' => ?_⟩
        simp only [joinTransversal, mem_insert, mem_singleton] at hv'
        rcases hv' with rfl | rfl | rfl
        exacts [rfl, absurd hG' hy, absurd hG' hz]
      · refine ⟨(x, y', z), by simp [joinTransversal], fun v' hv' hG' => ?_⟩
        simp only [joinTransversal, mem_insert, mem_singleton] at hv'
        rcases hv' with rfl | rfl | rfl
        exacts [absurd hG' hx, rfl, absurd hG' hz]
      · refine ⟨(x, y, z'), by simp [joinTransversal], fun v' hv' hG' => ?_⟩
        simp only [joinTransversal, mem_insert, mem_singleton] at hv'
        rcases hv' with rfl | rfl | rfl
        exacts [absurd hG' hx, absurd hG' hy, rfl]
    have h4 : ∑ e ∈ s, w e * (l t' e + r t') = 0 := by
      have h5 := congrArg (l t') hw1
      simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h5
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h5, zero_add]
      rw [show ∑ e ∈ s, w e = 0 from hw0, zero_mul]
    rw [Finset.sum_eq_single_of_mem _ hes fun e _ hne => ?_] at h4
    · exact (mul_eq_zero.mp h4).resolve_right (hpos t' v hv).ne'
    · obtain ⟨e, he', heG'⟩ := e
      obtain ⟨v', rfl⟩ := hext.le he'
      have : v' ∉ joinTransversal t' := fun h => hne (Subtype.ext (congrArg p (ht' v' h heG')))
      rw [hzero t' v' this, mul_zero]
  · rw [mem_joinBoundary (by omega) (by omega) (by omega), mem_boundaryComplex, map_nonempty,
      coe_map, hext]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
      refine ⟨Set.image_subset_range _ _, {q ∈ convexHull ℝ (Set.range p) |
        (-l (x, y, z)) q = r (x, y, z)}, isFace_iff_exists_functional.mpr
          ⟨-l (x, y, z), r (x, y, z), fun q hq => ?_, rfl⟩, fun h => ?_, ?_⟩
      · refine convexHull_min (t := {q | (-l (x, y, z)) q ≤ r (x, y, z)}) ?_
          (convex_halfSpace_le (-l (x, y, z)).toLinearMap.isLinear _) hq
        rintro _ ⟨v, rfl⟩
        have := hnonneg (x, y, z) v
        rw [Set.mem_ofPred_eq, neg_apply]
        linarith
      · have h4 := (h.ge (hmem (.inl x))).2
        have h5 := hpos (x, y, z) (.inl x) (by simp [joinTransversal])
        rw [neg_apply] at h4
        linarith
      · rintro _ ⟨v, hv, rfl⟩
        have h5 : v ∉ joinTransversal (x, y, z) := fun h => by
          simp only [joinTransversal, mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl
          exacts [hx hv, hy hv, hz hv]
        have h6 := hzero _ _ h5
        refine ⟨hmem v, ?_⟩
        rw [neg_apply]
        change -(l (x, y, z)) (p v) = _
        linarith
    · rintro ⟨-, G, hG, hGP, hsub⟩
      obtain ⟨⟨x, y, z⟩, ht⟩ := hface hG hGP
      exact ⟨⟨x, fun h => ht _ (by simp [joinTransversal]) (hsub ⟨_, h, rfl⟩)⟩,
        ⟨y, fun h => ht _ (by simp [joinTransversal]) (hsub ⟨_, h, rfl⟩)⟩,
        ⟨z, fun h => ht _ (by simp [joinTransversal]) (hsub ⟨_, h, rfl⟩)⟩⟩

end Functionals

/-! ### The realization by unit vectors -/

section Realization

/-- The `i`-th vertex of the simplex with the vertices `e_{s+1}, …, e_{s+n-1}, -(e_{s+1} + ⋯ +
e_{s+n-1})` in `ℝ^d`. The coordinates are numbered from `0`. -/
def blockVertex (d s : ℕ) {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => if (i : ℕ) + 1 < n then if (j : ℕ) = s + i then 1 else 0
    else if s ≤ j ∧ (j : ℕ) + 1 < s + n then -1 else 0

theorem blockVertex_apply (d s : ℕ) {n : ℕ} (i : Fin n) (j : Fin d) : blockVertex d s i j =
    if (i : ℕ) + 1 < n then if (j : ℕ) = s + i then 1 else 0
    else if s ≤ j ∧ (j : ℕ) + 1 < s + n then -1 else 0 := rfl

/-- The vertices other than the last one are unit vectors. -/
theorem blockVertex_eq_single {d s n : ℕ} {i : Fin n} (hi : (i : ℕ) + 1 < n) (hd : s + i < d) :
    blockVertex d s i = EuclideanSpace.single ⟨s + i, hd⟩ 1 := by
  ext j
  rw [blockVertex_apply, ite_eq_left hi, PiLp.single_apply]
  exact if_congr (by rw [Fin.ext_iff]) rfl rfl

theorem sum_blockVertex (d s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin n, blockVertex d s i = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_castSucc]
  simp only [blockVertex_apply, Fin.val_castSucc, Fin.val_last, lt_irrefl, ite_false,
    Nat.add_lt_add_iff_right, Fin.is_lt, ite_true]
  by_cases hj : s ≤ j ∧ (j : ℕ) < s + n
  · rw [Finset.sum_eq_single (⟨j - s, by omega⟩ : Fin n) (fun i _ hi => ite_eq_right fun h =>
        hi (Fin.ext (by simp; omega))) (fun h => absurd (mem_univ _) h),
      ite_eq_left (by simp; omega), ite_eq_left (by omega)]
    simp
  · rw [Finset.sum_eq_zero fun i _ => ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

/-- A linear functional with the value `n - 1` at the `i`-th vertex of a simplex, `-1` at its other
vertices and `0` at the vertices of the other simplices. -/
noncomputable def blockFunctional (d s : ℕ) {n : ℕ} (i : Fin n) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
  ∑ j : Fin d, ((if (i : ℕ) + 1 < n ∧ (j : ℕ) = s + i then (n : ℝ) else 0) -
    if s ≤ j ∧ (j : ℕ) + 1 < s + n then 1 else 0) • EuclideanSpace.proj j

theorem blockFunctional_apply (d s : ℕ) {n : ℕ} (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    blockFunctional d s i w = ∑ j : Fin d, ((if (i : ℕ) + 1 < n ∧ (j : ℕ) = s + i then (n : ℝ)
      else 0) - if s ≤ j ∧ (j : ℕ) + 1 < s + n then 1 else 0) * w j := by
  simp [blockFunctional]

theorem blockFunctional_blockVertex {d s n : ℕ} (hd : s + n ≤ d + 1) (i i' : Fin n) :
    blockFunctional d s i (blockVertex d s i') = (if i = i' then (n : ℝ) else 0) - 1 := by
  have key (i' : Fin n) (hi' : (i' : ℕ) + 1 < n) :
      blockFunctional d s i (blockVertex d s i') = (if i = i' then (n : ℝ) else 0) - 1 := by
    have hlt : s + i' < d := by omega
    rw [blockVertex_eq_single hi' hlt, blockFunctional_apply,
      Finset.sum_eq_single ⟨s + i', hlt⟩ (fun j _ hj => by
        rw [PiLp.single_apply, ite_eq_right hj, mul_zero])
        (fun h => absurd (mem_univ _) h), PiLp.single_apply, ite_eq_left rfl, mul_one]
    congr 1
    · refine if_congr ?_ rfl rfl
      rw [Fin.ext_iff]
      simp only
      omega
    · exact ite_eq_left ⟨Nat.le_add_right _ _, by simp only; omega⟩
  by_cases hi' : (i' : ℕ) + 1 < n
  · exact key i' hi'
  · -- the sum of the values at all vertices is zero
    have h1 : ∑ x : Fin n, (blockFunctional d s i (blockVertex d s x) -
        ((if i = x then (n : ℝ) else 0) - 1)) = 0 := by
      rw [Finset.sum_sub_distrib, ← map_sum, sum_blockVertex d s (by omega), map_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (mem_univ i)]
      simp
    rw [Finset.sum_eq_single i' (fun x _ hx => sub_eq_zero.mpr (key x (by
      have := Fin.val_ne_of_ne hx
      omega))) (fun h => absurd (mem_univ _) h)] at h1
    exact sub_eq_zero.mp h1

theorem blockFunctional_blockVertex_of_disjoint {d s n s' n' : ℕ}
    (h : s + n ≤ s' + 1 ∨ s' + n' ≤ s + 1) (i : Fin n) (i' : Fin n') :
    blockFunctional d s i (blockVertex d s' i') = 0 := by
  rw [blockFunctional_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [blockVertex_apply]
  split_ifs <;> first | omega | simp

/-- **The points `e_1, …, e_{a-1}, -∑ e_i; e_a, …, e_{a+b-2}, -∑ e_i; e_{a+b-1}, …, e_d, -∑ e_i`**
of `ℝ^d` for `d = (a - 1) + (b - 1) + (c - 1)`, as in the proof of Corollary 6.11 of
arXiv:2604.16905. In each of the three groups the sum is over the unit vectors of the group. -/
def joinVertex (d a b c : ℕ) : Fin a ⊕ Fin b ⊕ Fin c → EuclideanSpace ℝ (Fin d)
  | .inl x => blockVertex d 0 x
  | .inr (.inl y) => blockVertex d (a - 1) y
  | .inr (.inr z) => blockVertex d (a - 1 + (b - 1)) z

variable {a b c d : ℕ}

/-- **The points `joinVertex d a b c` are the vertices of a simplicial polytope whose boundary
complex is the join** of the boundaries of simplices with `a`, `b` and `c` vertices. -/
theorem isNaturalEmbedding_joinVertex (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hd : d + 3 = a + b + c) : IsNaturalEmbedding (joinBoundary a b c)
      (convexHull ℝ (Set.range (joinVertex d a b c))) (joinVertex d a b c) := by
  refine isNaturalEmbedding_of_functionals ha hb hc (fun ⟨x, y, z⟩ => ?_)
    (sum_blockVertex d 0 (by omega)) (sum_blockVertex d _ (by omega))
    (sum_blockVertex d _ (by omega))
  let l := blockFunctional d 0 x + blockFunctional d (a - 1) y +
    blockFunctional d (a - 1 + (b - 1)) z
  have h1 (x' : Fin a) : l (joinVertex d a b c (.inl x')) + 1 = if x = x' then (a : ℝ) else 0 := by
    simp only [l, add_apply, joinVertex]
    rw [blockFunctional_blockVertex (by omega),
      blockFunctional_blockVertex_of_disjoint (by omega),
      blockFunctional_blockVertex_of_disjoint (by omega)]
    ring
  have h2 (y' : Fin b) : l (joinVertex d a b c (.inr (.inl y'))) + 1 =
      if y = y' then (b : ℝ) else 0 := by
    simp only [l, add_apply, joinVertex]
    rw [blockFunctional_blockVertex_of_disjoint (by omega),
      blockFunctional_blockVertex (by omega),
      blockFunctional_blockVertex_of_disjoint (by omega)]
    ring
  have h3 (z' : Fin c) : l (joinVertex d a b c (.inr (.inr z'))) + 1 =
      if z = z' then (c : ℝ) else 0 := by
    simp only [l, add_apply, joinVertex]
    rw [blockFunctional_blockVertex_of_disjoint (by omega),
      blockFunctional_blockVertex_of_disjoint (by omega),
      blockFunctional_blockVertex (by omega)]
    ring
  refine ⟨l, 1, fun v hv => ?_, fun v hv => ?_⟩
  · simp only [joinTransversal, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · rw [h1, ite_eq_left rfl]
      exact_mod_cast (by omega : 0 < a)
    · rw [h2, ite_eq_left rfl]
      exact_mod_cast (by omega : 0 < b)
    · rw [h3, ite_eq_left rfl]
      exact_mod_cast (by omega : 0 < c)
  · simp only [joinTransversal, mem_insert, mem_singleton, not_or] at hv
    obtain ⟨hx, hy, hz⟩ := hv
    rcases v with x' | y' | z'
    · rw [h1, ite_eq_right fun h : x = x' => hx (h ▸ rfl)]
    · rw [h2, ite_eq_right fun h : y = y' => hy (h ▸ rfl)]
    · rw [h3, ite_eq_right fun h : z = z' => hz (h ▸ rfl)]

/-- **The origin is an interior point** of the polytope with the vertices `joinVertex d a b c`. In
particular the polytope has dimension `d`. -/
theorem zero_mem_interior_joinPolytope (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hd : d + 3 = a + b + c) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range (joinVertex d a b c))) := by
  let p := joinVertex d a b c
  have hmem (v) : p v ∈ convexHull ℝ (Set.range p) := subset_convexHull ℝ _ ⟨v, rfl⟩
  have hP : IsPolytope (convexHull ℝ (Set.range p)) := isPolytope_convexHull_range p
  have hsum : ∑ x, p (.inl x) = 0 := sum_blockVertex d 0 (by omega)
  have hsum' : ∑ y, p (.inr (.inl y)) = 0 := sum_blockVertex d _ (by omega)
  have hsum'' : ∑ z, p (.inr (.inr z)) = 0 := sum_blockVertex d _ (by omega)
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range p) := by
    have h1 := (convex_convexHull ℝ (Set.range p)).sum_mem (t := univ)
      (w := fun _ : Fin a => (a : ℝ)⁻¹) (z := fun x => p (.inl x)) (fun _ _ => by positivity) (by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀]
        exact_mod_cast (by omega : a ≠ 0)) fun x _ => hmem _
    rwa [← Finset.smul_sum, hsum, smul_zero] at h1
  -- the points span the space
  have hspan : affineSpan ℝ (convexHull ℝ (Set.range p)) = ⊤ := by
    rw [affineSpan_convexHull]
    refine (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
      ⟨_, Set.mem_range_self (.inl ⟨0, by omega⟩)⟩).mpr ?_
    rw [← vectorSpan_convexHull, eq_top_iff, ← (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.span_eq,
      Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    suffices h : EuclideanSpace.single j (1 : ℝ) ∈ Set.range p by
      obtain ⟨v, hv⟩ := h
      rw [← hv, ← sub_zero (p v)]
      exact vsub_mem_vectorSpan ℝ (hmem v) h0
    by_cases h1 : (j : ℕ) < a - 1
    · refine ⟨.inl ⟨j, by omega⟩, ?_⟩
      refine (blockVertex_eq_single (by simp only; omega) (by simp only; omega)).trans ?_
      congr 1
      exact Fin.ext (by simp only; omega)
    · by_cases h2 : (j : ℕ) < a - 1 + (b - 1)
      · refine ⟨.inr (.inl ⟨j - (a - 1), by omega⟩), ?_⟩
        refine (blockVertex_eq_single (by simp only; omega) (by simp only; omega)).trans ?_
        congr 1
        exact Fin.ext (by simp only; omega)
      · refine ⟨.inr (.inr ⟨j - (a - 1 + (b - 1)), by omega⟩), ?_⟩
        refine (blockVertex_eq_single (by simp only; omega) (by simp only; omega)).trans ?_
        congr 1
        exact Fin.ext (by simp only; omega)
  rw [← intrinsicInterior_eq_interior hspan]
  refine ((tfae_mem_intrinsicInterior hP h0 rfl).out 1 3).mpr fun l r hl hr => ?_
  rw [map_zero] at hr
  subst hr
  have hblock {n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin d))
      (hq : ∀ x, q x ∈ convexHull ℝ (Set.range p)) (hs : ∑ x, q x = 0) (x : Fin n) :
      l (q x) = 0 := by
    have h4 : ∑ x, l (q x) = 0 := by rw [← map_sum, hs, map_zero]
    exact (Finset.sum_eq_zero_iff_of_nonpos fun x _ => hl _ (hq x)).mp h4 x (mem_univ x)
  refine fun x hx => convexHull_min (t := {x | l x = 0}) ?_
    (convex_hyperplane l.toLinearMap.isLinear 0) hx
  rintro _ ⟨x | y | z, rfl⟩
  · exact hblock (fun x => p (.inl x)) (fun x => hmem _) hsum x
  · exact hblock (fun y => p (.inr (.inl y))) (fun x => hmem _) hsum' y
  · exact hblock (fun z => p (.inr (.inr z))) (fun x => hmem _) hsum'' z

end Realization

end TopComb.GNumbers
