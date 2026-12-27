module

public import TopComb.Polytopes.ProductFaces

/-!
# Faces of finite products of polytopes

The product of a finite family of polytopes `P i` is the set `Set.pi univ P`.

* `TopComb.Polytopes.isPolytope_pi`, `affineDim_pi`: the product is a polytope, and its dimension is
  the sum of the dimensions.
* `TopComb.Polytopes.isFace_pi_iff`: **the nonempty faces of the product are the products of
  nonempty faces**.
* `TopComb.Polytopes.isFacet_pi_iff`, `ncard_facets_pi`: a facet of the product is given by a facet
  of one factor, so the numbers of facets add up.
* `TopComb.Polytopes.ncard_extremePoints_pi`: the numbers of vertices are multiplied.
* `TopComb.Polytopes.isSimple_pi`: a product of simple polytopes is simple.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 0.5.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] {P F : ∀ i, Set (E i)}

theorem isPolytope_pi (hP : ∀ i, IsPolytope (P i)) : IsPolytope (univ.pi P) := by
  classical
  choose S hS using hP
  refine ⟨Fintype.piFinset S, ?_⟩
  rw [Fintype.coe_piFinset, convexHull_pi]
  exact congrArg _ (funext hS)

/-- The product of faces is a face. -/
theorem isFace_pi (hF : ∀ i, IsFace (P i) (F i)) : IsFace (univ.pi P) (univ.pi F) := by
  choose l c hl hF using fun i => isFace_iff_exists_functional.1 (hF i)
  have hs : ∀ x : ∀ i, E i, (∑ i, (l i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) x =
      ∑ i, l i (x i) := fun x => by simp
  refine isFace_iff_exists_functional.2
    ⟨∑ i, (l i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i), ∑ i, c i, fun x hx => ?_, ?_⟩
  · rw [hs]
    exact Finset.sum_le_sum fun i _ => hl i _ (hx i (mem_univ i))
  · ext x
    change x ∈ univ.pi F ↔ x ∈ univ.pi P ∧ _ = _
    rw [hs]
    constructor
    · intro hx
      have h1 : ∀ i, x i ∈ P i ∧ l i (x i) = c i := fun i => by
        have := hx i (mem_univ i)
        rwa [hF i] at this
      exact ⟨fun i _ => (h1 i).1, Finset.sum_congr rfl fun i _ => (h1 i).2⟩
    · rintro ⟨hx, h⟩ i -
      rw [hF i]
      exact ⟨hx i (mem_univ i), (Finset.sum_eq_sum_iff_of_le fun i _ =>
        hl i _ (hx i (mem_univ i))).1 h i (Finset.mem_univ i)⟩

/-- **The nonempty faces of a finite product** are the products of nonempty faces. -/
theorem isFace_pi_iff {K : Set (∀ i, E i)} (hne : K.Nonempty) :
    IsFace (univ.pi P) K ↔ ∃ F : ∀ i, Set (E i), (∀ i, IsFace (P i) (F i) ∧ (F i).Nonempty) ∧
      K = univ.pi F := by
  classical
  constructor
  · intro hK
    obtain ⟨l, c, hl, rfl⟩ := exists_functional_of_isFace hK hne
    obtain ⟨x₀, hx₀, h0⟩ := hne
    set a : ∀ i, StrongDual ℝ (E i) := fun i => l.comp (ContinuousLinearMap.single ℝ E i)
    have hs : ∀ x, l x = ∑ i, a i (x i) := fun x => by
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      rfl
    have ha : ∀ i, ∀ y ∈ P i, a i y ≤ a i (x₀ i) := fun i y hy => by
      have h1 := hl (Function.update x₀ i y) fun j _ => by
        rcases eq_or_ne j i with rfl | hj
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hj]
          exact hx₀ j (mem_univ j)
      rw [← h0, hs, hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (a := i) _ _ (Finset.mem_univ i), Function.update_self,
        Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]] at h1
      exact le_of_add_le_add_right h1
    refine ⟨fun i => {y ∈ P i | a i y = a i (x₀ i)}, fun i => ⟨isFace_iff_exists_functional.2
      ⟨a i, _, ha i, rfl⟩, x₀ i, hx₀ i (mem_univ i), rfl⟩, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, h⟩ i -
      rw [← h0, hs, hs] at h
      exact ⟨hx i (mem_univ i), (Finset.sum_eq_sum_iff_of_le fun i _ =>
        ha i _ (hx i (mem_univ i))).1 h i (Finset.mem_univ i)⟩
    · intro hx
      refine ⟨fun i _ => (hx i (mem_univ i)).1, ?_⟩
      rw [← h0, hs, hs]
      exact Finset.sum_congr rfl fun i _ => (hx i (mem_univ i)).2
  · rintro ⟨F, hF, rfl⟩
    exact isFace_pi fun i => (hF i).1

/-- The direction space of a product is the product of the direction spaces. -/
theorem vectorSpan_pi (hne : ∀ i, (P i).Nonempty) :
    vectorSpan ℝ (univ.pi P) = Submodule.pi univ fun i => vectorSpan ℝ (P i) := by
  classical
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩ i hi
    exact vsub_mem_vectorSpan ℝ (hx i hi) (hy i hi)
  · choose x₀ hx₀ using hne
    have h1 : ∀ i, vectorSpan ℝ (P i) ≤
        (vectorSpan ℝ (univ.pi P)).comap (LinearMap.single ℝ E i) := fun i => by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have h2 : ∀ z ∈ P i, Function.update x₀ i z ∈ univ.pi P := fun z hz j _ => by
        rcases eq_or_ne j i with rfl | hj
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hj]
          exact hx₀ j
      have h3 := vsub_mem_vectorSpan ℝ (h2 x hx) (h2 y hy)
      have h4 : Function.update x₀ i x -ᵥ Function.update x₀ i y =
          LinearMap.single ℝ E i (x - y) := by
        ext j
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [hj]
      rwa [h4] at h3
    intro v hv
    rw [← Finset.univ_sum_single v]
    exact sum_mem fun i _ => h1 i (hv i (mem_univ i))

variable [∀ i, FiniteDimensional ℝ (E i)]

/-- **The dimension of a finite product** is the sum of the dimensions. -/
theorem affineDim_pi (hne : ∀ i, (P i).Nonempty) :
    affineDim (univ.pi P) = ∑ i, affineDim (P i) := by
  let e : Submodule.pi univ (fun i => vectorSpan ℝ (P i)) ≃ₗ[ℝ] ∀ i, vectorSpan ℝ (P i) :=
    { toFun := fun v i => ⟨v.1 i, v.2 i (mem_univ i)⟩
      invFun := fun v => ⟨fun i => (v i).1, fun i _ => (v i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [affineDim, vectorSpan_pi hne, e.finrank_eq, Module.finrank_pi_fintype]
  rfl

/-- **The facets of a finite product** are given by a facet of one factor. -/
theorem isFacet_pi_iff [DecidableEq ι] (hP : ∀ i, IsPolytope (P i)) (hne : ∀ i, (P i).Nonempty)
    {K : Set (∀ i, E i)} :
    IsFacet (univ.pi P) K ↔ ∃ i H, IsFacet (P i) H ∧ K = univ.pi (Function.update P i H) := by
  constructor
  · intro hK
    obtain ⟨F, hF, rfl⟩ := (isFace_pi_iff hK.2.1).1 hK.1
    have h1 := hK.2.2.2
    rw [affineDim_pi fun i => (hF i).2, affineDim_pi hne] at h1
    have h2 : ∀ i, affineDim (F i) ≤ affineDim (P i) := fun i => affineDim_mono (hF i).1.subset
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (Nat.lt_of_succ_le h1.le)
    have h3 := Finset.add_sum_erase Finset.univ (fun j => affineDim (F j)) (Finset.mem_univ i)
    have h4 := Finset.add_sum_erase Finset.univ (fun j => affineDim (P j)) (Finset.mem_univ i)
    have h5 : ∑ j ∈ Finset.univ.erase i, affineDim (F j) ≤
      ∑ j ∈ Finset.univ.erase i, affineDim (P j) := Finset.sum_le_sum fun j _ => h2 j
    have h6 := (Finset.sum_eq_sum_iff_of_le fun j _ => h2 j).1
      (show ∑ j ∈ Finset.univ.erase i, affineDim (F j) =
        ∑ j ∈ Finset.univ.erase i, affineDim (P j) by omega)
    refine ⟨i, F i, isFacet_iff_affineDim_add_one.2 ⟨hF i, by omega⟩, ?_⟩
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact eq_of_isFace_of_affineDim_eq (hP j).convex (hF j).1 (hF j).2
        (h6 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩))
  · rintro ⟨i, H, hH, rfl⟩
    have h1 : ∀ j, IsFace (P j) (Function.update P i H j) ∧ (Function.update P i H j).Nonempty := by
      intro j
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]
        exact ⟨hH.1, hH.2.1⟩
      · rw [Function.update_of_ne hj]
        exact ⟨isFace_self _, hne j⟩
    refine isFacet_iff_affineDim_add_one.2 ⟨⟨isFace_pi fun j => (h1 j).1,
      univ_pi_nonempty_iff.2 fun j => (h1 j).2⟩, ?_⟩
    rw [affineDim_pi fun j => (h1 j).2, affineDim_pi hne,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
      ← Finset.add_sum_erase Finset.univ (fun j => affineDim (P j)) (Finset.mem_univ i), ← hH.2.2.2,
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
    ring

/-- The numbers of the facets of the product with a condition on the facets of the factors. -/
theorem ncard_facets_pi_of_iff [DecidableEq ι] (hP : ∀ i, IsPolytope (P i))
    (hne : ∀ i, (P i).Nonempty) {p : Set (∀ i, E i) → Prop} {q : ∀ i, Set (E i) → Prop}
    (h : ∀ i H, p (univ.pi (Function.update P i H)) ↔ q i H) :
    {K | IsFacet (univ.pi P) K ∧ p K}.ncard = ∑ i, {H | IsFacet (P i) H ∧ q i H}.ncard := by
  have hfin : ∀ i, {H | IsFacet (P i) H ∧ q i H}.Finite := fun i =>
    (finite_facets (hP i)).subset fun H h => h.1
  have := fun i => (hfin i).to_subtype
  let f : (Σ i, {H | IsFacet (P i) H ∧ q i H}) → {K | IsFacet (univ.pi P) K ∧ p K} := fun X =>
    ⟨univ.pi (Function.update P X.1 X.2.1),
      (isFacet_pi_iff hP hne).2 ⟨X.1, X.2.1, X.2.2.1, rfl⟩, (h _ _).2 X.2.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, H, hH, hq⟩ ⟨j, H', hH', hq'⟩ h1
      have h2 : univ.pi (Function.update P i H) = univ.pi (Function.update P j H') :=
        congrArg Subtype.val h1
      have hK := (isFacet_pi_iff hP hne).2 ⟨i, H, hH, rfl⟩
      have h3 : Function.update P i H = Function.update P j H' := by
        have h4 := univ_pi_nonempty_iff.1 hK.2.1
        have h5 := univ_pi_nonempty_iff.1 (h2 ▸ hK.2.1)
        funext k
        rw [← eval_image_univ_pi (univ_pi_nonempty_iff.2 h4) (i := k),
          ← eval_image_univ_pi (univ_pi_nonempty_iff.2 h5) (i := k), h2]
      obtain rfl : i = j := by
        by_contra hij
        have h4 := congrFun h3 i
        rw [Function.update_self, Function.update_of_ne hij] at h4
        exact hH.2.2.1 h4
      have h4 := congrFun h3 i
      rw [Function.update_self, Function.update_self] at h4
      subst h4
      rfl
    · rintro ⟨K, hK, hp⟩
      obtain ⟨i, H, hH, rfl⟩ := (isFacet_pi_iff hP hne).1 hK
      exact ⟨⟨i, H, hH, (h i H).1 hp⟩, rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
  exact Finset.sum_congr rfl fun i _ => Nat.card_coe_set_eq _

/-- **The number of facets of a finite product** is the sum of the numbers of facets. -/
theorem ncard_facets_pi (hP : ∀ i, IsPolytope (P i)) (hne : ∀ i, (P i).Nonempty) :
    {K | IsFacet (univ.pi P) K}.ncard = ∑ i, {H | IsFacet (P i) H}.ncard := by
  classical
  simpa using ncard_facets_pi_of_iff hP hne (p := fun _ => True) (q := fun _ _ => True)
    fun _ _ => Iff.rfl

omit [∀ i, FiniteDimensional ℝ (E i)] in
/-- **The number of vertices of a finite product** is the product of the numbers of vertices. -/
theorem ncard_extremePoints_pi (P : ∀ i, Set (E i)) :
    ((univ.pi P).extremePoints ℝ).ncard = ∏ i, ((P i).extremePoints ℝ).ncard := by
  classical
  rw [extremePoints_pi, ← Nat.card_coe_set_eq,
    Nat.card_congr (Equiv.Set.univPi fun i => (P i).extremePoints ℝ), Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => Nat.card_coe_set_eq _

/-- **A finite product of simple polytopes is simple.** -/
theorem isSimple_pi (hP : ∀ i, IsPolytope (P i)) (hne : ∀ i, (P i).Nonempty)
    (hs : ∀ i, IsSimple (P i)) : IsSimple (univ.pi P) := by
  classical
  have hpi : IsPolytope (univ.pi P) := isPolytope_pi hP
  rw [isSimple_iff_ncard_facets_vertex hpi]
  intro v hv
  have hv' : ∀ i, v i ∈ (P i).extremePoints ℝ := fun i => by
    rw [extremePoints_pi] at hv
    exact hv i (mem_univ i)
  rw [ncard_facets_pi_of_iff hP hne (p := fun K => v ∈ K) (q := fun i H => v i ∈ H) fun i H => ?_,
    affineDim_pi hne]
  · exact Finset.sum_congr rfl fun i _ =>
      (isSimple_iff_ncard_facets_vertex (hP i)).1 (hs i) (v i) (hv' i)
  · constructor
    · intro h
      simpa using h i (mem_univ i)
    · intro h j _
      rcases eq_or_ne j i with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact (hv' j).1

end TopComb.Polytopes
