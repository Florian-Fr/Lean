module

public import TopComb.Arrangement.ManyCells.Maximum
public import TopComb.Arrangement.Zones.ZoneTheorem
public import TopComb.Cuttings.CuttingLemma

/-!
# The complexity of many cells in an arrangement of lines

For `m` different cells in an arrangement of `n` lines in the plane the sum of the numbers of edges
is at most of the order `m^(2/3) n^(2/3) + m + n` (K. Clarkson, H. Edelsbrunner, L. Guibas,
M. Sharir, E. Welzl).

The proof uses a cutting of the plane into `t` generalized triangles, the interiors of which are met
by at most `n / r` of the lines. Every side of a cell has a point in one of the triangles `Δ`, such
that points of the cell close to it lie in the interior of `Δ`. The cells that lie inside of `Δ` are
cells of the arrangement of the lines that meet the interior of `Δ`; for them the elementary bound
`2 m √n + n` is used. The other cells meet the boundary of `Δ`, and the zone theorem bounds the
number of their sides in `Δ`. Finally, the line of a side may be one of the three lines that bound
`Δ`, and this adds at most three sides for each pair of a cell and a triangle.

## Main results

* `AffineArrangement.sum_card_sides_le_of_isCutting`: the bound by means of a cutting.
* `AffineArrangement.exists_maxCellFaces_one_le`: **the complexity of `m` cells**.

## References

* K. L. Clarkson, H. Edelsbrunner, L. J. Guibas, M. Sharir, E. Welzl, *Combinatorial complexity
  bounds for arrangements of curves and spheres*, Discrete Comput. Geom. 5 (1990).
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 4.1 and 6.4, Exercises 4.3.3 and 6.4.3.
-/

@[expose] public section

open Module TopComb.Cuttings
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {f : ι → E →ᵃ[ℝ] ℝ} {τ τ' : ι → SignType} {i : ι}

/-- Every side of a cell has a point `x`, such that a point `y` of the cell close to `x` lies on no
line of a given finite family. More precisely, `x` lies only on those lines `h j = 0` of the family
that contain the line of the side, and `h j y` has the sign of `h j x` if this is not zero. -/
private theorem exists_points {κ : Type*} [Finite κ] {h : κ → E →ᵃ[ℝ] ℝ} (hh : ∀ j, ∃ x, h j x ≠ 0)
    (hτ : τ ∈ regions f) (hi : i ∈ sides f τ) :
    ∃ x y, f i x = 0 ∧ (∀ j, j ≠ i → SignType.sign (f j x) = τ j) ∧ signVector f y = τ ∧
      ∀ j, h j y ≠ 0 ∧ (h j x ≠ 0 → SignType.sign (h j y) = SignType.sign (h j x)) ∧
        (h j x = 0 → hyperplane (f i) ≤ hyperplane (h j)) := by
  classical
  have := Fintype.ofFinite κ
  have h0 := (mem_regions_iff.1 hτ).2
  let g : ι ⊕ κ → E →ᵃ[ℝ] ℝ := Sum.elim f h
  obtain ⟨x₀, hx₀, hx₀'⟩ := mem_sides.1 hi
  obtain ⟨x, hx, hx1⟩ := exists_mem_forall_ne_zero (f := g) (E := hyperplane (f i))
    (mem_hyperplane.2 hx₀) (Finset.univ.filter fun j => ¬hyperplane (f i) ≤ hyperplane (g j))
    fun j hj => (Finset.mem_filter.1 hj).2
  have hx2 : ∀ j, g j x = 0 → hyperplane (f i) ≤ hyperplane (g j) := fun j hj => by
    by_contra h1
    exact (hx1 j (by simpa using h1)).1 hj
  have hx3 : ∀ j, j ≠ i → SignType.sign (f j x) = τ j := fun j hj => by
    have h1 : f j x₀ ≠ 0 := fun h1 => h0 j (by rw [← hx₀' j hj, h1, sign_zero])
    have h2 : ¬hyperplane (f i) ≤ hyperplane (g (.inl j)) := fun h2 =>
      h1 (mem_hyperplane.1 (h2 (mem_hyperplane.2 hx₀)))
    exact ((hx1 (.inl j) (by simpa using h2)).2 h1).trans (hx₀' j hj)
  obtain ⟨⟨z₀, hz₀⟩, -⟩ := mem_regions_iff.1 hτ
  obtain ⟨z, -, hz1⟩ := exists_mem_forall_ne_zero (f := g) (E := ⊤)
    (AffineSubspace.mem_top ℝ E z₀) Finset.univ fun j _ => by
      rcases j with j | j
      · exact fun h1 => h0 j (by
          rw [← hz₀]
          exact signVector_eq_zero_iff.2 (mem_hyperplane.1 (h1 (AffineSubspace.mem_top ℝ E z₀))))
      · obtain ⟨w, hw⟩ := hh j
        exact fun h1 => hw (mem_hyperplane.1 (h1 (AffineSubspace.mem_top ℝ E w)))
  have hz2 : signVector f z = τ := by
    rw [← hz₀]
    funext j
    refine (hz1 (.inl j) (Finset.mem_univ _)).2 fun h1 => h0 j ?_
    rw [← hz₀]
    exact signVector_eq_zero_iff.2 h1
  obtain ⟨ε, hε, h1⟩ := exists_pos_signsOn (f := g)
    (s := Finset.univ.filter fun j => g j x ≠ 0) (x := x) (by simp) (z - x)
  have h2 := signsOn_eq_iff.1 (h1 (min ε 1) (by
    rw [abs_of_pos (lt_min hε one_pos)]
    exact min_le_left _ _))
  have hpos : 0 < min ε 1 := lt_min hε one_pos
  have hxcl : x ∈ closedFace f τ := mem_closedFace_iff.2 fun j hj =>
    hx3 j fun h3 => hj (h3 ▸ mem_hyperplane.1 hx)
  refine ⟨x, x + min ε 1 • (z - x), mem_hyperplane.1 hx, hx3,
    add_smul_sub_mem_faceSet hz2 hxcl hpos (min_le_right _ _), fun j => ⟨?_, ?_, ?_⟩⟩
  · by_cases h3 : h j x = 0
    · rw [map_add_smul, linear_sub, h3, sub_zero, zero_add]
      exact mul_ne_zero hpos.ne' (hz1 (.inr j) (Finset.mem_univ _)).1
    · intro h4
      have h5 := h2 (.inr j) (by simpa [g] using h3)
      change SignType.sign (h j _) = SignType.sign (h j x) at h5
      rw [h4, sign_zero, eq_comm, sign_eq_zero_iff] at h5
      exact h3 h5
  · exact fun h3 => h2 (.inr j) (by simpa [g] using h3)
  · exact hx2 (.inr j)

omit [Fintype ι] in
/-- The cells that meet the interior of a convex set are determined by their signs for the lines
that meet this interior. -/
private theorem eq_of_restrict_eq [FiniteDimensional ℝ E] {Δ : Set E} (hΔ : Convex ℝ Δ)
    (h : (faceSet f τ ∩ interior Δ).Nonempty) (h' : (faceSet f τ' ∩ interior Δ).Nonempty)
    (he : ∀ i, (∃ x ∈ interior Δ, f i x = 0) → τ i = τ' i) : τ = τ' := by
  obtain ⟨x, rfl, hx⟩ := h
  obtain ⟨y, rfl, hy⟩ := h'
  funext i
  by_cases h1 : ∃ x ∈ interior Δ, f i x = 0
  · exact he i h1
  · push Not at h1
    have hx0 := h1 x hx
    have hy0 := h1 y hy
    rcases forall_nonneg_or_forall_nonpos hΔ ⟨x, hx⟩ h1 with h2 | h2
    · have h3 := (h2 x (interior_subset hx)).lt_of_ne' hx0
      have h4 := (h2 y (interior_subset hy)).lt_of_ne' hy0
      rw [signVector, signVector, sign_pos h3, sign_pos h4]
    · have h3 := (h2 x (interior_subset hx)).lt_of_ne hx0
      have h4 := (h2 y (interior_subset hy)).lt_of_ne hy0
      rw [signVector, signVector, sign_neg h3, sign_neg h4]

section Triangle

variable {Δ : Set E} {C : Finset (ι → SignType)}

open scoped Classical in
/-- The indices of the lines that meet the interior of `Δ`. -/
private noncomputable def interiorLines (f : ι → E →ᵃ[ℝ] ℝ) (Δ : Set E) : Finset ι :=
  Finset.univ.filter fun i => ∃ x ∈ interior Δ, f i x = 0

private theorem mem_interiorLines : i ∈ interiorLines f Δ ↔ ∃ x ∈ interior Δ, f i x = 0 := by
  simp [interiorLines]

/-- The forms of the lines that meet the interior of `Δ`. -/
private noncomputable def interiorForms (f : ι → E →ᵃ[ℝ] ℝ) (Δ : Set E) :
    interiorLines f Δ → E →ᵃ[ℝ] ℝ := fun i => f i

/-- The signs for the lines that meet the interior of `Δ`. -/
private def restrictSigns (f : ι → E →ᵃ[ℝ] ℝ) (Δ : Set E) (τ : ι → SignType) :
    interiorLines f Δ → SignType := fun i => τ i

private theorem restrictSigns_mem_regions (hτ : τ ∈ regions f) :
    restrictSigns f Δ τ ∈ regions (interiorForms f Δ) := by
  obtain ⟨⟨x, rfl⟩, h⟩ := mem_regions_iff.1 hτ
  exact mem_regions_iff.2 ⟨⟨x, rfl⟩, fun i => h i⟩

private theorem mem_sides_restrictSigns {i : interiorLines f Δ} (hi : i.1 ∈ sides f τ) :
    i ∈ sides (interiorForms f Δ) (restrictSigns f Δ τ) := by
  obtain ⟨x, h1, h2⟩ := mem_sides.1 hi
  exact mem_sides.2 ⟨x, h1, fun j hj => h2 j fun h => hj (Subtype.ext h)⟩

variable [FiniteDimensional ℝ E]

private theorem injOn_restrictSigns (hΔ : Convex ℝ Δ) :
    Set.InjOn (restrictSigns f Δ) {τ | (faceSet f τ ∩ interior Δ).Nonempty} :=
  fun _ hτ _ hτ' he => eq_of_restrict_eq hΔ hτ hτ' fun i hi =>
    congrFun he ⟨i, mem_interiorLines.2 hi⟩

open scoped Classical in
/-- The cells inside of `Δ`: the number of sides on lines that meet the interior of `Δ`. -/
private theorem card_inner_le (hd : finrank ℝ E = 2) (hΔ : Convex ℝ Δ)
    (hC : (C : Set (ι → SignType)) ⊆ regions f)
    (hCΔ : ∀ τ ∈ C, (faceSet f τ ∩ interior Δ).Nonempty) :
    ((∑ τ ∈ C, (sides f τ ∩ interiorLines f Δ).card : ℕ) : ℝ) ≤
      2 * C.card * √((interiorLines f Δ).card) + (interiorLines f Δ).card := by
  classical
  have h1 : Set.InjOn (restrictSigns f Δ) C := (injOn_restrictSigns hΔ).mono fun τ hτ => hCΔ τ hτ
  have h2 : (C.image (restrictSigns f Δ) : Set (interiorLines f Δ → SignType)) ⊆
      regions (interiorForms f Δ) := by
    intro ρ hρ
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hρ)
    exact restrictSigns_mem_regions (hC hτ)
  have h3 := sum_card_sides_le hd h2
  rw [Finset.sum_image h1, Finset.card_image_of_injOn h1, Fintype.card_coe] at h3
  refine le_trans ?_ h3
  refine Nat.cast_le.2 (Finset.sum_le_sum fun τ _ => ?_)
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨h4, h5⟩ := Finset.mem_inter.1 hi
  exact Finset.mem_map.2 ⟨⟨i, h5⟩, mem_sides_restrictSigns h4, rfl⟩

omit [FiniteDimensional ℝ E] in
open scoped Classical in
/-- A cell that meets the interior of `Δ`, but is not contained in it, meets a line that bounds
`Δ`. -/
private theorem restrictSigns_mem_cellsMeeting {g : Fin 3 → E →ᵃ[ℝ] ℝ}
    (hg : interior Δ = {x | ∀ j, 0 < g j x}) (hτ : τ ∈ regions f)
    (h : (faceSet f τ ∩ interior Δ).Nonempty) (h' : ¬faceSet f τ ⊆ interior Δ) :
    restrictSigns f Δ τ ∈ cellsMeeting (interiorForms f Δ)
      (⋃ j ∈ Finset.univ.filter fun j => (g j).linear ≠ 0, (hyperplane (g j) : Set E)) := by
  classical
  obtain ⟨y, hy, hyΔ⟩ := h
  obtain ⟨z, hz, hzΔ⟩ := Set.not_subset.1 h'
  rw [hg] at hyΔ hzΔ
  obtain ⟨j, hj⟩ : ∃ j, g j z ≤ 0 := by simpa using hzΔ
  have hyj : 0 < g j y := hyΔ j
  have hpos : 0 < g j y - g j z := by linarith
  have h1 : g j (y + (g j y / (g j y - g j z)) • (z - y)) = 0 := by
    rw [map_add_smul, linear_sub]
    field_simp
    ring
  have h2 : signVector f (y + (g j y / (g j y - g j z)) • (z - y)) = τ := by
    have h3 := signsOn_add_smul_sub (f := f) (s := Finset.univ) (x := y) (y := z)
      (by rw [signsOn_univ, signsOn_univ]; exact hy.trans hz.symm)
      (t := g j y / (g j y - g j z)) (by positivity) ((div_le_one hpos).2 (by linarith))
    rw [signsOn_univ, signsOn_univ] at h3
    exact h3.trans hy
  refine mem_cellsMeeting_iff.2 ⟨fun i => (mem_regions_iff.1 hτ).2 i, _,
    Set.mem_iUnion₂.2 ⟨j, ?_, mem_hyperplane.2 h1⟩, ?_⟩
  · rw [Finset.mem_filter_univ]
    intro h3
    have h4 := linear_sub (g j) y z
    rw [h3] at h4
    exact hpos.ne h4
  · funext i
    exact congrFun h2 i

open scoped Classical in
/-- The other cells: the number of sides on lines that meet the interior of `Δ`, and the number of
the cells. -/
private theorem card_outer_le (hd : finrank ℝ E = 2) (hf : ∀ i, (f i).linear ≠ 0)
    (hΔ : Convex ℝ Δ)
    {g : Fin 3 → E →ᵃ[ℝ] ℝ} (hg : interior Δ = {x | ∀ j, 0 < g j x})
    (hC : (C : Set (ι → SignType)) ⊆ regions f)
    (hCΔ : ∀ τ ∈ C, (faceSet f τ ∩ interior Δ).Nonempty)
    (hC' : ∀ τ ∈ C, ¬faceSet f τ ⊆ interior Δ) :
    ∑ τ ∈ C, (sides f τ ∩ interiorLines f Δ).card ≤ 30 * (interiorLines f Δ).card ∧
      C.card ≤ 3 * ((interiorLines f Δ).card + 1) := by
  classical
  have h1 : Set.InjOn (restrictSigns f Δ) C := (injOn_restrictSigns hΔ).mono fun τ hτ => hCΔ τ hτ
  set J : Finset (Fin 3) := Finset.univ.filter fun j => (g j).linear ≠ 0 with hJ
  have hJc : J.card ≤ 3 := (Finset.card_le_univ J).trans_eq (Fintype.card_fin 3)
  set G : Set E := ⋃ j ∈ J, (hyperplane (g j) : Set E) with hG
  have hmem : ∀ τ ∈ C, restrictSigns f Δ τ ∈ cellsMeeting (interiorForms f Δ) G := fun τ hτ =>
    restrictSigns_mem_cellsMeeting hg (hC hτ) (hCΔ τ hτ) (hC' τ hτ)
  constructor
  · have h2 := ncard_cell_edge_pairs_le_mul (G := G) hd (interiorForms f Δ)
      (g := fun j : J => g j) (fun j => (Finset.mem_filter.1 j.2).2) Finset.univ
      (Set.iUnion₂_subset fun j hj => Set.subset_iUnion₂_of_subset ⟨j, hj⟩ (Finset.mem_univ _)
        subset_rfl)
    rw [Fintype.card_coe, Finset.card_univ, Fintype.card_coe] at h2
    refine le_trans ?_ (h2.trans (by nlinarith))
    rw [← Finset.card_sigma, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun q => (restrictSigns f Δ q.1,
      restrictSigns f Δ (Function.update q.1 q.2 0))) ?_ ?_ (Set.toFinite _)
    · rintro ⟨τ, i⟩ hq
      obtain ⟨hτ, hi⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hq)
      obtain ⟨hi, hi'⟩ := Finset.mem_inter.1 hi
      have h3 : restrictSigns f Δ (Function.update τ i 0) =
          Function.update (restrictSigns f Δ τ) ⟨i, hi'⟩ 0 := by
        funext j
        by_cases hj : j = ⟨i, hi'⟩
        · subst hj
          simp [restrictSigns]
        · have hj' : j.1 ≠ i := fun h => hj (Subtype.ext h)
          simp [restrictSigns, hj, hj']
      have h0 := (mem_regions_iff.1 (hC hτ)).2
      change _ ∧ _ ∧ _ ∧ _
      simp only [h3]
      refine ⟨hmem τ hτ, update_mem_faces (mem_sides_restrictSigns (i := ⟨i, hi'⟩) hi),
        fun j hj => ?_, ?_⟩
      · by_cases hj' : j = ⟨i, hi'⟩
        · subst hj'
          simp at hj
        · rw [Function.update_of_ne hj']
      · rw [faceDim, faceSpan_eq_hyperplane (i := ⟨i, hi'⟩) fun j => ?_]
        · exact finrank_direction_hyperplane hd (hf i)
        by_cases hj' : j = ⟨i, hi'⟩
        · simp [hj']
        · rw [Function.update_of_ne hj']
          exact ⟨fun h => absurd h (h0 j), fun h => absurd h hj'⟩
    · rintro ⟨τ, i⟩ hq ⟨τ', i'⟩ hq' he
      obtain ⟨hτ, hi⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hq)
      obtain ⟨hτ', hi'⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hq')
      obtain ⟨he1, he2⟩ := Prod.mk.injEq _ _ _ _ ▸ he
      obtain rfl : τ = τ' := h1 hτ hτ' he1
      have h3 := congrFun he2 ⟨i, (Finset.mem_inter.1 hi).2⟩
      by_contra hne
      have hii : i ≠ i' := fun h => hne (by rw [h])
      simp only [restrictSigns, Function.update_self, Function.update_of_ne hii] at h3
      exact (mem_regions_iff.1 (hC hτ)).2 i h3.symm
  · rw [← Finset.card_image_of_injOn h1, ← Set.ncard_coe_finset]
    have h2 : ((C.image (restrictSigns f Δ) : Finset _) : Set (interiorLines f Δ → SignType)) ⊆
        ⋃ j ∈ J, cellsMeeting (interiorForms f Δ) (hyperplane (g j)) := by
      intro ρ hρ
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hρ)
      obtain ⟨h3, y, hy, hyG⟩ := hmem τ hτ
      obtain ⟨j, hj, h4⟩ := Set.mem_iUnion₂.1 hyG
      exact Set.mem_iUnion₂.2 ⟨j, hj, h3, y, hy, h4⟩
    refine (Set.ncard_le_ncard h2 (Set.toFinite _)).trans
      ((Finset.set_ncard_biUnion_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ ((interiorLines f Δ).card + 1) fun j hj => ?_).trans ?_
    · refine (ncard_cellsMeeting_le (interiorForms f Δ) (Finset.mem_filter.1 hj).2).trans_eq ?_
      rw [hd, Fintype.card_coe]
      simp [Finset.sum_range_succ, add_comm]
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ hJc

end Triangle

/-! ### The sum over the triangles -/

/-- **The sides of many cells by means of a cutting**: if a `1/r`-cutting for `n` different lines
has `t` members with disjoint interiors, then `m` cells of the arrangement of the lines have at most
`2 m √(n / r) + 3 m + t (40 n / r + 9)` sides. -/
theorem sum_card_sides_le_of_isCutting (hd : finrank ℝ E = 2) (hf : ∀ i, (f i).linear ≠ 0)
    (hinj : Function.Injective fun i => hyperplane (f i)) {C : Finset (ι → SignType)}
    (hC : (C : Set (ι → SignType)) ⊆ regions f) {r : ℝ} {𝒞 : Finset (Set E)}
    (h𝒞 : IsCutting (fun i => {x | f i x = 0}) Finset.univ r 𝒞)
    (hdis : (𝒞 : Set (Set E)).PairwiseDisjoint interior) :
    ((∑ τ ∈ C, (sides f τ).card : ℕ) : ℝ) ≤ 2 * C.card * √(Fintype.card ι / r) + 3 * C.card +
      𝒞.card * (40 * (Fintype.card ι / r) + 9) := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hex : ∀ Δ, ∃ g : Fin 3 → E →ᵃ[ℝ] ℝ, Δ ∈ 𝒞 → (∀ j, ∃ x, g j x ≠ 0) ∧
      Δ = {x | ∀ j, 0 ≤ g j x} ∧ interior Δ = {x | ∀ j, 0 < g j x} := fun Δ => by
    by_cases hΔ : Δ ∈ 𝒞
    · have h1 := (h𝒞.1 Δ hΔ).exists_interior_eq
      rw [hd] at h1
      exact h1.imp fun _ h _ => h
    · exact ⟨fun _ => 0, fun h => absurd h hΔ⟩
  choose g hg using hex
  set c : ℝ := Fintype.card ι / r with hc
  have hcΔ : ∀ Δ ∈ 𝒞, ((interiorLines f Δ).card : ℝ) ≤ c := fun Δ hΔ => by
    have h1 := h𝒞.card_le Δ hΔ
    rw [Finset.card_univ] at h1
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)) h1
    obtain ⟨x, hx, h2⟩ := mem_interiorLines.1 hi
    exact mem_meetingInterior.2 ⟨Finset.mem_univ i, x, h2, hx⟩
  let D : Set E → Finset (ι → SignType) := fun Δ =>
    C.filter fun τ => (faceSet f τ ∩ interior Δ).Nonempty
  let I : Set E → Finset (ι → SignType) := fun Δ =>
    (D Δ).filter fun τ => faceSet f τ ⊆ interior Δ
  let O : Set E → Finset (ι → SignType) := fun Δ =>
    (D Δ).filter fun τ => ¬faceSet f τ ⊆ interior Δ
  let S : Set E → Finset ι := fun Δ =>
    Finset.univ.filter fun i => ∃ j, hyperplane (f i) = hyperplane (g Δ j)
  have hS : ∀ Δ, (S Δ).card ≤ 3 := fun Δ => by
    choose! j hj using fun i (hi : i ∈ S Δ) => (Finset.mem_filter.1 hi).2
    refine (Finset.card_le_card_of_injOn j (fun i _ => Finset.mem_coe.2 (Finset.mem_univ _))
      fun i hi i' hi' h => hinj ?_).trans_eq ((Finset.card_univ).trans (Fintype.card_fin 3))
    exact (hj i hi).trans (h ▸ (hj i' hi').symm)
  -- every side belongs to one of the triangles
  have hside : ∀ τ ∈ C, ∀ i ∈ sides f τ, ∃ Δ ∈ 𝒞, τ ∈ D Δ ∧
      (i ∈ interiorLines f Δ ∨ i ∈ S Δ) := by
    intro τ hτ i hi
    obtain ⟨x, y, hxi, -, hy, hxy⟩ := exists_points
      (h := fun q : 𝒞 × Fin 3 => g q.1 q.2) (fun q => (hg q.1 q.1.2).1 q.2) (hC hτ) hi
    obtain ⟨Δ, hΔ, hyΔ⟩ := h𝒞.exists_mem y
    obtain ⟨h1, h2, h3⟩ := hg Δ hΔ
    have h4 : ∀ j, 0 < g Δ j y := fun j => by
      rw [h2] at hyΔ
      exact (hyΔ j).lt_of_ne' (hxy (⟨Δ, hΔ⟩, j)).1
    refine ⟨Δ, hΔ, Finset.mem_filter.2 ⟨hτ, y, hy, h3 ▸ h4⟩, ?_⟩
    by_cases h5 : ∃ j, g Δ j x = 0
    · obtain ⟨j, hj⟩ := h5
      have h6 := (hxy (⟨Δ, hΔ⟩, j)).2.2 hj
      have h7 : (g Δ j).linear ≠ 0 := fun h7 => by
        have h8 := linear_sub (g Δ j) y x
        rw [h7, hj, sub_zero] at h8
        exact (h4 j).ne h8
      exact .inr (Finset.mem_filter.2 ⟨Finset.mem_univ i, j,
        hyperplane_eq_of_le hd (hf i) h7 hxi h6⟩)
    · push Not at h5
      refine .inl (mem_interiorLines.2 ⟨x, h3 ▸ fun j => ?_, hxi⟩)
      have h6 := (hxy (⟨Δ, hΔ⟩, j)).2.1 (h5 j)
      rw [sign_pos (h4 j)] at h6
      exact sign_eq_one_iff.1 h6.symm
  have h1 : ∑ τ ∈ C, (sides f τ).card ≤
      ∑ Δ ∈ 𝒞, ∑ τ ∈ D Δ, ((sides f τ ∩ interiorLines f Δ).card + 3) := by
    rw [← Finset.card_sigma]
    refine (Finset.card_le_card (t := 𝒞.biUnion fun Δ => (D Δ).sigma fun τ =>
      (sides f τ ∩ interiorLines f Δ) ∪ S Δ) ?_).trans (Finset.card_biUnion_le.trans ?_)
    · rintro ⟨τ, i⟩ hq
      obtain ⟨hτ, hi⟩ := Finset.mem_sigma.1 hq
      obtain ⟨Δ, hΔ, h2, h3⟩ := hside τ hτ i hi
      refine Finset.mem_biUnion.2 ⟨Δ, hΔ, Finset.mem_sigma.2 ⟨h2, Finset.mem_union.2 ?_⟩⟩
      exact h3.imp (fun h => Finset.mem_inter.2 ⟨hi, h⟩) id
    · refine Finset.sum_le_sum fun Δ _ => ?_
      rw [Finset.card_sigma]
      exact Finset.sum_le_sum fun τ _ => (Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (hS Δ) _)
  have h2 : ∀ Δ ∈ 𝒞, ((∑ τ ∈ D Δ, ((sides f τ ∩ interiorLines f Δ).card + 3) : ℕ) : ℝ) ≤
      (2 * √c + 3) * (I Δ).card + (40 * c + 9) := by
    intro Δ hΔ
    have hconv := (h𝒞.1 Δ hΔ).convex
    have h3 := card_inner_le (C := I Δ) hd hconv (fun τ hτ => hC (Finset.mem_filter.1
      (Finset.mem_filter.1 hτ).1).1) fun τ hτ => (Finset.mem_filter.1 (Finset.mem_filter.1 hτ).1).2
    obtain ⟨h4, h5⟩ := card_outer_le (C := O Δ) hd hf hconv (hg Δ hΔ).2.2
      (fun τ hτ => hC (Finset.mem_filter.1 (Finset.mem_filter.1 hτ).1).1)
      (fun τ hτ => (Finset.mem_filter.1 (Finset.mem_filter.1 hτ).1).2)
      fun τ hτ => (Finset.mem_filter.1 hτ).2
    have h4 : ((∑ τ ∈ O Δ, (sides f τ ∩ interiorLines f Δ).card : ℕ) : ℝ) ≤
        30 * (interiorLines f Δ).card := by exact_mod_cast h4
    have h5 : ((O Δ).card : ℝ) ≤ 3 * ((interiorLines f Δ).card + 1) := by exact_mod_cast h5
    have h6 : ∑ τ ∈ D Δ, ((sides f τ ∩ interiorLines f Δ).card + 3) =
        ∑ τ ∈ I Δ, (sides f τ ∩ interiorLines f Δ).card +
          ∑ τ ∈ O Δ, (sides f τ ∩ interiorLines f Δ).card + 3 * ((I Δ).card + (O Δ).card) := by
      rw [Finset.sum_filter_add_sum_filter_not, Finset.card_filter_add_card_filter_not,
        Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    have h7 := hcΔ Δ hΔ
    have h8 : 2 * ((I Δ).card : ℝ) * √((interiorLines f Δ).card) ≤ 2 * (I Δ).card * √c :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h7)
        (mul_nonneg zero_le_two (Nat.cast_nonneg _))
    rw [h6]
    push_cast at h3 h4 ⊢
    linarith
  have h3 : ∑ Δ ∈ 𝒞, (I Δ).card ≤ C.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.2 fun Δ _ =>
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    · intro Δ hΔ Δ' hΔ' hne
      refine Finset.disjoint_left.2 fun τ hτ hτ' => ?_
      obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hτ
      obtain ⟨x, hx, -⟩ := (Finset.mem_filter.1 h4).2
      exact Set.disjoint_left.1 (hdis hΔ hΔ' hne) (h5 hx) ((Finset.mem_filter.1 hτ').2 hx)
  calc _ ≤ ((∑ Δ ∈ 𝒞, ∑ τ ∈ D Δ, ((sides f τ ∩ interiorLines f Δ).card + 3) : ℕ) : ℝ) :=
        Nat.cast_le.2 h1
    _ ≤ ∑ Δ ∈ 𝒞, ((2 * √c + 3) * (I Δ).card + (40 * c + 9)) := by
        rw [Nat.cast_sum]
        exact Finset.sum_le_sum h2
    _ = (2 * √c + 3) * ((∑ Δ ∈ 𝒞, (I Δ).card : ℕ) : ℝ) + 𝒞.card * (40 * c + 9) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
    _ ≤ (2 * √c + 3) * C.card + 𝒞.card * (40 * c + 9) := by
        have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 h3)
          (by positivity : 0 ≤ 2 * √c + 3)
        linarith
    _ = _ := by ring

/-- **The complexity of `m` cells in an arrangement of `n` lines** (K. Clarkson, H. Edelsbrunner,
L. Guibas, M. Sharir, E. Welzl, 1990; J. Matoušek, *Lectures on Discrete Geometry*, Section 4.1 and
Exercise 4.3.3): the sum of the numbers of edges of `m` different cells is at most
`K (m^(2/3) n^(2/3) + m + n)` with an absolute constant `K`. -/
theorem exists_maxCellFaces_one_le : ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ,
    (maxCellFaces 1 m n : ℝ) ≤
      K * ((m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + m + n) := by
  obtain ⟨K, hK, hcut⟩ := exists_isCutting.{0, 0} 2
  refine ⟨5 + 49 * K, by positivity, fun m n => ?_⟩
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨f, hf, C, hC, hm, h0⟩ := exists_sum_eq_maxCellFaces 1 m n
  have hlin := hf.linear_ne_zero (by omega)
  have hinj := hf.injective_hyperplane (by omega)
  rw [Finset.sum_congr rfl fun τ hτ => ncard_cellFaces_one hd hlin hinj (hC hτ)] at h0
  rw [← h0]
  have hCm : (C.card : ℝ) ≤ m := Nat.cast_le.2 (hm ▸ min_le_left _ _)
  set X : ℝ := (m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the bound for a given number `r`
  have key : ∀ r : ℝ, 1 ≤ r → ((∑ τ ∈ C, (sides f τ).card : ℕ) : ℝ) ≤
      2 * m * √(n / r) + 3 * m + K * r ^ 2 * (40 * (n / r) + 9) := fun r hr => by
    obtain ⟨𝒞, h1, h2, h3⟩ := hcut hd f Finset.univ (fun i _ => by
      by_contra! h4
      refine hlin i (LinearMap.ext fun v => ?_)
      have h5 := linear_sub (f i) v 0
      rwa [h4, h4, sub_zero, sub_zero] at h5) r hr
    have h4 := sum_card_sides_le_of_isCutting hd hlin hinj hC h1 h3
    rw [Fintype.card_fin] at h4
    have h5 : 0 ≤ (n : ℝ) / r := by positivity
    have h6 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 40 * ((n : ℝ) / r) + 9)
    have h7 := mul_le_mul_of_nonneg_right hCm (Real.sqrt_nonneg ((n : ℝ) / r))
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : ∑ τ ∈ C, (sides f τ).card = 0 := Finset.sum_eq_zero fun τ _ => by
      rw [Finset.card_eq_zero]
      exact Finset.eq_empty_of_isEmpty _
    rw [h1, Nat.cast_zero]
    positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases le_total ((m : ℝ) ^ 2) n with h1 | h1
  · -- few cells
    have h2 := sum_card_sides_le hd hC
    rw [Fintype.card_fin] at h2
    have h3 : (m : ℝ) ≤ √n := Real.le_sqrt_of_sq_le h1
    have h4 : (m : ℝ) * √n ≤ n := (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hn0)
    have h5 := mul_le_mul_of_nonneg_right hCm (Real.sqrt_nonneg (n : ℝ))
    have h6 : 0 ≤ K * (X + m + n) := by positivity
    linarith
  have hmpos : (0 : ℝ) < m := by
    by_contra! h2
    nlinarith
  rcases le_total ((n : ℝ) ^ 2) m with h2 | h2
  · -- many cells
    have h3 := key n hn1
    rw [div_self (by positivity), Real.sqrt_one] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 hK.le
    have h5 : 0 ≤ K * (X + n) := by positivity
    linarith
  · set a : ℝ := (m : ℝ) ^ (1 / 3 : ℝ) with ha
    set b : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with hb
    have ha0 : 0 < a := by positivity
    have hb0 : 0 < b := by positivity
    have ha3 : a ^ 3 = m := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hm0]
      norm_num
    have hb3 : b ^ 3 = n := by
      rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hn0]
      norm_num
    have hXab : X = a ^ 2 * b ^ 2 := by
      rw [hX, ha, hb, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hm0,
        ← Real.rpow_mul hn0]
      norm_num
    have hab : b ≤ a ^ 2 := by
      refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
      rw [hb3, ← pow_mul, mul_comm 2 3, pow_mul, ha3]
      exact h1
    have hba : a ≤ b ^ 2 := by
      refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
      rw [ha3, ← pow_mul, mul_comm 2 3, pow_mul, hb3]
      exact h2
    have h3 := key (a ^ 2 / b) ((one_le_div hb0).2 hab)
    have h4 : (n : ℝ) / (a ^ 2 / b) = (b ^ 2 / a) ^ 2 := by
      rw [← hb3]
      field_simp
    rw [h4, Real.sqrt_sq (by positivity)] at h3
    have h5 : 2 * (m : ℝ) * (b ^ 2 / a) = 2 * X := by
      rw [hXab, ← ha3]
      field_simp
    have h6 : K * (a ^ 2 / b) ^ 2 * (40 * (b ^ 2 / a) ^ 2 + 9) =
        40 * (K * X) + 9 * (K * (a ^ 2 / b) ^ 2) := by
      rw [hXab]
      field_simp
    have h7 : (a ^ 2 / b) ^ 2 ≤ X := by
      rw [hXab, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [div_le_iff₀ hb0]
      nlinarith
    have h8 := mul_le_mul_of_nonneg_left h7 hK.le
    have h9 : 0 ≤ K * (m + n) := by positivity
    rw [h5, h6] at h3
    linarith

end TopComb.AffineArrangement
