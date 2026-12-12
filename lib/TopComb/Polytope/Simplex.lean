module

public import TopComb.Polytope.Skeleton
public import TopComb.Prescribable.Complex

@[expose] public section

/-!
# Faces and skeleta of the standard simplex

The simplex `Δ_N = Simplex N ⊆ ℝ^{N+1}` is a polytope (`isPolytope_simplex`) of dimension `N`
(`affineDim_simplex`), the convex hull of the standard basis vectors `Pi.single j 1`
(`simplex_eq_convexHull`). The minimal face of a point `x ∈ Δ_N` is the face spanned by the
vertices in the support of `x`, so its dimension is `#(supp x) − 1`
(`affineDim_minimalFace_simplex`). Hence:

* `mem_skeleton_simplex_iff`: `x` lies in the `m`-skeleton if and only if `#(supp x) ≤ m + 1`;
* `mem_skeleton_zero_simplex_iff`: the `0`-skeleton consists of the vertices `Pi.single j 1`;
* `skeleton_simplex_eq`: the `m`-skeleton of the polytope `Δ_N` is the realization of the
  simplicial `m`-skeleton `(Cx.full N).skel m`.

The dimension count uses `affineDim_convexHull`: in any real vector space, a set and its convex
hull have the same dimension.
-/

noncomputable section

open Set

namespace TopComb.Polytope

/-- A set and its convex hull have the same dimension. -/
theorem affineDim_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) :
    Convex.affineDim (convexHull ℝ s) = Convex.affineDim s := by
  rw [Convex.affineDim_eq_finrank_direction_affineSpan,
    Convex.affineDim_eq_finrank_direction_affineSpan, affineSpan_convexHull]

variable {N : ℕ}

theorem convex_simplex (N : ℕ) : Convex ℝ (Simplex N) := by
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
  refine ⟨fun v => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx0 v)) (mul_nonneg hb (hy0 v))
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx1, hy1, hab]

theorem single_mem_simplex (j : Fin (N + 1)) : (Pi.single j 1 : Fin (N + 1) → ℝ) ∈ Simplex N :=
  ⟨fun v => by by_cases h : v = j <;> simp [h], by simp⟩

/-- The support of a point of `Δ_N` is nonempty. -/
theorem supp_nonempty_of_mem_simplex {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) :
    (supp x).Nonempty := by
  by_contra h
  have h0 : ∀ j, x j = 0 := fun j => by
    simpa [supp] using fun hj : x j ≠ 0 => h ⟨j, by simpa [supp] using hj⟩
  simpa [h0] using hx.2

/-- A point of `Δ_N` supported in `S` is a convex combination of the vertices `Pi.single j 1`,
`j ∈ S`. -/
theorem mem_convexHull_image_single {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N)
    {S : Finset (Fin (N + 1))} (hS : supp x ⊆ S) :
    x ∈ convexHull ℝ (S.image fun j => (Pi.single j 1 : Fin (N + 1) → ℝ) : Set _) := by
  have h0 : ∀ j ∉ S, x j = 0 := fun j hj => by
    by_contra h
    exact hj (hS (by simpa [supp] using h))
  have hx' : x = ∑ j ∈ S, x j • (Pi.single j 1 : Fin (N + 1) → ℝ) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq]
    split_ifs with hi
    · rfl
    · exact h0 i hi
  rw [hx']
  refine (convex_convexHull ℝ _).sum_mem (fun j _ => hx.1 j) ?_ fun j hj =>
    subset_convexHull ℝ _ (by simp only [Finset.coe_image]; exact mem_image_of_mem _ hj)
  rw [← hx.2]
  exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj => h0 j hj

theorem convexHull_image_single_subset (S : Finset (Fin (N + 1))) :
    convexHull ℝ (S.image fun j => (Pi.single j 1 : Fin (N + 1) → ℝ) : Set _) ⊆ Simplex N :=
  convexHull_min (by simp only [Finset.coe_image]; rintro _ ⟨j, -, rfl⟩; exact single_mem_simplex j)
    (convex_simplex N)

/-- `Δ_N` is the convex hull of the standard basis vectors. -/
theorem simplex_eq_convexHull (N : ℕ) :
    Simplex N =
      convexHull ℝ (Finset.univ.image fun j => (Pi.single j 1 : Fin (N + 1) → ℝ) : Set _) :=
  Subset.antisymm (fun _ hx => mem_convexHull_image_single hx (Finset.subset_univ _))
    (convexHull_image_single_subset _)

theorem isPolytope_simplex (N : ℕ) : Convex.IsPolytope (Simplex N) :=
  ⟨_, (simplex_eq_convexHull N).symm⟩

theorem affineIndependent_single :
    AffineIndependent ℝ fun j : Fin (N + 1) => (Pi.single j 1 : Fin (N + 1) → ℝ) := by
  convert (Pi.basisFun ℝ (Fin (N + 1))).linearIndependent.affineIndependent using 1
  funext j
  simp

/-- The face of `Δ_N` spanned by `m + 1` vertices has dimension `m`. -/
theorem affineDim_image_single {S : Finset (Fin (N + 1))} {m : ℕ} (hS : S.card = m + 1) :
    Convex.affineDim
      (S.image fun j => (Pi.single j 1 : Fin (N + 1) → ℝ) : Set (Fin (N + 1) → ℝ)) = m :=
  affineIndependent_single.finrank_vectorSpan_image_finset hS

/-- `Δ_N` has dimension `N`. -/
theorem affineDim_simplex (N : ℕ) : Convex.affineDim (Simplex N) = N := by
  rw [simplex_eq_convexHull, affineDim_convexHull]
  exact affineDim_image_single (by simp)

/-- For `x ∈ Δ_N` and `j` in the support of `x`, the vertex `Pi.single j 1` lies in the minimal
face of `x`: `x` is an open convex combination of this vertex and a point of `Δ_N`. -/
theorem single_mem_minimalFace {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) {j : Fin (N + 1)}
    (hj : j ∈ supp x) :
    (Pi.single j 1 : Fin (N + 1) → ℝ) ∈ Convex.minimalFace (Simplex N) x := by
  have hF := Convex.isFace_minimalFace (isPolytope_simplex N) hx
  have hxj : x j ≤ 1 := by
    rw [← hx.2]
    exact Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ j)
  rcases hxj.eq_or_lt with h1 | h1
  · -- `x` is the vertex itself.
    have hrest : ∀ i ∈ Finset.univ.erase j, x i = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx.1 i).1 ?_
      have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
      rw [hx.2, h1] at this
      linarith
    have : x = Pi.single j 1 := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [h1]
      · simp [hi, hrest i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)]
    rw [← this]
    exact Convex.mem_minimalFace _ x
  · set t := 1 - x j with ht
    have htpos : 0 < t := by linarith
    have hxj0 : 0 < x j := lt_of_le_of_ne (hx.1 j) (Ne.symm (by simpa [supp] using hj))
    set y : Fin (N + 1) → ℝ := t⁻¹ • (x - x j • Pi.single j 1) with hy
    have hyS : y ∈ Simplex N := by
      refine ⟨fun i => ?_, ?_⟩
      · simp only [hy, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        refine mul_nonneg (inv_nonneg.2 htpos.le) ?_
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi, hx.1 i]
      · simp only [hy, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, hx.2]
        simp [Pi.single_apply, ← ht, htpos.ne']
    have hcomb : (1 - t) • (Pi.single j 1 : Fin (N + 1) → ℝ) + t • y = x := by
      rw [hy, smul_inv_smul₀ htpos.ne', ht]
      simp
    refine hF.mem_left_of_open_combo (single_mem_simplex j) hyS ⟨htpos, by linarith⟩ ?_
    rw [hcomb]
    exact Convex.mem_minimalFace _ x

/-- The points of `Δ_N` supported in `S` form a face of `Δ_N`. -/
theorem isFace_simplex_supp_subset (S : Finset (Fin (N + 1))) :
    Convex.IsFace (Simplex N) {y | y ∈ Simplex N ∧ ∀ j ∉ S, y j = 0} := by
  refine ((isPolytope_simplex N).isFace_iff_isExtreme ?_).2 ⟨fun y hy => hy.1, ?_⟩
  · rintro y ⟨hy, hy0⟩ z ⟨hz, hz0⟩ a b ha hb hab
    exact ⟨convex_simplex N hy hz ha hb hab, fun j hj => by simp [hy0 j hj, hz0 j hj]⟩
  · rintro y hy z hz u ⟨-, hu0⟩ ⟨a, b, ha, hb, -, rfl⟩
    refine ⟨hy, fun j hj => ?_⟩
    have := hu0 j hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have h := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (hy.1 j))
      (mul_nonneg hb.le (hz.1 j))).1 this
    exact (mul_eq_zero.1 h.1).resolve_left ha.ne'

/-- The minimal face of `x ∈ Δ_N` is spanned by the vertices in the support of `x`: its dimension
is `#(supp x) − 1`. -/
theorem affineDim_minimalFace_simplex {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) :
    Convex.affineDim (Convex.minimalFace (Simplex N) x) + 1 = (supp x).card := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Finset.card_pos.2 (supp_nonempty_of_mem_simplex hx))
  rw [zero_add] at hm
  have hdim := affineDim_image_single hm
  have hle : Convex.affineDim (Convex.minimalFace (Simplex N) x) ≤ m := by
    have hsub : Convex.minimalFace (Simplex N) x ⊆
        convexHull ℝ ((supp x).image fun j => (Pi.single j 1 : Fin (N + 1) → ℝ) : Set _) := by
      refine (Convex.minimalFace_subset (isFace_simplex_supp_subset (supp x))
        (And.intro hx fun j hj => by simpa [supp] using hj)).trans ?_
      rintro y ⟨hy, hy0⟩
      exact mem_convexHull_image_single hy fun j hj => by
        by_contra h
        exact (by simpa [supp] using hj : y j ≠ 0) (hy0 j h)
    exact (Convex.affineDim_mono hsub).trans (by rw [affineDim_convexHull, hdim])
  have hge : m ≤ Convex.affineDim (Convex.minimalFace (Simplex N) x) := by
    rw [← hdim]
    refine Convex.affineDim_mono ?_
    simp only [Finset.coe_image]
    rintro _ ⟨j, hj, rfl⟩
    exact single_mem_minimalFace hx hj
  omega

/-- A point of `Δ_N` lies in the `m`-skeleton if and only if its support has at most `m + 1`
elements. -/
theorem mem_skeleton_simplex_iff {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) {m : ℕ} :
    x ∈ skeleton (Simplex N) m ↔ (supp x).card ≤ m + 1 := by
  rw [mem_skeleton_iff (isPolytope_simplex N) hx, ← affineDim_minimalFace_simplex hx]
  omega

/-- The `0`-skeleton of `Δ_N` consists of its vertices. -/
theorem mem_skeleton_zero_simplex_iff {x : Fin (N + 1) → ℝ} :
    x ∈ skeleton (Simplex N) 0 ↔ ∃ j, x = Pi.single j 1 := by
  constructor
  · intro h
    have hx := skeleton_subset _ _ h
    have hcard := (mem_skeleton_simplex_iff hx).1 h
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1
      (le_antisymm hcard (Finset.card_pos.2 (supp_nonempty_of_mem_simplex hx)))
    have h0 : ∀ i ≠ j, x i = 0 := fun i hi => by
      by_contra h
      exact hi (Finset.mem_singleton.1 (hj ▸ (by simpa [supp] using h : i ∈ supp x)))
    refine ⟨j, funext fun i => ?_⟩
    by_cases hi : i = j
    · subst hi
      have := hx.2
      rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i),
        Finset.sum_eq_zero fun l hl => h0 l (Finset.ne_of_mem_erase hl)] at this
      simpa using this
    · simp [hi, h0 i hi]
  · rintro ⟨j, rfl⟩
    refine (mem_skeleton_simplex_iff (single_mem_simplex j)).2 ?_
    have : supp (Pi.single j 1 : Fin (N + 1) → ℝ) = {j} := by
      ext i
      by_cases hi : i = j <;> simp [supp, Pi.single_apply, hi]
    simp [this]

/-- The `m`-skeleton of the polytope `Δ_N` is the realization of the simplicial `m`-skeleton of
the full simplex. -/
theorem skeleton_simplex_eq (N m : ℕ) : skeleton (Simplex N) m = ((Cx.full N).skel m).space := by
  ext x
  simp only [Cx.space, Cx.skel, Cx.full, Realization, mem_ofPred_eq]
  constructor
  · intro h
    have hx := skeleton_subset _ _ h
    exact ⟨hx.1, hx.2, supp_nonempty_of_mem_simplex hx, (mem_skeleton_simplex_iff hx).1 h⟩
  · rintro ⟨h0, h1, -, hcard⟩
    exact (mem_skeleton_simplex_iff ⟨h0, h1⟩).2 hcard

end TopComb.Polytope
