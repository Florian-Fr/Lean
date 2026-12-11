module

public import TopComb.MW.PLB.Statements
public import TopComb.PLTop.GenericCone

@[expose] public section

/-!
# The slices have the expected dimension (for `CutDownStmt`)

`dimLE_of_prod_subset`: if `A × U` (with `U ⊆ F` open, nonempty) is covered by finitely many
affine subspaces of dimension `≤ n`, then `A` is covered by affine subspaces of dimension
`≤ n - dim F`. For each `x ∈ A`, some covering subspace contains all of `x × F` (else a generic
`u ∈ U` misses all the fibres), so its direction contains `0 × F`, and its projection to `E` has
dimension `≤ n - dim F`.

Hence `dim Mᵢ ≤ nᵢ - c` for a sliced configuration (`SlicedConfig.dimLE_M`): `Mᵢ × B(b, δ)` lies
in the PL image `Fᵢ (Cube nᵢ)`.
-/

noncomputable section

open Set Metric Module TopComb

namespace TopComb.MW.L4.CutDown

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A subspace containing `0 × F` projects to a subspace of dimension `dim W - dim F`. -/
theorem finrank_map_fst_add {W : Submodule ℝ (E × F)}
    (hW : ∀ v : F, ((0 : E), v) ∈ W) :
    finrank ℝ (W.map (LinearMap.fst ℝ E F)) + finrank ℝ F = finrank ℝ W := by
  set f := (LinearMap.fst ℝ E F).comp W.subtype
  have hr : LinearMap.range f = W.map (LinearMap.fst ℝ E F) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hle : LinearMap.ker (LinearMap.fst ℝ E F) ≤ W := by
    rw [LinearMap.ker_fst]
    rintro _ ⟨v, rfl⟩
    exact hW v
  have hk : finrank ℝ (LinearMap.ker f) = finrank ℝ F := by
    rw [LinearMap.ker_comp, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, LinearMap.ker_fst,
      LinearMap.finrank_range_of_inj LinearMap.inr_injective]
  rw [← hr, ← hk, LinearMap.finrank_range_add_finrank_ker]

/-- **Product dimension**: `A × U ⊆ ⋃ Pₖ` with `U` open nonempty and `dim Pₖ ≤ n` gives
`dim A ≤ n - dim F`. -/
theorem dimLE_of_prod_subset {A : Set E} {U : Set F} (hU : IsOpen U) (hUne : U.Nonempty)
    {n : ℤ} (h : DimLE (A ×ˢ U) n) : DimLE A (n - finrank ℝ F) := by
  obtain ⟨N, P, hcov, hP⟩ := h
  classical
  let good : Finset (Fin N) := Finset.univ.filter fun k => ∀ v : F, ((0 : E), v) ∈ (P k).direction
  have hcov' : A ⊆ ⋃ k ∈ (good : Set (Fin N)),
      (((P k).map (AffineMap.fst (k := ℝ) (P1 := E) (P2 := F)) : AffineSubspace ℝ E) : Set E) := by
    intro x hx
    -- the fibres `{u | (x, u) ∈ Pₖ}`
    let R : Fin N → AffineSubspace ℝ F := fun k =>
      (P k).comap ((AffineMap.const ℝ F x).prod (AffineMap.id ℝ F))
    have hR : ∀ k u, u ∈ R k ↔ (x, u) ∈ P k := fun k u => by
      simp [R, AffineSubspace.mem_comap]
    by_cases hall : ∃ k, R k = ⊤
    · obtain ⟨k, hk⟩ := hall
      have hmem : ∀ u, (x, u) ∈ P k := fun u => (hR k u).1 (hk ▸ AffineSubspace.mem_top ℝ F u)
      refine mem_iUnion₂.2 ⟨k, ?_, ?_⟩
      · simp only [good, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
        intro v
        have := AffineSubspace.vsub_mem_direction (hmem v) (hmem 0)
        simpa using this
      · exact ⟨(x, 0), hmem 0, rfl⟩
    · push Not at hall
      have hgen : ∀ᶠ u in genericFilter F, ∀ k, u ∉ R k := by
        refine Filter.eventually_all.2 fun k => ?_
        rcases (R k : Set F).eq_empty_or_nonempty with he | hne
        · exact Filter.Eventually.of_forall fun u hu => by
            rw [← SetLike.mem_coe, he] at hu; exact hu
        · refine eventually_genericFilter_not_mem _ fun htop => hall k ?_
          exact (AffineSubspace.direction_eq_top_iff_of_nonempty hne).1 htop
      obtain ⟨u, huU, hu⟩ := genericFilter.exists_mem hU hUne hgen
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov (mk_mem_prod hx huU))
      exact (hu k ((hR k u).2 hk)).elim
  refine (DimLE.biUnion (Finset.finite_toSet good) fun k hk => dimLE_of_subset subset_rfl ?_).mono
    hcov' le_rfl
  have hgk : ∀ v : F, ((0 : E), v) ∈ (P k).direction := by
    simpa [good] using hk
  rw [AffineSubspace.map_direction]
  have := finrank_map_fst_add hgk
  have h2 := hP k
  change (finrank ℝ ((P k).direction.map (LinearMap.fst ℝ E F)) : ℤ) ≤ n - finrank ℝ F
  omega

omit [FiniteDimensional ℝ F] in
/-- The PL image of a set of `ℝⁿ` has dimension `≤ n`. -/
theorem dimLE_image' {n : ℕ} {f : (Fin n → ℝ) → F} {S : Set (Fin n → ℝ)}
    (hf : TauCeti.IsPiecewiseAffineOn f S) : DimLE (f '' S) n := by
  obtain ⟨N, C, A, -, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hf
  refine ⟨N, fun k => (⊤ : AffineSubspace ℝ (Fin n → ℝ)).map (A k).toAffineMap, ?_, fun k => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hx)
    refine mem_iUnion.2 ⟨k, ?_⟩
    rw [heq k ⟨hx, hk⟩]
    exact AffineSubspace.mem_map.2 ⟨x, AffineSubspace.mem_top _ _ _, rfl⟩
  · rw [AffineSubspace.map_direction, AffineSubspace.direction_top, Submodule.map_top]
    have := LinearMap.finrank_range_le (A k).toAffineMap.linear
    rw [Module.finrank_fin_fun] at this
    exact_mod_cast this

/-- **The slices have dimension `≤ nᵢ - c`.** -/
theorem _root_.TopComb.MW.L4.SlicedConfig.dimLE_M {q s c : ℕ} {n : Fin q → ℕ}
    (S : SlicedConfig q s c n) (i : Fin q) {m : ℕ} (hm : m + c = n i) : DimLE (S.M i) m := by
  have hsub : S.M i ×ˢ ball S.b S.δ ⊆ S.F i '' Cube (n i) := by
    rintro ⟨x, u⟩ ⟨hx, hu⟩
    obtain ⟨y, hy, hyx⟩ := hx
    have hx1 : x ∈ closedBall (0 : Fin s → ℝ) 1 := by
      have := (S.proper i).1 hy
      rw [hyx, mem_closedBall_zero_iff] at this
      exact mem_closedBall_zero_iff.2 ((norm_fst_le _).trans this)
    exact (S.vert i x hx1 u (ball_subset_closedBall hu)).2 ⟨y, hy, hyx⟩
  have h := dimLE_of_prod_subset isOpen_ball (nonempty_ball.2 S.δ_pos)
    ((dimLE_image' (S.pl i)).mono hsub le_rfl)
  rw [Module.finrank_fin_fun] at h
  exact h.mono subset_rfl (by omega)

end TopComb.MW.L4.CutDown
