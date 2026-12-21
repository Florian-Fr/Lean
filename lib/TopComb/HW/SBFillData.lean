module

public import TopComb.HW.SBFillInterp

@[expose] public section

/-!
# The join decomposition of a triangulated polyhedron along a subpolyhedron

Let `S` be a compact polyhedron, `A ⊆ S` a compact subpolyhedron and `b` a PL map on `S`.
Triangulate `S` with `A` a subcomplex and `b` affine on every simplex. Every simplex `s` splits
into the face `s ∩ A` (vertices in `A`) and the opposite face `j` (vertices off `A`), and a
point `x = ∑ aₑ e` of `s` is the join point `(1 - λ) x_a + λ x_j` with `λ = ∑_{e ∈ j} aₑ`.
`TopComb.HW.exists_joinData` records the PL maps that this decomposition provides on `S`
(for the filling map of the single-ball proof of Step B):

* `lam x = λ`, `bet x = λ x_j = ∑_{e ∈ j} aₑ e`;
* `gam x = (1 - λ) b(x_a) = ∑_{e ∈ s ∩ A} aₑ b(e)` and `del x = λ b(x_j)`, with `gam + del = b`;
* the compact set `J ⊆ S`, the union of the simplices with no vertex in `A`, disjoint from `A`,
  containing `x_j = λ⁻¹ • bet x` whenever `λ > 0`.

The coordinates of `gam` vanish wherever those of `b` vanish on `A`. Only the subcomplex
property of `A` is used, not fullness.
-/

noncomputable section

open Set Metric Geometry

namespace TopComb.HW

variable {p d : ℕ}

/-- Weights supported on the vertices off `A`: the sum over a simplex of the terms with
`e ∉ A`. -/
private theorem sum_ite_mem {M : Type*} [AddCommMonoid M] (s : Finset (Fin p → ℝ))
    (A : Set (Fin p → ℝ)) [DecidablePred (· ∈ A)] (f : (Fin p → ℝ) → M) :
    ∑ e ∈ s, (if e ∈ A then 0 else f e) = ∑ e ∈ s.filter (· ∉ A), f e := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun e _ => by by_cases he : e ∈ A <;> simp [he]

/-- **The join decomposition** of a triangulated compact polyhedron `S` along a compact
subpolyhedron `A`, for a PL map `b` on `S`. -/
theorem exists_joinData {S A : Set (Fin p → ℝ)} (hS : IsCompactPolyhedron S)
    (hA : IsCompactPolyhedron A) (hAS : A ⊆ S) {b : (Fin p → ℝ) → Fin d → ℝ}
    (hb : TauCeti.IsPLOn b S) :
    ∃ (lam : (Fin p → ℝ) → ℝ) (bet : (Fin p → ℝ) → Fin p → ℝ)
      (gam del : (Fin p → ℝ) → Fin d → ℝ) (J : Set (Fin p → ℝ)),
      TauCeti.IsPiecewiseAffineOn lam S ∧ TauCeti.IsPiecewiseAffineOn bet S ∧
      TauCeti.IsPiecewiseAffineOn gam S ∧ IsCompact J ∧ J ⊆ S ∧ Disjoint J A ∧
      ∀ x ∈ S, 0 ≤ lam x ∧ lam x ≤ 1 ∧ gam x + del x = b x ∧
        (∀ i, (∀ y ∈ A, b y i = 0) → gam x i = 0) ∧
        (lam x = 0 → bet x = 0 ∧ del x = 0) ∧
        (0 < lam x → (lam x)⁻¹ • bet x ∈ J ∧ b ((lam x)⁻¹ • bet x) = (lam x)⁻¹ • del x) := by
  classical
  obtain ⟨K, ⟨hKf, hKS⟩, hsub, haff⟩ := hS.exists_triangulation (ι := Unit) (M := Unit)
    (Y := fun _ => A) (fun _ => hA) (fun _ => hAS) (f := fun _ => b) (fun _ => hb)
  obtain ⟨lam, hlam, hlamA⟩ := exists_interp K hKf (fun v => if v ∈ A then (0 : ℝ) else 1)
  obtain ⟨bet, hbet, hbetA⟩ :=
    exists_interp K hKf (fun v => if v ∈ A then (0 : Fin p → ℝ) else v)
  obtain ⟨gam, hgam, hgamA⟩ :=
    exists_interp K hKf (fun v => if v ∈ A then b v else (0 : Fin d → ℝ))
  obtain ⟨del, -, hdelA⟩ :=
    exists_interp K hKf (fun v => if v ∈ A then (0 : Fin d → ℝ) else b v)
  set J : Set (Fin p → ℝ) :=
    ⋃ s ∈ {s ∈ K.faces | ∀ v ∈ s, v ∉ A}, convexHull ℝ (s : Set (Fin p → ℝ)) with hJ
  -- `b` on a simplex
  have hbs : ∀ s ∈ K.faces, ∃ B : (Fin p → ℝ) →ᴬ[ℝ] (Fin d → ℝ), (∀ v ∈ s, B v = b v) ∧
      EqOn b B (convexHull ℝ (s : Set (Fin p → ℝ))) := by
    intro s hs
    obtain ⟨B, hB⟩ := haff s hs ()
    exact ⟨B, fun v hv => (hB (subset_convexHull ℝ _ hv)).symm, hB⟩
  -- `lam` on a simplex
  have hlam_eq : ∀ s ∈ K.faces, ∀ a : (Fin p → ℝ) → ℝ, (∀ e, 0 ≤ a e) →
      ∑ e ∈ s, a e = 1 → lam (∑ e ∈ s, a e • e) = ∑ e ∈ s.filter (· ∉ A), a e := by
    intro s hs a ha0 ha1
    obtain ⟨Al, hAl, hlEq⟩ := hlamA s hs
    rw [interp_apply hAl hlEq ha0 ha1, ← sum_ite_mem]
    exact Finset.sum_congr rfl fun e _ => by by_cases he : e ∈ A <;> simp [he]
  -- `lam` vanishes on `A`
  have hlam0 : ∀ x ∈ A, lam x = 0 := by
    intro x hx
    rw [← (hsub ()).2] at hx
    obtain ⟨t, ⟨htK, htA⟩, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨a, ha0, -, ha1, rfl⟩ := exists_weights hxt
    rw [hlam_eq t htK a ha0 ha1]
    refine Finset.sum_eq_zero fun e he => ?_
    exact absurd (htA (subset_convexHull ℝ _ (Finset.mem_filter.1 he).1))
      (Finset.mem_filter.1 he).2
  -- `lam` is `1` on `J`
  have hlam1 : ∀ x ∈ J, lam x = 1 := by
    intro x hx
    simp only [hJ, mem_iUnion, mem_ofPred_eq] at hx
    obtain ⟨t, ⟨htK, htA⟩, hxt⟩ := hx
    obtain ⟨a, ha0, -, ha1, rfl⟩ := exists_weights hxt
    rw [hlam_eq t htK a ha0 ha1, ← ha1]
    exact Finset.sum_congr (Finset.filter_true_of_mem htA) fun _ _ => rfl
  refine ⟨lam, bet, gam, del, J, hKS ▸ hlam, hKS ▸ hbet, hKS ▸ hgam, ?_, ?_, ?_, ?_⟩
  · exact (hKf.subset (sep_subset _ _)).isCompact_biUnion fun s _ =>
      (Finset.finite_toSet s).isCompact_convexHull (𝕜 := ℝ)
  · intro x hx
    simp only [hJ, mem_iUnion, mem_ofPred_eq] at hx
    obtain ⟨t, ⟨htK, -⟩, hxt⟩ := hx
    rw [← hKS]
    exact SimplicialComplex.mem_space_iff.2 ⟨t, htK, hxt⟩
  · refine Set.disjoint_left.2 fun x hxJ hxA => ?_
    have h1 := hlam1 x hxJ
    rw [hlam0 x hxA] at h1
    exact zero_ne_one h1
  intro x hx
  rw [← hKS] at hx
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨a, ha0, -, ha1, rfl⟩ := exists_weights hxs
  set s₁ := s.filter (· ∉ A) with hs₁
  obtain ⟨B, hBv, hB⟩ := hbs s hs
  obtain ⟨Ab, hAb, hbEq⟩ := hbetA s hs
  obtain ⟨Ag, hAg, hgEq⟩ := hgamA s hs
  obtain ⟨Ad, hAd, hdEq⟩ := hdelA s hs
  have hl : lam (∑ e ∈ s, a e • e) = ∑ e ∈ s₁, a e := hlam_eq s hs a ha0 ha1
  have hbet' : bet (∑ e ∈ s, a e • e) = ∑ e ∈ s₁, a e • e := by
    rw [interp_apply hAb hbEq ha0 ha1, ← sum_ite_mem]
    exact Finset.sum_congr rfl fun e _ => by by_cases he : e ∈ A <;> simp [he]
  have hdel' : del (∑ e ∈ s, a e • e) = ∑ e ∈ s₁, a e • b e := by
    rw [interp_apply hAd hdEq ha0 ha1, ← sum_ite_mem]
    exact Finset.sum_congr rfl fun e _ => by by_cases he : e ∈ A <;> simp [he]
  have hgam' : gam (∑ e ∈ s, a e • e) =
      ∑ e ∈ s, a e • (if e ∈ A then b e else (0 : Fin d → ℝ)) :=
    interp_apply hAg hgEq ha0 ha1
  have hb' : b (∑ e ∈ s, a e • e) = ∑ e ∈ s, a e • b e := interp_apply hBv hB ha0 ha1
  have hs₁le : ∑ e ∈ s₁, a e ≤ 1 := by
    rw [← ha1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun e _ _ => ha0 e
  refine ⟨hl ▸ Finset.sum_nonneg fun e _ => ha0 e, hl ▸ hs₁le, ?_, ?_, ?_, ?_⟩
  · -- `gam + del = b`
    rw [hgam', hdel', hb', ← sum_ite_mem, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by by_cases he : e ∈ A <;> simp [he]
  · -- the coordinates of `gam` vanishing on `b(A)`
    intro i hi
    rw [hgam', Finset.sum_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases he : e ∈ A <;> simp [he, hi e]
  · -- `lam = 0`
    intro h0
    rw [hl] at h0
    have hz : ∀ e ∈ s₁, a e = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun e _ => ha0 e).1 h0
    refine ⟨?_, ?_⟩
    · rw [hbet']
      exact Finset.sum_eq_zero fun e he => by rw [hz e he, zero_smul]
    · rw [hdel']
      exact Finset.sum_eq_zero fun e he => by rw [hz e he, zero_smul]
  · -- `lam > 0`
    intro hpos
    rw [hl] at hpos ⊢
    rw [hbet', hdel']
    set ℓ := ∑ e ∈ s₁, a e with hℓ
    have hs₁ne : s₁.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [hℓ, h, Finset.sum_empty] at hpos
      exact lt_irrefl _ hpos
    have hs₁K : s₁ ∈ K.faces := K.down_closed hs (Finset.filter_subset _ _) hs₁ne
    set a' : (Fin p → ℝ) → ℝ := fun e => ℓ⁻¹ * a e with ha'
    have ha'0 : ∀ e, 0 ≤ a' e := fun e => mul_nonneg (inv_nonneg.2 hpos.le) (ha0 e)
    have ha'1 : ∑ e ∈ s₁, a' e = 1 := by
      rw [ha', ← Finset.mul_sum, ← hℓ, inv_mul_cancel₀ hpos.ne']
    have hy : ℓ⁻¹ • ∑ e ∈ s₁, a e • e = ∑ e ∈ s₁, a' e • e := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun e _ => by rw [smul_smul]
    have hyd : ℓ⁻¹ • ∑ e ∈ s₁, a e • b e = ∑ e ∈ s₁, a' e • b e := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun e _ => by rw [smul_smul]
    rw [hy, hyd]
    have hmem : ∑ e ∈ s₁, a' e • e ∈ convexHull ℝ (s₁ : Set (Fin p → ℝ)) :=
      (convex_convexHull ℝ _).sum_mem (fun e _ => ha'0 e) ha'1 fun e he =>
        subset_convexHull ℝ _ he
    refine ⟨?_, ?_⟩
    · simp only [hJ, mem_iUnion, mem_ofPred_eq]
      exact ⟨s₁, ⟨hs₁K, fun v hv => (Finset.mem_filter.1 hv).2⟩, hmem⟩
    · have hsub₁ : convexHull ℝ (s₁ : Set (Fin p → ℝ)) ⊆ convexHull ℝ (s : Set (Fin p → ℝ)) :=
        convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
      exact interp_apply (fun v hv => hBv v (Finset.filter_subset _ _ hv)) (hB.mono hsub₁)
        ha'0 ha'1

end TopComb.HW
