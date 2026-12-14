module

public import TopComb.PLGen.GPPerturb
public import TopComb.PLTop.SurgeryInputs
public import TauCeti.Analysis.Convex.Polyhedron.Simplex
public import TauCeti.Analysis.Convex.SimplicialComplex.Interpolation

@[expose] public section

/-!
# C5 (`GPApproxRelStatement`): relative general-position approximation

`exists_gpOn_approx_rel d : GPApproxRelStatement d`. Given cells `C i`, a PL map `h` on `⋃ C i`, in
general position on a polyhedron `A` and non-degenerate on `A`:

1. triangulate `⋃ C i` with every cell, every convex piece of `A`, every piece of `h` and every
   injectivity piece of `h` on `A` as subcomplexes (`exists_triangulation_cells`);
2. take two centroid subdivisions `L₁`, `L₂` (`exists_centroidSub`); `A` is full in `L₁`, and the
   vertices in `A` of simplices of `L₂` with a common tail lie in one simplex of `K` inside `A`
   (`shared_tail`), on which `h` is injective;
3. move the values of `h` at the vertices of `L₂` outside `A` to generic nearby values
   (`exists_gp_perturb`, from the relative Core Lemma) and interpolate on the simplices of `L₂`;
   outside `|L₂| = ⋃ C i` keep `h`.

The new map equals `h` on `A` (the simplices of `L₂` meeting `A` lie in `A`, where the vertex
values are unchanged), is `ε`-close to `h` (convex combinations of vertex changes `< ε`) and is in
general position.
-/

noncomputable section

open Set Finset Module Geometry

namespace TopComb.PLGen

variable {M : ℕ}

local notation "𝔼" => Fin M → ℝ

/-- A simplex in a cell of dimension `≤ n` has at most `n + 1` vertices. -/
theorem card_le_of_cell {t : Finset 𝔼} (hind : AffineIndependent ℝ ((↑) : t → 𝔼))
    {C : Set 𝔼} {n : ℕ} (hC : finrank ℝ (vectorSpan ℝ C) ≤ n)
    (h : convexHull ℝ (t : Set 𝔼) ⊆ C) : #t ≤ n + 1 := by
  classical
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨k, hk⟩ : ∃ k, #t = k + 1 := ⟨#t - 1, by have := hne.card_pos; omega⟩
  have h1 := hind.finrank_vectorSpan (n := k) (by simpa using hk)
  have hr : Set.range ((↑) : t → 𝔼) = (t : Set 𝔼) := by ext; simp
  rw [hr] at h1
  have h2 := Submodule.finrank_mono (vectorSpan_mono ℝ ((subset_convexHull ℝ _).trans h))
  omega

/-- Every simplex of a second centroid subdivision lies in a simplex of the base. -/
theorem IsCentroidSub.hull₂ {K L₁ L₂ : SimplicialComplex ℝ 𝔼} (h₁ : IsCentroidSub L₁ K)
    (h₂ : IsCentroidSub L₂ L₁) {t : Finset 𝔼} (ht : t ∈ L₂.faces) :
    ∃ s ∈ K.faces, convexHull ℝ (t : Set 𝔼) ⊆ convexHull ℝ (s : Set 𝔼) ∧ openS t ⊆ openS s := by
  obtain ⟨s₁, hs₁, h1, h1'⟩ := h₂.hull ht
  obtain ⟨s₀, hs₀, h0, h0'⟩ := h₁.hull hs₁
  exact ⟨s₀, hs₀, h1.trans h0, h1'.trans h0'⟩

/-- **C5 is a theorem.** -/
theorem exists_gpOn_approx_rel (d : ℕ) : GPApproxRelStatement d := by
  intro M ι _ C n hC h hh A hA hgpA hinjA ε hε
  classical
  obtain ⟨nh, Ph, Ah, hPh, hcovh, heqh⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hh
  obtain ⟨na, Pa, hPa, hAeq⟩ := hA
  obtain ⟨nq, Pq, hPq, hAq, hinjq⟩ := hinjA
  -- the triangulation
  let D : (Fin nh ⊕ Fin na) ⊕ Fin nq → Set (Fin M → ℝ) := Sum.elim (Sum.elim Ph Pa) Pq
  have hD : ∀ k, TauCeti.IsConvexPolyhedron (D k) := by
    rintro ((k | k) | k)
    exacts [hPh k, hPa k, hPq k]
  obtain ⟨K, hKf, hKsp, hKC, hKD⟩ := exists_triangulation_cells C (fun i => (hC i).2.1)
    (fun i => (hC i).1) D hD
  have hKA : IsSubOf K A := by
    rintro s hs ⟨x, hxs, hxA⟩
    rw [hAeq] at hxA ⊢
    obtain ⟨l, hl⟩ := mem_iUnion.1 hxA
    exact (hKD (.inl (.inr l)) s hs ⟨x, hxs, hl⟩).trans (subset_iUnion Pa l)
  have hKsub : ∀ s ∈ K.faces, convexHull ℝ (s : Set (Fin M → ℝ)) ⊆ ⋃ i, C i := fun s hs =>
    hKsp ▸ K.convexHull_subset_space hs
  have hKh : ∀ s ∈ K.faces, ∃ Aff : (Fin M → ℝ) →ᵃ[ℝ] (Fin d → ℝ),
      EqOn h Aff (convexHull ℝ (s : Set (Fin M → ℝ))) := by
    intro s hs
    obtain ⟨y, hy⟩ := openS_nonempty (K.nonempty_of_mem_faces hs)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcovh (hKsub s hs (intrinsicInterior_subset hy)))
    have hsk := hKD (.inl (.inl k)) s hs ⟨y, hy, hk⟩
    exact ⟨(Ah k).toAffineMap, fun x hx => heqh k ⟨hKsub s hs hx, hsk hx⟩⟩
  have hKinj : ∀ s ∈ K.faces, convexHull ℝ (s : Set (Fin M → ℝ)) ⊆ A →
      InjOn h (convexHull ℝ (s : Set (Fin M → ℝ))) := by
    intro s hs hsA
    obtain ⟨y, hy⟩ := openS_nonempty (K.nonempty_of_mem_faces hs)
    obtain ⟨r, hr⟩ := mem_iUnion.1 (hAq (hsA (intrinsicInterior_subset hy)))
    have hsr := hKD (.inr r) s hs ⟨y, hy, hr⟩
    exact (hinjq r).mono fun x hx => (⟨hsA hx, hsr hx⟩ : x ∈ A ∩ Pq r)
  -- two centroid subdivisions
  obtain ⟨L₁, hL₁f, hL₁sp, h₁⟩ := exists_centroidSub K hKf
  obtain ⟨L, hLf, hLsp, h₂⟩ := exists_centroidSub L₁ hL₁f
  have hLspace : L.space = ⋃ i, C i := hLsp.trans (hL₁sp.trans hKsp)
  have hLA : IsSubOf L A := h₂.isSubOf (h₁.isSubOf hKA)
  have hLh : ∀ t ∈ L.faces, ∃ Aff : (Fin M → ℝ) →ᵃ[ℝ] (Fin d → ℝ),
      EqOn h Aff (convexHull ℝ (t : Set (Fin M → ℝ))) := fun t ht => by
    obtain ⟨s₀, hs₀, hts, -⟩ := h₁.hull₂ h₂ ht
    obtain ⟨Aff, hAff⟩ := hKh s₀ hs₀
    exact ⟨Aff, hAff.mono hts⟩
  have hLinj : ∀ t ∈ L.faces, convexHull ℝ (t : Set (Fin M → ℝ)) ⊆ A →
      InjOn h (convexHull ℝ (t : Set (Fin M → ℝ))) := fun t ht htA => by
    obtain ⟨s₀, hs₀, hts, hots⟩ := h₁.hull₂ h₂ ht
    obtain ⟨y, hy⟩ := openS_nonempty (L.nonempty_of_mem_faces ht)
    have hs₀A := hKA s₀ hs₀ ⟨y, hots hy, htA (intrinsicInterior_subset hy)⟩
    exact (hKinj s₀ hs₀ hs₀A).mono hts
  have hdisj : ∀ t ∈ L.faces, ∀ t' ∈ L.faces, t.filter (· ∉ A) = t'.filter (· ∉ A) →
      (t.filter (· ∉ A)).Nonempty →
      InjOn h (convexHull ℝ ((t.filter (· ∈ A) ∪ t'.filter (· ∈ A) : Finset (Fin M → ℝ)) :
        Set (Fin M → ℝ))) := by
    intro t ht t' ht' hG hGne
    have key : ∀ {t t' : Finset (Fin M → ℝ)}, t ∈ L.faces → t' ∈ L.faces →
        t.filter (· ∉ A) = t'.filter (· ∉ A) → (t.filter (· ∉ A)).Nonempty →
        (t.filter (· ∈ A)).Nonempty →
        InjOn h (convexHull ℝ ((t.filter (· ∈ A) ∪ t'.filter (· ∈ A) : Finset (Fin M → ℝ)) :
          Set (Fin M → ℝ))) := by
      intro t t' ht ht' hG hGne hH
      obtain ⟨s₀, hs₀, hs₀A, hH1, hH2⟩ := shared_tail h₁ h₂ hKA ht ht' hG hGne hH
      refine (hKinj s₀ hs₀ hs₀A).mono (convexHull_min ?_ (convex_convexHull ℝ _))
      rw [coe_union]
      exact union_subset hH1 hH2
    rcases (t.filter (· ∈ A)).eq_empty_or_nonempty with hH | hH
    · rcases (t'.filter (· ∈ A)).eq_empty_or_nonempty with hH' | hH'
      · rw [hH, hH', Finset.union_empty, Finset.coe_empty, convexHull_empty]
        exact Set.injOn_empty _
      · rw [Finset.union_comm]
        exact key ht' ht hG.symm (hG ▸ hGne) hH'
    · exact key ht ht' hG hGne hH
  have hCsub : ∀ i, IsSubOf L (C i) := fun i => h₂.isSubOf (h₁.isSubOf (hKC i))
  have hCdim : ∀ i, ∀ t ∈ L.faces, convexHull ℝ (t : Set (Fin M → ℝ)) ⊆ C i → #t ≤ n i + 1 :=
    fun i t ht hsub => card_le_of_cell (L.indep ht) (hC i).2.2 hsub
  have hAfull : ∀ t ∈ L.faces,
      convexHull ℝ ((t.filter (· ∈ A) : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) ⊆ A :=
    fun t ht => (h₂.full (h₁.isSubOf hKA) ht).2
  obtain ⟨val, hvalA, hvald, hgp⟩ := exists_gp_perturb C n L hLf hLspace.ge hCsub hCdim A hAfull
    h hLh hLinj hdisj hgpA hε
  -- interpolation
  have : Finite L.faces := hLf.to_subtype
  obtain ⟨f, -, hfv, hfA⟩ := SimplicialComplex.exists_continuousOn_simplexwise_affine L
    (locallyFinite_of_finite _) val
  have hfaff : ∀ t ∈ L.faces, ∃ Aff : (Fin M → ℝ) →ᵃ[ℝ] (Fin d → ℝ),
      EqOn f Aff (convexHull ℝ (t : Set (Fin M → ℝ))) := fun t ht => by
    obtain ⟨B, -, hB⟩ := hfA t ht
    exact ⟨B.toAffineMap, hB⟩
  have hfvert : ∀ t ∈ L.faces, ∀ v ∈ t, f v = val v := fun t ht v hv =>
    hfv (L.down_closed ht (singleton_subset_iff.2 hv) (singleton_nonempty v))
  have hgpf := hgp f hfaff hfvert
  -- the new map
  refine ⟨fun x => if x ∈ L.space then f x else h x, ?_, ?_, ?_, ?_⟩
  · -- piecewise affine
    choose B _ hB using hfA
    refine TauCeti.isPiecewiseAffineOn_of_finite (ι := L.faces)
      (C := fun t => convexHull ℝ ((t : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)))
      (A := fun t => B t.1 t.2) (fun t => (L.indep t.2).isConvexPolyhedron_convexHull)
      (fun x hx => ?_) fun t x hx => ?_
    · obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 (hLspace ▸ hx)
      exact mem_iUnion.2 ⟨⟨t, ht⟩, hxt⟩
    · have hxL : x ∈ L.space := hLspace ▸ hx.1
      simp only [hxL, ↓reduceIte]
      exact hB t.1 t.2 hx.2
  · -- equal to `h` on `A`
    intro x hxA
    by_cases hxL : x ∈ L.space
    · simp only [hxL, ↓reduceIte]
      obtain ⟨t, ⟨ht, hxt⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hxL
      have htA := hLA t ht ⟨x, hxt, hxA⟩
      obtain ⟨Aff, hAff⟩ := hLh t ht
      obtain ⟨Bf, hBf⟩ := hfaff t ht
      obtain ⟨w, hw0, hw1, rfl⟩ := (mem_openS_iff (L.indep ht)).1 hxt
      have hm := intrinsicInterior_subset hxt
      rw [hBf hm, hAff hm, affine_sum Bf t w _ hw1, affine_sum Aff t w _ hw1]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvc := subset_convexHull ℝ _ hv
      rw [← hBf hvc, ← hAff hvc, hfvert t ht v hv, hvalA v (htA hvc)]
    · simp [hxL]
  · -- close to `h`
    intro z hz
    have hzL : z ∈ L.space := hLspace ▸ hz
    simp only [hzL, ↓reduceIte]
    obtain ⟨t, ⟨ht, hzt⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hzL
    obtain ⟨Aff, hAff⟩ := hLh t ht
    obtain ⟨Bf, hBf⟩ := hfaff t ht
    obtain ⟨w, hw0, hw1, rfl⟩ := (mem_openS_iff (L.indep ht)).1 hzt
    have hm := intrinsicInterior_subset hzt
    rw [hBf hm, hAff hm, affine_sum Bf t w _ hw1, affine_sum Aff t w _ hw1, dist_eq_norm,
      ← Finset.sum_sub_distrib]
    calc ‖∑ v ∈ t, (w v • Bf v - w v • Aff v)‖ ≤ ∑ v ∈ t, ‖w v • Bf v - w v • Aff v‖ :=
          norm_sum_le _ _
      _ < ∑ v ∈ t, w v * ε := by
          refine Finset.sum_lt_sum_of_nonempty (L.nonempty_of_mem_faces ht) fun v hv => ?_
          have hvc := subset_convexHull ℝ _ hv
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw0 v hv).le, ← hBf hvc, ← hAff hvc,
            hfvert t ht v hv, ← dist_eq_norm]
          exact mul_lt_mul_of_pos_left (hvald v) (hw0 v hv)
      _ = ε := by rw [← Finset.sum_mul, hw1, one_mul]
  · -- general position
    intro m k hm
    refine (hgpf m k hm).mono (fun z hz => ⟨hz.1, hz.2.1, fun j l => ?_⟩) le_rfl
    have hzj : z j ∈ L.space := hLspace ▸ mem_iUnion.2 ⟨k j, (hz.1 j).1⟩
    have hzl : z l ∈ L.space := hLspace ▸ mem_iUnion.2 ⟨k l, (hz.1 l).1⟩
    have := hz.2.2 j l
    simpa only [hzj, hzl, ↓reduceIte] using this

@[deprecated (since := "2026-12-13")] alias gpApproxRelInput := exists_gpOn_approx_rel

end TopComb.PLGen

namespace TopComb

/-- **C5** (relative general-position approximation), proved. -/
theorem exists_gpOn_approx_rel (d : ℕ) : GPApproxRelStatement d :=
  PLGen.exists_gpOn_approx_rel d

@[deprecated (since := "2026-12-13")] alias gpApproxRelInput := exists_gpOn_approx_rel

end TopComb
