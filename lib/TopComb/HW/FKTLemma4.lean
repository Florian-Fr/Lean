module

public import TopComb.HW.FKTTrace

@[expose] public section

/-!
# Step B of Weber's theorem: Lemma 4 in a convex cell with a face (part of W4)

Weber's Lemma 4 ([We67, §6]):
in a ball `Dᵏ` with a face `Dᵏ⁻¹`, a polyhedron `Xˣ` meeting `∂Dᵏ` only in the face lies in an
(admissibly) collapsible `C ⊆ Dᵏ` of dimension `≤ x + 1` meeting `∂Dᵏ` only in the face, with
`dim (C ∩ ∂Dᵏ) ≤ dim (X ∩ ∂Dᵏ) + 1`. Lemma 5 applies it to `f₁(τ₂^{q−r})` (`C₁`), `f₁(B₂ᵖ)`
(`C₂`) and `ℝᵐ − N̊` (`C₄`).

In a convex cell `D` with a convex face `F` (given by an injective affine parametrization
`ι : ℝ^{M'} → aff F` and an open set `O` with `ι(O) ⊆ F`) the trace is the cone over `X` from a
generic apex `a ∈ ι(O)`; the radial collapse onto `a` moves points of the face inside the face.

* `exists_trace_with_face`: the cone `coneSet a X` collapses onto `a`, is a compact polyhedron of
  dimension `≤ k + 1`, contains `X`, lies in `D`, meets the complement of the interior of `D` only
  in the cone over `X ∖ int D` (with apex), hence only in `F`, and meets each given `Yⱼ` only in
  `X` (general position, `k + mⱼ + 2 ≤ M'`; cone-injectivity needs `2k + 2 ≤ M'`).
* `DimLE.preimage_affine`: preimages of polyhedra of dimension `≤ k` under injective affine maps
  have dimension `≤ k`.
-/

noncomputable section

open Set Module

namespace TopComb.HW

/-- The comap of a subspace under an injective linear map has at most its dimension. -/
theorem finrank_comap_le_of_injective {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {g : V →ₗ[ℝ] W}
    (hg : Function.Injective g) (S : Submodule ℝ W) :
    finrank ℝ (S.comap g) ≤ finrank ℝ S := by
  rw [(Submodule.equivMapOfInjective g hg _).finrank_eq]
  exact Submodule.finrank_mono (Submodule.map_comap_le g S)

/-- The preimage of an affine subspace under an injective affine map has at most its dimension. -/
theorem finrank_direction_comap_le {M M' : ℕ} {ι : (Fin M' → ℝ) →ᵃ[ℝ] (Fin M → ℝ)}
    (hι : Function.Injective ι) (Q : AffineSubspace ℝ (Fin M → ℝ)) :
    finrank ℝ (Q.comap ι).direction ≤ finrank ℝ Q.direction :=
  (Submodule.finrank_mono (AffineSubspace.direction_comap_le ι Q)).trans
    (finrank_comap_le_of_injective ((AffineMap.linear_injective_iff ι).2 hι) _)

/-- **Preimages under injective affine maps** keep the dimension bound. -/
theorem DimLE.preimage_affine {M M' : ℕ} {ι : (Fin M' → ℝ) →ᵃ[ℝ] (Fin M → ℝ)}
    (hι : Function.Injective ι) {S : Set (Fin M → ℝ)} {k : ℤ} (hS : DimLE S k) :
    DimLE (ι ⁻¹' S) k := by
  obtain ⟨n, P, hSP, hP⟩ := hS
  refine ⟨n, fun i => (P i).comap ι, fun u hu => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hSP hu)
    exact mem_iUnion.2 ⟨i, hi⟩
  · exact (Int.ofNat_le.2 (finrank_direction_comap_le hι (P i))).trans (hP i)

/-- A point of the cone outside the interior of a convex set that contains the base and the apex
lies on the cone over the part of the base outside the interior, or is the apex. -/
theorem mem_coneSet_diff_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D X : Set E} (hD : Convex ℝ D) {a : E} (haD : a ∈ D) {x : E} (hx : x ∈ coneSet a X)
    (hxi : x ∉ interior D) : x ∈ coneSet a (X \ interior D) ∪ {a} := by
  obtain ⟨y, hy, t, ht, rfl⟩ := hx
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · right; rw [← h0]; simp
  · by_cases hyi : y ∈ interior D
    · exfalso
      apply hxi
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · rw [h1]; simpa using hyi
      · exact hD.combo_interior_self_mem_interior hyi haD hpos (by linarith) (by ring)
    · left; exact ⟨y, ⟨hy, hyi⟩, t, ht, rfl⟩

/-- **Lemma 4 in a convex cell with a face.** Let `D` be convex, `F ⊆ D` convex (the face),
`ι : ℝ^{M'} → ℝ^M` affine and injective, `O ⊆ ℝ^{M'}` open and nonempty with `ι(O) ⊆ F`. Let `X ⊆ D`
be a nonempty compact polyhedron of dimension `≤ k` (`2k + 2 ≤ M'`) meeting the complement of the
interior of `D` only in `F`, and `Yⱼ` finitely many sets of dimension `≤ mⱼ` (`k + mⱼ + 2 ≤ M'`).
Then for some apex `a ∈ ι(O)`, the cone `C = coneSet a X` collapses onto `a`, is a compact
polyhedron of dimension `≤ k + 1` containing `X`, lies in `D`, meets the complement of the interior
of `D` only in the cone over `X ∖ int D` and the apex (so only in `F`), and meets each `Yⱼ` only in
`X`. -/
theorem exists_trace_with_face {M M' : ℕ} {D F : Set (Fin M → ℝ)} (hD : Convex ℝ D)
    (hF : Convex ℝ F) (hFD : F ⊆ D) (ι : (Fin M' → ℝ) →ᵃ[ℝ] (Fin M → ℝ))
    (hι : Function.Injective ι) {O : Set (Fin M' → ℝ)} (hO : IsOpen O) (hOne : O.Nonempty)
    (hOF : ι '' O ⊆ F) {k : ℤ} {X : Set (Fin M → ℝ)} (hXp : IsCompactPolyhedron X)
    (hXne : X.Nonempty) (hXk : DimLE X k) (hk : 2 * k + 2 ≤ M') (hXD : X ⊆ D)
    (hXF : X \ interior D ⊆ F) {r : ℕ} (Y : Fin r → Set (Fin M → ℝ)) (mY : Fin r → ℤ)
    (hY : ∀ j, DimLE (Y j) (mY j)) (hYk : ∀ j, k + mY j + 2 ≤ M') :
    ∃ a ∈ ι '' O, Collapses (coneSet a X) {a} ∧ IsCompactPolyhedron (coneSet a X) ∧
      DimLE (coneSet a X) (k + 1) ∧ X ⊆ coneSet a X ∧ coneSet a X ⊆ D ∧
      coneSet a X \ interior D ⊆ coneSet a (X \ interior D) ∪ {a} ∧
      coneSet a X \ interior D ⊆ F ∧ ∀ j, coneSet a X ∩ Y j ⊆ X := by
  obtain ⟨n, P, hXP, hP⟩ := hXk
  choose nY QY hYQ hQY using hY
  have hfin : finrank ℝ (Fin M' → ℝ) = M' := Module.finrank_fin_fun ℝ
  -- the bad joins, pulled back to the parameter space
  have h1 : ∀ᶠ u in genericFilter (Fin M' → ℝ), ∀ i j, ι u ∉ P i ⊔ P j := by
    simp only [Filter.eventually_all]
    intro i j
    have hd : DimLE (ι ⁻¹' ((P i ⊔ P j : AffineSubspace ℝ (Fin M → ℝ)) : Set (Fin M → ℝ)))
        (2 * k + 1) := by
      refine DimLE.preimage_affine hι (dimLE_of_subset (P := P i ⊔ P j) subset_rfl ?_)
      have := finrank_direction_sup_le (P i) (P j)
      have hi := hP i
      have hj := hP j
      omega
    exact hd.eventually_genericFilter_not_mem (by rw [hfin]; omega)
  have h2 : ∀ᶠ u in genericFilter (Fin M' → ℝ), ∀ l, ∀ i j, ι u ∉ P i ⊔ QY l j := by
    simp only [Filter.eventually_all]
    intro l i j
    have hd : DimLE (ι ⁻¹' ((P i ⊔ QY l j : AffineSubspace ℝ (Fin M → ℝ)) : Set (Fin M → ℝ)))
        (k + mY l + 1) := by
      refine DimLE.preimage_affine hι (dimLE_of_subset (P := P i ⊔ QY l j) subset_rfl ?_)
      have := finrank_direction_sup_le (P i) (QY l j)
      have hi := hP i
      have hj := hQY l j
      omega
    exact hd.eventually_genericFilter_not_mem (by rw [hfin]; have := hYk l; omega)
  obtain ⟨u, huO, hu1, hu2⟩ := genericFilter.exists_mem hO hOne (h1.and h2)
  set a := ι u
  have haF : a ∈ F := hOF ⟨u, huO, rfl⟩
  have haD : a ∈ D := hFD haF
  have hinj : IsConeInjective a X := isConeInjective_of_not_mem_sup hXP hu1
  have hcol : Collapses (coneSet a X) {a} := collapses_coneSet hXp hXne hinj
  have hsub : coneSet a X \ interior D ⊆ coneSet a (X \ interior D) ∪ {a} :=
    fun x hx => mem_coneSet_diff_interior hD haD hx.1 hx.2
  refine ⟨a, ⟨u, huO, rfl⟩, hcol, isCompactPolyhedron_of_collapses_point hcol,
    DimLE.coneSet ⟨n, P, hXP, hP⟩ a, fun x hx => ⟨x, hx, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩,
    ?_, hsub, ?_, fun l => coneSet_inter_subset hXP (hYQ l) (hu2 l)⟩
  · rintro _ ⟨y, hy, t, ht, rfl⟩
    exact hD (hXD hy) haD ht.1 (by linarith [ht.2]) (by ring)
  · intro x hx
    rcases hsub hx with ⟨y, hy, t, ht, rfl⟩ | hxa
    · exact hF (hXF hy) haF ht.1 (by linarith [ht.2]) (by ring)
    · rw [mem_singleton_iff.1 hxa]; exact haF

end TopComb.HW
