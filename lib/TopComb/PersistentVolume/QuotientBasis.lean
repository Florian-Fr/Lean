module

public import TopComb.Persistence.LeadingIndices

/-!
# A basis of a quotient from leading indices

Given subspaces `B ≤ Z` of a finite coordinate space, choose one vector of `Z` per leading
index of `Z` that is not a leading index of `B`. Their classes form a basis of `Z / B`.
This applies to the subspaces of boundaries and cycles at each stage of a filtration.
-/

@[expose] public section

open Finsupp Module Set Submodule

namespace TopComb.PersistentVolume

section

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]

/-- The quotient of `Z` by the elements of `Z` in `B`. -/
abbrev Subquotient (Z B : Submodule F M) := ↥Z ⧸ B.comap Z.subtype

/-- Projection to the subquotient. -/
noncomputable def project (Z B : Submodule F M) : Z →ₗ[F] Subquotient Z B :=
  (B.comap Z.subtype).mkQ

theorem project_eq_zero (Z B : Submodule F M) (x : Z) :
    project Z B x = 0 ↔ x.val ∈ B :=
  Submodule.Quotient.mk_eq_zero (B.comap Z.subtype)

theorem finrank_subquotient [Module.Finite F M] {Z B : Submodule F M} (h : B ≤ Z) :
    finrank F (Subquotient Z B) + finrank F B = finrank F Z := by
  have he := Submodule.finrank_quotient_add_finrank (B.comap Z.subtype)
  rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.2 h] at he
  exact he

end

variable {F ι P J : Type*} [Field F] [LinearOrder P] {p : ι → P}
  {B Z : Submodule F (ι →₀ F)} {i : J → ι}

/-- Distinct leading indices outside those of `B` give linear independence modulo `B`. -/
theorem linearIndependent_mkQ_of_isTop (hp : Function.Injective p)
    (hi : Function.Injective i) (hB : ∀ j, ¬ IsLeading p B (i j))
    (v : J → Z) (hv : ∀ j, IsTop p (v j).val (i j)) :
    LinearIndependent F (fun j ↦ project Z B (v j)) := by
  classical
  refine linearIndependent_iff'.2 fun s a h j hj ↦ ?_
  by_contra hj'
  obtain ⟨m, hm, hmax⟩ := (s.filter fun k ↦ a k ≠ 0).exists_max_image (p ∘ i)
    ⟨j, Finset.mem_filter.2 ⟨hj, hj'⟩⟩
  -- The last nonzero summand determines the leading index of the sum.
  have hmem : (∑ k ∈ s, a k • (v k).val) ∈ B := by
    have hsum : project Z B (∑ k ∈ s, a k • v k) = 0 := by
      simpa only [map_sum, map_smul] using h
    rw [project_eq_zero] at hsum
    change (↑(∑ k ∈ s, a k • v k) : ι →₀ F) ∈ B at hsum
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hsum
  refine hB m ⟨_, hmem, ?_, fun r hr ↦ ?_⟩
  · rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem m (Finset.mem_filter.1 hm).1]
    · rw [Finsupp.smul_apply]
      exact smul_ne_zero (Finset.mem_filter.1 hm).2 (hv m).1
    · intro k hk hkm
      by_cases h0 : a k = 0
      · simp [h0]
      have hlt : p (i k) < p (i m) :=
        lt_of_le_of_ne (hmax k (Finset.mem_filter.2 ⟨hk, h0⟩)) fun e ↦ hkm (hi (hp e))
      rw [Finsupp.smul_apply, (hv k).2 _ hlt, smul_zero]
  · rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    by_cases h0 : a k = 0
    · simp [h0]
    have hlt : p (i k) < p r := lt_of_le_of_lt (hmax k (Finset.mem_filter.2 ⟨hk, h0⟩)) hr
    rw [Finsupp.smul_apply, (hv k).2 _ hlt, smul_zero]

/-- Representatives for the leading indices of `Z` outside those of `B` give a basis of
`Z / B`. This is the basis criterion for (7) of arXiv:1712.05103. -/
theorem exists_basis_mkQ_of_isTop [Finite ι] (hp : Function.Injective p) (hle : B ≤ Z)
    (hi : Function.Injective i)
    (hr : range i = {r | IsLeading p Z r} \ {r | IsLeading p B r})
    (v : J → Z) (hv : ∀ j, IsTop p (v j).val (i j)) :
    ∃ e : Basis J F (Subquotient Z B), ∀ j, e j = project Z B (v j) := by
  have hB (j : J) : ¬ IsLeading p B (i j) := by
    have h : i j ∈ range i := ⟨_, rfl⟩
    rw [hr] at h
    exact h.2
  have := Finite.of_injective i hi
  let := Fintype.ofFinite J
  have hc : Fintype.card J = finrank F (Subquotient Z B) := by
    have hsub : {r | IsLeading p B r} ⊆ {r | IsLeading p Z r} :=
      fun _ h ↦ IsLeading.mono hle h
    refine Nat.add_right_cancel (m := finrank F B) ?_
    rw [finrank_subquotient hle, finrank_eq_ncard_isLeading hp,
      finrank_eq_ncard_isLeading hp, ← Nat.card_eq_fintype_card,
      ← ncard_range_of_injective hi, hr]
    exact ncard_sdiff_add_ncard_of_subset hsub
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' _
    (linearIndependent_mkQ_of_isTop hp hi hB v hv) hc, ?_⟩
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank', implies_true]

end TopComb.PersistentVolume
