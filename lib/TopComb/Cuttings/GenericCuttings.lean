module

public import TopComb.Cuttings.BottomVertexScheme
public import TopComb.Cuttings.DisjointRefinement

@[expose] public section

/-!
# Cuttings of large simplices for hyperplanes in general position

Every finite family of affine forms `h a` on a space of dimension `d` is approximated by families in
general position: for suitable forms `g a` the forms `s • h a + g a` are in general position for all
large `s`, and this remains true together with the walls `s + W j`, `j = 0, …, d`, of a simplex that
grows with `s` to the whole space, and with a generic height. The bottom-vertex triangulations of
the cells in the simplex are a decomposition scheme, and so the simplex has a cutting of optimal
order.

* `TopComb.Cuttings.exists_walls`: a family in general position together with a simplex.
* `TopComb.Cuttings.exists_generic_cutting`: **the cutting lemma for the approximating families in
  the growing simplex**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  pp. 160–161.
-/

noncomputable section

open Module Filter Topology

universe u v

namespace TopComb.Cuttings

open AffineArrangement

section Walls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Walls of a simplex in general position**: for every finite `ι` there are forms in general
position, `d + 1` of which add up to `1`. -/
theorem exists_walls (ι : Type*) [Finite ι] : ∃ g : ι ⊕ Fin (finrank ℝ E + 1) → E →ᵃ[ℝ] ℝ,
    IsGeneralPosition g ∧ ∀ x, ∑ j, g (Sum.inr j) x = 1 := by
  classical
  obtain ⟨g, hg⟩ := exists_isGeneralPosition (ι ⊕ Fin (finrank ℝ E + 1)) ℝ E
  let w : Fin (finrank ℝ E + 1) → E →ᵃ[ℝ] ℝ := fun j => g (Sum.inr j)
  have hw : IsGeneralPosition w := hg.comp_injective Sum.inr_injective
  -- the constant form is a combination of the walls
  have h1 : LinearIndependent ℝ w := by
    have h2 := (isGeneralPosition_iff_linearIndepOn.1 hw).2 Finset.univ (by simp)
    rwa [Finset.coe_univ, linearIndepOn_univ_iff] at h2
  obtain ⟨c, hc⟩ : ∃ c : Fin (finrank ℝ E + 1) → ℝ, ∀ x, ∑ j, c j * w j x = 1 := by
    have h2 : ¬LinearIndependent ℝ fun j => (w j).linear := fun h3 => by
      have h4 := h3.fintype_card_le_finrank
      have h5 : finrank ℝ (E →ₗ[ℝ] ℝ) = finrank ℝ E := Subspace.dual_finrank_eq
      rw [h5, Fintype.card_fin] at h4
      omega
    obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h2
    have h3 : ∀ x, ∑ j, c j * w j x = ∑ j, c j * w j 0 := fun x => by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      have h4 := congrArg (fun l : E →ₗ[ℝ] ℝ => l x) hc
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] at h4
      rw [← h4]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, ← linear_sub, sub_zero]
    have h4 : ∑ j, c j * w j 0 ≠ 0 := fun h0 => by
      refine hi (Fintype.linearIndependent_iff.1 h1 c ?_ i)
      ext x
      have h5 : ∀ s : Finset (Fin (finrank ℝ E + 1)),
          (∑ j ∈ s, c j • w j) x = ∑ j ∈ s, c j * w j x := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      rw [h5, h3, h0]
      rfl
    refine ⟨fun j => (∑ j, c j * w j 0)⁻¹ * c j, fun x => ?_⟩
    simp only [mul_assoc]
    rw [← Finset.mul_sum, h3 x, inv_mul_cancel₀ h4]
  have hc0 : ∀ j, c j ≠ 0 := by
    intro j hj
    have h2 := hw.linearIndepOn (t := Finset.univ.erase j) (by simp)
    have h3 : ∀ x, ∑ i ∈ Finset.univ.erase j, c i * w i x = 1 := fun x => by
      rw [← hc x, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj, zero_mul, zero_add]
    have h4 : ∑ i ∈ Finset.univ.erase j, c i • (w i).linear = 0 := by
      ext x
      have h5 := (h3 x).trans (h3 0).symm
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h5
      rw [LinearMap.zero_apply, ← h5, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply, smul_eq_mul, ← mul_sub, ← linear_sub, sub_zero]
    have h5 := linearIndepOn_finset_iff.1 h2 c h4
    have h6 := h3 0
    rw [Finset.sum_eq_zero fun i hi => by rw [h5 i hi, zero_mul]] at h6
    exact zero_ne_one h6
  let c' : ι ⊕ Fin (finrank ℝ E + 1) → ℝ := Sum.elim (fun _ => 1) c
  refine ⟨fun k => c' k • g k, (isGeneralPosition_smul_iff ?_).2 hg, hc⟩
  rintro (i | j)
  exacts [one_ne_zero, hc0 j]

/-- The polyhedron of `d + 1` walls in general position that add up to `1` is bounded. -/
theorem isBounded_walls {w : Fin (finrank ℝ E + 1) → E →ᵃ[ℝ] ℝ} (hw : IsGeneralPosition w)
    (h1 : ∀ x, ∑ j, w j x = 1) (s : ℝ) : Bornology.IsBounded {x | ∀ j, 0 ≤ s + w j x} := by
  classical
  let L : E →ₗ[ℝ] (Fin (finrank ℝ E + 1) → ℝ) := LinearMap.pi fun j => (w j).linear
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h2 : ∀ j, (w j).linear x = 0 := fun j => congrFun hx j
    -- `d` of the linear parts are a basis of the dual space
    have h3 := hw.linearIndepOn (t := Finset.univ.erase (Fin.last _)) (by simp)
    have h4 : Submodule.span ℝ (Set.range fun j : ((Finset.univ.erase (Fin.last _) :
        Finset (Fin (finrank ℝ E + 1))) : Set (Fin (finrank ℝ E + 1))) => (w j).linear) = ⊤ := by
      refine LinearIndependent.span_eq_top_of_card_eq_finrank' h3 ?_
      rw [show finrank ℝ (E →ₗ[ℝ] ℝ) = finrank ℝ E from Subspace.dual_finrank_eq]
      simp
    refine (Module.forall_dual_apply_eq_zero_iff ℝ x).1 fun φ => ?_
    have h5 : φ ∈ Submodule.span ℝ (Set.range fun j : ((Finset.univ.erase (Fin.last _) :
        Finset (Fin (finrank ℝ E + 1))) : Set (Fin (finrank ℝ E + 1))) => (w j).linear) := by
      rw [h4]
      exact Submodule.mem_top
    induction h5 using Submodule.span_induction with
    | mem φ h =>
      obtain ⟨j, rfl⟩ := h
      exact h2 j
    | zero => rfl
    | add φ ψ _ _ h h' => rw [LinearMap.add_apply, h, h', add_zero]
    | smul a φ _ h => rw [LinearMap.smul_apply, h, smul_zero]
  obtain ⟨K, -, hK⟩ := L.exists_antilipschitzWith hL
  have h2 : Bornology.IsBounded (L ⁻¹' Metric.closedBall 0
      (1 + finrank ℝ E * |s| + |s| + ∑ j, |w j 0|)) :=
    hK.isBounded_preimage Metric.isBounded_closedBall
  refine h2.subset fun x hx => ?_
  rw [Set.mem_preimage, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have h3 : L x j = w j x - w j 0 := by
    change (w j).linear x = _
    rw [← linear_sub, sub_zero]
  have h4 : |w j 0| ≤ ∑ j, |w j 0| :=
    Finset.single_le_sum (f := fun j => |w j 0|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h5 : w j x ≤ 1 + finrank ℝ E * |s| := by
    have h6 : ∑ i ∈ Finset.univ.erase j, -|s| ≤ ∑ i ∈ Finset.univ.erase j, w i x :=
      Finset.sum_le_sum fun i _ => by linarith [hx i, le_abs_self s]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul] at h6
    have h7 := h1 x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h7
    linarith
  have h6 : 0 ≤ (finrank ℝ E : ℝ) * |s| := by positivity
  rw [h3, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx j, le_abs_self s, le_abs_self (w j 0), neg_abs_le (w j 0),
    abs_nonneg s]

end Walls

/-- **Cuttings for families in general position.** There is a constant `K` that depends only on `d`,
such that every finite family of affine forms `h a` on a space of dimension `d` has forms `g a` and
walls `W j` with the following property. For all large `s` and all `r ≥ 1` the simplex
`{x | ∀ j, 0 ≤ s + W j x}` is covered by at most `K r ^ d` simplices with disjoint interiors, each
of which is met in its interior by at most `|α| / r` of the hyperplanes `s • h a + g a = 0`. -/
theorem exists_generic_cutting (d : ℕ) : ∃ K : ℝ, 0 < K ∧
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      finrank ℝ E = d → ∀ {α : Type v} [Fintype α] (h : α → E →ᵃ[ℝ] ℝ),
      ∃ (g : α → E →ᵃ[ℝ] ℝ) (W : Fin (finrank ℝ E + 1) → E →ᵃ[ℝ] ℝ), ∀ᶠ s : ℝ in atTop,
        ∀ r : ℝ, 1 ≤ r → ∃ ℱ : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E),
          (ℱ.card : ℝ) ≤ K * r ^ d ∧
          {x | ∀ j, 0 ≤ s + W j x} ⊆ ⋃ f ∈ ℱ, convexHull ℝ (Set.range f) ∧
          (∀ f ∈ ℱ, ((meetingInterior (fun a => {x | s * h a x + g a x = 0}) Finset.univ
            (convexHull ℝ (Set.range f))).card : ℝ) ≤ Fintype.card α / r) ∧
          (ℱ : Set (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E)).PairwiseDisjoint
            fun f => interior (convexHull ℝ (Set.range f)) := by
  classical
  obtain ⟨K, hK, H⟩ := exists_disjoint_simplices_card_le_of_scheme.{u, v, u} d (d * (d + 3) / 2) d
    (A := 4 ^ d * ((d + 1 : ℝ) ^ d + 1)) (by positivity)
  refine ⟨K, hK, ?_⟩
  intro E _ _ _ hd α _ h
  obtain ⟨g₀, hg₀, hsum⟩ := exists_walls (E := E) (Option α)
  let W : Fin (finrank ℝ E + 1) → E →ᵃ[ℝ] ℝ := fun j => g₀ (Sum.inr j)
  let F : Option α ⊕ Fin (finrank ℝ E + 1) → E →ᵃ[ℝ] ℝ :=
    Sum.elim (fun o => o.elim 0 h) fun _ => AffineMap.const ℝ E 1
  refine ⟨fun a => g₀ (Sum.inl (some a)), W, ?_⟩
  have hev : ∀ᶠ s : ℝ in atTop, IsGeneralPosition fun k => s • F k + g₀ k :=
    mem_of_superset
      (atTop_le_cofinite (finite_setOf_not_isGeneralPosition hg₀ F).compl_mem_cofinite)
      fun s hs => not_not.1 hs
  have hpos : ∀ᶠ s : ℝ in atTop, ∀ j, 0 < s + W j 0 := eventually_all.2 fun j =>
    (tendsto_atTop_add_const_right _ _ tendsto_id).eventually_gt_atTop 0
  filter_upwards [hev, hpos] with s hs hs0 r hr
  -- the hyperplanes, the walls and the height
  let h' : α → E →ᵃ[ℝ] ℝ := fun a => s • h a + g₀ (Sum.inl (some a))
  let W' : Fin (finrank ℝ E + 1) → E →ᵃ[ℝ] ℝ := fun j => s • AffineMap.const ℝ E 1 + W j
  let ℓ : E →ₗ[ℝ] ℝ := (g₀ (Sum.inl none)).linear
  let e : Option (α ⊕ Fin (finrank ℝ E + 1)) → Option α ⊕ Fin (finrank ℝ E + 1) := fun o =>
    o.elim (Sum.inl none) (Sum.map some id)
  have he : Function.Injective e := by
    rintro (_ | a | a) (_ | b | b) h
    · rfl
    · cases h
    · cases h
    · cases h
    · cases h
      rfl
    · cases h
    · cases h
    · cases h
    · cases h
      rfl
  have hgp := hs.comp_injective he
  have hf : IsGeneralPosition (Sum.elim h' W') := by
    convert hgp.comp_injective (Option.some_injective _) using 1
    funext k
    rcases k with a | j <;> rfl
  have hl : IsGenericHeight (Sum.elim h' W') ℓ := by
    convert isGenericHeight_of_option hgp using 1
    · funext k
      rcases k with a | j <;> rfl
    · change ℓ = (s • (0 : E →ᵃ[ℝ] ℝ) + g₀ (Sum.inl none)).linear
      rw [smul_zero, zero_add]
  have hW' : ∀ j x, W' j x = s + W j x := fun j x => by simp [W']
  have hY : {x | ∀ j, 0 ≤ s + W j x} = {x | ∀ j, 0 ≤ W' j x} := by simp only [hW']
  have hb : Bornology.IsBounded {x | ∀ j, 0 ≤ W' j x} := by
    rw [← hY]
    exact isBounded_walls (hg₀.comp_injective Sum.inr_injective) hsum s
  have hcl : {x | ∀ j, 0 ≤ W' j x} ⊆ closure (interior {x | ∀ j, 0 ≤ W' j x}) := by
    have hc : Convex ℝ {x | ∀ j, 0 ≤ W' j x} := (isPolytope_setOf_nonneg W' hb).convex
    have hi : (interior {x | ∀ j, 0 ≤ W' j x}).Nonempty := by
      refine ⟨0, mem_interior_iff_mem_nhds.2 ?_⟩
      have h1 : ∀ᶠ x in 𝓝 (0 : E), ∀ j, 0 ≤ W' j x := eventually_all.2 fun j => by
        have h2 := (W' j).continuous_of_finiteDimensional.tendsto 0
        exact (h2.eventually_const_lt (by rw [hW']; exact hs0 j)).mono fun _ => le_of_lt
      exact h1
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure
  obtain ⟨ℱ, h1, h2, h3, h4⟩ := H hd (bottomVertexScheme h' W' hf hl)
    (hd ▸ definedByAtMost_bottomVertexScheme hf hl)
    (by simpa [hd] using sizeAtMost_bottomVertexScheme hf hl)
    (fun a => {x | h' a x = 0}) Finset.univ id {x | ∀ j, 0 ≤ W' j x} hcl
    (fun S _ => subset_iUnion_bottomVertexScheme hb hcl S)
    (fun S _ => pairwiseDisjoint_bottomVertexScheme hb S)
    (fun _ _ _ _ ha => mem_conflict_of_nonempty ha) r hr
  exact ⟨ℱ, h1, hY ▸ h2, h3, h4⟩

end TopComb.Cuttings
