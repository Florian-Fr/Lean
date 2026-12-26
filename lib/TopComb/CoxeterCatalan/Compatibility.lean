module

public import TopComb.CoxeterCatalan.ClusterRoots

/-!
# The recursion for the compatibility of almost positive roots

N. Reading defines the compatibility of almost positive roots with respect to a Coxeter element `c`
by a recursion. Let `s i` be the first letter of a word of `c`, and let `σ i` be the map of the
almost positive roots that is the reflection at `e i`, except that it fixes the vectors `-e j` with
`j ≠ i`.

* `TopComb.CoxeterCatalan.IsOrthogonalRep.rotateRoot`: the map `σ i`.
* `TopComb.CoxeterCatalan.IsOrthogonalRep.isCompatible_rotateRoot`: two almost positive roots are
  compatible for the word `i :: ω` if and only if their images under `σ i` are compatible for the
  word `ω ++ [i]`.
* `TopComb.CoxeterCatalan.IsOrthogonalRep.eq_isCompatible_of_recursion`: **the compatibility is the
  only relation, for all words of Coxeter elements at once, with this property for which `-e i` is
  compatible with a positive root `β` if and only if the coefficient of `e i` in `β` is zero, and
  with all vectors `-e j`.**

Together with `TopComb.CoxeterCatalan.IsOrthogonalRep.exists_mem_clusterComplex_iff` this compares
the subword complex of the word `ω` and the `ω`-sorting word of the longest element with the complex
of the compatible sets of almost positive roots.

## References

* N. Reading, *Clusters, Coxeter-sortable elements and noncrossing partitions*, Trans. Amer. Math.
  Soc. 359 (2007), 5931–5958.
* C. Ceballos, J.-P. Labbé, C. Stump, *Subword complexes, cluster complexes, and generalized
  multi-associahedra*, J. Algebraic Combin. 39 (2014), 17–51.
-/

@[expose] public section

open Module Submodule CoxeterSystem TauCeti
open scoped RealInnerProductSpace NNReal

namespace TopComb.CoxeterCatalan

open AffineArrangement

variable {B G : Type*} [Group G] {M : CoxeterMatrix B} {cs : CoxeterSystem M G}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {e : B → V}

namespace IsOrthogonalRep

variable (h : IsOrthogonalRep cs ρ e) [Finite G] [FiniteDimensional ℝ V]
include h

/-- The reflection at a simple root permutes the other positive roots. -/
theorem vrefl_mem_of_ne {β : V} {i : B} (hβ : β ∈ roots ρ.range)
    (hβP : β ∈ span ℝ≥0 (Set.range e)) (hne : β ≠ e i) :
    vrefl (e i) β ∈ span ℝ≥0 (Set.range e) := by
  classical
  have : Finite B := h.linearIndependent.finite
  let _ : Fintype B := Fintype.ofFinite B
  have hp := List.perm_cons_erase (a := i) (l := Finset.univ.toList) (by simp)
  have hω : (i :: Finset.univ.toList.erase i).Nodup := hp.nodup_iff.1 (Finset.nodup_toList _)
  have hω' : ∀ j, j ∈ i :: Finset.univ.toList.erase i := fun j => hp.mem_iff.1 (by simp)
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  obtain ⟨hxr, hs⟩ := h.isSimpleList hx hω hω'
  have hcone := posCone_map (e := e) hω'
  rw [← hcone] at hβP ⊢
  exact hs.vrefl_mem_posCone hxr hβ hβP hne

open Classical in
/-- **The map `σ i`** of the almost positive roots: it fixes `-e j` for `j ≠ i` and is the
reflection at `e i` on the other almost positive roots. -/
noncomputable def rotateRoot (i : B) : AlmostPositiveRoot ρ e → AlmostPositiveRoot ρ e
  | .inl j => if j = i then .inr ⟨e i, h.mem_roots_basis i, subset_span (Set.mem_range_self i)⟩
      else .inl j
  | .inr β => if hβ : β.1 = e i then .inl i else .inr ⟨vrefl (e i) β.1,
      apply_mem_roots (h.mem_roots_basis i).2 β.2.1, h.vrefl_mem_of_ne β.2.1 β.2.2 hβ⟩

theorem rotateRoot_inl_self (i : B) : h.rotateRoot i (.inl i) =
    .inr ⟨e i, h.mem_roots_basis i, subset_span (Set.mem_range_self i)⟩ := by
  rw [rotateRoot, ite_eq_left rfl]

theorem rotateRoot_inl_of_ne {i j : B} (hj : j ≠ i) : h.rotateRoot i (.inl j) = .inl j := by
  rw [rotateRoot, ite_eq_right hj]

theorem rotateRoot_inr_self {i : B} (β) (hβ : β.1 = e i) : h.rotateRoot i (.inr β) = .inl i := by
  rw [rotateRoot, dite_eq_left hβ]

theorem rotateRoot_inr_of_ne {i : B} (β) (hβ : β.1 ≠ e i) :
    h.rotateRoot i (.inr β) = .inr ⟨vrefl (e i) β.1,
      apply_mem_roots (h.mem_roots_basis i).2 β.2.1, h.vrefl_mem_of_ne β.2.1 β.2.2 hβ⟩ := by
  rw [rotateRoot, dite_eq_right hβ]

variable {i : B} {ω : List B} (hω : (i :: ω).Nodup) (hω' : ∀ j, j ∈ i :: ω)
include hω hω'

omit [Finite G] [FiniteDimensional ℝ V] [NormedAddCommGroup V] [InnerProductSpace ℝ V] h in
theorem setOf_mem_map_eq : {v | v ∈ ω.map e} = e '' {i}ᶜ := by
  ext v
  rw [Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, fun h₁ => (List.nodup_cons.1 hω).1 (h₁ ▸ hj), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, (List.mem_cons.1 (hω' j)).resolve_left hj, rfl⟩

/-- The coefficient of the first simple root in terms of the form. -/
theorem mem_span_compl_iff {β : V} (hβP : β ∈ span ℝ≥0 (Set.range e)) :
    (β ∈ span ℝ (e '' {i}ᶜ) ↔ coxForm (coxElt ((i :: ω).map e)) β (e i) = 0) ∧
      (vrefl (e i) β ∈ span ℝ (e '' {i}ᶜ) ↔
        coxForm (coxElt ((i :: ω).map e)) (e i) β = 0) := by
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  obtain ⟨-, hs⟩ := h.isSimpleList hx hω hω'
  rw [← posCone_map (e := e) hω'] at hβP
  rw [← setOf_mem_map_eq hω hω']
  rw [List.map_cons] at hs hβP ⊢
  obtain ⟨a, -, y, hy, rfl⟩ := mem_posCone_cons.1 hβP
  have hy' := posCone_le_span hy
  have key : ∀ b : ℝ, b • e i + y ∈ span ℝ {v | v ∈ ω.map e} ↔ b = 0 := fun b => by
    constructor
    · intro h₁
      exact (hs.coeff_eq (a := b) (b := 0) hy' h₁ (by rw [zero_smul, zero_add])).1
    · rintro rfl
      rwa [zero_smul, zero_add]
  constructor
  · rw [key, hs.coxForm_head a hy', div_eq_zero_iff]
    norm_num
  · rw [hs.vrefl_head a hy', key]
    constructor <;> intro h₁ <;> linarith

/-- **The recursion.** Two almost positive roots are compatible for the word `i :: ω` if and only if
their images under `σ i` are compatible for the word `ω ++ [i]`. -/
theorem isCompatible_rotateRoot (β γ : AlmostPositiveRoot ρ e) :
    IsCompatible (ω ++ [i]) (h.rotateRoot i β) (h.rotateRoot i γ) ↔
      IsCompatible (i :: ω) β γ := by
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  obtain ⟨hxr, hs⟩ := h.isSimpleList hx hω hω'
  have hcone := posCone_map (e := e) hω'
  have hα0 := h.linearIndependent.ne_zero i
  have hαP : e i ∈ span ℝ≥0 (Set.range e) := subset_span (Set.mem_range_self i)
  have hsp : ∀ β ∈ span ℝ≥0 (Set.range e), β ∈ span ℝ {v | v ∈ (i :: ω).map e} := fun β hβ =>
    posCone_le_span (hcone ▸ hβ)
  have hM : ∀ β ∈ span ℝ≥0 (Set.range e), β ∈ movedSpace (coxElt ((i :: ω).map e)) :=
    fun β hβ => hs.mem_movedSpace_of_mem_posCone (hcone ▸ hβ)
  have hrot : ∀ β ∈ span ℝ {v | v ∈ (i :: ω).map e}, ∀ γ ∈ span ℝ {v | v ∈ (i :: ω).map e},
      coxForm (coxElt ((ω ++ [i]).map e)) (vrefl (e i) β) (vrefl (e i) γ) =
        coxForm (coxElt ((i :: ω).map e)) β γ := fun β hβ γ hγ => by
    rw [List.map_append, List.map_cons, List.map_nil]
    exact hs.coxForm_rotate hβ hγ
  -- the signs of the form for the first simple root
  have h₁ : ∀ γ ∈ roots ρ.range, γ ∈ span ℝ≥0 (Set.range e) → γ ≠ e i →
      coxForm (coxElt ((i :: ω).map e)) (e i) γ ≤ 0 := fun γ hγ hγP hne =>
    hs.coxForm_head_nonpos hxr hγ (hcone ▸ hγP) hne
  have h₂ : ∀ γ ∈ span ℝ≥0 (Set.range e), 0 ≤ coxForm (coxElt ((i :: ω).map e)) γ (e i) :=
    fun γ hγP => hs.coxForm_head_nonneg (hcone ▸ hγP)
  have hrotα : ∀ β ∈ span ℝ≥0 (Set.range e),
      coxForm (coxElt ((ω ++ [i]).map e)) (e i) (vrefl (e i) β) =
          -coxForm (coxElt ((i :: ω).map e)) (e i) β ∧
        coxForm (coxElt ((ω ++ [i]).map e)) (vrefl (e i) β) (e i) =
          -coxForm (coxElt ((i :: ω).map e)) β (e i) := fun β hβ => by
    have h₃ := hrot _ (neg_mem (hsp _ hαP)) _ (hsp _ hβ)
    have h₄ := hrot _ (hsp _ hβ) _ (neg_mem (hsp _ hαP))
    rw [map_neg, vrefl_self hα0, neg_neg] at h₃ h₄
    rw [h₃, h₄, coxForm_neg_left, coxForm_neg_right (hM _ hβ) (hM _ hαP)]
    exact ⟨rfl, rfl⟩
  have hej : ∀ j ≠ i, e i ∈ span ℝ (e '' {j}ᶜ) := fun j hj =>
    subset_span ⟨i, hj.symm, rfl⟩
  have hnot : e i ∉ span ℝ (e '' {i}ᶜ) := fun h₃ => by
    rw [← setOf_mem_map_eq hω hω'] at h₃
    exact hs.notMem_span h₃
  have hM' : ∀ β ∈ span ℝ≥0 (Set.range e), β ∈ movedSpace (coxElt ((ω ++ [i]).map e)) :=
    fun β hβ => by
      rw [List.map_append, List.map_cons, List.map_nil]
      refine hs.rotate.mem_movedSpace_of_mem_posCone ?_
      rw [posCone_rotate]
      exact hcone ▸ hβ
  have hself := hs.coxForm_self (h.mem_roots_basis i) (hcone ▸ hαP)
  -- a negative simple root and an almost positive root
  have key : ∀ (j : B) (γ : AlmostPositiveRoot ρ e),
      IsCompatible (ω ++ [i]) (h.rotateRoot i (.inl j)) (h.rotateRoot i γ) ↔
        IsCompatible (i :: ω) (.inl j) γ := by
    rintro j (k | γ)
    · by_cases hj : j = i <;> by_cases hk : k = i
      · rw [hj, hk, h.rotateRoot_inl_self]
        refine iff_of_true ?_ trivial
        change 0 ≤ coxForm _ (e i) (e i) ∧ 0 ≤ coxForm _ (e i) (e i)
        have h₃ := (hrotα _ hαP).1
        rw [vrefl_self hα0, coxForm_neg_right (hM' _ hαP) (hM' _ hαP), hself] at h₃
        rw [neg_injective h₃]
        norm_num
      · subst hj
        rw [h.rotateRoot_inl_self, h.rotateRoot_inl_of_ne hk]
        exact iff_of_true (hej k hk) trivial
      · subst hk
        rw [h.rotateRoot_inl_self, h.rotateRoot_inl_of_ne hj]
        exact iff_of_true (hej j hj) trivial
      · rw [h.rotateRoot_inl_of_ne hj, h.rotateRoot_inl_of_ne hk]
        exact Iff.rfl
    · by_cases hj : j = i <;> by_cases hγ : γ.1 = e i
      · subst hj
        rw [h.rotateRoot_inl_self, h.rotateRoot_inr_self γ hγ]
        change e j ∈ span ℝ (e '' {j}ᶜ) ↔ γ.1 ∈ span ℝ (e '' {j}ᶜ)
        rw [hγ]
      · subst hj
        rw [h.rotateRoot_inl_self, h.rotateRoot_inr_of_ne γ hγ]
        change 0 ≤ coxForm _ (e j) (vrefl (e j) γ.1) ∧ 0 ≤ coxForm _ (vrefl (e j) γ.1) (e j) ↔
          γ.1 ∈ span ℝ (e '' {j}ᶜ)
        rw [(hrotα _ γ.2.2).1, (hrotα _ γ.2.2).2, (h.mem_span_compl_iff hω hω' γ.2.2).1]
        have h₃ := h₁ _ γ.2.1 γ.2.2 hγ
        have h₄ := h₂ _ γ.2.2
        exact ⟨fun h₅ => by linarith [h₅.2], fun h₅ => ⟨by linarith, by linarith⟩⟩
      · rw [h.rotateRoot_inl_of_ne hj, h.rotateRoot_inr_self γ hγ]
        refine iff_of_true trivial ?_
        change γ.1 ∈ span ℝ (e '' {j}ᶜ)
        rw [hγ]
        exact hej j hj
      · rw [h.rotateRoot_inl_of_ne hj, h.rotateRoot_inr_of_ne γ hγ]
        change vrefl (e i) γ.1 ∈ span ℝ (e '' {j}ᶜ) ↔ γ.1 ∈ span ℝ (e '' {j}ᶜ)
        have h₃ : ∀ v ∈ span ℝ (e '' {j}ᶜ), vrefl (e i) v ∈ span ℝ (e '' {j}ᶜ) := fun v hv => by
          rw [vrefl_apply]
          exact sub_mem hv (smul_mem _ _ (hej j hj))
        exact ⟨fun h₄ => vrefl_vrefl (e i) γ.1 ▸ h₃ _ h₄, h₃ _⟩
  rcases β with j | β
  · exact key j γ
  · rcases γ with j | γ
    · rw [isCompatible_comm, key, isCompatible_comm]
    · by_cases hβ : β.1 = e i <;> by_cases hγ : γ.1 = e i
      · rw [h.rotateRoot_inr_self β hβ, h.rotateRoot_inr_self γ hγ]
        refine iff_of_true trivial ?_
        change 0 ≤ coxForm _ β.1 γ.1 ∧ 0 ≤ coxForm _ γ.1 β.1
        rw [hβ, hγ, hself]
        norm_num
      · rw [h.rotateRoot_inr_self β hβ, h.rotateRoot_inr_of_ne γ hγ]
        change vrefl (e i) γ.1 ∈ span ℝ (e '' {i}ᶜ) ↔
          0 ≤ coxForm _ β.1 γ.1 ∧ 0 ≤ coxForm _ γ.1 β.1
        rw [(h.mem_span_compl_iff hω hω' γ.2.2).2, hβ]
        have h₃ := h₁ _ γ.2.1 γ.2.2 hγ
        have h₄ := h₂ _ γ.2.2
        exact ⟨fun h₅ => ⟨h₅.ge, h₄⟩, fun h₅ => le_antisymm h₃ h₅.1⟩
      · rw [h.rotateRoot_inr_of_ne β hβ, h.rotateRoot_inr_self γ hγ]
        change vrefl (e i) β.1 ∈ span ℝ (e '' {i}ᶜ) ↔
          0 ≤ coxForm _ β.1 γ.1 ∧ 0 ≤ coxForm _ γ.1 β.1
        rw [(h.mem_span_compl_iff hω hω' β.2.2).2, hγ]
        have h₃ := h₁ _ β.2.1 β.2.2 hβ
        have h₄ := h₂ _ β.2.2
        exact ⟨fun h₅ => ⟨h₄, h₅.ge⟩, fun h₅ => le_antisymm h₃ h₅.2⟩
      · rw [h.rotateRoot_inr_of_ne β hβ, h.rotateRoot_inr_of_ne γ hγ]
        change 0 ≤ coxForm _ (vrefl (e i) β.1) (vrefl (e i) γ.1) ∧
          0 ≤ coxForm _ (vrefl (e i) γ.1) (vrefl (e i) β.1) ↔
            0 ≤ coxForm _ β.1 γ.1 ∧ 0 ≤ coxForm _ γ.1 β.1
        rw [hrot _ (hsp _ β.2.2) _ (hsp _ γ.2.2), hrot _ (hsp _ γ.2.2) _ (hsp _ β.2.2)]

omit hω hω' i ω in
/-- **The compatibility is determined by the recursion.** Let `R ω` be a relation on the almost
positive roots for every word `ω` with every simple reflection once. If `-e i` is related to
all vectors `-e j` and to those positive roots in which the coefficient of `e i` is zero, and if the
maps `σ i` transport `R (i :: ω)` to `R (ω ++ [i])`, then `R ω` is the compatibility. (This is the
form of the definition by N. Reading.) -/
theorem eq_isCompatible_of_recursion
    {R : List B → AlmostPositiveRoot ρ e → AlmostPositiveRoot ρ e → Prop}
    (hneg : ∀ (ω : List B), ω.Nodup → (∀ j, j ∈ ω) → ∀ i j, R ω (.inl i) (.inl j))
    (hinit : ∀ (ω : List B), ω.Nodup → (∀ j, j ∈ ω) → ∀ i β, R ω (.inl i) (.inr β) ↔
      β.1 ∈ span ℝ (e '' {i}ᶜ))
    (hrec : ∀ (i : B) (ω : List B), (i :: ω).Nodup → (∀ j, j ∈ i :: ω) → ∀ β γ,
      R (ω ++ [i]) (h.rotateRoot i β) (h.rotateRoot i γ) ↔ R (i :: ω) β γ)
    {ω : List B} (hω : ω.Nodup) (hω' : ∀ j, j ∈ ω) (β γ : AlmostPositiveRoot ρ e) :
    R ω β γ ↔ IsCompatible ω β γ := by
  -- the case of a negative simple root
  have key : ∀ (ω : List B), ω.Nodup → (∀ j, j ∈ ω) → ∀ i γ,
      R ω (.inl i) γ ↔ IsCompatible ω (.inl i) γ := by
    rintro ω hω hω' i (j | γ)
    · exact iff_of_true (hneg ω hω hω' i j) trivial
    · exact hinit ω hω hω' i γ
  rcases β with i | β
  · exact key ω hω hω' i γ
  have : Finite ρ.range := Set.finite_range ρ
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  obtain ⟨hxr, hs⟩ := h.isSimpleList hx hω hω'
  have hβ : β.1 ∈ posCone (ω.map e) := by
    rw [posCone_map hω']
    exact β.2.2
  refine hs.rotation_induction (P := fun l v => ∀ (ω : List B), ω.Nodup → (∀ j, j ∈ ω) →
    ω.map e = l → ∀ (β : {β : V // β ∈ roots ρ.range ∧ β ∈ span ℝ≥0 (Set.range e)}), β.1 = v →
      ∀ γ, R ω (.inr β) γ ↔ IsCompatible ω (.inr β) γ) ?_ ?_ hβ (ne_zero_of_mem_roots β.2.1)
    ω hω hω' rfl β rfl γ
  · rintro α l v hs hv - h₁ (_ | ⟨i, ω⟩) hω hω' he β rfl γ
    · cases he
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 he
    have hβi : β.1 = e i := by
      by_contra hne
      exact (hs.coxForm_head_nonpos hxr β.2.1 hv hne).not_gt h₁
    have hp : (i :: ω).Perm (ω ++ [i]) := (List.perm_append_singleton i ω).symm
    rw [← hrec i ω hω hω', ← h.isCompatible_rotateRoot hω hω', h.rotateRoot_inr_self β hβi]
    exact key _ (hp.nodup_iff.1 hω) (fun j => hp.mem_iff.1 (hω' j)) _ _
  · rintro α l v hs hv - h₁ hv' ih (_ | ⟨i, ω⟩) hω hω' he β rfl γ
    · cases he
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 he
    have hp : (i :: ω).Perm (ω ++ [i]) := (List.perm_append_singleton i ω).symm
    have hβi : β.1 ≠ e i := fun h₂ => by
      rw [h₂, hs.coxForm_self (h.mem_roots_basis i) (mem_posCone_of_mem List.mem_cons_self)] at h₁
      norm_num at h₁
    rw [← hrec i ω hω hω', ← h.isCompatible_rotateRoot hω hω', h.rotateRoot_inr_of_ne β hβi]
    exact ih _ (hp.nodup_iff.1 hω) (fun j => hp.mem_iff.1 (hω' j)) (by simp) _ rfl _

end IsOrthogonalRep

end TopComb.CoxeterCatalan
