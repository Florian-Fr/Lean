module

public import TopComb.CoxeterCatalan.OrthogonalRep
public import TopComb.CoxeterCatalan.SortingWord
public import TopComb.CoxeterCatalan.ClusterComplex

/-!
# The roots of the sorting word of the longest element

Let `cs` be a finite Coxeter system with an orthogonal representation `ρ` and simple roots `e i`.
The root sequence of a word `i₁ i₂ …` is `e i₁, r₁ (e i₂), r₁ r₂ (e i₃), …`, where `r_k` is the
reflection at `e i_k`. Let `ω` be a word with every simple reflection once, and let `E` be the
bilinear form of its Coxeter element.

* `TopComb.CoxeterCatalan.rootSeq`, `TopComb.CoxeterCatalan.inversionSet`: the root sequence, and
  the set of the positive roots that become negative under `ρ w⁻¹`.
* `TopComb.CoxeterCatalan.IsOrthogonalRep.mem_rootSeq_sortingWord_iff`: the root sequence of the
  `ω`-sorting word of the longest element `w₀` contains every positive root, and
  `TopComb.CoxeterCatalan.IsOrthogonalRep.nodup_rootSeq_sortingWord`: it contains it once.
* `TopComb.CoxeterCatalan.IsOrthogonalRep.pairwise_rootSeq_sortingWord`: **if `β` is before `γ` in
  the root sequence of the sorting word of `w₀`, then `E β γ ≤ 0` and `E γ β ≥ 0`.**
* `TopComb.CoxeterCatalan.IsOrthogonalRep.map_wordProd_subword_compl`: the effect of the deletion of
  letters on the product of a word.

The third statement is proved letter by letter. When a letter of the infinite word `ω ω …` is not
taken, then its simple root is orthogonal to all roots that are left.

## References

* N. Reading, *Clusters, Coxeter-sortable elements and noncrossing partitions*, Trans. Amer. Math.
  Soc. 359 (2007), 5931–5958.
* C. Ceballos, J.-P. Labbé, C. Stump, *Subword complexes, cluster complexes, and generalized
  multi-associahedra*, J. Algebraic Combin. 39 (2014), 17–51.
-/

@[expose] public section

open Module Submodule Set CoxeterSystem TauCeti
open scoped RealInnerProductSpace NNReal

namespace TopComb.CoxeterCatalan

open AffineArrangement

variable {B G : Type*} [Group G] {M : CoxeterMatrix B} {cs : CoxeterSystem M G}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {e : B → V}

/-! ### Sorting letter by letter -/

section StepSort

variable (cs)

open Classical in
/-- The letters that are taken for `w` from the first `n` letters of the infinite word `ω ω …`. -/
noncomputable def stepSort : ℕ → List B → G → List B
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | n + 1, i :: ω, w => if cs.IsLeftDescent w i then
      i :: stepSort n (ω ++ [i]) (cs.simple i * w) else stepSort n (ω ++ [i]) w

variable {cs} {ω : List B} {w : G} {i : B}

theorem stepSort_of_isLeftDescent (n : ℕ) (h : cs.IsLeftDescent w i) :
    stepSort cs (n + 1) (i :: ω) w = i :: stepSort cs n (ω ++ [i]) (cs.simple i * w) := by
  rw [stepSort, ite_eq_left h]

theorem stepSort_of_not_isLeftDescent (n : ℕ) (h : ¬cs.IsLeftDescent w i) :
    stepSort cs (n + 1) (i :: ω) w = stepSort cs n (ω ++ [i]) w := by
  rw [stepSort, ite_eq_right h]

theorem stepSort_length_add (n : ℕ) (ω₂ ω₁ : List B) (w : G) :
    stepSort cs (ω₂.length + n) (ω₂ ++ ω₁) w =
      sortingPass cs ω₂ w ++ stepSort cs n (ω₁ ++ ω₂) (sortingRest cs ω₂ w) := by
  induction ω₂ generalizing ω₁ w with
  | nil =>
    rw [sortingRest, sortingPass_nil, cs.wordProd_nil, inv_one, one_mul, List.append_nil,
      List.nil_append, List.nil_append, List.length_nil, zero_add]
  | cons i ω₂ ih =>
    rw [List.length_cons, add_right_comm, List.cons_append]
    by_cases h : cs.IsLeftDescent w i
    · rw [stepSort_of_isLeftDescent _ h, List.append_assoc, ih, sortingPass_cons_of_isLeftDescent h,
        sortingRest_cons_of_isLeftDescent h, List.append_assoc, List.singleton_append,
        List.cons_append]
    · rw [stepSort_of_not_isLeftDescent _ h, List.append_assoc, ih,
        sortingPass_cons_of_not_isLeftDescent h, sortingRest_cons_of_not_isLeftDescent h,
        List.append_assoc, List.singleton_append]

/-- The sorting word is found letter by letter. -/
theorem stepSort_eq_sortingAux (ω : List B) (n : ℕ) (w : G) :
    stepSort cs (n * ω.length) ω w = sortingAux cs ω n w := by
  induction n generalizing w with
  | zero => rw [zero_mul]; rfl
  | succ n ih =>
    have h := stepSort_length_add (cs := cs) (n * ω.length) ω [] w
    rw [List.append_nil, List.nil_append, ih] at h
    rw [Nat.succ_mul, add_comm, h, sortingAux]

end StepSort

/-! ### Root sequences and inversions -/

/-- **The root sequence** `e i₁, r₁ (e i₂), r₁ r₂ (e i₃), …` of a word `i₁ i₂ …`. -/
noncomputable def rootSeq (e : B → V) : List B → List V
  | [] => []
  | i :: σ => e i :: (rootSeq e σ).map (vrefl (e i))

@[simp] theorem length_rootSeq (e : B → V) (σ : List B) : (rootSeq e σ).length = σ.length := by
  induction σ with
  | nil => rfl
  | cons i σ ih => rw [rootSeq, List.length_cons, List.length_map, ih, List.length_cons]

variable (ρ e) in
/-- **The inversions** of an element `w`: the positive roots `β` such that `ρ w⁻¹ β` is negative. -/
def inversionSet (w : G) : Set V := {β | β ∈ roots ρ.range ∧ β ∈ span ℝ≥0 (range e) ∧
  -ρ w⁻¹ β ∈ span ℝ≥0 (range e)}

namespace IsOrthogonalRep

variable (h : IsOrthogonalRep cs ρ e)
include h

section Descents

variable [FiniteDimensional ℝ V] {w : G} {i : B} {β : V}

theorem eq_zero_of_neg_mem (hβ : β ∈ span ℝ≥0 (range e)) (hβ' : -β ∈ span ℝ≥0 (range e)) :
    β = 0 := by
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  have key : ∀ v ∈ span ℝ≥0 (range e), 0 ≤ ⟪v, x⟫ ∧ (⟪v, x⟫ = 0 → v = 0) := by
    intro v hv
    induction hv using span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      rw [hx i]
      exact ⟨zero_le_one, fun h₁ => (one_ne_zero h₁).elim⟩
    | zero => exact ⟨by rw [inner_zero_left], fun _ => rfl⟩
    | add u v _ _ hu hv =>
      rw [inner_add_left]
      refine ⟨add_nonneg hu.1 hv.1, fun h₁ => ?_⟩
      obtain ⟨h₂, h₃⟩ := (add_eq_zero_iff_of_nonneg hu.1 hv.1).1 h₁
      rw [hu.2 h₂, hv.2 h₃, add_zero]
    | smul a v _ hv =>
      change 0 ≤ ⟪(a : ℝ) • v, x⟫ ∧ (⟪(a : ℝ) • v, x⟫ = 0 → (a : ℝ) • v = 0)
      rw [real_inner_smul_left]
      refine ⟨mul_nonneg a.2 hv.1, fun h₁ => ?_⟩
      rcases mul_eq_zero.1 h₁ with h₂ | h₂
      · rw [h₂, zero_smul]
      · rw [hv.2 h₂, smul_zero]
  have h₁ := (key _ hβ').1
  rw [inner_neg_left] at h₁
  exact (key _ hβ).2 (le_antisymm (neg_nonneg.1 h₁) (key _ hβ).1)

omit [FiniteDimensional ℝ V] in
theorem mem_inversionSet_of_isLeftDescent (hi : cs.IsLeftDescent w i) :
    e i ∈ inversionSet ρ e w :=
  ⟨h.mem_roots_basis i, subset_span (mem_range_self i),
    h.neg_mem_of_isRightDescent (cs.isRightDescent_inv_iff.2 hi)⟩

theorem notMem_inversionSet_of_not_isLeftDescent (hi : ¬cs.IsLeftDescent w i) :
    e i ∉ inversionSet ρ e w := fun h₁ => by
  have h₂ := h.mem_of_not_isRightDescent w⁻¹ i (mt cs.isRightDescent_inv_iff.1 hi)
  have h₃ := h.eq_zero_of_neg_mem h₂ h₁.2.2
  exact h.linearIndependent.ne_zero i ((map_eq_zero_iff _ (ρ w⁻¹).injective).1 h₃)

omit [FiniteDimensional ℝ V] in
theorem map_inv_simple_mul_apply (w : G) (i : B) (β : V) :
    ρ (cs.simple i * w)⁻¹ β = ρ w⁻¹ (vrefl (e i) β) := by
  rw [mul_inv_rev, cs.inv_simple, map_mul, h.map_simple, mul_apply]

/-- The inversions of `w` are in the root sequence of every word of `w`. -/
theorem mem_rootSeq_of_mem_inversionSet [Finite G] {ω : List B} (hω : ω.Nodup)
    (hω' : ∀ i, i ∈ ω) {σ : List B} (hβ : β ∈ inversionSet ρ e (cs.wordProd σ)) :
    β ∈ rootSeq e σ := by
  classical
  induction σ generalizing β with
  | nil =>
    have h₁ := hβ.2.2
    rw [cs.wordProd_nil, inv_one, map_one, one_apply] at h₁
    exact (ne_zero_of_mem_roots hβ.1 (h.eq_zero_of_neg_mem hβ.2.1 h₁)).elim
  | cons i σ ih =>
    by_cases hβi : β = e i
    · rw [hβi]
      exact List.mem_cons_self
    · obtain ⟨x, hx⟩ := h.exists_inner_eq_one
      have hp := List.perm_cons_erase (hω' i)
      have hω₁ : ∀ j, j ∈ i :: ω.erase i := fun j => hp.mem_iff.1 (hω' j)
      obtain ⟨h₁, h₂⟩ := h.isSimpleList hx (hp.nodup_iff.1 hω) hω₁
      have h₃ := h₂.vrefl_mem_posCone h₁ hβ.1 (by
        rw [← List.map_cons, posCone_map hω₁]
        exact hβ.2.1) hβi
      rw [← List.map_cons, posCone_map hω₁] at h₃
      have h₄ := hβ.2.2
      rw [cs.wordProd_cons, h.map_inv_simple_mul_apply] at h₄
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, ih
        ⟨apply_mem_roots (h.mem_roots_basis i).2 hβ.1, h₃, h₄⟩, vrefl_vrefl _ _⟩)

end Descents

/-! ### The order of the roots -/

section Order

variable [Finite G] [FiniteDimensional ℝ V]

/-- **The invariant.** Let `Q ω w` be the statement that `E δ γ ≥ 0` and `E γ δ ≤ 0` for all
inversions `γ` of `w` and all other positive roots `δ`, where `E` is the form of the Coxeter element
of `ω`. If `Q ω w` holds, then the root sequence of the letters that are taken for `w` consists of
inversions, and `E β γ ≤ 0` and `E γ β ≥ 0` if `β` is before `γ`. -/
theorem pairwise_rootSeq_stepSort (n : ℕ) {ω : List B} {w : G} (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω)
    (hQ : ∀ γ ∈ inversionSet ρ e w, ∀ δ ∈ roots ρ.range, δ ∈ span ℝ≥0 (range e) →
      δ ∉ inversionSet ρ e w → 0 ≤ coxForm (coxElt (ω.map e)) δ γ ∧
        coxForm (coxElt (ω.map e)) γ δ ≤ 0) :
    ((rootSeq e (stepSort cs n ω w)).Pairwise fun β γ => coxForm (coxElt (ω.map e)) β γ ≤ 0 ∧
        0 ≤ coxForm (coxElt (ω.map e)) γ β) ∧
      ∀ β ∈ rootSeq e (stepSort cs n ω w), β ∈ inversionSet ρ e w := by
  induction n generalizing ω w with
  | zero => exact ⟨List.Pairwise.nil, by simp [stepSort, rootSeq]⟩
  | succ n ih =>
    cases ω with
    | nil => exact ⟨List.Pairwise.nil, by simp [stepSort, rootSeq]⟩
    | cons i ω =>
      obtain ⟨x, hx⟩ := h.exists_inner_eq_one
      obtain ⟨hxr, hs⟩ := h.isSimpleList hx hω hω'
      have hcone := posCone_map (e := e) hω'
      have hp : (i :: ω).Perm (ω ++ [i]) := (List.perm_append_singleton i ω).symm
      have hω₁ := hp.nodup_iff.1 hω
      have hω₁' : ∀ j, j ∈ ω ++ [i] := fun j => hp.mem_iff.1 (hω' j)
      rw [List.map_cons] at hs hcone hQ ⊢
      have hαr := h.mem_roots_basis i
      have hαP : e i ∈ span ℝ≥0 (range e) := subset_span (mem_range_self i)
      have hα0 := h.linearIndependent.ne_zero i
      -- positive roots and the first reflection
      have hrP : ∀ β ∈ roots ρ.range, β ∈ span ℝ≥0 (range e) → β ≠ e i →
          vrefl (e i) β ∈ span ℝ≥0 (range e) := fun β hβ hβP hne => by
        rw [← hcone] at hβP ⊢
        exact hs.vrefl_mem_posCone hxr hβ hβP hne
      have hsp : ∀ β ∈ span ℝ≥0 (range e), β ∈ span ℝ {v | v ∈ e i :: ω.map e} := fun β hβ =>
        posCone_le_span (hcone ▸ hβ)
      have hM : ∀ β ∈ span ℝ≥0 (range e), β ∈ movedSpace (coxElt (e i :: ω.map e)) := fun β hβ =>
        hs.mem_movedSpace_of_mem_posCone (hcone ▸ hβ)
      have hrot : ∀ β ∈ span ℝ {v | v ∈ e i :: ω.map e}, ∀ γ ∈ span ℝ {v | v ∈ e i :: ω.map e},
          coxForm (coxElt ((ω ++ [i]).map e)) (vrefl (e i) β) (vrefl (e i) γ) =
            coxForm (coxElt (e i :: ω.map e)) β γ := fun β hβ γ hγ => by
        rw [List.map_append, List.map_cons, List.map_nil]
        exact hs.coxForm_rotate hβ hγ
      -- the signs of the form for the first simple root
      have h₁ : ∀ γ ∈ roots ρ.range, γ ∈ span ℝ≥0 (range e) → γ ≠ e i →
          coxForm (coxElt (e i :: ω.map e)) (e i) γ ≤ 0 := fun γ hγ hγP hne =>
        hs.coxForm_head_nonpos hxr hγ (hcone ▸ hγP) hne
      have h₂ : ∀ γ ∈ span ℝ≥0 (range e), 0 ≤ coxForm (coxElt (e i :: ω.map e)) γ (e i) :=
        fun γ hγP => hs.coxForm_head_nonneg (hcone ▸ hγP)
      have hrotα : ∀ β ∈ span ℝ≥0 (range e),
          coxForm (coxElt ((ω ++ [i]).map e)) (e i) (vrefl (e i) β) =
              -coxForm (coxElt (e i :: ω.map e)) (e i) β ∧
            coxForm (coxElt ((ω ++ [i]).map e)) (vrefl (e i) β) (e i) =
              -coxForm (coxElt (e i :: ω.map e)) β (e i) := fun β hβ => by
        have h₃ := hrot _ (neg_mem (hsp _ hαP)) _ (hsp _ hβ)
        have h₄ := hrot _ (hsp _ hβ) _ (neg_mem (hsp _ hαP))
        rw [map_neg, vrefl_self hα0, neg_neg] at h₃ h₄
        rw [h₃, h₄, coxForm_neg_left, coxForm_neg_right (hM _ hβ) (hM _ hαP)]
        exact ⟨rfl, rfl⟩
      by_cases hi : cs.IsLeftDescent w i
      · -- the letter is taken
        rw [stepSort_of_isLeftDescent n hi, rootSeq]
        have hαw : e i ∉ inversionSet ρ e (cs.simple i * w) :=
          h.notMem_inversionSet_of_not_isLeftDescent
            (cs.isLeftDescent_iff_not_isLeftDescent_mul.1 hi)
        have hinv : ∀ β ∈ inversionSet ρ e (cs.simple i * w),
            vrefl (e i) β ∈ inversionSet ρ e w ∧ vrefl (e i) β ≠ e i := fun β hβ => by
          have hne : β ≠ e i := fun h₃ => hαw (h₃ ▸ hβ)
          refine ⟨⟨apply_mem_roots hαr.2 hβ.1, hrP β hβ.1 hβ.2.1 hne, ?_⟩, fun h₃ => ?_⟩
          · rw [← h.map_inv_simple_mul_apply]
            exact hβ.2.2
          · have h₄ := congrArg (vrefl (e i)) h₃
            rw [vrefl_vrefl, vrefl_self hα0] at h₄
            exact hα0 (h.eq_zero_of_neg_mem hαP (h₄ ▸ hβ.2.1))
        obtain ⟨h₃, h₄⟩ := ih (w := cs.simple i * w) hω₁ hω₁' fun γ hγ δ hδ hδP hδγ => by
          obtain ⟨h₅, h₆⟩ := hinv γ hγ
          have hγ' := hsp _ h₅.2.1
          rw [← vrefl_vrefl (e i) γ]
          by_cases hδi : δ = e i
          · rw [hδi, (hrotα _ h₅.2.1).1, (hrotα _ h₅.2.1).2]
            exact ⟨neg_nonneg.2 (h₁ _ h₅.1 h₅.2.1 h₆), neg_nonpos.2 (h₂ _ h₅.2.1)⟩
          · have h₇ := hrP δ hδ hδP hδi
            rw [← vrefl_vrefl (e i) δ, hrot _ (hsp _ h₇) _ hγ', hrot _ hγ' _ (hsp _ h₇)]
            refine hQ _ h₅ _ (apply_mem_roots hαr.2 hδ) h₇ fun h₈ => hδγ ⟨hδ, hδP, ?_⟩
            rw [h.map_inv_simple_mul_apply]
            exact h₈.2.2
        refine ⟨List.pairwise_cons.2 ⟨fun γ hγ => ?_, ?_⟩, fun β hβ => ?_⟩
        · obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hγ
          obtain ⟨h₅, h₆⟩ := hinv β (h₄ β hβ)
          exact ⟨h₁ _ h₅.1 h₅.2.1 h₆, h₂ _ h₅.2.1⟩
        · rw [List.pairwise_map]
          refine List.Pairwise.imp_of_mem (fun {β γ} hβ hγ h₅ => ?_) h₃
          have h₆ := hsp _ (hinv β (h₄ β hβ)).1.2.1
          have h₇ := hsp _ (hinv γ (h₄ γ hγ)).1.2.1
          rwa [← hrot _ h₆ _ h₇, ← hrot _ h₇ _ h₆, vrefl_vrefl, vrefl_vrefl]
        · rcases List.mem_cons.1 hβ with rfl | hβ
          · exact h.mem_inversionSet_of_isLeftDescent hi
          · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hβ
            exact (hinv γ (h₄ γ hγ)).1
      · -- the letter is not taken: its root is orthogonal to the inversions
        rw [stepSort_of_not_isLeftDescent n hi]
        have hαw := h.notMem_inversionSet_of_not_isLeftDescent hi
        have horth : ∀ γ ∈ inversionSet ρ e w,
            coxForm (coxElt (e i :: ω.map e)) (e i) γ = 0 ∧ vrefl (e i) γ = γ := fun γ hγ => by
          obtain ⟨h₃, h₄⟩ := hQ γ hγ (e i) hαr hαP hαw
          have h₅ := le_antisymm (h₁ γ hγ.1 hγ.2.1 fun h₆ => hαw (h₆ ▸ hγ)) h₃
          have h₆ := le_antisymm h₄ (h₂ γ hγ.2.1)
          refine ⟨h₅, (vrefl_eq_self_iff hα0).2 ?_⟩
          rw [← coxForm_add_swap (hM _ hαP) (hM _ hγ.2.1), h₅, h₆, add_zero]
        have hrot' : ∀ β ∈ inversionSet ρ e w, ∀ γ ∈ inversionSet ρ e w,
            coxForm (coxElt ((ω ++ [i]).map e)) β γ = coxForm (coxElt (e i :: ω.map e)) β γ :=
          fun β hβ γ hγ => by
            rw [← hrot _ (hsp _ hβ.2.1) _ (hsp _ hγ.2.1), (horth β hβ).2, (horth γ hγ).2]
        obtain ⟨h₃, h₄⟩ := ih (w := w) hω₁ hω₁' fun γ hγ δ hδ hδP hδγ => by
          have hγ' := hsp _ hγ.2.1
          rw [← (horth γ hγ).2]
          by_cases hδi : δ = e i
          · rw [hδi, (hrotα _ hγ.2.1).1, (hrotα _ hγ.2.1).2, (horth γ hγ).1, neg_zero]
            exact ⟨le_rfl, neg_nonpos.2 (h₂ _ hγ.2.1)⟩
          · have h₇ := hrP δ hδ hδP hδi
            rw [← vrefl_vrefl (e i) δ, hrot _ (hsp _ h₇) _ hγ', hrot _ hγ' _ (hsp _ h₇)]
            refine hQ _ hγ _ (apply_mem_roots hαr.2 hδ) h₇ fun h₈ => hδγ ?_
            rw [← vrefl_vrefl (e i) δ, (horth _ h₈).2]
            exact h₈
        exact ⟨List.Pairwise.imp_of_mem (fun {β γ} hβ hγ h₅ => by
          rwa [← hrot' _ (h₄ β hβ) _ (h₄ γ hγ), ← hrot' _ (h₄ γ hγ) _ (h₄ β hβ)]) h₃, h₄⟩

variable {ω : List B} {w₀ : G} (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) (hw : cs.IsLongest w₀)

omit [Finite G] [FiniteDimensional ℝ V] in
include hw in
/-- All positive roots are inversions of the longest element. -/
theorem mem_inversionSet_isLongest {β : V} (hβ : β ∈ roots ρ.range)
    (hβP : β ∈ span ℝ≥0 (range e)) : β ∈ inversionSet ρ e w₀ := by
  refine ⟨hβ, hβP, ?_⟩
  rw [hw.inv_eq]
  clear hβ
  induction hβP using span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    exact h.neg_mem_of_isRightDescent (hw.isRightDescent i)
  | zero => rw [map_zero, neg_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [map_add, neg_add]; exact add_mem hu hv
  | smul a v _ hv =>
    change -ρ w₀ ((a : ℝ) • v) ∈ _
    rw [map_smul, ← smul_neg]
    exact smul_mem _ a hv

include hω hω' hw

theorem pairwise_and_mem_rootSeq_sortingWord :
    ((rootSeq e (sortingWord cs ω w₀)).Pairwise fun β γ => coxForm (coxElt (ω.map e)) β γ ≤ 0 ∧
        0 ≤ coxForm (coxElt (ω.map e)) γ β) ∧
      ∀ β ∈ rootSeq e (sortingWord cs ω w₀), β ∈ inversionSet ρ e w₀ := by
  rw [sortingWord, ← stepSort_eq_sortingAux]
  exact h.pairwise_rootSeq_stepSort _ hω hω' fun γ _ δ hδ hδP hδγ =>
    (hδγ (h.mem_inversionSet_isLongest hw hδ hδP)).elim

/-- **The order of the positive roots.** If `β` is before `γ` in the root sequence of the sorting
word of the longest element, then `E β γ ≤ 0` and `E γ β ≥ 0`. -/
theorem pairwise_rootSeq_sortingWord : (rootSeq e (sortingWord cs ω w₀)).Pairwise fun β γ =>
    coxForm (coxElt (ω.map e)) β γ ≤ 0 ∧ 0 ≤ coxForm (coxElt (ω.map e)) γ β :=
  (h.pairwise_and_mem_rootSeq_sortingWord hω hω' hw).1

/-- The roots of the sorting word of the longest element are the positive roots. -/
theorem mem_rootSeq_sortingWord_iff {β : V} : β ∈ rootSeq e (sortingWord cs ω w₀) ↔
    β ∈ roots ρ.range ∧ β ∈ span ℝ≥0 (range e) := by
  constructor
  · intro hβ
    have h₁ := (h.pairwise_and_mem_rootSeq_sortingWord hω hω' hw).2 β hβ
    exact ⟨h₁.1, h₁.2.1⟩
  · rintro ⟨h₁, h₂⟩
    refine h.mem_rootSeq_of_mem_inversionSet hω hω' ?_
    rw [wordProd_sortingWord hω']
    exact h.mem_inversionSet_isLongest hw h₁ h₂

/-- The roots of the sorting word of the longest element are pairwise different. -/
theorem nodup_rootSeq_sortingWord : (rootSeq e (sortingWord cs ω w₀)).Nodup := by
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  obtain ⟨-, hs⟩ := h.isSimpleList hx hω hω'
  refine List.Pairwise.imp_of_mem (fun {β γ} hβ _ h₁ => ?_)
    (h.pairwise_rootSeq_sortingWord hω hω' hw)
  rintro rfl
  obtain ⟨h₂, h₃⟩ := (h.mem_rootSeq_sortingWord_iff hω hω' hw).1 hβ
  rw [hs.coxForm_self h₂ (by rw [posCone_map hω']; exact h₃)] at h₁
  norm_num at h₁

end Order

/-! ### Deletion of letters -/

section Deletion

open Finset in
/-- **Deletion of letters.** The product of a word without the letters at the positions in `J` is
the product of the reflections at the roots of these positions, in increasing order, times the
product of the word. -/
theorem map_wordProd_subword_compl (σ : List B) (J : Finset (Fin σ.length)) :
    ρ (cs.wordProd (SubwordComplex.subword σ.get Jᶜ)) =
      coxElt (SubwordComplex.subword (fun a : Fin σ.length => (rootSeq e σ).getD a 0) J) *
        ρ (cs.wordProd σ) := by
  induction σ with
  | nil =>
    have h₁ (T : Finset (Fin ([] : List B).length)) : T = ∅ := by
      ext a
      exact a.elim0
    rw [h₁ J, h₁ ∅ᶜ, SubwordComplex.subword_empty, SubwordComplex.subword_empty]
    simp [coxElt]
  | cons i σ ih =>
    -- the subwords of the two families of positions
    let s : Fin σ.length ↪o Fin (i :: σ).length := Fin.succOrderEmb σ.length
    let f (a : Fin (i :: σ).length) : V := (rootSeq e (i :: σ)).getD a 0
    let f' (a : Fin σ.length) : V := (rootSeq e σ).getD a 0
    have hs0 (T : Finset (Fin σ.length)) : ∀ x ∈ T.map s.toEmbedding,
        (0 : Fin (σ.length + 1)) < x := fun x hx => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
      exact Fin.succ_pos y
    have hff' : f ∘ s = vrefl (e i) ∘ f' := by
      funext a
      change (rootSeq e (i :: σ)).getD (a + 1) 0 = vrefl (e i) ((rootSeq e σ).getD a 0)
      rw [rootSeq, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map]
      cases (rootSeq e σ)[(a : ℕ)]? with
      | none => exact (map_zero _).symm
      | some v => rfl
    have h₁ (T : Finset (Fin σ.length)) :
        SubwordComplex.subword (i :: σ).get (T.map s.toEmbedding) =
          SubwordComplex.subword σ.get T := subword_map s _ T
    have h₂ (T : Finset (Fin σ.length)) : SubwordComplex.subword (i :: σ).get
        (insert (0 : Fin (σ.length + 1)) (T.map s.toEmbedding)) =
          i :: SubwordComplex.subword σ.get T := by
      rw [SubwordComplex.subword_insert_min (hs0 T), h₁]
      rfl
    have h₃ (T : Finset (Fin σ.length)) : SubwordComplex.subword f (T.map s.toEmbedding) =
        (SubwordComplex.subword f' T).map (vrefl (e i)) := by
      rw [subword_map, hff', SubwordComplex.subword, SubwordComplex.subword, List.map_map]
    have h₄ (T : Finset (Fin σ.length)) : SubwordComplex.subword f
        (insert (0 : Fin (σ.length + 1)) (T.map s.toEmbedding)) =
          e i :: (SubwordComplex.subword f' T).map (vrefl (e i)) := by
      rw [SubwordComplex.subword_insert_min (hs0 T), h₃]
      rfl
    have h₅ (T : Finset (Fin σ.length)) (a : Fin σ.length) :
        a.succ ∈ T.map s.toEmbedding ↔ a ∈ T := mem_map' s.toEmbedding
    have h₆ (T : Finset (Fin σ.length)) : (0 : Fin (σ.length + 1)) ∉ T.map s.toEmbedding :=
      fun h => (hs0 T _ h).false
    let J' : Finset (Fin σ.length) := univ.filter fun a => a.succ ∈ J
    have ih' := ih J'
    rw [cs.wordProd_cons, map_mul, h.map_simple]
    by_cases h0 : (0 : Fin (σ.length + 1)) ∈ J
    · have hJ : J = insert (0 : Fin (σ.length + 1)) (J'.map s.toEmbedding) := by
        ext a
        cases a using Fin.cases with
        | zero => exact iff_of_true h0 (mem_insert_self _ _)
        | succ a => rw [Finset.mem_insert, h₅, mem_filter]; simp
      have hJc : Jᶜ = J'ᶜ.map s.toEmbedding := by
        ext a
        cases a using Fin.cases with
        | zero => exact iff_of_false (fun h => Finset.mem_compl.1 h h0) (h₆ _)
        | succ a => rw [Finset.mem_compl, h₅, Finset.mem_compl, mem_filter]; simp
      change _ = coxElt (SubwordComplex.subword f J) * _
      rw [hJc, h₁, ih', hJ, h₄, coxElt_cons, coxElt_map, vrefl_inv]
      simp only [mul_assoc, vrefl_mul_cancel_left]
      rfl
    · have hJ : J = J'.map s.toEmbedding := by
        ext a
        cases a using Fin.cases with
        | zero => exact iff_of_false h0 (h₆ _)
        | succ a => rw [h₅, mem_filter]; simp
      have hJc : Jᶜ = insert (0 : Fin (σ.length + 1)) (J'ᶜ.map s.toEmbedding) := by
        ext a
        cases a using Fin.cases with
        | zero => exact iff_of_true (Finset.mem_compl.2 h0) (mem_insert_self _ _)
        | succ a => rw [Finset.mem_compl, Finset.mem_insert, h₅, Finset.mem_compl, mem_filter]; simp
      change _ = coxElt (SubwordComplex.subword f J) * _
      rw [hJc, h₂, cs.wordProd_cons, map_mul, h.map_simple, ih', hJ, h₃, coxElt_map, vrefl_inv]
      simp only [mul_assoc, vrefl_mul_cancel_left]
      rfl

end Deletion

end IsOrthogonalRep

end TopComb.CoxeterCatalan
