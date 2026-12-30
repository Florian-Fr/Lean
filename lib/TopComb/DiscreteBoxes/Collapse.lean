module

public import TopComb.DiscreteBoxes.Chains
public import TopComb.Leray.Wegner

/-!
# Collapsing the discrete nerve of boxes

The face criterion for the discrete nerve of a family `B` is the existence of a common
point in `S`. Choose a point of `S` satisfying as few conditions as possible in one
direction. On the simplex of boxes containing that point, only the other directions
matter for finding a different common point. A sequence of elementary collapses removes
all faces supported only by the chosen point.

This gives Theorem 3.1 of T. Edwards and P. Soberón, *Extensions of discrete Helly
theorems for boxes*, arXiv:2404.14308.
-/

@[expose] public section

open Finset TopComb.Leray Relation

namespace TopComb.DiscreteBoxes

variable {V X D : Type*} {B : V → Set X}

/-- Collapse the simplex on `τ` relative to `K`. Only sets containing `σ` need to be
tested for membership in `K`. For these sets, membership means admitting a witness from
`P` in the directions `I`. Each collapse uses at most `#σ + #I` vertices. -/
private theorem collapse_simplex (A : ChainPresentation B D) (m : ℕ) (K : Set (Finset V))
    (P : Set X) (I : Finset D) (σ τ : Finset V) (hK : IsLowerSet K) (hστ : σ ⊆ τ)
    (hsize : #σ + #I ≤ m) (hmiss : ∀ ρ ⊆ τ, ¬ σ ⊆ ρ → ρ ∈ K)
    (hmem : ∀ ρ, σ ⊆ ρ → ρ ⊆ τ →
      (ρ ∈ K ↔ ∃ x ∈ P, ∀ v ∈ ρ, ∀ i ∈ I, x ∈ A.U i v)) :
    ReflTransGen (IsElementaryCollapse m) (K ∪ {ρ | ρ ⊆ τ}) K := by
  classical
  induction he : #τ + #I using Nat.strong_induction_on generalizing K P I σ τ with
  | _ n ih =>
  by_cases hτ : τ ∈ K
  · rw [Set.union_eq_self_of_subset_right (show {ρ | ρ ⊆ τ} ⊆ K from fun _ h => hK h hτ)]
  by_cases hσ : σ ∈ K
  swap
  · -- The entire interval [σ, τ] can be removed in one collapse.
    refine .single ⟨σ, τ, hστ, .inr Subset.rfl, by omega, ?_, ?_⟩
    · rintro ρ (h | h) hσρ
      · exact (hσ (hK hσρ h)).elim
      · exact h
    · ext ρ
      exact ⟨fun h => ⟨.inl h, fun hσρ => hσ (hK hσρ h)⟩,
        fun h => h.1.elim id fun hρ => hmiss ρ hρ h.2⟩
  obtain ⟨x, hx, -⟩ := (hmem _ Subset.rfl hστ).1 hσ
  have hI : I.Nonempty := by
    by_contra h
    exact hτ ((hmem _ hστ Subset.rfl).2 ⟨x, hx, fun _ _ i hi => (h ⟨i, hi⟩).elim⟩)
  have hτne : τ.Nonempty := by
    obtain ⟨v, hv, -⟩ := (ssubset_iff_of_subset hστ).1
      ⟨hστ, fun h => hτ (hK h hσ)⟩
    exact ⟨v, hv⟩
  obtain ⟨i, hi⟩ := hI
  obtain ⟨v, hv, hmin⟩ := A.exists_least i hτne
  -- First remove the faces outside K containing v. Requiring v allows the direction i
  -- to be absorbed into the set of witnesses.
  let K' := K ∪ {ρ | ρ ⊆ τ.erase v}
  have hK' : IsLowerSet K' := hK.union fun _ _ h hρ => h.trans hρ
  have heq : K' ∪ {ρ | ρ ⊆ τ} = K ∪ {ρ | ρ ⊆ τ} := by
    have hsub : {ρ | ρ ⊆ τ.erase v} ⊆ {ρ | ρ ⊆ τ} :=
      fun _ h => Finset.Subset.trans h (erase_subset _ _)
    unfold K'
    rw [Set.union_assoc, Set.union_eq_self_of_subset_left hsub]
  rw [← heq]
  refine ReflTransGen.trans (b := K') ?_ ?_
  · refine ih _ ?_ K' (P ∩ A.U i v) (I.erase i) (insert v σ) τ hK'
      (insert_subset_iff.2 ⟨hv, hστ⟩) ?_ ?_ ?_ rfl
    · have := card_erase_lt_of_mem hi
      omega
    · have := card_erase_lt_of_mem hi
      have := card_insert_le v σ
      omega
    · intro ρ hρ h
      by_cases hvρ : v ∈ ρ
      · exact .inl (hmiss ρ hρ fun hσρ => h (insert_subset_iff.2 ⟨hvρ, hσρ⟩))
      · exact .inr (subset_erase.2 ⟨hρ, hvρ⟩)
    · intro ρ hsub hρ
      obtain ⟨hvρ, hσρ⟩ := insert_subset_iff.1 hsub
      constructor
      · rintro (h | h)
        · obtain ⟨y, hy, hy'⟩ := (hmem _ hσρ hρ).1 h
          exact ⟨y, ⟨hy, hy' v hvρ i hi⟩, fun w hw j hj => hy' w hw j (mem_erase.1 hj).2⟩
        · exact ((subset_erase.1 h).2 hvρ).elim
      · rintro ⟨y, ⟨hy, hyi⟩, hy'⟩
        refine .inl ((hmem _ hσρ hρ).2 ⟨y, hy, fun w hw j hj => ?_⟩)
        by_cases hji : j = i
        · subst j
          exact hmin w (hρ hw) hyi
        · exact hy' w hw j (mem_erase.2 ⟨hji, hj⟩)
  · -- The faces avoiding v lie in a smaller simplex.
    by_cases hvσ : v ∈ σ
    · have hk : {ρ | ρ ⊆ τ.erase v} ⊆ K := fun ρ h =>
        hmiss ρ (subset_erase.1 h).1 fun hσρ => (subset_erase.1 h).2 (hσρ hvσ)
      rw [show K' = K from Set.union_eq_self_of_subset_right hk]
    · refine ih _ ?_ K P I σ (τ.erase v) hK (subset_erase.2 ⟨hστ, hvσ⟩) hsize
        (fun ρ h => hmiss ρ (subset_erase.1 h).1)
        (fun ρ hσρ h => hmem ρ hσρ (subset_erase.1 h).1) rfl
      have := card_erase_lt_of_mem hv
      omega

/-- The discrete nerve `K(B, S)` of Section 3 of arXiv:2404.14308, the nerve of the
boxes restricted to `S`. If `S` is empty, even the empty set has no witness. -/
abbrev sNerve (B : V → Set X) (S : Set X) : Set (Finset V) :=
  nerveFaces (fun v => (Subtype.val : S → X) ⁻¹' B v)

theorem mem_sNerve {S : Set X} {ρ : Finset V} :
    ρ ∈ sNerve B S ↔ ∃ x ∈ S, ∀ v ∈ ρ, x ∈ B v := by
  rw [sNerve, mem_nerveFaces]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, x.2, fun v hv => Set.mem_iInter₂.1 hx v hv⟩,
    fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, Set.mem_iInter₂.2 h⟩⟩

/-- In one direction the sets of conditions satisfied by individual points form a
chain too. A point satisfying the fewest conditions is extremal for this direction. -/
private theorem exists_extreme (A : ChainPresentation B D) (i : D)
    {S : Set X} (hS : S.Finite) (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ∀ v, x ∈ A.U i v → y ∈ A.U i v := by
  let F : X → Set V := fun x => {v | x ∈ A.U i v}
  obtain ⟨x, hx, hmin⟩ := hS.exists_minimalFor F S hne
  refine ⟨x, hx, fun y hy v hxv => ?_⟩
  by_contra hyv
  have hsub : F y ⊆ F x := by
    intro w hyw
    exact (A.total i v w).elim (fun h => h hxv) fun h => (hyv (h hyw)).elim
  exact hyv (hmin hy hsub hxv)

variable [Finite V] [Fintype D]

/-- Deleting an extremal point in direction `i` takes a sequence of collapses
with at most `|D| - 1` vertices per free face. -/
private theorem collapse_extreme (A : ChainPresentation B D) (i : D) (x : X) (S : Set X)
    (hx : ∀ y ∈ S, ∀ v, x ∈ A.U i v → y ∈ A.U i v) :
    ReflTransGen (IsElementaryCollapse (Fintype.card D - 1))
      (sNerve B (insert x S)) (sNerve B S) := by
  classical
  let := Fintype.ofFinite V
  let τ : Finset V := {v | x ∈ B v}
  have hτ (v : V) : v ∈ τ ↔ x ∈ B v := by simp [τ]
  have heq : sNerve B (insert x S) = sNerve B S ∪ {ρ | ρ ⊆ τ} := by
    ext ρ
    rw [mem_sNerve, Set.mem_union, mem_sNerve]
    constructor
    · rintro ⟨y, rfl | hy, h⟩
      · exact .inr fun v hv => (hτ v).2 (h v hv)
      · exact .inl ⟨y, hy, h⟩
    · rintro (⟨y, hy, h⟩ | h)
      · exact ⟨y, .inr hy, h⟩
      · exact ⟨x, .inl rfl, fun v hv => (hτ v).1 (h hv)⟩
  rw [heq]
  refine collapse_simplex A _ _ S (univ.erase i) ∅ τ (isLowerSet_nerveFaces _)
    (empty_subset _) (by simp [card_erase_of_mem]) (fun _ _ h => (h (empty_subset _)).elim) ?_
  intro ρ _ hρ
  rw [mem_sNerve]
  refine ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, fun v hv j _ => (A.mem_iff _ _).1 (h v hv) j⟩, ?_⟩
  rintro ⟨y, hy, h⟩
  refine ⟨y, hy, fun v hv => (A.mem_iff _ _).2 fun j => ?_⟩
  by_cases hji : j = i
  · subst j
    exact hx y hy v ((A.mem_iff _ _).1 ((hτ v).1 (hρ hv)) i)
  · exact h v hv j (mem_erase.2 ⟨hji, mem_univ _⟩)

private theorem isCollapsible_of_finite (A : ChainPresentation B D)
    {S : Set X} (hS : S.Finite) :
    IsCollapsible (Fintype.card D - 1) (sNerve B S) := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have h : sNerve B ∅ = ∅ := by ext; simp [mem_sNerve]
    rw [h]
    exact ReflTransGen.refl
  rcases isEmpty_or_nonempty D with hD | hD
  · let := Fintype.ofFinite V
    convert isCollapsible_simplex (Fintype.card D - 1) (univ : Finset V) using 1
    ext ρ
    exact ⟨fun _ => subset_univ _, fun _ => mem_sNerve.2 ⟨hne.some, hne.some_mem,
      fun v _ => (A.mem_iff _ _).2 fun j => hD.elim j⟩⟩
  obtain ⟨i⟩ := hD
  obtain ⟨x, hx, h⟩ := exists_extreme A i hS hne
  have hstep := collapse_extreme A i x (S \ {x}) (fun y hy => h y hy.1)
  rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx] at hstep
  have hlt := Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.2 hx) hS
  exact hstep.trans (ih _ (hn ▸ hlt) hS.sdiff rfl)

/-- The discrete nerve of a finite family given by intersections of `k` chains is
`(k - 1)`-collapsible. This is the chain form of Theorem 3.1 of arXiv:2404.14308. -/
theorem ChainPresentation.isCollapsible_sNerve (A : ChainPresentation B D) (S : Set X) :
    IsCollapsible (Fintype.card D - 1) (sNerve B S) := by
  -- Retaining one witness per face suffices, even if the point set is infinite.
  choose x hx h using fun ρ : sNerve B S => mem_sNerve.1 ρ.2
  have heq : sNerve B S = sNerve B (Set.range x) := by
    ext ρ
    refine ⟨fun hρ => mem_sNerve.2 ⟨_, ⟨⟨ρ, hρ⟩, rfl⟩, h ⟨ρ, hρ⟩⟩, fun hρ => ?_⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := mem_sNerve.1 hρ
    exact mem_sNerve.2 ⟨_, hx t, ht⟩
  rw [heq]
  exact isCollapsible_of_finite A (Set.finite_range x)

/-- **Collapsibility of the discrete nerve**, Theorem 3.1 of arXiv:2404.14308.
For any point set `S` the discrete nerve of a finite family of axis-parallel boxes in
`ℝ^d` is `(2d - 1)`-collapsible. -/
theorem isCollapsible_sNerve {d : ℕ} {F : V → Set (Fin d → ℝ)}
    (hF : ∀ v, Piercing.IsIntervalProduct (F v)) (S : Set (Fin d → ℝ)) :
    IsCollapsible (2 * d - 1) (sNerve F S) := by
  obtain ⟨A⟩ := nonempty_chainPresentation_of_isIntervalProduct hF
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using
    A.isCollapsible_sNerve S

end TopComb.DiscreteBoxes
