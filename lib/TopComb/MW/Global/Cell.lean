module

public import TopComb.MW.Global.Interfaces
public import TopComb.PL.Moves
public import TopComb.Prescribable.Complex

@[expose] public section

/-!
# Cells of `Π` and the combinatorics of the induction

Vocabulary for the globalization: the configuration space `Ydel r d = (ℝ^d)^r − δ_r`, the map `f^r`
(`fr`), unions of cells (`cellUnion`), and the combinatorial facts behind the induction over
`𝔖_r`-orbits of cells in order of dimension:
* the cells of one orbit are pairwise disjoint (`cellSet_tupAct_disjoint`);
* a point of `σ^×` off `int σ^×` lies in a cell of smaller dimension (`exists_face_of_not_open`);
* a cell `τ` of dimension `≤ dim σ` not in the orbit of `σ` has a factor `τⱼ` containing no `σᵢ`
  (`exists_free_factor`). This is the combinatorial core of [Sk17, (4.1.2)].
-/

namespace TopComb.MW

open Set TopComb
open Finset (card)

variable {N d r : ℕ}

/-- `(ℝ^d)^r − δ_r`. -/
def Ydel (r d : ℕ) : Set (Fin r → Fin d → ℝ) := {y | ∃ i j, y i ≠ y j}

/-- `f^r (x₁, …, x_r) = (f x₁, …, f x_r)`. -/
def fr (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (x : Fin r → Fin (N + 1) → ℝ) : Fin r → Fin d → ℝ :=
  fun i => f (x i)

/-- The union `⋃_{σ ∈ S} σ^×` of a set of cells. -/
def cellUnion (S : Finset (Fin r → Finset (Fin (N + 1)))) : Set (Fin r → Fin (N + 1) → ℝ) :=
  ⋃ σ ∈ S, cellSet σ

theorem tupAct_mem_Ydel_iff (π : Equiv.Perm (Fin r)) {y : Fin r → Fin d → ℝ} :
    tupAct π y ∈ Ydel r d ↔ y ∈ Ydel r d := by
  constructor
  · rintro ⟨i, j, h⟩; exact ⟨_, _, h⟩
  · rintro ⟨i, j, h⟩; exact ⟨π i, π j, by simpa using h⟩

theorem fr_tupAct (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (π : Equiv.Perm (Fin r))
    (x : Fin r → Fin (N + 1) → ℝ) : fr f (tupAct π x) = tupAct π (fr f x) := rfl

theorem isClosed_cellSet (σ : Fin r → Finset (Fin (N + 1))) : IsClosed (cellSet σ) := by
  have : cellSet σ = ⋂ i, (fun x : Fin r → Fin (N + 1) → ℝ => x i) ⁻¹' face (σ i) := by
    ext x; simp [cellSet]
  rw [this]
  exact isClosed_iInter fun i => (isClosed_face (σ i)).preimage (continuous_apply i)

theorem isCompact_cellSet (σ : Fin r → Finset (Fin (N + 1))) : IsCompact (cellSet σ) := by
  have : cellSet σ = Set.pi univ fun i => face (σ i) := by ext x; simp [cellSet]
  rw [this]
  exact isCompact_univ_pi fun i => isCompact_face (σ i)

theorem isClosed_cellUnion (S : Finset (Fin r → Finset (Fin (N + 1)))) :
    IsClosed (cellUnion S) :=
  S.finite_toSet.isClosed_biUnion fun σ _ => isClosed_cellSet σ

theorem isCompact_cellUnion (S : Finset (Fin r → Finset (Fin (N + 1)))) :
    IsCompact (cellUnion S) :=
  S.finite_toSet.isCompact_biUnion fun σ _ => isCompact_cellSet σ

theorem tupAct_mem_cellSet_iff (π : Equiv.Perm (Fin r)) {σ : Fin r → Finset (Fin (N + 1))}
    {x : Fin r → Fin (N + 1) → ℝ} : tupAct π x ∈ cellSet (tupAct π σ) ↔ x ∈ cellSet σ := by
  constructor
  · intro h i; simpa using h (π i)
  · intro h i; exact h _

/-- A point of a closed face lying in the open face of `σ` forces `σ ⊆ τ`. -/
theorem subset_of_mem_face_openFace {σ τ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ}
    (hτ : x ∈ face τ) (hσ : x ∈ openFace σ) : σ ⊆ τ :=
  hσ.2 ▸ hτ.2

/-- **The cells of one orbit are pairwise disjoint.** -/
theorem cellSet_tupAct_disjoint {K : Cx N} {dd : Fin r → ℕ} {σ : Fin r → Finset (Fin (N + 1))}
    (hσ : IsPiCell K dd σ) {π π' : Equiv.Perm (Fin r)} {x : Fin r → Fin (N + 1) → ℝ}
    (h : x ∈ cellSet (tupAct π σ)) (h' : x ∈ cellSet (tupAct π' σ)) : π = π' := by
  by_contra hne
  have hne' : π.symm ≠ π'.symm := fun e => hne (by simpa using congrArg Equiv.symm e)
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hne'
  have h1 := (h i).2
  have h2 := (h' i).2
  simp only [tupAct_apply] at h1 h2
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex (h i).1
  exact Finset.disjoint_left.1 (hσ.2.1 _ _ hi) (h1 hv) (h2 hv)

/-- **The boundary of a cell lies in cells of smaller dimension**: if `xᵢ` is not in the open face
of `σᵢ`, replacing `σᵢ` by the support of `xᵢ` gives a cell containing `x` of smaller dimension. -/
theorem exists_face_of_not_open {K : Cx N} {dd : Fin r → ℕ} {σ : Fin r → Finset (Fin (N + 1))}
    (hσ : IsPiCell K dd σ) {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ cellSet σ) {i : Fin r}
    (hi : x i ∉ openFace (σ i)) :
    ∃ τ, IsPiCell K dd τ ∧ prodDim τ < prodDim σ ∧ x ∈ cellSet τ := by
  classical
  set τ := Function.update σ i (supp (x i))
  have hsub : ∀ j, τ j ⊆ σ j := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa [τ] using (hx j).2
    · simp [τ, hj]
  have hne : supp (x i) ≠ σ i := fun h => hi ⟨(hx i).1, h⟩
  have hlt : card (supp (x i)) < card (σ i) :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨(hx i).2, hne⟩)
  have hpos : 0 < card (supp (x i)) :=
    Finset.card_pos.2 (supp_nonempty_of_mem_Simplex (hx i).1)
  refine ⟨τ, ⟨fun j => ?_, fun j j' hjj' => ?_, ?_⟩, ?_, fun j => ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp only [τ, Function.update_self]
      exact K.down_closed _ (hσ.1 j) _ (hx j).2 (supp_nonempty_of_mem_Simplex (hx j).1)
    · simpa [τ, hj] using hσ.1 j
  · exact (hσ.2.1 j j' hjj').mono (hsub j) (hsub j')
  · exact hσ.2.2.mono (fun j => Finset.card_le_card (hsub j)) le_rfl
  · unfold prodDim dims
    refine Finset.sum_lt_sum (fun j _ => Nat.sub_le_sub_right (Finset.card_le_card (hsub j)) 1)
      ⟨i, Finset.mem_univ _, ?_⟩
    simp only [τ, Function.update_self]
    omega
  · by_cases hj : j = i
    · subst hj; simpa [τ] using mem_face_supp (hx j).1
    · simpa [τ, hj] using hx j

/-- **A cell `τ` with `dim τ ≤ dim σ` outside the orbit of `σ` has a factor `τⱼ` that contains
no `σᵢ`** (the combinatorial core of [Sk17, (4.1.2)]). -/
theorem exists_free_factor {K : Cx N} {dd : Fin r → ℕ} {σ τ : Fin r → Finset (Fin (N + 1))}
    (hσ : IsPiCell K dd σ) (hτ : IsPiCell K dd τ) (hdim : prodDim τ ≤ prodDim σ)
    (horb : ∀ π : Equiv.Perm (Fin r), τ ≠ tupAct π σ) : ∃ j, ∀ i, ¬ σ i ⊆ τ j := by
  classical
  by_contra hcon
  push Not at hcon
  choose p hp using hcon
  have hinj : Function.Injective p := by
    intro j j' hjj'
    by_contra hne
    obtain ⟨v, hv⟩ := hσ.nonempty (p j)
    exact Finset.disjoint_left.1 (hτ.2.1 j j' hne) (hp j hv) (hp j' (hjj' ▸ hv))
  set e : Equiv.Perm (Fin r) := Equiv.ofBijective p (Finite.injective_iff_bijective.1 hinj)
  have hcard : ∀ j, card (σ (p j)) ≤ card (τ j) := fun j => Finset.card_le_card (hp j)
  have hsum : ∑ j, dims σ (p j) = prodDim σ := by
    unfold prodDim
    exact Equiv.sum_comp e (dims σ)
  have hle : ∀ j, dims σ (p j) ≤ dims τ j := fun j => Nat.sub_le_sub_right (hcard j) 1
  have heq : ∀ j, dims σ (p j) = dims τ j := by
    have htot : ∑ j, dims σ (p j) = ∑ j, dims τ j := le_antisymm
      (Finset.sum_le_sum fun j _ => hle j) (hsum ▸ hdim)
    exact fun j => (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).1 htot j (Finset.mem_univ j)
  have hfeq : ∀ j, σ (p j) = τ j := by
    intro j
    refine Finset.eq_of_subset_of_card_le (hp j) ?_
    have h1 := heq j
    have h2 := Finset.card_pos.2 (hσ.nonempty (p j))
    have h3 := Finset.card_pos.2 (hτ.nonempty j)
    unfold dims at h1
    omega
  refine horb e.symm (funext fun j => ?_)
  simp [tupAct_apply, e, hfeq]

end TopComb.MW
