module

public import TopComb.MW.Global.Local

@[expose] public section

/-!
# The cell step of the globalization

The invariant of the induction ([Sk17, Thm 4.1]) for a set `S` of cells of `Π` and a map `f`
(`HInv`): `S` is `𝔖_r`-invariant and *dimension-initial*, and there is an equivariant homotopy `H`
on `E = ⋃_{τ ∈ S} τ^×` from the given `𝔖_r`-map `g` to `f^r`, with values in `(ℝ^d)^r − δ_r`. The
step (`HInv.step`) adds the orbit of a cell `σ` of minimal dimension not in `S`: it changes `f` near
`σ` (Ball Lemma, local disjunction, local realization, completion) and extends `H` over the orbit of
`σ^×` by transport. No equivariant homotopy extension theorem is needed.
-/

namespace TopComb.MW

open Set Metric TopComb
open Finset (card)

variable {r N d : ℕ}

/-- **The invariant of the induction.** -/
structure HInv (K : Cx N) (dd : Fin r → ℕ) (g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ)
    (S : Finset (Fin r → Finset (Fin (N + 1)))) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : Prop where
  cells : ∀ σ ∈ S, IsPiCell K dd σ
  equiv : ∀ σ ∈ S, ∀ π : Equiv.Perm (Fin r), tupAct π σ ∈ S
  initial : ∀ σ ∈ S, ∀ τ, IsPiCell K dd τ → τ ∉ S → prodDim σ ≤ prodDim τ
  cont : ContinuousOn f K.space
  hom : ∃ H : ℝ → (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
    IsHtpy H (cellUnion S) (Ydel r d) ∧ (∀ x ∈ cellUnion S, H 0 x = g x) ∧
    (∀ x ∈ cellUnion S, H 1 x = fr f x) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ (π : Equiv.Perm (Fin r)), ∀ x ∈ cellUnion S,
      H t (tupAct π x) = tupAct π (H t x)

section Lemmas

variable {K : Cx N} {dd : Fin r → ℕ}

theorem cellSet_subset_PiK {σ : Fin r → Finset (Fin (N + 1))} (hσ : IsPiCell K dd σ) :
    cellSet σ ⊆ PiK K dd := by
  intro x hx
  have hsupp : ∀ i, supp (x i) ⊆ σ i := fun i => (hx i).2
  refine ⟨⟨fun i => (hx i).1, fun i j hij => (hσ.2.1 i j hij).mono (hsupp i) (hsupp j), ?_⟩,
    fun i => K.down_closed _ (hσ.1 i) _ (hsupp i) (supp_nonempty_of_mem_Simplex (hx i).1)⟩
  exact hσ.2.2.mono (fun i => Finset.card_le_card (hsupp i)) le_rfl

theorem cellSet_subset_space {σ : Fin r → Finset (Fin (N + 1))} (hσ : IsPiCell K dd σ)
    {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ cellSet σ) (i : Fin r) : x i ∈ K.space :=
  K.face_subset_space (hσ.1 i) (hx i)

theorem tupAct_mem_cellUnion {S : Finset (Fin r → Finset (Fin (N + 1)))}
    (hS : ∀ σ ∈ S, ∀ π : Equiv.Perm (Fin r), tupAct π σ ∈ S) (π : Equiv.Perm (Fin r))
    {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ cellUnion S) : tupAct π x ∈ cellUnion S := by
  obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion₂.2 ⟨_, hS σ hσ π, (tupAct_mem_cellSet_iff π).2 hxσ⟩

variable {S : Finset (Fin r → Finset (Fin (N + 1)))} {σ : Fin r → Finset (Fin (N + 1))}

/-- The boundary of a minimal cell outside `S` lies in `E`. -/
theorem mem_cellUnion_of_bd (hσ : IsPiCell K dd σ)
    (hmin : ∀ τ, IsPiCell K dd τ → τ ∉ S → prodDim σ ≤ prodDim τ) {x : Fin r → Fin (N + 1) → ℝ}
    (hx : x ∈ cellSet σ) (hbd : ∃ i, x i ∉ openFace (σ i)) : x ∈ cellUnion S := by
  obtain ⟨i, hi⟩ := hbd
  obtain ⟨τ, hτ, hlt, hxτ⟩ := exists_face_of_not_open hσ hx hi
  by_cases hτS : τ ∈ S
  · exact mem_iUnion₂.2 ⟨τ, hτS, hxτ⟩
  · exact absurd (hmin τ hτ hτS) (not_le.2 hlt)

/-- A point of `σ^× ∩ E` lies on `∂σ^×`. -/
theorem bd_of_mem_cellUnion
    (hinit : ∀ τ ∈ S, ∀ ν, IsPiCell K dd ν → ν ∉ S → prodDim τ ≤ prodDim ν)
    (hσ : IsPiCell K dd σ) (hσS : σ ∉ S) {x : Fin r → Fin (N + 1) → ℝ}
    (hE : x ∈ cellUnion S) : ∃ i, x i ∉ openFace (σ i) := by
  by_contra hall
  push Not at hall
  obtain ⟨τ, hτS, hxτ⟩ := mem_iUnion₂.1 hE
  have hsub : ∀ i, σ i ⊆ τ i := fun i => subset_of_mem_face_openFace (hxτ i) (hall i)
  have hle : prodDim τ ≤ prodDim σ := hinit τ hτS σ hσ hσS
  have hle' : ∀ i, dims σ i ≤ dims τ i := fun i => Nat.sub_le_sub_right (Finset.card_le_card (hsub i)) 1
  have heq : ∀ i, dims σ i = dims τ i := by
    have htot : ∑ i, dims σ i = ∑ i, dims τ i := le_antisymm
      (Finset.sum_le_sum fun i _ => hle' i) hle
    exact fun i => (Finset.sum_eq_sum_iff_of_le fun i _ => hle' i).1 htot i (Finset.mem_univ i)
  have hστ : σ = τ := funext fun i => by
    refine Finset.eq_of_subset_of_card_le (hsub i) ?_
    have h1 := heq i
    have h2 := Finset.card_pos.2 (hσ.nonempty i)
    unfold dims at h1
    omega
  exact hσS (hστ ▸ hτS)

/-- `S(W_r^{⊕d}) ⊆ (ℝ^d)^r − δ_r`. -/
theorem SW_subset_Ydel (hr : 1 ≤ r) : SW r d ⊆ Ydel r d := by
  intro y ⟨hW, hn⟩
  by_contra h
  simp only [Ydel, Set.mem_ofPred_eq, not_exists, not_not] at h
  have h0 : y = 0 := by
    have hsum : ∑ i, y i = 0 := hW
    have this : ∀ i, y i = y ⟨0, by omega⟩ := fun i => h i _
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    funext i j
    have hj := congrFun hsum j
    simp only [Finset.sum_apply, this, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Pi.zero_apply] at hj
    rw [this i]; exact (mul_eq_zero.1 hj).resolve_left hr'
  subst h0; simp at hn

end Lemmas

end TopComb.MW
