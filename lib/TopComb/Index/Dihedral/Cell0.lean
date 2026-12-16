module

public import TopComb.Index.Dihedral.Chart
public import TopComb.Index.Dihedral.Collar

@[expose] public section

/-!
# Parity on the cell `θ₀`

The collar identity (`collar_identity`) for the angle chart `chart₀` of `θ₀ = {0 < x₀ < y₀}`,
with walls `α = π/2` (`x₀ = 0`) and `α = π/4` (`x₀ = y₀`). Each wall slab splits into two pieces
exchanged by a symmetry of the join: the wall `x₀ = 0` by the sign of `x₁`, exchanged by the
antipodal map of the first factor, and the wall `x₀ = y₀` by the sign of `x₁ − y₁`, exchanged by
the swap of the factors. In the chart both symmetries are linear in `w` and fix `α`
(`chart₀_negW`, `chart₀_swapW`), so the two pieces have degrees `d` and `±d`
(`even_of_slab_pair`). Hence (`even_degree_cell₀`): if a homotopy `Φ` is equivariant for these
two symmetries and has no zeros on the separators `{x₀ = x₁ = 0}` and `{x₀ = y₀, x₁ = y₁}`
(besides the hypotheses of the collar identity), then `Φ 0 ∘ chart₀` has even degree on the cell.
No sign has to be computed: `d ± d` is even. With the relative collar identity
(`collar_identity_rel`) the same pairing gives `even_sub_degree_cell₀`: if `Φ 1` has no zeros on
the two walls, the degrees of `Φ 0 ∘ chart₀` and `Φ 1 ∘ chart₀` on the cell have the same parity.
-/

noncomputable section

open Set Real TauCeti

namespace TopComb.Dihedral

variable {n : ℕ}

/-- The open unit ball `|w| < 1` of `(ℝ^n)²`. -/
def ballW (n : ℕ) : Set (Fin 2 → Fin n → ℝ) := {w | sqn w < 1}

theorem isOpen_ballW : IsOpen (ballW n) := isOpen_lt continuous_sqn continuous_const

theorem sq_le_sqn (w : Fin 2 → Fin n → ℝ) (i : Fin 2) (j : Fin n) : w i j ^ 2 ≤ sqn w := by
  unfold sqn
  calc w i j ^ 2 ≤ ∑ j', w i j' ^ 2 :=
        Finset.single_le_sum (f := fun j' => w i j' ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', w i' j' ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j', w i' j' ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem isBounded_ballW : Bornology.IsBounded (ballW n) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → Fin n → ℝ)) (r := 1)).subset
    fun w hw => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have h := sq_le_sqn w i j
  have hw' : sqn w < 1 := hw
  rw [Real.norm_eq_abs]
  nlinarith [abs_nonneg (w i j), sq_abs (w i j)]

theorem closure_ballW_subset : closure (ballW n) ⊆ {w | sqn w ≤ 1} :=
  closure_minimal (fun w (hw : sqn w < 1) => (le_of_lt hw : sqn w ≤ 1))
    (isClosed_le continuous_sqn continuous_const)

theorem frontier_ballW_subset : frontier (ballW n) ⊆ {w | sqn w = 1} := by
  intro w hw
  have h1 : sqn w ≤ 1 := closure_ballW_subset (frontier_subset_closure hw)
  have h2 : w ∉ ballW n := by rw [isOpen_ballW.frontier_eq] at hw; exact hw.2
  exact le_antisymm h1 (not_lt.1 h2)

theorem cellDom₀_eq : cellDom₀ n = Ioo (π / 4) (π / 2) ×ˢ ballW n := by
  ext z; simp [cellDom₀, ballW, and_assoc]

/-- The antipodal map of the first factor on `w`: `(w₀, w₁) ↦ (−w₀, w₁)`. -/
def negW (n : ℕ) : (Fin 2 → Fin n → ℝ) ≃L[ℝ] (Fin 2 → Fin n → ℝ) :=
  (LinearEquiv.ofInvolutive
    ({ toFun := fun w => Function.update w 0 (-w 0)
       map_add' := fun v w => by
         ext i j; by_cases hi : i = 0 <;> simp [hi]; ring
       map_smul' := fun c w => by
         ext i j; by_cases hi : i = 0 <;> simp [hi] } :
      (Fin 2 → Fin n → ℝ) →ₗ[ℝ] (Fin 2 → Fin n → ℝ))
    fun w => by
      ext i j; by_cases hi : i = 0 <;> simp [hi]).toContinuousLinearEquiv

/-- The swap on `w`: `(w₀, w₁) ↦ (w₁, w₀)`. -/
def swapW (n : ℕ) : (Fin 2 → Fin n → ℝ) ≃L[ℝ] (Fin 2 → Fin n → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ (Fin n → ℝ) (Equiv.swap 0 1)).toContinuousLinearEquiv

theorem negW_apply (w : Fin 2 → Fin n → ℝ) : negW n w = Function.update w 0 (-w 0) := rfl

theorem swapW_apply (w : Fin 2 → Fin n → ℝ) : swapW n w = w ∘ Equiv.swap 0 1 := by
  ext i j; simp [swapW, LinearEquiv.funCongrLeft_apply]

theorem sqn_update_neg (w : Fin 2 → Fin n → ℝ) : sqn (Function.update w 0 (-w 0)) = sqn w := by
  simp [sqn, Fin.sum_univ_two, Function.update_apply]

theorem sqn_comp_swap (w : Fin 2 → Fin n → ℝ) : sqn (w ∘ Equiv.swap 0 1) = sqn w := by
  simp [sqn, Fin.sum_univ_two, add_comm]

theorem sqn_negW (w : Fin 2 → Fin n → ℝ) : sqn (negW n w) = sqn w := by
  rw [negW_apply, sqn_update_neg]

theorem sqn_swapW (w : Fin 2 → Fin n → ℝ) : sqn (swapW n w) = sqn w := by
  rw [swapW_apply, sqn_comp_swap]

theorem col_neg (a : ℝ) (v : Fin n → ℝ) : col (-a) (-v) = -col a v := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [col]
  · simp [col]

/-- On the wall `α = π/2`, the antipodal map of the first factor is `negW` in the chart. -/
theorem chart₀_negW (w : Fin 2 → Fin n → ℝ) :
    chart₀ (π / 2, negW n w) = Function.update (chart₀ (π / 2, w)) 0 (-chart₀ (π / 2, w) 0) := by
  ext i : 1
  fin_cases i
  · simp only [chart₀, rad, negW_apply, sqn_update_neg, cos_pi_div_two, mul_zero]
    simp [← col_neg]
  · simp [chart₀, rad, negW_apply, sqn_update_neg]

/-- On the wall `α = π/4`, the swap of the factors is `swapW` in the chart. -/
theorem chart₀_swapW (w : Fin 2 → Fin n → ℝ) :
    chart₀ (π / 4, swapW n w) = chart₀ (π / 4, w) ∘ Equiv.swap 0 1 := by
  ext i : 1
  fin_cases i
  · simp [chart₀, rad, swapW_apply, sqn_comp_swap, cos_pi_div_four, sin_pi_div_four]
  · simp [chart₀, rad, swapW_apply, sqn_comp_swap, cos_pi_div_four, sin_pi_div_four]

/-- **The wall slabs of `θ₀` have even degree.** Let `Φ` satisfy the hypotheses of the relative
collar identity for the chart `chart₀` of `θ₀`, be equivariant for the antipodal map of the first
factor and for the swap (through linear automorphisms `T₀`, `Tτ` of the target), and have no
zeros on the separators `{x₀ = x₁ = 0}` and `{x₀ = y₀, x₁ = y₁}` of the two walls for
`t ∈ [0, 1]`. Then both slab homotopies have even degree. -/
theorem even_slabs_cell₀ {Φ : ℝ → Amb n → Dom n} (j : Fin n)
    (h : CollarHypRel Φ chart₀ (π / 4) (π / 2) (ballW n)) (T₀ Tτ : Dom n ≃L[ℝ] Dom n)
    (heq₀ : ∀ t z, Φ t (Function.update z 0 (-z 0)) = T₀ (Φ t z))
    (heqτ : ∀ t z, Φ t (z ∘ Equiv.swap 0 1) = Tτ (Φ t z))
    (hsep₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ ballW n, w 0 j = 0 → Φ t (chart₀ (π / 2, w)) ≠ 0)
    (hsepτ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ ballW n, w 0 j = w 1 j →
      Φ t (chart₀ (π / 4, w)) ≠ 0) :
    Even (brouwerDegree (slabLo Φ chart₀ (π / 4)) (Ioo (π / 4 - 1) (π / 4) ×ˢ ballW n) 0) ∧
      Even (brouwerDegree (slabHi Φ chart₀ (π / 2)) (Ioo (π / 2) (π / 2 + 1) ×ˢ ballW n) 0) := by
  have hc0 : ∀ (i : Fin 2) (k : Fin n), Continuous fun w : Fin 2 → Fin n → ℝ => w i k :=
    fun i k => (continuous_apply k).comp (continuous_apply i)
  -- the wall `x₀ = 0`
  have hHi : Even (brouwerDegree (slabHi Φ chart₀ (π / 2)) (Ioo (π / 2) (π / 2 + 1) ×ˢ ballW n)
      0) := by
    let P : Set (Fin 2 → Fin n → ℝ) := {w | w ∈ ballW n ∧ 0 < w 0 j}
    have hP2 : negW n '' P = {w | w ∈ ballW n ∧ w 0 j < 0} := by
      ext w
      simp only [mem_image, mem_ofPred_eq, P]
      constructor
      · rintro ⟨v, ⟨hv, hv0⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · show sqn (negW n v) < 1; rw [sqn_negW]; exact hv
        · simp [negW_apply]; linarith
      · rintro ⟨hw, hw0⟩
        refine ⟨negW n w, ⟨?_, ?_⟩, ?_⟩
        · show sqn (negW n w) < 1; rw [sqn_negW]; exact hw
        · simp [negW_apply]; linarith
        · ext i k; by_cases hi : i = 0 <;> simp [negW_apply, hi]
    refine even_of_slab_pair (P := P) (negW n) T₀ ?_ fun u _ => ?_
    · rw [hP2]
      refine brouwerDegree_slab_split isOpen_ballW isBounded_ballW
        (isOpen_ballW.inter (isOpen_lt continuous_const (hc0 0 j)))
        (isOpen_ballW.inter (isOpen_lt (hc0 0 j) continuous_const))
        (fun w hw => hw.1) (fun w hw => hw.1) ?_ h.continuous_slabHi
        (fun u hu => slabHi_ne_zero_of_frontier h hu) fun u hu h1 h2 => ?_
      · exact Set.disjoint_left.2 fun w hw hw' => by linarith [hw.2, hw'.2]
      · have hz : u.2 0 j = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact h2 ⟨hu.2, hlt⟩
          · exact h1 ⟨hu.2, hlt⟩
        exact hsep₀ _ ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩ _ hu.2 hz
    · simp only [slabHi]
      rw [chart₀_negW, heq₀]
  -- the wall `x₀ = y₀`
  have hLo : Even (brouwerDegree (slabLo Φ chart₀ (π / 4)) (Ioo (π / 4 - 1) (π / 4) ×ˢ ballW n)
      0) := by
    let P : Set (Fin 2 → Fin n → ℝ) := {w | w ∈ ballW n ∧ w 1 j < w 0 j}
    have hP2 : swapW n '' P = {w | w ∈ ballW n ∧ w 0 j < w 1 j} := by
      ext w
      simp only [mem_image, mem_ofPred_eq, P]
      constructor
      · rintro ⟨v, ⟨hv, hv0⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · show sqn (swapW n v) < 1; rw [sqn_swapW]; exact hv
        · simpa [swapW_apply] using hv0
      · rintro ⟨hw, hw0⟩
        refine ⟨swapW n w, ⟨?_, ?_⟩, ?_⟩
        · show sqn (swapW n w) < 1; rw [sqn_swapW]; exact hw
        · simpa [swapW_apply] using hw0
        · ext i k; fin_cases i <;> simp [swapW_apply]
    refine even_of_slab_pair (P := P) (swapW n) Tτ ?_ fun u _ => ?_
    · rw [hP2]
      refine brouwerDegree_slab_split isOpen_ballW isBounded_ballW
        (isOpen_ballW.inter (isOpen_lt (hc0 1 j) (hc0 0 j)))
        (isOpen_ballW.inter (isOpen_lt (hc0 0 j) (hc0 1 j)))
        (fun w hw => hw.1) (fun w hw => hw.1) ?_ h.continuous_slabLo
        (fun u hu => slabLo_ne_zero_of_frontier h hu) fun u hu h1 h2 => ?_
      · exact Set.disjoint_left.2 fun w hw hw' => by linarith [hw.2, hw'.2]
      · have hz : u.2 0 j = u.2 1 j := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact h2 ⟨hu.2, hlt⟩
          · exact h1 ⟨hu.2, hlt⟩
        exact hsepτ _ ⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩ _ hu.2 hz
    · simp only [slabLo]
      rw [chart₀_swapW, heqτ]
  exact ⟨hLo, hHi⟩

/-- **Parity on `θ₀`.** Let `Φ` satisfy the hypotheses of the collar identity for the chart
`chart₀` of `θ₀`, be equivariant for the antipodal map of the first factor and for the swap
(through linear automorphisms `T₀`, `Tτ` of the target), and have no zeros on the separators
`{x₀ = x₁ = 0}` and `{x₀ = y₀, x₁ = y₁}` of the two walls for `t ∈ [0, 1]`. Then
`deg(Φ 0 ∘ chart₀, θ₀)` is even. -/
theorem even_degree_cell₀ {Φ : ℝ → Amb n → Dom n} (j : Fin n)
    (h : CollarHyp Φ chart₀ (π / 4) (π / 2) (ballW n)) (T₀ Tτ : Dom n ≃L[ℝ] Dom n)
    (heq₀ : ∀ t z, Φ t (Function.update z 0 (-z 0)) = T₀ (Φ t z))
    (heqτ : ∀ t z, Φ t (z ∘ Equiv.swap 0 1) = Tτ (Φ t z))
    (hsep₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ ballW n, w 0 j = 0 → Φ t (chart₀ (π / 2, w)) ≠ 0)
    (hsepτ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ ballW n, w 0 j = w 1 j →
      Φ t (chart₀ (π / 4, w)) ≠ 0) :
    Even (brouwerDegree (fun u => Φ 0 (chart₀ u)) (cellDom₀ n) 0) := by
  have hc := collar_identity h
  rw [← cellDom₀_eq] at hc
  obtain ⟨hLo, hHi⟩ := even_slabs_cell₀ j h.toRel T₀ Tτ heq₀ heqτ hsep₀ hsepτ
  have : brouwerDegree (fun u => Φ 0 (chart₀ u)) (cellDom₀ n) 0 =
      -(brouwerDegree (slabLo Φ chart₀ (π / 4)) (Ioo (π / 4 - 1) (π / 4) ×ˢ ballW n) 0 +
        brouwerDegree (slabHi Φ chart₀ (π / 2)) (Ioo (π / 2) (π / 2 + 1) ×ˢ ballW n) 0) := by
    linarith
  rw [this]
  exact (hLo.add hHi).neg

/-- **Relative parity on `θ₀`.** Under the hypotheses of `even_degree_cell₀`, with `Φ 1` asked
to have no zeros only on the two walls (`CollarHypRel`), `deg(Φ 0 ∘ chart₀, θ₀)` and
`deg(Φ 1 ∘ chart₀, θ₀)` have the same parity. -/
theorem even_sub_degree_cell₀ {Φ : ℝ → Amb n → Dom n} (j : Fin n)
    (h : CollarHypRel Φ chart₀ (π / 4) (π / 2) (ballW n)) (T₀ Tτ : Dom n ≃L[ℝ] Dom n)
    (heq₀ : ∀ t z, Φ t (Function.update z 0 (-z 0)) = T₀ (Φ t z))
    (heqτ : ∀ t z, Φ t (z ∘ Equiv.swap 0 1) = Tτ (Φ t z))
    (hsep₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ ballW n, w 0 j = 0 → Φ t (chart₀ (π / 2, w)) ≠ 0)
    (hsepτ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ ballW n, w 0 j = w 1 j →
      Φ t (chart₀ (π / 4, w)) ≠ 0) :
    Even (brouwerDegree (fun u => Φ 0 (chart₀ u)) (cellDom₀ n) 0 -
      brouwerDegree (fun u => Φ 1 (chart₀ u)) (cellDom₀ n) 0) := by
  have hc := collar_identity_rel h
  rw [← cellDom₀_eq] at hc
  obtain ⟨hLo, hHi⟩ := even_slabs_cell₀ j h T₀ Tτ heq₀ heqτ hsep₀ hsepτ
  have : brouwerDegree (fun u => Φ 0 (chart₀ u)) (cellDom₀ n) 0 -
      brouwerDegree (fun u => Φ 1 (chart₀ u)) (cellDom₀ n) 0 =
      -(brouwerDegree (slabLo Φ chart₀ (π / 4)) (Ioo (π / 4 - 1) (π / 4) ×ˢ ballW n) 0 +
        brouwerDegree (slabHi Φ chart₀ (π / 2)) (Ioo (π / 2) (π / 2 + 1) ×ˢ ballW n) 0) := by
    linarith
  rw [this]
  exact (hLo.add hHi).neg

end TopComb.Dihedral
