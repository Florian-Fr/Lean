module

public import TopComb.TopObstruction.Hopf
public import TopComb.Obstruction.Homotopy
public import TopComb.DiffCochain.Margin
public import TopComb.Basic.Rep

@[expose] public section

/-!
# Equivariant maps from vanishing intersection cocycles

Let `Π = Π_r^{d₁,…,d_r}(K)` with `∑ dᵢ = (r - 1) d`, so that `Π` has dimension at most `(r - 1) d`,
the dimension of the representation `W_r^{⊕d}`.

* `exists_ne_zero_of_brouwerDegree_eq_zero`: an equivariant map `Φ : Π → ℝ^{(r-1)d}` without zeros
  on the cells of dimension less than `(r - 1) d` whose Brouwer degree at `0` vanishes on every top
  cell can be changed in the interiors of the top cells to an equivariant map without zeros. On one
  cell in each orbit the map is extended from the boundary by Hopf's theorem
  (`exists_extension_of_brouwerDegree_eq_zero`), and the extension is transported to the other
  cells of the orbit; the action on the cells is free.
* `exists_srMap_of_phi_eq_zero`: if the cocycle `φ_f` of a map `f` in general position is `0`, there
  is an `𝔖_r`-map `Π → S(W_r^{⊕d})`. The numbers `φ_f(σ)` are the degrees of the target map of `f`
  (`brouwerDegree_eq_interNum`).

The case that `φ_f` is the coboundary of an equivariant cochain is `exists_srMap_of_isEqCoboundary`
(`VanKampen/GeneralPosition.lean`).
-/

noncomputable section

open Finset Topology TauCeti

namespace TopComb.VanKampen

open Obstruction DiffCochain TopObstruction

variable {N m d : ℕ} {K : Cx N} {dd : Fin (m + 1) → ℕ}

/-! ### The chart of a cell -/

section Chart

variable {n : ℕ} {μ : Fin (m + 1) → Finset (Fin (N + 1))} (hE : #(edgeSet μ) = n)

theorem chart_convexCombination {a b : ℝ} (hab : a + b = 1) (s t : Fin n → ℝ) (i : Fin (m + 1))
    (w : Fin (N + 1)) :
    chart μ hE (a • s + b • t) i w = a * chart μ hE s i w + b * chart μ hE t i w := by
  have h : disp μ hE (a • s + b • t) i = a • disp μ hE s i + b • disp μ hE t i := by
    simp only [disp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, sum_add_distrib, mul_smul,
      smul_sum]
  simp only [chart, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -hab * vertVec (minV (μ i) : ℕ) w

theorem convex_cellDom (hmin : ∀ i, minV (μ i) ∈ μ i) : Convex ℝ (cellDom μ hE) := by
  intro s hs t ht a b ha hb hab
  rw [mem_cellDom_iff μ hE hmin] at hs ht ⊢
  intro i w hw
  rw [chart_convexCombination hE hab]
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    simpa [hab] using ht i w hw
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (hs i w hw)) (mul_nonneg hb (ht i w hw).le)

theorem cpt_mem_cellDom (hmin : ∀ i, minV (μ i) ∈ μ i) : cpt μ hE ∈ cellDom μ hE := by
  rw [mem_cellDom_iff_rho_lt hE hmin]
  have h := rho_homog hE hmin (cpt μ hE) le_rfl
  simp only [sub_self, smul_zero, add_zero, zero_mul] at h
  rw [h]
  exact one_pos

/-- The coordinates of a point of the closed cell lie in the closure of the chart domain. -/
theorem unchart_mem_closure_cellDom (hmin : ∀ i, minV (μ i) ∈ μ i)
    {y : Fin (m + 1) → Fin (N + 1) → ℝ} (hy : ∀ i, y i ∈ face (μ i)) :
    unchart μ hE y ∈ closure (cellDom μ hE) := by
  have hc := cpt_mem_cellDom hE hmin
  refine closure_mono ?_ (segment_subset_closure_openSegment (𝕜 := ℝ)
    (right_mem_segment ℝ (cpt μ hE) (unchart μ hE y)))
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  rw [mem_cellDom_iff μ hE hmin] at hc ⊢
  intro i w hw
  rw [chart_convexCombination hE hab, chart_unchart μ hE hmin hy]
  exact add_pos_of_pos_of_nonneg (mul_pos ha (hc i w hw)) (mul_nonneg hb.le ((hy i).1.1 w))

theorem continuous_unchart : Continuous (unchart μ hE) :=
  continuous_pi fun _ => (continuous_apply _).comp (continuous_apply _)

end Chart

/-! ### Representatives of the orbits of cells -/

section Orbits

variable {r : ℕ}

/-- The orbit relation of the permutation action on tuples of vertex sets. -/
def cellSetoid (r N : ℕ) : Setoid (Fin r → Finset (Fin (N + 1))) where
  r μ ν := ∃ π : Equiv.Perm (Fin r), tupAct π μ = ν
  iseqv :=
    { refl := fun _ => ⟨1, rfl⟩
      symm := by
        rintro μ _ ⟨π, rfl⟩
        exact ⟨π⁻¹, funext fun i => congrArg μ (π.symm_apply_apply i)⟩
      trans := by
        rintro μ _ _ ⟨π, rfl⟩ ⟨ρ, rfl⟩
        exact ⟨ρ * π, rfl⟩ }

/-- A representative of the orbit of a cell. -/
def cellRep (μ : Fin r → Finset (Fin (N + 1))) : Fin r → Finset (Fin (N + 1)) :=
  (Quotient.mk (cellSetoid r N) μ).out

theorem exists_tupAct_cellRep (μ : Fin r → Finset (Fin (N + 1))) :
    ∃ π : Equiv.Perm (Fin r), tupAct π (cellRep μ) = μ :=
  Quotient.exact (s := cellSetoid r N) (Quotient.out_eq _)

/-- The permutation that moves the representative of the orbit of `μ` to `μ`. -/
def cellPerm (μ : Fin r → Finset (Fin (N + 1))) : Equiv.Perm (Fin r) :=
  (exists_tupAct_cellRep μ).choose

theorem tupAct_cellPerm (μ : Fin r → Finset (Fin (N + 1))) :
    tupAct (cellPerm μ) (cellRep μ) = μ :=
  (exists_tupAct_cellRep μ).choose_spec

theorem cellRep_tupAct (π : Equiv.Perm (Fin r)) (μ : Fin r → Finset (Fin (N + 1))) :
    cellRep (tupAct π μ) = cellRep μ :=
  congrArg Quotient.out (Quotient.sound (s := cellSetoid r N)
    ((cellSetoid r N).symm ⟨π, rfl⟩ : (cellSetoid r N).r (tupAct π μ) μ))

theorem isPiCell_cellRep {K : Cx N} {dd : Fin r → ℕ} {μ : Fin r → Finset (Fin (N + 1))}
    (hμ : IsPiCell K dd μ) : IsPiCell K dd (cellRep μ) :=
  (isPiCell_tupAct_iff (cellPerm μ)).1 ((tupAct_cellPerm μ).symm ▸ hμ)

theorem cellPerm_tupAct {K : Cx N} {dd : Fin r → ℕ} {μ : Fin r → Finset (Fin (N + 1))}
    (hμ : IsPiCell K dd μ) (π : Equiv.Perm (Fin r)) :
    cellPerm (tupAct π μ) = π * cellPerm μ := by
  refine (tupAct_eq_tupAct_iff (isPiCell_cellRep hμ)).1 ?_
  have h := tupAct_cellPerm (tupAct π μ)
  rw [cellRep_tupAct] at h
  exact h.trans (congrArg (tupAct π) (tupAct_cellPerm μ)).symm

end Orbits

theorem actE_injective (π : Equiv.Perm (Fin (m + 1))) :
    Function.Injective (actE (m := m) (d := d) π) := by
  have h : (actE (m := m) (d := d) π⁻¹).comp (actE π) = LinearMap.id := by
    rw [← actE_mul, inv_mul_cancel, actE_one]
  exact Function.LeftInverse.injective (g := actE π⁻¹) fun z => LinearMap.congr_fun h z

theorem supp_tupAct (π : Equiv.Perm (Fin (m + 1))) (y : Fin (m + 1) → Fin (N + 1) → ℝ) :
    (fun i => supp (tupAct π y i)) = tupAct π fun i => supp (y i) :=
  rfl

/-! ### The extension -/

/-- **Equivariant extension over the top cells.** Let `Π = Π_{m+1}^{dd}(K)` have dimension at most
`md`, `md ≥ 2`, and let `Φ : Π → ℝ^{md}` be equivariant without zeros on the cells of dimension less
than `md`. If the Brouwer degree of `Φ` at `0` is `0` on every top cell, then there is an
equivariant map `Ψ : Π → ℝ^{md}` without zeros that agrees with `Φ` on the cells of dimension less
than `md`. -/
theorem exists_ne_zero_of_brouwerDegree_eq_zero (hmd : 2 ≤ m * d)
    (hdim : ∀ ν, IsPiCell K dd ν → prodDim ν ≤ m * d)
    {Φ : (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ} (hc : ContinuousOn Φ (PiK K dd))
    (he : ∀ π, ∀ y ∈ PiK K dd, Φ (tupAct π y) = actE π (Φ y))
    (h0 : ∀ y ∈ PiK K dd, prodDim (fun i => supp (y i)) < m * d → Φ y ≠ 0)
    (hdeg : ∀ μ, IsCell K dd (m * d) μ → ∀ hE : #(edgeSet μ) = m * d,
      brouwerDegree (fun s => Φ (chart μ hE s)) (cellDom μ hE) 0 = 0) :
    ∃ Ψ : (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ, ContinuousOn Ψ (PiK K dd) ∧
      (∀ y ∈ PiK K dd, Ψ y ≠ 0) ∧ (∀ π, ∀ y ∈ PiK K dd, Ψ (tupAct π y) = actE π (Ψ y)) ∧
      ∀ y ∈ PiK K dd, prodDim (fun i => supp (y i)) < m * d → Ψ y = Φ y := by
  classical
  have hEμ : ∀ {μ}, IsCell K dd (m * d) μ → #(edgeSet μ) = m * d :=
    fun {μ} hμ => (card_edgeSet μ).trans hμ.2
  have hminμ : ∀ {μ}, IsCell K dd (m * d) μ → ∀ i, minV (μ i) ∈ μ i :=
    fun {μ} hμ i => minV_mem_of_nonempty (hμ.1.nonempty i)
  -- the extension over one closed cell
  have hext : ∀ μ, IsCell K dd (m * d) μ → ∃ g : (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ,
      ContinuousOn g (cellSet μ) ∧ (∀ y ∈ cellSet μ, g y ≠ 0) ∧
        ∀ y ∈ cellSet μ, prodDim (fun i => supp (y i)) < m * d → g y = Φ y := by
    intro μ hμ
    have hE := hEμ hμ
    have hmin := hminμ hμ
    have hΩ := isOpen_cellDom μ hE hmin
    have hcl : ∀ s ∈ closure (cellDom μ hE), chart μ hE s ∈ PiK K dd := fun s hs =>
      mem_PiK_of_face hμ.1 (closure_cellDom_subset μ hE hmin hs)
    obtain ⟨g, hgc, hg0, hgf⟩ := exists_extension_of_brouwerDegree_eq_zero
      (E := Fin (m * d) → ℝ) (by simpa using hmd) hΩ (convex_cellDom hE hmin)
      ⟨_, cpt_mem_cellDom hE hmin⟩ (isBounded_cellDom μ hE)
      (f := fun s => Φ (chart μ hE s))
      (hc.comp (continuous_chart' μ hE).continuousOn hcl)
      (fun s hs => h0 _ (hcl s (frontier_subset_closure hs))
        (frontier_cellDom_mem hμ.1.nonempty hE hs).2)
      (hdeg μ hμ hE)
    refine ⟨fun y => g (unchart μ hE y), ?_, fun y hy => ?_, fun y hy hlow => ?_⟩
    · exact hgc.comp (continuous_unchart hE).continuousOn fun y hy =>
        unchart_mem_closure_cellDom hE hmin (mem_cellSet.1 hy)
    · exact hg0 _ (unchart_mem_closure_cellDom hE hmin (mem_cellSet.1 hy))
    · have hcu := chart_unchart μ hE hmin (mem_cellSet.1 hy)
      have hfr : unchart μ hE y ∈ frontier (cellDom μ hE) := by
        rw [hΩ.frontier_eq]
        refine ⟨unchart_mem_closure_cellDom hE hmin (mem_cellSet.1 hy), fun h => ?_⟩
        have hs : (fun i => supp (y i)) = μ := funext fun i => by
          have := (h i).2
          rwa [hcu] at this
        rw [hs, hμ.2] at hlow
        exact lt_irrefl _ hlow
      change g (unchart μ hE y) = Φ y
      rw [hgf _ hfr, hcu]
  choose! g hgc hg0 hgf using hext
  have hrep : ∀ {μ}, IsCell K dd (m * d) μ → IsCell K dd (m * d) (cellRep μ) := fun {μ} hμ =>
    (isCell_tupAct_iff (cellPerm μ)).1 ((tupAct_cellPerm μ).symm ▸ hμ)
  have hmove : ∀ {μ} {y : Fin (m + 1) → Fin (N + 1) → ℝ}, y ∈ cellSet μ →
      tupAct (cellPerm μ)⁻¹ y ∈ cellSet (cellRep μ) := by
    intro μ y hy
    refine mem_cellSet.2 fun i => ?_
    have h := mem_cellSet.1 hy (cellPerm μ i)
    have hμ := congrFun (tupAct_cellPerm μ) (cellPerm μ i)
    simp only [tupAct, Equiv.symm_apply_apply] at hμ
    rw [← hμ] at h
    exact h
  -- the map on the closed top cell `μ`
  let F : (Fin (m + 1) → Finset (Fin (N + 1))) → (Fin (m + 1) → Fin (N + 1) → ℝ) →
      Fin (m * d) → ℝ :=
    fun μ y => actE (cellPerm μ) (g (cellRep μ) (tupAct (cellPerm μ)⁻¹ y))
  have hinv : ∀ (π : Equiv.Perm (Fin (m + 1))) (y : Fin (m + 1) → Fin (N + 1) → ℝ),
      tupAct π (tupAct π⁻¹ y) = y := fun π y => by
    rw [tupAct_tupAct, mul_inv_cancel]
    rfl
  have hFc : ∀ μ, IsCell K dd (m * d) μ → ContinuousOn (F μ) (cellSet μ) := fun μ hμ =>
    (LinearMap.continuous_of_finiteDimensional _).comp_continuousOn
      ((hgc _ (hrep hμ)).comp (continuous_pi fun i => continuous_apply _).continuousOn
        fun y hy => hmove hy)
  have hF0 : ∀ μ, IsCell K dd (m * d) μ → ∀ y ∈ cellSet μ, F μ y ≠ 0 := fun μ hμ y hy h =>
    hg0 _ (hrep hμ) _ (hmove hy) (actE_injective (cellPerm μ) (h.trans (map_zero _).symm))
  have hFΦ : ∀ μ, IsCell K dd (m * d) μ → ∀ y ∈ cellSet μ,
      prodDim (fun i => supp (y i)) < m * d → F μ y = Φ y := by
    intro μ hμ y hy hlow
    have hy' := hmove hy
    change actE _ (g _ _) = _
    rw [hgf _ (hrep hμ) _ hy' (by rw [supp_tupAct, prodDim_tupAct]; exact hlow),
      ← he _ _ (mem_PiK_of_face (hrep hμ).1 (mem_cellSet.1 hy')), hinv]
  -- the glued map
  let Ψ : (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ := fun y =>
    if prodDim (fun i => supp (y i)) = m * d then F (fun i => supp (y i)) y else Φ y
  have hself : ∀ y ∈ PiK K dd, y ∈ cellSet (fun i => supp (y i)) := fun y hy =>
    mem_cellSet.2 fun i => mem_face_supp (hy.1.1 i)
  have hΨlow : ∀ y, prodDim (fun i => supp (y i)) < m * d → Ψ y = Φ y := fun y hy =>
    ite_eq_right hy.ne
  have hΨtop : ∀ μ, IsCell K dd (m * d) μ → ∀ y ∈ cellSet μ, Ψ y = F μ y := by
    intro μ hμ y hy
    have hyP := mem_PiK_of_face hμ.1 (mem_cellSet.1 hy)
    rcases (hdim _ (isPiCell_supp_of_mem_PiK hyP)).lt_or_eq with hlt | heq
    · rw [hΨlow y hlt, hFΦ μ hμ y hy hlt]
    · have hs : (fun i => supp (y i)) = μ := by
        by_contra hne
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
        have hsub : ∀ j, supp (y j) ⊆ μ j := fun j => (mem_cellSet.1 hy j).2
        have hpos : ∀ j, 0 < #(supp (y j)) := fun j =>
          card_pos.2 (supp_nonempty_of_mem_Simplex (hyP.1.1 j))
        have hlt : prodDim (fun i => supp (y i)) < prodDim μ := by
          refine sum_lt_sum (fun j _ => Nat.sub_le_sub_right (card_le_card (hsub j)) 1)
            ⟨i, mem_univ i, ?_⟩
          have h1 : #(supp (y i)) < #(μ i) :=
            card_lt_card (ssubset_of_subset_of_ne (hsub i) hi)
          have h2 := hpos i
          change #(supp (y i)) - 1 < #(μ i) - 1
          omega
        rw [heq, hμ.2] at hlt
        exact lt_irrefl _ hlt
      change (if _ then _ else _) = _
      rw [ite_eq_left heq, hs]
  refine ⟨Ψ, ?_, fun y hy => ?_, fun π y hy => ?_, fun y _ hlow => hΨlow y hlow⟩
  · -- continuity on the finitely many closed cells
    have hcov : PiK K dd ⊆ ⋃ ν : {ν : Fin (m + 1) → Finset (Fin (N + 1)) // IsPiCell K dd ν},
        cellSet ν.1 := fun y hy =>
      Set.mem_iUnion.2 ⟨⟨_, isPiCell_supp_of_mem_PiK hy⟩, hself y hy⟩
    refine ContinuousOn.mono ?_ hcov
    refine (locallyFinite_of_finite _).continuousOn_iUnion
      (fun ν => (isCompact_cellSet ν.1).isClosed) fun ν => ?_
    have hsub : cellSet ν.1 ⊆ PiK K dd := fun y hy => mem_PiK_of_face ν.2 (mem_cellSet.1 hy)
    rcases (hdim ν.1 ν.2).lt_or_eq with hlt | heq
    · refine (hc.mono hsub).congr fun y hy => hΨlow y (lt_of_le_of_lt ?_ hlt)
      exact sum_le_sum fun j _ =>
        Nat.sub_le_sub_right (card_le_card (mem_cellSet.1 hy j).2) 1
    · exact (hFc ν.1 ⟨ν.2, heq⟩).congr fun y hy => hΨtop ν.1 ⟨ν.2, heq⟩ y hy
  · rcases (hdim _ (isPiCell_supp_of_mem_PiK hy)).lt_or_eq with hlt | heq
    · rw [hΨlow y hlt]
      exact h0 y hy hlt
    · have hμ : IsCell K dd (m * d) fun i => supp (y i) := ⟨isPiCell_supp_of_mem_PiK hy, heq⟩
      rw [hΨtop _ hμ y (hself y hy)]
      exact hF0 _ hμ y (hself y hy)
  · have hcell := isPiCell_supp_of_mem_PiK hy
    have hdimπ : prodDim (fun i => supp (tupAct π y i)) = prodDim fun i => supp (y i) := by
      rw [supp_tupAct, prodDim_tupAct]
    rcases (hdim _ hcell).lt_or_eq with hlt | heq
    · rw [hΨlow y hlt, hΨlow _ (hdimπ ▸ hlt), he π y hy]
    · have hμ : IsCell K dd (m * d) fun i => supp (y i) := ⟨hcell, heq⟩
      rw [hΨtop _ hμ y (hself y hy),
        hΨtop _ ((isCell_tupAct_iff π).2 hμ) (tupAct π y) (hself _ (tupAct_mem_PiK π hy))]
      change actE _ (g _ _) = actE π (actE _ (g _ _))
      rw [cellPerm_tupAct hcell, cellRep_tupAct, actE_mul, LinearMap.comp_apply, tupAct_tupAct]
      congr 4
      group

/-! ### Maps to the representation sphere -/

/-- An equivariant map to `ℝ^{md}` without zeros gives an `𝔖_{m+1}`-map to `S(W_{m+1}^{⊕d})`. -/
theorem exists_srMap_of_ne_zero {Z : Set (Fin (m + 1) → Fin (N + 1) → ℝ)}
    {Ψ : (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ} (hc : ContinuousOn Ψ Z)
    (h0 : ∀ y ∈ Z, Ψ y ≠ 0) (he : ∀ π, ∀ y ∈ Z, Ψ (tupAct π y) = actE π (Ψ y)) :
    ∃ g, IsSrMap tupAct tupAct Z (SW (m + 1) d) g := by
  refine exists_srMap_SW_iff.2 ⟨fun y => pr (secL m d (Ψ y)), ?_, fun y hy => ⟨pr_mem_W _, ?_⟩,
    fun π y hy => ?_⟩
  · exact continuous_pr.comp_continuousOn
      ((LinearMap.continuous_of_finiteDimensional _).comp_continuousOn hc)
  · intro h
    have h' := pr_eq_zero_iff.1 h
    refine h0 y hy ?_
    rw [← tgtL_secL (Ψ y)]
    exact (tgtL_eq_zero_iff _).2 fun i => h' i _
  · change pr (secL m d (Ψ (tupAct π y))) = tupAct π (pr (secL m d (Ψ y)))
    rw [he π y hy, actE_apply, secL_tgtL, ← pr_tupAct, pr_add]
    have h : pr (fun _ : Fin (m + 1) => -tupAct π (secL m d (Ψ y)) (Fin.last m)) = 0 :=
      pr_eq_zero_iff.2 fun _ _ => rfl
    rw [h, add_zero]

/-- If all the intersection numbers `φ_f(σ)` of a map `f` in general position vanish, there is an
`𝔖_r`-map `Π_r^{d₁,…,d_r}(K) → S(W_r^{⊕d})`; here `∑ dᵢ = (r - 1) d ≥ 2`. -/
theorem exists_srMap_of_phi_eq_zero {r : ℕ} {dd : Fin r → ℕ} (hrd : 2 ≤ (r - 1) * d)
    (hsum : ∑ i, dd i = (r - 1) * d) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsGP K dd f)
    (h : phi K dd f = 0) : ∃ g, IsSrMap tupAct tupAct (PiK K dd) (SW r d) g := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by
    have : r - 1 ≠ 0 := fun h => by simp [h] at hrd
    omega⟩
  rw [Nat.add_sub_cancel] at hrd hsum
  have hdim : ∀ ν, IsPiCell K dd ν → prodDim ν ≤ m * d := by
    rintro ν ⟨-, -, π, hπ⟩
    rw [← hsum, ← Equiv.sum_comp π dd]
    exact sum_le_sum fun i _ => Nat.sub_le_iff_le_add.2 (hπ i)
  obtain ⟨Ψ, hc, h0, he, -⟩ := exists_ne_zero_of_brouwerDegree_eq_zero (Φ := tgt f) hrd hdim
    (continuousOn_tgt hf.2.1) (fun π y _ => tgt_tupAct f π y)
    (fun y hy hlow => tgt_ne_zero_of_mem_lowPart hf (mem_lowPart hy hlow))
    (fun μ hμ hE => by
      rw [brouwerDegree_eq_interNum hf hμ hE]
      have h' := congrFun h μ
      have hμ' : IsCell K dd ((m + 1 - 1) * d) μ := by rwa [Nat.add_sub_cancel]
      simpa only [phi, hμ', ↓reduceIte, Pi.zero_apply] using h')
  exact exists_srMap_of_ne_zero hc h0 he

end TopComb.VanKampen

end
