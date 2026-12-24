module

public import TopComb.AlexanderSpanier.Cohomology
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Homotopy invariance of Alexander–Spanier cohomology

Homotopic maps `X → Y` induce the same map `H̄ⁿ(Y; M) → H̄ⁿ(X; M)`, for arbitrary topological spaces
`X` and `Y` (`AlexanderSpanier.map_eq_of_homotopic`; E. H. Spanier, *Algebraic Topology*, Section
6.5). Homotopy equivalences induce isomorphisms (`AlexanderSpanier.bijective_map`).

**Proof.** Let `ψ` be a cocycle on `X × [0, 1]`. For the grid `0, 2^{-l}, …, 1` let `P_l ψ` be the
sum of the prism operators over the intervals of the grid. If `δψ` vanishes on all tuples with
points of `F × J`, `F` finite, `J` an interval of the grid, then `δ P_l ψ = h₁^*ψ - h₀^*ψ` on `F`.
Such an `l` exists for every `F` in a small neighbourhood of a point `x`, but it depends on `x`,
and without paracompactness the dependence cannot be made continuous. The functions `P_{l+1} ψ` and
`P_l ψ` differ on `F` by the coboundary of an explicit function `S_l ψ`. Therefore the functions
`R_l = P_l ψ + δ (S_0 ψ + ⋯ + S_{l-1} ψ)` have on every small tuple a value that does not depend on
the large number `l`; this value defines a function `u` with `δu = h₁^*ψ - h₀^*ψ` near the
diagonal.
-/

@[expose] public section

open Topology Filter Set
open scoped unitInterval

namespace TopComb.AlexanderSpanier

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {M : Type*} [AddCommGroup M]

section Grid

/-- The inclusion `x ↦ (x, t)` of `X` into `X × ℝ`. -/
def level (t : ℝ) (x : X) : X × ℝ := (x, t)

/-- The point `j / 2^l` of the grid. -/
noncomputable def grid (l j : ℕ) : ℝ := j / 2 ^ l

theorem grid_two_mul (l j : ℕ) : grid (l + 1) (2 * j) = grid l j := by
  unfold grid
  push_cast
  rw [pow_succ', mul_div_mul_left _ _ two_ne_zero]

theorem grid_le_grid (l : ℕ) {i j : ℕ} (h : i ≤ j) : grid l i ≤ grid l j :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 h) (by positivity)

/-- `P_l ψ`: the sum of the prism operators over the intervals of the grid. -/
noncomputable def gridPrism (l : ℕ) {n : ℕ} (ψ : (Fin (n + 1) → X × ℝ) → M) : (Fin n → X) → M :=
  ∑ j ∈ Finset.range (2 ^ l), prism (level (grid l j)) (level (grid l (j + 1))) ψ

/-- The sum over the intervals of the grid of the operators for the two end points and the
midpoint of the interval. -/
noncomputable def gridTriangle (l : ℕ) {n : ℕ} (ψ : (Fin (n + 2) → X × ℝ) → M) :
    (Fin n → X) → M :=
  ∑ j ∈ Finset.range (2 ^ l), triangle (level (grid l j)) (level (grid (l + 1) (2 * j + 1)))
    (level (grid l (j + 1))) ψ

/-- `ψ` vanishes on all tuples of points of `F × J`, for every interval `J` of the grid. -/
def VanishesOn (F : Set X) (l : ℕ) {n : ℕ} (ψ : (Fin n → X × ℝ) → M) : Prop :=
  ∀ j < 2 ^ l, ∀ w : Fin n → X × ℝ,
    (∀ i, w i ∈ F ×ˢ Icc (grid l j) (grid l (j + 1))) → ψ w = 0

omit [TopologicalSpace X] in
theorem VanishesOn.mono {F F' : Set X} {l : ℕ} {n : ℕ} {ψ : (Fin n → X × ℝ) → M}
    (h : VanishesOn F l ψ) (hF : F' ⊆ F) : VanishesOn F' l ψ :=
  fun j hj w hw => h j hj w fun i => ⟨hF (hw i).1, (hw i).2⟩

omit [TopologicalSpace X] in
theorem VanishesOn.succ {F : Set X} {l : ℕ} {n : ℕ} {ψ : (Fin n → X × ℝ) → M}
    (h : VanishesOn F l ψ) : VanishesOn F (l + 1) ψ := by
  intro j hj w hw
  have hj' : j / 2 < 2 ^ l := by rw [pow_succ] at hj; omega
  refine h (j / 2) hj' w fun i => ⟨(hw i).1, ?_, ?_⟩
  · refine le_trans ?_ (hw i).2.1
    rw [← grid_two_mul]
    exact grid_le_grid _ (by omega)
  · refine (hw i).2.2.trans ?_
    rw [← grid_two_mul l (j / 2 + 1)]
    exact grid_le_grid _ (by omega)

omit [TopologicalSpace X] in
theorem VanishesOn.of_le {F : Set X} {l m : ℕ} (hlm : l ≤ m) {n : ℕ} {ψ : (Fin n → X × ℝ) → M}
    (h : VanishesOn F l ψ) : VanishesOn F m ψ := by
  induction m, hlm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih.succ

variable {n : ℕ}

omit [TopologicalSpace X] in
theorem gridPrism_eq_zero {l : ℕ} {ψ : (Fin (n + 1) → X × ℝ) → M} {F : Set X}
    (h : VanishesOn F l ψ) {v : Fin n → X} (hv : ∀ i, v i ∈ F) : gridPrism l ψ v = 0 := by
  rw [gridPrism, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hle := grid_le_grid l (Nat.le_succ j)
  exact prism_eq_zero _ _ (h j (Finset.mem_range.1 hj)) (fun i => ⟨hv i, le_rfl, hle⟩)
    fun i => ⟨hv i, hle, le_rfl⟩

omit [TopologicalSpace X] in
theorem gridTriangle_eq_zero {l : ℕ} {ψ : (Fin (n + 2) → X × ℝ) → M} {F : Set X}
    (h : VanishesOn F l ψ) {v : Fin n → X} (hv : ∀ i, v i ∈ F) : gridTriangle l ψ v = 0 := by
  rw [gridTriangle, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hle := grid_le_grid l (Nat.le_succ j)
  refine triangle_eq_zero _ _ _ (h j (Finset.mem_range.1 hj)) (fun i => ⟨hv i, le_rfl, hle⟩)
    (fun i => ⟨hv i, ?_, ?_⟩) fun i => ⟨hv i, hle, le_rfl⟩
  · rw [← grid_two_mul l j]
    exact grid_le_grid _ (by omega)
  · rw [← grid_two_mul l (j + 1)]
    exact grid_le_grid _ (by omega)

omit [TopologicalSpace X] in
/-- `δ P_l ψ + P_l δψ = h₁^*ψ - h₀^*ψ`. -/
theorem coboundary_gridPrism (l : ℕ) (ψ : (Fin (n + 1) → X × ℝ) → M) :
    coboundary (gridPrism l ψ) + gridPrism l (coboundary ψ) =
      pull (level 1) ψ - pull (level 0) ψ := by
  rw [gridPrism, gridPrism, coboundary_sum, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun j _ => coboundary_prism _ _ ψ,
    Finset.sum_range_sub fun j => pull (level (grid l j)) ψ]
  have h₁ : grid l (2 ^ l) = 1 := by simp [grid]
  have h₀ : grid l 0 = 0 := by simp [grid]
  rw [h₁, h₀]

omit [TopologicalSpace X] in
/-- The sums of the prism operators over two consecutive grids. -/
theorem gridTriangle_coboundary (l : ℕ) (ψ : (Fin (n + 2) → X × ℝ) → M) :
    gridTriangle l (coboundary ψ) - coboundary (gridTriangle l ψ) =
      gridPrism (l + 1) ψ - gridPrism l ψ := by
  have h (N : ℕ) : ∑ j ∈ Finset.range (2 * N),
      prism (level (grid (l + 1) j)) (level (grid (l + 1) (j + 1))) ψ =
      ∑ j ∈ Finset.range N,
        (prism (level (grid l j)) (level (grid (l + 1) (2 * j + 1))) ψ +
          prism (level (grid (l + 1) (2 * j + 1))) (level (grid l (j + 1))) ψ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, grid_two_mul,
        show 2 * N + 1 + 1 = 2 * (N + 1) by ring, grid_two_mul, add_assoc]
  rw [gridTriangle, gridTriangle, coboundary_sum, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun j _ => triangle_coboundary _ _ _ ψ, Finset.sum_sub_distrib,
    gridPrism, gridPrism, pow_succ', h]

/-- `R_l ψ = P_l ψ + δ (S_0 ψ + ⋯ + S_{l-1} ψ)`. -/
noncomputable def corrected (ψ : (Fin (n + 2) → X × ℝ) → M) (l : ℕ) : (Fin (n + 1) → X) → M :=
  gridPrism l ψ + coboundary (∑ m ∈ Finset.range l, gridTriangle m ψ)

omit [TopologicalSpace X] in
theorem corrected_succ (ψ : (Fin (n + 2) → X × ℝ) → M) (l : ℕ) :
    corrected ψ (l + 1) = corrected ψ l + gridTriangle l (coboundary ψ) := by
  have h := gridTriangle_coboundary l ψ
  rw [corrected, corrected, Finset.sum_range_succ, coboundary_add]
  have h' : gridPrism (l + 1) ψ = gridTriangle l (coboundary ψ) -
      coboundary (gridTriangle l ψ) + gridPrism l ψ := by rw [h]; abel
  rw [h']
  abel

omit [TopologicalSpace X] in
theorem corrected_eq {ψ : (Fin (n + 2) → X × ℝ) → M} {F : Set X} {l m : ℕ} (hlm : l ≤ m)
    (h : VanishesOn F l (coboundary ψ)) {v : Fin (n + 1) → X} (hv : ∀ i, v i ∈ F) :
    corrected ψ m v = corrected ψ l v := by
  induction m, hlm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [corrected_succ, Pi.add_apply, gridTriangle_eq_zero (h.of_le hm) hv, add_zero, ih]

open Classical in
/-- The common value of the functions `R_l ψ` for large `l`. -/
noncomputable def limitCochain (ψ : (Fin (n + 2) → X × ℝ) → M) : (Fin (n + 1) → X) → M :=
  fun v => if h : ∃ l, VanishesOn (range v) l (coboundary ψ) then
    corrected ψ (Classical.choose h) v else 0

omit [TopologicalSpace X] in
theorem limitCochain_eq {ψ : (Fin (n + 2) → X × ℝ) → M} {F : Set X} {l : ℕ}
    (h : VanishesOn F l (coboundary ψ)) {v : Fin (n + 1) → X} (hv : ∀ i, v i ∈ F) :
    limitCochain ψ v = corrected ψ l v := by
  have hF : range v ⊆ F := range_subset_iff.2 hv
  have h' : ∃ l, VanishesOn (range v) l (coboundary ψ) := ⟨l, h.mono hF⟩
  rw [limitCochain, dite_eq_left h', ← corrected_eq (le_max_left _ l) (Classical.choose_spec h')
    fun i => mem_range_self i, corrected_eq (le_max_right _ l) h hv]

omit [TopologicalSpace X] in
theorem coboundary_limitCochain {ψ : (Fin (n + 2) → X × ℝ) → M} {F : Set X} {l : ℕ}
    (h : VanishesOn F l (coboundary ψ)) {v : Fin (n + 2) → X} (hv : ∀ i, v i ∈ F) :
    coboundary (limitCochain ψ) v = ψ (level 1 ∘ v) - ψ (level 0 ∘ v) := by
  rw [coboundary_congr (ψ := corrected ψ l) fun i => limitCochain_eq h fun j => hv _,
    corrected, coboundary_add, coboundary_coboundary, add_zero]
  have := congrFun (coboundary_gridPrism l ψ) v
  rw [Pi.add_apply, gridPrism_eq_zero h hv, add_zero] at this
  exact this

end Grid

/-- A function that vanishes near the diagonal of `X × ℝ` over `X × [0, 1]` vanishes, near every
point of `X`, on the tuples over the intervals of a grid. -/
theorem exists_vanishesOn {n : ℕ} {φ : (Fin n → X × ℝ) → M} (x : X)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ v in 𝓝 (fun _ : Fin n => (x, t)), φ v = 0) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ l, VanishesOn U l φ := by
  have h' (t : Icc (0 : ℝ) 1) : ∃ (U : Set X) (V : Set ℝ), IsOpen U ∧ x ∈ U ∧ IsOpen V ∧
      (t : ℝ) ∈ V ∧ ∀ v : Fin n → X × ℝ, (∀ i, v i ∈ U ×ˢ V) → φ v = 0 := by
    obtain ⟨W, hW, hx, hp⟩ := eventually_diagonal_iff.1 (h t t.2)
    obtain ⟨U, V, hU, hV, hxU, htV, hUV⟩ := isOpen_prod_iff.1 hW x t hx
    exact ⟨U, V, hU, hxU, hV, htV, fun v hv => hp v fun i => hUV (hv i)⟩
  choose U V hU hxU hV htV hp using h'
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover V hV
    fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, htV _⟩
  have hc : Icc (0 : ℝ) 1 ⊆ ⋃ t : s, V t := fun t ht => by
    obtain ⟨i, hi, hti⟩ := mem_iUnion₂.1 (hs ht)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hti⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun t : s => hV t) hc
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨⋂ t ∈ s, U t, isOpen_biInter_finset fun t _ => hU t,
    mem_iInter₂.2 fun t _ => hxU t, l, fun j hj w hw => ?_⟩
  have hpos : (0 : ℝ) < 2 ^ l := by positivity
  have hj₁ : grid l j ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by unfold grid; positivity, ?_⟩
    rw [grid, div_le_one hpos]
    exact_mod_cast hj.le
  obtain ⟨t, ht⟩ := hleb _ hj₁
  refine hp t w fun i => ⟨mem_iInter₂.1 (hw i).1 t t.2, ht ?_⟩
  have h₁ := (hw i).2.1
  have h₂ := (hw i).2.2
  have h₃ : grid l (j + 1) = grid l j + (1 / 2) ^ l := by
    unfold grid
    push_cast
    rw [add_div, one_div_pow]
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The two ends of a cylinder induce cohomologous cocycles. -/
theorem isCoboundary_level_sub {n : ℕ} {ψ : (Fin (n + 1) → X × ℝ) → M}
    (h : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ v in 𝓝 (fun _ : Fin (n + 2) => (x, t)),
      coboundary ψ v = 0) :
    IsCoboundary (pull (level 1) ψ - pull (level 0) ψ : (Fin (n + 1) → X) → M) := by
  cases n with
  | zero =>
    refine isCoboundary_of_eventuallyEq_zero fun x => ?_
    obtain ⟨U, hU, hx, l, hl⟩ := exists_vanishesOn x (h x)
    refine eventually_diagonal_iff.2 ⟨U, hU, hx, fun v hv => ?_⟩
    have := congrFun (coboundary_gridPrism l ψ) v
    rw [Pi.add_apply, gridPrism_eq_zero hl hv, add_zero] at this
    rw [← this]
    have h₀ : gridPrism l ψ = 0 := Finset.sum_eq_zero fun j _ => prism_arity_zero _ _ _
    rw [h₀, coboundary_zero]
  | succ n =>
    refine isCoboundary_succ_iff.2 ⟨limitCochain ψ, fun x => ?_⟩
    obtain ⟨U, hU, hx, l, hl⟩ := exists_vanishesOn x (h x)
    refine eventually_diagonal_iff.2 ⟨U, hU, hx, fun v hv => ?_⟩
    rw [coboundary_limitCochain hl hv]
    rfl

section Module

variable (R : Type*) [CommRing R] [Module R M] {n : ℕ}

/-- **Homotopy invariance** (Spanier, *Algebraic Topology*, Section 6.5): homotopic maps of
arbitrary topological spaces induce the same map in Alexander–Spanier cohomology. -/
theorem map_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) :
    map (M := M) (n := n) R f = map R g := by
  obtain ⟨F⟩ := h
  refine LinearMap.ext fun c => ?_
  obtain ⟨φ, hφ, rfl⟩ := exists_cls R c
  rw [map_cls, map_cls, eq_comm, cls_eq_cls_iff]
  let k : X × ℝ → Y := fun p => F (projIcc 0 1 zero_le_one p.2, p.1)
  have hk : Continuous k := F.continuous.comp
    ((continuous_projIcc.comp continuous_snd).prodMk continuous_fst)
  have h₀ : k ∘ level 0 = f := funext fun x => by simp [k, level]
  have h₁ : k ∘ level 1 = g := funext fun x => by simp [k, level]
  have := isCoboundary_level_sub (ψ := pull k φ) fun x t _ => (hφ.pull hk) (x, t)
  rwa [pull_pull, pull_pull, h₀, h₁] at this

/-- **Homotopy equivalences** induce isomorphisms in Alexander–Spanier cohomology. -/
theorem bijective_map {f : C(X, Y)} {g : C(Y, X)} (hgf : (g.comp f).Homotopic (.id X))
    (hfg : (f.comp g).Homotopic (.id Y)) :
    Function.Bijective (map (M := M) (n := n) R f) := by
  have h₁ : (map (M := M) (n := n) R f).comp (map R g) = LinearMap.id := by
    rw [← map_comp, map_eq_of_homotopic R hgf, map_id]
  have h₂ : (map (M := M) (n := n) R g).comp (map R f) = LinearMap.id := by
    rw [← map_comp, map_eq_of_homotopic R hfg, map_id]
  exact ⟨Function.LeftInverse.injective (g := map R g) (LinearMap.congr_fun h₂),
    Function.RightInverse.surjective (g := map R g) (LinearMap.congr_fun h₁)⟩

end Module

end TopComb.AlexanderSpanier
