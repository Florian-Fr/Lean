module

public import Mathlib.Analysis.Convex.GaugeRescale
public import TopComb.Hom.Bridge

/-!
# Products of simplices are balls

Let `V` and `W` be finite and let `η` be a function from `V` to the nonempty subsets of `W`. The
product of the simplices with vertex sets `η v` is the set `ProductComplex.cellSet η` of the
families `(x_v)` of probability vectors on `W` such that `x_v` vanishes outside `η v`. Its interior
`ProductComplex.openCellSet η` consists of the families with `x_v w > 0` for all `w ∈ η v`.

* `ProductComplex.exists_partialEquiv_cellSet`: a homeomorphism from the closed unit ball of the sup
  norm on `ℝⁿ`, `n = dim η`, onto `cellSet η` that maps the open ball onto `openCellSet η`, given
  by an injective continuous map on `ℝⁿ`. In coordinates that omit one vertex of each simplex the
  product is a convex body, which the gauge maps onto the ball.
* `ProductComplex.supportCell`: the cell whose interior contains a given family.
-/

@[expose] public section

open Finset Metric

namespace TopComb.ProductComplex

universe u

variable {V W : Type u} [Fintype W]

/-! ### Closed and open cells -/

/-- The product of the simplices with vertex sets `η v`, as a set of families of probability
vectors. -/
def cellSet (η : V → NonemptyFinset W) : Set (V → W → ℝ) :=
  {x | (∀ v w, 0 ≤ x v w) ∧ (∀ v, ∑ w, x v w = 1) ∧ ∀ v w, x v w ≠ 0 → w ∈ (η v).1}

/-- The interior of the product of the simplices with vertex sets `η v`: the families of probability
vectors with supports `η v`. -/
def openCellSet (η : V → NonemptyFinset W) : Set (V → W → ℝ) :=
  {x | (∀ v w, 0 ≤ x v w) ∧ (∀ v, ∑ w, x v w = 1) ∧ ∀ v w, x v w ≠ 0 ↔ w ∈ (η v).1}

variable {η θ : V → NonemptyFinset W} {x : V → W → ℝ}

theorem openCellSet_subset_cellSet (η : V → NonemptyFinset W) : openCellSet η ⊆ cellSet η :=
  fun _ hx => ⟨hx.1, hx.2.1, fun v w => (hx.2.2 v w).1⟩

theorem cellSet_mono (h : θ ≤ η) : cellSet θ ⊆ cellSet η :=
  fun _ hx => ⟨hx.1, hx.2.1, fun v w hw => h v (hx.2.2 v w hw)⟩

/-- The product of the uniform probability vectors, the barycenter of a cell, is an interior
point. -/
theorem uniform_mem_openCellSet (η : V → NonemptyFinset W) :
    (fun v => NonemptyFinset.uniform (η v)) ∈ openCellSet η :=
  ⟨fun _ => NonemptyFinset.uniform_nonneg _, fun _ => NonemptyFinset.sum_uniform _,
    fun _ _ => NonemptyFinset.uniform_ne_zero_iff⟩

theorem cellSet_nonempty (η : V → NonemptyFinset W) : (cellSet η).Nonempty :=
  ⟨_, openCellSet_subset_cellSet _ (uniform_mem_openCellSet η)⟩

/-- Different cells have disjoint interiors. -/
theorem eq_of_mem_openCellSet (h₁ : x ∈ openCellSet η) (h₂ : x ∈ openCellSet θ) : η = θ :=
  funext fun v => Subtype.ext <| Finset.ext fun w => (h₁.2.2 v w).symm.trans (h₂.2.2 v w)

theorem convex_cellSet (η : V → NonemptyFinset W) : Convex ℝ (cellSet η) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun v w => ?_, fun v => ?_, fun v w h => ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 v w)) (mul_nonneg hb (hy.1 v w))
  · change ∑ w, (a * x v w + b * y v w) = 1
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx.2.1, hy.2.1, mul_one, mul_one, hab]
  · by_contra hw
    refine h ?_
    change a * x v w + b * y v w = 0
    rw [not_imp_comm.1 (hx.2.2 v w) hw, not_imp_comm.1 (hy.2.2 v w) hw, mul_zero, mul_zero,
      add_zero]

theorem isClosed_cellSet (η : V → NonemptyFinset W) : IsClosed (cellSet η) := by
  have hc : ∀ v w, Continuous fun x : V → W → ℝ => x v w := fun v w =>
    (continuous_apply w).comp (continuous_apply v)
  have h : cellSet η = (⋂ v, ⋂ w, {x | 0 ≤ x v w}) ∩ ((⋂ v, {x | ∑ w, x v w = 1}) ∩
      ⋂ v, ⋂ w, ⋂ (_ : w ∉ (η v).1), {x | x v w = 0}) := by
    ext x
    simp only [cellSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun v w => not_imp_comm
  rw [h]
  refine (isClosed_iInter fun v => isClosed_iInter fun w =>
    isClosed_le continuous_const (hc v w)).inter ((isClosed_iInter fun v =>
      isClosed_eq (continuous_finsetSum _ fun w _ => hc v w) continuous_const).inter
    (isClosed_iInter fun v => isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_eq (hc v w) continuous_const))

theorem isCompact_cellSet (η : V → NonemptyFinset W) : IsCompact (cellSet η) := by
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : V => isCompact_univ_pi
    fun _ : W => isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isClosed_cellSet η) fun x hx v _ w _ => ?_
  exact ⟨hx.1 v w, hx.2.1 v ▸ single_le_sum (f := x v) (fun u _ => hx.1 v u) (mem_univ w)⟩

open scoped Classical in
/-- The supports of the vectors of a family of vectors with sum `1`. -/
noncomputable def supportCell (x : V → W → ℝ) (hx : ∀ v, ∑ w, x v w = 1) : V → NonemptyFinset W :=
  fun v => ⟨univ.filter fun w => x v w ≠ 0, by
    obtain ⟨w, hw, h⟩ := exists_ne_zero_of_sum_ne_zero ((hx v).trans_ne one_ne_zero)
    exact ⟨w, mem_filter.2 ⟨hw, h⟩⟩⟩

@[simp] theorem mem_supportCell {hx : ∀ v, ∑ w, x v w = 1} {v : V} {w : W} :
    w ∈ (supportCell x hx v).1 ↔ x v w ≠ 0 := by
  classical simp [supportCell]

theorem mem_openCellSet_supportCell (h₀ : ∀ v w, 0 ≤ x v w) (h₁ : ∀ v, ∑ w, x v w = 1) :
    x ∈ openCellSet (supportCell x h₁) := ⟨h₀, h₁, fun _ _ => mem_supportCell.symm⟩

theorem supportCell_le (hx : x ∈ cellSet η) : supportCell x hx.2.1 ≤ η :=
  fun v w hw => hx.2.2 v w (mem_supportCell.1 hw)

/-! ### Coordinates -/

section Coordinates

variable [Fintype V] {n : ℕ}

/-- The coordinates of a cell: all pairs `(v, w)` with `w ∈ η v`, except for one pair for each
`v`. -/
abbrev CoordIndex (η : V → NonemptyFinset W) : Type u :=
  {p : V × W // p.2 ∈ (η p.1).1 ∧ p.2 ≠ (η p.1).2.choose}

open scoped Classical in
theorem card_coordIndex (η : V → NonemptyFinset W) : Fintype.card (CoordIndex η) = dim η := by
  rw [Fintype.card_subtype, ← univ_product_univ, card_filter, sum_product, dim]
  refine sum_congr rfl fun v _ => ?_
  rw [← card_filter, ← card_erase_of_mem (η v).2.choose_spec]
  congr 1
  ext w
  simp [and_comm]

/-- Coordinates of a cell of dimension `n`. -/
noncomputable def coordEquiv (hd : dim η = n) : CoordIndex η ≃ Fin n :=
  open scoped Classical in Fintype.equivFinOfCardEq ((card_coordIndex η).trans hd)

open scoped Classical in
/-- The family of vectors with the given coordinates, extended by zero. -/
noncomputable def coordLin (hd : dim η = n) (t : Fin n → ℝ) (v : V) (w : W) : ℝ :=
  if h : w ∈ (η v).1 ∧ w ≠ (η v).2.choose then t (coordEquiv hd ⟨(v, w), h⟩) else 0

open scoped Classical in
/-- The family of vectors with sum `1` and the given coordinates. -/
noncomputable def coordMap (hd : dim η = n) (t : Fin n → ℝ) (v : V) (w : W) : ℝ :=
  if w = (η v).2.choose then 1 - ∑ u, coordLin hd t v u else coordLin hd t v w

/-- The coordinates of a family of vectors. -/
noncomputable def coordInv (hd : dim η = n) (x : V → W → ℝ) (i : Fin n) : ℝ :=
  x ((coordEquiv hd).symm i).1.1 ((coordEquiv hd).symm i).1.2

theorem coordLin_choose (hd : dim η = n) (t : Fin n → ℝ) (v : V) :
    coordLin hd t v (η v).2.choose = 0 := dite_eq_right fun h => h.2 rfl

theorem coordLin_of_notMem (hd : dim η = n) (t : Fin n → ℝ) {v : V} {w : W} (h : w ∉ (η v).1) :
    coordLin hd t v w = 0 := dite_eq_right fun h' => h h'.1

theorem coordMap_choose (hd : dim η = n) (t : Fin n → ℝ) (v : V) :
    coordMap hd t v (η v).2.choose = 1 - ∑ u, coordLin hd t v u := ite_eq_left rfl

theorem coordMap_of_ne (hd : dim η = n) (t : Fin n → ℝ) {v : V} {w : W}
    (h : w ≠ (η v).2.choose) : coordMap hd t v w = coordLin hd t v w := ite_eq_right h

theorem coordMap_of_notMem (hd : dim η = n) (t : Fin n → ℝ) {v : V} {w : W} (h : w ∉ (η v).1) :
    coordMap hd t v w = 0 := by
  rw [coordMap_of_ne hd t, coordLin_of_notMem hd t h]
  rintro rfl
  exact h (η v).2.choose_spec

theorem sum_coordMap (hd : dim η = n) (t : Fin n → ℝ) (v : V) : ∑ w, coordMap hd t v w = 1 := by
  classical
  rw [← add_sum_erase _ _ (mem_univ (η v).2.choose), coordMap_choose,
    sum_congr rfl fun w hw => coordMap_of_ne hd t (ne_of_mem_erase hw),
    ← add_sum_erase _ (coordLin hd t v) (mem_univ (η v).2.choose), coordLin_choose]
  ring

theorem coordInv_coordMap (hd : dim η = n) (t : Fin n → ℝ) : coordInv hd (coordMap hd t) = t := by
  funext i
  have h := ((coordEquiv hd).symm i).2
  rw [coordInv, coordMap, ite_eq_right h.2, coordLin, dite_eq_left h]
  exact congrArg t ((coordEquiv hd).apply_symm_apply i)

theorem coordMap_coordInv (hd : dim η = n) (h₁ : ∀ v, ∑ w, x v w = 1)
    (h₂ : ∀ v w, x v w ≠ 0 → w ∈ (η v).1) : coordMap hd (coordInv hd x) = x := by
  classical
  have h (v w) (hw : w ≠ (η v).2.choose) : coordLin hd (coordInv hd x) v w = x v w := by
    rw [coordLin]
    split_ifs with h
    · rw [coordInv, (coordEquiv hd).symm_apply_apply]
    · by_contra hne
      exact h ⟨h₂ v w fun h' => hne h'.symm, hw⟩
  funext v w
  rw [coordMap]
  split_ifs with hw
  · rw [← h₁ v, ← add_sum_erase _ (coordLin hd _ v) (mem_univ w),
      ← add_sum_erase _ (x v) (mem_univ w),
      sum_congr rfl fun u hu => h v u (hw ▸ ne_of_mem_erase hu), hw, coordLin_choose]
    ring
  · exact h v w hw

theorem continuous_coordLin (hd : dim η = n) (v : V) (w : W) :
    Continuous fun t => coordLin hd t v w := by
  unfold coordLin
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem continuous_coordMap (hd : dim η = n) : Continuous (coordMap hd) := by
  refine continuous_pi fun v => continuous_pi fun w => ?_
  unfold coordMap
  split_ifs
  · exact continuous_const.sub (continuous_finsetSum _ fun u _ => continuous_coordLin hd v u)
  · exact continuous_coordLin hd v w

omit [Fintype W] [Fintype V] in
theorem continuous_apply_apply (v : V) (w : W) : Continuous fun x : V → W → ℝ => x v w :=
  (continuous_apply w).comp (continuous_apply v)

theorem continuous_coordInv (hd : dim η = n) : Continuous (coordInv hd) :=
  continuous_pi fun _ => continuous_apply_apply _ _

theorem coordMap_convex (hd : dim η = n) (t t' : Fin n → ℝ) {a b : ℝ} (hab : a + b = 1) :
    coordMap hd (a • t + b • t') = a • coordMap hd t + b • coordMap hd t' := by
  have h (v w) : coordLin hd (a • t + b • t') v w =
      a * coordLin hd t v w + b * coordLin hd t' v w := by
    unfold coordLin
    split_ifs
    · rfl
    · ring
  funext v w
  change _ = a * coordMap hd t v w + b * coordMap hd t' v w
  unfold coordMap
  split_ifs
  · rw [sum_congr rfl fun u _ => h v u, sum_add_distrib, ← mul_sum, ← mul_sum]
    linear_combination -hab
  · exact h v w

/-- The interior of the cell in coordinates. -/
theorem interior_preimage_cellSet (hd : dim η = n) :
    interior (coordMap hd ⁻¹' cellSet η) = coordMap hd ⁻¹' openCellSet η := by
  classical
  refine Set.Subset.antisymm (fun t ht => ?_) (interior_maximal
    (Set.preimage_mono (openCellSet_subset_cellSet η)) ?_)
  · have hx : coordMap hd t ∈ cellSet η :=
      interior_subset (s := coordMap hd ⁻¹' cellSet η) ht
    refine ⟨hx.1, hx.2.1, fun v w => ⟨hx.2.2 v w, fun hw h => ?_⟩⟩
    obtain ⟨w', hw', h'⟩ : ∃ w' ∈ (η v).1, w' ≠ w := by
      by_contra! hne
      have := hx.2.1 v
      rw [Fintype.sum_eq_single w fun u hu => by
        by_contra h'; exact hu (hne u (hx.2.2 v u h')), h] at this
      exact zero_ne_one this
    -- move the weight from `w` to `w'`
    let y (ε : ℝ) : V → W → ℝ := fun a b =>
      coordMap hd t a b + if a = v then (if b = w' then ε else if b = w then -ε else 0) else 0
    have hy₀ : y 0 = coordMap hd t := by
      funext a b
      simp [y]
    have hyc : Continuous y := by
      refine continuous_pi fun a => continuous_pi fun b => continuous_const.add ?_
      split_ifs <;> fun_prop
    have hy₁ (ε : ℝ) (a : V) : ∑ b, y ε a b = 1 := by
      rw [sum_add_distrib, hx.2.1]
      split_ifs
      · have : ∀ b, (if b = w' then ε else if b = w then -ε else 0) =
            (if b = w' then ε else 0) + if b = w then -ε else 0 := fun b => by
          by_cases hb : b = w'
          · simp [hb, h']
          · simp [hb]
        rw [sum_congr rfl fun b _ => this b, sum_add_distrib, sum_ite_eq', sum_ite_eq',
          ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]
        ring
      · simp
    have hy₂ (ε : ℝ) (a : V) (b : W) (hb : y ε a b ≠ 0) : b ∈ (η a).1 := by
      by_contra hne
      refine hb ?_
      have h₁ : ¬ (a = v ∧ (b = w' ∨ b = w)) := by
        rintro ⟨rfl, rfl | rfl⟩ <;> contradiction
      have h₂ : (if a = v then (if b = w' then ε else if b = w then -ε else 0) else 0 : ℝ) = 0 := by
        split_ifs <;> tauto
      simp only [y]
      rw [h₂, coordMap_of_notMem hd t hne, add_zero]
    have hopen : IsOpen ((fun ε => coordInv hd (y ε)) ⁻¹' interior (coordMap hd ⁻¹' cellSet η)) :=
      isOpen_interior.preimage ((continuous_coordInv hd).comp hyc)
    have h0 : (0 : ℝ) ∈ (fun ε => coordInv hd (y ε)) ⁻¹' interior (coordMap hd ⁻¹' cellSet η) := by
      rw [Set.mem_preimage, hy₀, coordInv_coordMap]
      exact ht
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
    have h₃ : coordMap hd (coordInv hd (y (δ / 2))) ∈ cellSet η := by
      refine interior_subset (s := coordMap hd ⁻¹' cellSet η) (hball ?_)
      rw [mem_ball_zero_iff, Real.norm_of_nonneg (by linarith)]
      linarith
    rw [coordMap_coordInv hd (hy₁ _) (hy₂ _)] at h₃
    have h₄ := h₃.1 v w
    simp only [y, h, zero_add, ite_true, h'.symm, ite_false] at h₄
    linarith
  · have : coordMap hd ⁻¹' openCellSet η = ⋂ v, ⋂ w ∈ (η v).1, {t | 0 < coordMap hd t v w} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h v w hw
        exact lt_of_le_of_ne (h.1 v w) ((h.2.2 v w).2 hw).symm
      · intro h
        refine ⟨fun v w => ?_, sum_coordMap hd t, fun v w =>
          ⟨fun h' => ?_, fun hw => (h v w hw).ne'⟩⟩
        · by_cases hw : w ∈ (η v).1
          · exact (h v w hw).le
          · rw [coordMap_of_notMem hd t hw]
        · by_contra hw
          exact h' (coordMap_of_notMem hd t hw)
    rw [this]
    exact isOpen_iInter_of_finite fun v => isOpen_biInter_finset fun w _ =>
      isOpen_lt continuous_const ((continuous_apply_apply v w).comp (continuous_coordMap hd))

/-- **A product of simplices is a ball**: there is an injective continuous map on `ℝⁿ`, with `n` the
dimension of the product, that maps the closed unit ball onto the product and the open ball
homeomorphically onto its interior. -/
theorem exists_partialEquiv_cellSet (hd : dim η = n) :
    ∃ f : PartialEquiv (Fin n → ℝ) (V → W → ℝ), f.source = ball 0 1 ∧ f.target = openCellSet η ∧
      Continuous f ∧ Function.Injective f ∧ ContinuousOn f.symm f.target ∧
      f '' closedBall 0 1 = cellSet η := by
  have hconv : Convex ℝ (coordMap hd ⁻¹' cellSet η) := by
    intro t ht t' ht' a b ha hb hab
    rw [Set.mem_preimage, coordMap_convex hd t t' hab]
    exact convex_cellSet η ht ht' ha hb hab
  have himage : coordMap hd ⁻¹' cellSet η = coordInv hd '' cellSet η := by
    ext t
    refine ⟨fun h => ⟨_, h, coordInv_coordMap hd t⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    rw [Set.mem_preimage, coordMap_coordInv hd hx.2.1 hx.2.2]
    exact hx
  have hcomp : IsCompact (coordMap hd ⁻¹' cellSet η) := by
    rw [himage]
    exact (isCompact_cellSet η).image (continuous_coordInv hd)
  have hne : (interior (coordMap hd ⁻¹' cellSet η)).Nonempty := by
    rw [interior_preimage_cellSet]
    have hu := uniform_mem_openCellSet η
    refine ⟨coordInv hd fun v => NonemptyFinset.uniform (η v), ?_⟩
    rw [Set.mem_preimage, coordMap_coordInv hd hu.2.1 fun v w => (hu.2.2 v w).1]
    exact hu
  obtain ⟨g, hg₁, hg₂, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hcomp.isBounded
  rw [hcomp.isClosed.closure_eq] at hg₂
  rw [interior_preimage_cellSet] at hg₁
  have h₁ : ∀ {x}, x ∈ cellSet η → coordMap hd (coordInv hd x) = x := fun hx =>
    coordMap_coordInv hd hx.2.1 hx.2.2
  refine ⟨{ toFun := coordMap hd ∘ g.symm
            invFun := g ∘ coordInv hd
            source := ball 0 1
            target := openCellSet η
            map_source' := fun y hy => ?_
            map_target' := fun x hx => ?_
            left_inv' := fun y _ => ?_
            right_inv' := fun x hx => ?_ }, rfl, rfl,
    (continuous_coordMap hd).comp g.symm.continuous, ?_,
    (g.continuous.comp (continuous_coordInv hd)).continuousOn, ?_⟩
  · rw [← hg₁] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    rw [Function.comp_apply, g.symm_apply_apply]
    exact ht
  · rw [← hg₁]
    refine Set.mem_image_of_mem g ?_
    rw [Set.mem_preimage, h₁ (openCellSet_subset_cellSet η hx)]
    exact hx
  · rw [Function.comp_apply, Function.comp_apply, coordInv_coordMap, g.apply_symm_apply]
  · rw [Function.comp_apply, Function.comp_apply, g.symm_apply_apply,
      h₁ (openCellSet_subset_cellSet η hx)]
  · exact (Function.LeftInverse.injective (coordInv_coordMap hd)).comp g.symm.injective
  · change coordMap hd ∘ g.symm '' _ = _
    rw [Set.image_comp, ← hg₂, g.image_symm, g.preimage_image, himage, ← Set.image_comp]
    refine (Set.image_congr fun x hx => ?_).trans (Set.image_id _)
    exact h₁ hx

end Coordinates

end TopComb.ProductComplex
