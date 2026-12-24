module

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import TopComb.Hom.Action

/-!
# Hom complexes and disjoint unions

The disjoint union of two relations is `Sum.LiftRel r r'`; for graphs it is the coproduct.

* `HomCell.sumIso`, `HomSp.sumHomeomorph`: `Hom(r ⊔ r', s) ≅ Hom(r, s) × Hom(r', s)`, for the
  posets of cells and for the spaces. The dimensions of cells add up (`HomCell.dim_sumIso`), and
  the cells of points correspond (`HomSp.cell_sumHomeomorph`).
* `HomCell.sumTargetIso`, `HomSp.sumTargetHomeomorph`: if `r` is connected and relates at least two
  elements (possibly equal), then `Hom(r, s ⊔ s') ≅ Hom(r, s) ⊔ Hom(r, s')`. The isomorphisms are
  given by the maps induced by the two inclusions.
* `HomSp.instCompactSpace`: the spaces `Hom(r, s)` are compact.
* `LoopGraph.sum`: the coproduct of two graphs with loops.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 18.4.1, p. 320.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

open ProductComplex

/-! ### Disjoint unions of relations -/

section SumRel

variable {V V' W : Type*} (r : V → V → Prop) (r' : V' → V' → Prop)

/-- The inclusion of the first summand of a disjoint union of relations. -/
def sumInl : r →r Sum.LiftRel r r' := ⟨Sum.inl, Sum.LiftRel.inl⟩

/-- The inclusion of the second summand of a disjoint union of relations. -/
def sumInr : r' →r Sum.LiftRel r r' := ⟨Sum.inr, Sum.LiftRel.inr⟩

@[simp] theorem sumInl_apply (v : V) : sumInl r r' v = Sum.inl v := rfl

@[simp] theorem sumInr_apply (v : V') : sumInr r r' v = Sum.inr v := rfl

/-- The coproduct of two graphs with loops: the disjoint union. -/
def LoopGraph.sum (G : LoopGraph V) (H : LoopGraph V') : LoopGraph (V ⊕ V') where
  Adj := Sum.LiftRel G.Adj H.Adj
  symm := ⟨fun _ _ h => by
    cases h with
    | inl h => exact .inl (G.adj_symm h)
    | inr h => exact .inr (H.adj_symm h)⟩

/-- For simple graphs the coproduct is the disjoint union `G ⊕g H`. -/
theorem LoopGraph.sum_ofSimple (G : SimpleGraph V) (H : SimpleGraph V') :
    (LoopGraph.ofSimple G).sum (LoopGraph.ofSimple H) = LoopGraph.ofSimple (G ⊕g H) := by
  refine LoopGraph.adj_injective (funext fun a => funext fun b => propext ?_)
  change Sum.LiftRel G.Adj H.Adj a b ↔ (G ⊕g H).Adj a b
  cases a <;> cases b <;> simp

end SumRel

/-! ### Unions in the first argument -/

namespace HomCell

variable {V V' W W' : Type*} {r : V → V → Prop} {r' : V' → V' → Prop} {s : W → W → Prop}
  {s' : W' → W' → Prop}

variable (r r' s) in
/-- **Disjoint unions in the first argument**: `Hom(r ⊔ r', s) ≅ Hom(r, s) × Hom(r', s)`, for the
posets of cells. -/
def sumIso : HomCell (Sum.LiftRel r r') s ≃o HomCell r s × HomCell r' s where
  toFun η := (comap (sumInl r r') η, comap (sumInr r r') η)
  invFun p := ⟨Sum.elim p.1.1 p.2.1, fun a b hab => by
    cases hab with
    | inl h => exact p.1.2 _ _ h
    | inr h => exact p.2.2 _ _ h⟩
  left_inv η := Subtype.ext (Sum.elim_comp_inl_inr η.1)
  right_inv _ := rfl
  map_rel_iff' := by
    intro η θ
    refine ⟨fun h v => ?_, fun h => ⟨fun v => h _, fun v => h _⟩⟩
    cases v with
    | inl v => exact h.1 v
    | inr v => exact h.2 v

@[simp] theorem sumIso_apply (η : HomCell (Sum.LiftRel r r') s) :
    sumIso r r' s η = (comap (sumInl r r') η, comap (sumInr r r') η) := rfl

/-- The dimensions of the two factors add up. -/
theorem dim_sumIso [Fintype V] [Fintype V'] (η : HomCell (Sum.LiftRel r r') s) :
    dim η.1 = dim (sumIso r r' s η).1.1 + dim (sumIso r r' s η).2.1 :=
  Fintype.sum_sum_type _

/-! ### Unions in the second argument -/

section Target

variable (hr : ∀ a b, Relation.EqvGen r a b) (hr' : ∃ a b, r a b)

include hr hr' in
/-- If `r` is connected and relates some elements, then the sets of a cell of `Hom(r, s ⊔ s')` all
lie in the same summand. -/
theorem exists_isLeft_eq (η : HomCell r (Sum.LiftRel s s')) :
    ∃ c : Bool, ∀ v, ∀ u ∈ (η.1 v).1, u.isLeft = c := by
  have key {a b : V} (h : r a b) {u w : W ⊕ W'} (hu : u ∈ (η.1 a).1) (hw : w ∈ (η.1 b).1) :
      u.isLeft = w.isLeft := by
    cases η.2 a b h u hu w hw <;> rfl
  have hiff (a b : V) (h : Relation.EqvGen r a b) (c : Bool) :
      (∀ u ∈ (η.1 a).1, u.isLeft = c) ↔ ∀ u ∈ (η.1 b).1, u.isLeft = c := by
    induction h with
    | rel a b h =>
      obtain ⟨u₀, hu₀⟩ := (η.1 a).2
      obtain ⟨w₀, hw₀⟩ := (η.1 b).2
      exact ⟨fun H w hw => (key h hu₀ hw).symm.trans (H _ hu₀),
        fun H u hu => (key h hu hw₀).trans (H _ hw₀)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨a, b, hab⟩ := hr'
  obtain ⟨w₀, hw₀⟩ := (η.1 b).2
  exact ⟨w₀.isLeft, fun v => (hiff a v (hr a v) _).1 fun u hu => key hab hu hw₀⟩

variable [DecidableEq W] [DecidableEq W']

/-- The map from the disjoint union of the posets of cells of `Hom(r, s)` and `Hom(r, s')` to that
of `Hom(r, s ⊔ s')`. -/
def sumTargetMap : HomCell r s ⊕ HomCell r s' → HomCell r (Sum.LiftRel s s') :=
  Sum.elim (map (sumInl s s')) (map (sumInr s s'))

theorem mem_map_inl {η : HomCell r s} {v : V} {u : W ⊕ W'} :
    u ∈ ((map (sumInl s s') η).1 v).1 ↔ ∃ w ∈ (η.1 v).1, Sum.inl w = u := mem_image

theorem mem_map_inr {η : HomCell r s'} {v : V} {u : W ⊕ W'} :
    u ∈ ((map (sumInr s s') η).1 v).1 ↔ ∃ w ∈ (η.1 v).1, Sum.inr w = u := mem_image

theorem sumTargetMap_le_iff [Nonempty V] {x y : HomCell r s ⊕ HomCell r s'} :
    sumTargetMap x ≤ sumTargetMap y ↔ x ≤ y := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  cases x with
  | inl η =>
    cases y with
    | inl θ =>
      rw [Sum.inl_le_inl_iff]
      refine forall_congr' fun v => ?_
      exact image_subset_image_iff Sum.inl_injective
    | inr θ =>
      refine ⟨fun h => ?_, fun h => absurd h Sum.not_inl_le_inr⟩
      obtain ⟨w, hw⟩ := (η.1 v₀).2
      obtain ⟨_, _, h⟩ := mem_map_inr.1 (h v₀ (mem_map_inl.2 ⟨w, hw, rfl⟩))
      exact (Sum.inr_ne_inl h).elim
  | inr η =>
    cases y with
    | inl θ =>
      refine ⟨fun h => ?_, fun h => absurd h Sum.not_inr_le_inl⟩
      obtain ⟨w, hw⟩ := (η.1 v₀).2
      obtain ⟨_, _, h⟩ := mem_map_inl.1 (h v₀ (mem_map_inr.2 ⟨w, hw, rfl⟩))
      exact (Sum.inl_ne_inr h).elim
    | inr θ =>
      rw [Sum.inr_le_inr_iff]
      refine forall_congr' fun v => ?_
      exact image_subset_image_iff Sum.inr_injective

include hr hr' in
theorem sumTargetMap_surjective :
    Function.Surjective (sumTargetMap : HomCell r s ⊕ HomCell r s' → _) := by
  intro η
  obtain ⟨c, hc⟩ := exists_isLeft_eq hr hr' η
  cases c with
  | true =>
    have hex (v : V) (u) (hu : u ∈ (η.1 v).1) : ∃ w, Sum.inl w = u := by
      obtain ⟨w, hw⟩ := Sum.isLeft_iff.1 (hc v u hu)
      exact ⟨w, hw.symm⟩
    refine ⟨Sum.inl ⟨fun v => ⟨(η.1 v).1.toLeft, ?_⟩, fun a b hab u hu w hw => ?_⟩,
      Subtype.ext <| funext fun v => Subtype.ext <| Finset.ext fun u => ?_⟩
    · obtain ⟨u, hu⟩ := (η.1 v).2
      obtain ⟨w, rfl⟩ := hex v u hu
      exact ⟨w, mem_toLeft.2 hu⟩
    · exact Sum.liftRel_inl_inl.1 (η.2 a b hab _ (mem_toLeft.1 hu) _ (mem_toLeft.1 hw))
    · refine mem_map_inl.trans ⟨?_, fun hu => ?_⟩
      · rintro ⟨w, hw, rfl⟩
        exact mem_toLeft.1 hw
      · obtain ⟨w, rfl⟩ := hex v u hu
        exact ⟨w, mem_toLeft.2 hu, rfl⟩
  | false =>
    have hex (v : V) (u) (hu : u ∈ (η.1 v).1) : ∃ w, Sum.inr w = u := by
      obtain ⟨w, hw⟩ := Sum.isRight_iff.1 (Sum.isLeft_eq_false.1 (hc v u hu))
      exact ⟨w, hw.symm⟩
    refine ⟨Sum.inr ⟨fun v => ⟨(η.1 v).1.toRight, ?_⟩, fun a b hab u hu w hw => ?_⟩,
      Subtype.ext <| funext fun v => Subtype.ext <| Finset.ext fun u => ?_⟩
    · obtain ⟨u, hu⟩ := (η.1 v).2
      obtain ⟨w, rfl⟩ := hex v u hu
      exact ⟨w, mem_toRight.2 hu⟩
    · exact Sum.liftRel_inr_inr.1 (η.2 a b hab _ (mem_toRight.1 hu) _ (mem_toRight.1 hw))
    · refine mem_map_inr.trans ⟨?_, fun hu => ?_⟩
      · rintro ⟨w, hw, rfl⟩
        exact mem_toRight.1 hw
      · obtain ⟨w, rfl⟩ := hex v u hu
        exact ⟨w, mem_toRight.2 hu, rfl⟩

/-- **Disjoint unions in the second argument**: if `r` is connected and relates some elements, then
`Hom(r, s) ⊔ Hom(r, s') ≅ Hom(r, s ⊔ s')`, for the posets of cells. -/
def sumTargetIso : HomCell r s ⊕ HomCell r s' ≃o HomCell r (Sum.LiftRel s s') :=
  have : Nonempty V := ⟨hr'.choose⟩
  { toEquiv := Equiv.ofBijective sumTargetMap
      ⟨fun _ _ h => le_antisymm (sumTargetMap_le_iff.1 h.le) (sumTargetMap_le_iff.1 h.ge),
        sumTargetMap_surjective hr hr'⟩
    map_rel_iff' := sumTargetMap_le_iff }

@[simp] theorem sumTargetIso_inl (η : HomCell r s) :
    sumTargetIso (s' := s') hr hr' (Sum.inl η) = map (sumInl s s') η := rfl

@[simp] theorem sumTargetIso_inr (η : HomCell r s') :
    sumTargetIso (s := s) hr hr' (Sum.inr η) = map (sumInr s s') η := rfl

end Target

end HomCell

/-! ### The spaces -/

namespace HomComplex.HomSp

variable {V V' W W' : Type} [Fintype W] [Fintype W'] {r : V → V → Prop} {r' : V' → V' → Prop}
  {s : W → W → Prop} {s' : W' → W' → Prop}

/-- The space `Hom(r, s)` is compact, for every `V`. -/
instance instCompactSpace : CompactSpace (HomSp r s) := by
  have hclosed : IsClosed (homRelSet r s) := by
    have h : homRelSet r s = {x | ∀ v w, 0 ≤ x v w} ∩ ({x | ∀ v, ∑ w, x v w = 1} ∩
        {x | ∀ a b, r a b → ∀ u w, ¬ s u w → x a u * x b w = 0}) := by
      ext x
      refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a =>
        forall_congr' fun b => forall_congr' fun _ => forall_congr' fun u =>
          forall_congr' fun w => ?_
      rw [mul_eq_zero]
      tauto
    rw [h]
    simp only [Set.ofPred_forall]
    refine (isClosed_iInter fun v => isClosed_iInter fun w => ?_).inter
      ((isClosed_iInter fun v => ?_).inter (isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_iInter fun _ => isClosed_iInter fun u => isClosed_iInter fun w =>
          isClosed_iInter fun _ => ?_))
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : V => isCompact_univ_pi fun _ : W => isCompact_Icc (a := (0 : ℝ))
      (b := 1)) hclosed fun x hx v _ w _ => ⟨hx.1 v w, ?_⟩)
  rw [← hx.2.1 v]
  exact single_le_sum (fun w _ => hx.1 v w) (mem_univ w)

variable (r r' s) in
/-- **Disjoint unions in the first argument**: `Hom(r ⊔ r', s) ≅ Hom(r, s) × Hom(r', s)`. -/
def sumHomeomorph : HomSp (Sum.LiftRel r r') s ≃ₜ HomSp r s × HomSp r' s where
  toFun x := (comap (sumInl r r') x, comap (sumInr r r') x)
  invFun p := mk (Sum.elim p.1.pt p.2.pt)
    ⟨Sum.rec p.1.pt_nonneg p.2.pt_nonneg, Sum.rec p.1.sum_pt p.2.sum_pt, fun a b hab => by
      cases hab with
      | inl h => exact p.1.pt_mem.2.2 _ _ h
      | inr h => exact p.2.pt_mem.2.2 _ _ h⟩
  left_inv x := ext (Sum.elim_comp_inl_inr x.pt)
  right_inv _ := rfl
  continuous_toFun := (comap _).continuous.prodMk (comap _).continuous
  continuous_invFun := continuous_of_continuous_pt <| continuous_pi fun v => by
    cases v with
    | inl v => exact (continuous_pt_apply v).comp continuous_fst
    | inr v => exact (continuous_pt_apply v).comp continuous_snd

@[simp] theorem sumHomeomorph_apply (x : HomSp (Sum.LiftRel r r') s) :
    sumHomeomorph r r' s x = (comap (sumInl r r') x, comap (sumInr r r') x) := rfl

/-- The cell of a point of `Hom(r ⊔ r', s)` corresponds to the pair of the cells. -/
theorem cell_sumHomeomorph (x : HomSp (Sum.LiftRel r r') s) :
    HomCell.sumIso r r' s x.cell =
      ((sumHomeomorph r r' s x).1.cell, (sumHomeomorph r r' s x).2.cell) :=
  (Prod.ext (cell_comap _ x) (cell_comap _ x)).symm

section Target

variable [DecidableEq W] [DecidableEq W']

/-- The map `Hom(r, s) ⊔ Hom(r, s') → Hom(r, s ⊔ s')` given by the two inclusions. -/
def sumTargetMap : C(HomSp r s ⊕ HomSp r s', HomSp r (Sum.LiftRel s s')) where
  toFun := Sum.elim (map (sumInl s s')) (map (sumInr s s'))
  continuous_toFun := (map _).continuous.sumElim (map _).continuous

variable (hr : ∀ a b, Relation.EqvGen r a b) (hr' : ∃ a b, r a b)

omit [Fintype W'] in
theorem push_inl_inl (y : W → ℝ) (w : W) :
    HomK.push (Sum.inl : W → W ⊕ W') y (Sum.inl w) = y w := by
  simp [HomK.push, filter_eq']

omit [Fintype W] in
theorem push_inr_inr (y : W' → ℝ) (w : W') :
    HomK.push (Sum.inr : W' → W ⊕ W') y (Sum.inr w) = y w := by
  simp [HomK.push, filter_eq']

omit [Fintype W'] in
theorem push_inl_inr (y : W → ℝ) (w : W') :
    HomK.push (Sum.inl : W → W ⊕ W') y (Sum.inr w) = 0 := by
  simp [HomK.push]

omit [Fintype W] in
theorem push_inr_inl (y : W' → ℝ) (w : W) :
    HomK.push (Sum.inr : W' → W ⊕ W') y (Sum.inl w) = 0 := by
  simp [HomK.push]

theorem sumTargetMap_injective [Nonempty V] :
    Function.Injective (sumTargetMap : HomSp r s ⊕ HomSp r s' → _) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro x y h
  have h (v : V) (u : W ⊕ W') := congrFun (congrFun (congrArg pt h) v) u
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      refine congrArg Sum.inl (ext (funext fun v => funext fun w => ?_))
      exact (push_inl_inl _ w).symm.trans ((h v (Sum.inl w)).trans (push_inl_inl _ w))
    | inr y =>
      obtain ⟨w, hw⟩ := x.exists_pt_ne_zero v₀
      exact (hw ((push_inl_inl _ w).symm.trans
        ((h v₀ (Sum.inl w)).trans (push_inr_inl _ w)))).elim
  | inr x =>
    cases y with
    | inl y =>
      obtain ⟨w, hw⟩ := x.exists_pt_ne_zero v₀
      exact (hw ((push_inr_inr _ w).symm.trans
        ((h v₀ (Sum.inr w)).trans (push_inl_inr _ w)))).elim
    | inr y =>
      refine congrArg Sum.inr (ext (funext fun v => funext fun w => ?_))
      exact (push_inr_inr _ w).symm.trans ((h v (Sum.inr w)).trans (push_inr_inr _ w))

include hr hr' in
theorem sumTargetMap_surjective :
    Function.Surjective (sumTargetMap : HomSp r s ⊕ HomSp r s' → _) := by
  intro x
  -- the closed cell of the cell of `x` is the image of a closed cell of one of the summands
  obtain ⟨θ, hθ⟩ := HomCell.sumTargetMap_surjective hr hr' x.cell
  have hx := x.mem_closedCell_cell
  rw [← hθ] at hx
  cases θ with
  | inl θ =>
    obtain ⟨y, -, hy⟩ := (image_map_closedCell (sumInl s s') θ).ge hx
    exact ⟨Sum.inl y, hy⟩
  | inr θ =>
    obtain ⟨y, -, hy⟩ := (image_map_closedCell (sumInr s s') θ).ge hx
    exact ⟨Sum.inr y, hy⟩

/-- **Disjoint unions in the second argument**: if `r` is connected and relates some elements, then
`Hom(r, s) ⊔ Hom(r, s') ≅ Hom(r, s ⊔ s')`. -/
def sumTargetHomeomorph : HomSp r s ⊕ HomSp r s' ≃ₜ HomSp r (Sum.LiftRel s s') :=
  have : Nonempty V := ⟨hr'.choose⟩
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective sumTargetMap ⟨sumTargetMap_injective, sumTargetMap_surjective hr hr'⟩)
    sumTargetMap.continuous

@[simp] theorem sumTargetHomeomorph_inl (x : HomSp r s) :
    sumTargetHomeomorph (s' := s') hr hr' (Sum.inl x) = map (sumInl s s') x := rfl

@[simp] theorem sumTargetHomeomorph_inr (x : HomSp r s') :
    sumTargetHomeomorph (s := s) hr hr' (Sum.inr x) = map (sumInr s s') x := rfl

end Target

end HomComplex.HomSp

end TopComb
