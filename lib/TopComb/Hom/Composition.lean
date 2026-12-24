module

public import TopComb.Hom.Action
public import TopComb.Nerve.OrderComplexProduct

/-!
# Composition of Hom complexes

For relations `r` on `V`, `s` on `W` and `t` on `U`, the composition of homomorphisms extends to
the complexes:

* `HomCell.comp : Hom(r, s) × Hom(s, t) → Hom(r, t)` on the posets of cells: the set at `v` of the
  composite of `α` and `β` is the union of the sets `β w` for `w ∈ α v`. It is associative
  (`HomCell.comp_comp`), and the composition with a vertex is the map induced by a homomorphism
  (`HomCell.comp_ofHom`, `HomCell.ofHom_comp`).
* `HomSp.comp`: the continuous map `(x · y)_v (u) = ∑_w x_v (w) y_w (u)` of the spaces. The cell of
  `x · y` is the composite of the cells of `x` and `y` (`HomSp.cell_comp`).
* `HomSp.compRealization`: the map of spaces that corresponds to the simplicial map
  `Δ(HomCell r s × HomCell s t) → Δ(HomCell r t)` induced by `HomCell.comp`, by the homeomorphisms
  of `TopComb.Hom.Bridge` and of `TopComb.Nerve.OrderComplexProduct`. It is homotopic to
  `HomSp.comp` (`HomSp.compRealization_homotopic_comp`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 18.4.3, pp. 322–323.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb

open ProductComplex

namespace HomCell

variable {V W U X : Type*} {r : V → V → Prop} {s : W → W → Prop} {t : U → U → Prop}
  {q : X → X → Prop}

/-- Composition of cells: the set at `v` is the union of the sets `β w` for `w ∈ α v`. -/
def comp [DecidableEq U] : HomCell r s × HomCell s t →o HomCell r t where
  toFun p := ⟨fun v => ⟨(p.1.1 v).1.biUnion fun w => (p.2.1 w).1,
      (p.1.1 v).2.biUnion fun w _ => (p.2.1 w).2⟩, fun a b hab u hu w hw => by
    obtain ⟨u', hu', hu⟩ := mem_biUnion.1 hu
    obtain ⟨w', hw', hw⟩ := mem_biUnion.1 hw
    exact p.2.2 u' w' (p.1.2 a b hab u' hu' w' hw') u hu w hw⟩
  monotone' _ _ h v := biUnion_subset_biUnion_of_subset_left _ (h.1 v) |>.trans
    (biUnion_mono fun w _ => h.2 w)

theorem comp_apply [DecidableEq U] (α : HomCell r s) (β : HomCell s t) (v : V) :
    ((comp (α, β)).1 v).1 = (α.1 v).1.biUnion fun w => (β.1 w).1 := rfl

@[simp] theorem mem_comp [DecidableEq U] {α : HomCell r s} {β : HomCell s t} {v : V} {u : U} :
    u ∈ ((comp (α, β)).1 v).1 ↔ ∃ w ∈ (α.1 v).1, u ∈ (β.1 w).1 := mem_biUnion

/-- Composition of cells is associative. -/
theorem comp_comp [DecidableEq U] [DecidableEq X] (α : HomCell r s) (β : HomCell s t)
    (γ : HomCell t q) : comp (comp (α, β), γ) = comp (α, comp (β, γ)) :=
  Subtype.ext <| funext fun _ => Subtype.ext (biUnion_biUnion _ _ _)

/-- Composition with a homomorphism on the right is the map of cells induced by it. -/
@[simp] theorem comp_ofHom [DecidableEq U] (α : HomCell r s) (g : s →r t) :
    comp (α, ofHom g) = map g α :=
  Subtype.ext <| funext fun _ => Subtype.ext biUnion_singleton

/-- Composition with a homomorphism on the left is the map of cells induced by it. -/
@[simp] theorem ofHom_comp [DecidableEq U] (f : r →r s) (β : HomCell s t) :
    comp (ofHom f, β) = comap f β :=
  Subtype.ext <| funext fun _ => Subtype.ext singleton_biUnion

end HomCell

namespace HomComplex.HomSp

variable {V W U X : Type} [Fintype W] [Fintype U] [Fintype X] {r : V → V → Prop}
  {s : W → W → Prop} {t : U → U → Prop} {q : X → X → Prop}

/-- An entry of the composite of two points is nonzero if and only if one of the products is. -/
theorem sum_mul_ne_zero_iff {x : HomSp r s} {y : HomSp s t} {v : V} {u : U} :
    ∑ w, x.pt v w * y.pt w u ≠ 0 ↔ ∃ w, x.pt v w ≠ 0 ∧ y.pt w u ≠ 0 := by
  rw [Ne, sum_eq_zero_iff_of_nonneg fun w _ => mul_nonneg (x.pt_nonneg v w) (y.pt_nonneg w u)]
  simp [not_or]

/-- **Composition** `Hom(r, s) × Hom(s, t) → Hom(r, t)` of points:
`(x · y)_v (u) = ∑_w x_v (w) y_w (u)`. -/
def comp : C(HomSp r s × HomSp s t, HomSp r t) where
  toFun p := mk (fun v u => ∑ w, p.1.pt v w * p.2.pt w u)
    ⟨fun v u => sum_nonneg fun w _ => mul_nonneg (p.1.pt_nonneg v w) (p.2.pt_nonneg w u),
      fun v => by
        rw [sum_comm]
        simp only [← mul_sum, sum_pt, mul_one],
      fun a b hab u u' hu hu' => by
        obtain ⟨w, hw, hu⟩ := sum_mul_ne_zero_iff.1 hu
        obtain ⟨w', hw', hu'⟩ := sum_mul_ne_zero_iff.1 hu'
        exact p.2.rel (p.1.rel hab hw hw') hu hu'⟩
  continuous_toFun := continuous_of_continuous_pt <| continuous_pi fun v => continuous_pi fun u =>
    continuous_finsetSum _ fun w _ =>
      ((continuous_apply w).comp ((continuous_pt_apply v).comp continuous_fst)).mul
        ((continuous_apply u).comp ((continuous_pt_apply w).comp continuous_snd))

@[simp] theorem pt_comp (x : HomSp r s) (y : HomSp s t) (v : V) (u : U) :
    (comp (x, y)).pt v u = ∑ w, x.pt v w * y.pt w u := rfl

/-- The cell of a composite is the composite of the cells. -/
theorem cell_comp [DecidableEq U] (x : HomSp r s) (y : HomSp s t) :
    (comp (x, y)).cell = HomCell.comp (x.cell, y.cell) := by
  refine Subtype.ext <| funext fun v => Subtype.ext <| Finset.ext fun u => ?_
  rw [mem_cell, pt_comp, sum_mul_ne_zero_iff, HomCell.mem_comp]
  simp only [mem_cell]

/-- Composition of points is associative. -/
theorem comp_comp (x : HomSp r s) (y : HomSp s t) (z : HomSp t q) :
    comp (comp (x, y), z) = comp (x, comp (y, z)) := by
  refine ext (funext fun v => funext fun a => ?_)
  simp only [pt_comp, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _

/-! ### The simplicial description -/

section Realization

variable [Finite V] [DecidableEq U] [DecidableEq (HomCell r s)] [DecidableEq (HomCell s t)]
  [DecidableEq (HomCell r t)]

variable (r s t) in
/-- The map `Hom(r, s) × Hom(s, t) → Hom(r, t)` that corresponds to the simplicial map of order
complexes induced by the composition of cells. -/
def compRealization : C(HomSp r s × HomSp s t, HomSp r t) :=
  ((ofRealization r t).comp
      (orderComplexMap (HomCell.comp (r := r) (s := s) (t := t))).realizationMap).comp
    (((Nerve.orderComplexProdHomeomorph (HomCell r s) (HomCell s t)).trans
      ((realizationHomeomorph r s).prodCongr (realizationHomeomorph s t))).symm : C(_, _))

/-- The defining property of `compRealization` in terms of points of the order complex of the
product. -/
theorem compRealization_apply (z : (orderComplex (HomCell r s × HomCell s t)).Realization) :
    compRealization r s t
        (ofRealization r s ((orderComplexMap
            (OrderHom.fst (α := HomCell r s) (β := HomCell s t))).realizationMap z),
          ofRealization s t ((orderComplexMap
            (OrderHom.snd (α := HomCell r s) (β := HomCell s t))).realizationMap z)) =
      ofRealization r t ((orderComplexMap HomCell.comp).realizationMap z) :=
  congrArg (fun z => ofRealization r t ((orderComplexMap HomCell.comp).realizationMap z))
    (((Nerve.orderComplexProdHomeomorph (HomCell r s) (HomCell s t)).trans
      ((realizationHomeomorph r s).prodCongr (realizationHomeomorph s t))).symm_apply_apply z)

omit [Finite V] [DecidableEq U] [DecidableEq (HomCell r s)] [DecidableEq (HomCell s t)] in
/-- The cell of the image of a point `z` under the simplicial map induced by a monotone map `f` to
the poset of cells is the image of the largest element of the support of `z`. -/
theorem cell_ofRealization_orderComplexMap {P : Type*} [PartialOrder P] (f : P →o HomCell r t)
    (z : (orderComplex P).Realization) {p : P} (hp : IsGreatest (z.1.support : Set P) p) :
    (ofRealization r t ((orderComplexMap f).realizationMap z)).cell = f p := by
  refine Subtype.ext <| funext fun v => Subtype.ext <| Finset.ext fun u => ?_
  rw [mem_cell, pt_ofRealization, realizationMap_orderComplexMap_val,
    NonemptyFinset.mixture_mapDomain, NonemptyFinset.mixture_ne_zero_iff (Realization.nonneg _ z)]
  exact ⟨fun ⟨p', hp', h⟩ => f.monotone (hp.2 hp') v h, fun h => ⟨p, hp.1, h⟩⟩

/-- **The two descriptions of the composition are homotopic**: the map given by the simplicial map
of the order complexes, and the map `(x · y)_v (u) = ∑_w x_v (w) y_w (u)`. -/
theorem compRealization_homotopic_comp : (compRealization r s t).Homotopic comp := by
  refine homotopic_of_cell_eq _ _ fun p => ?_
  obtain ⟨z, rfl⟩ := ((Nerve.orderComplexProdHomeomorph (HomCell r s) (HomCell s t)).trans
      ((realizationHomeomorph r s).prodCongr (realizationHomeomorph s t))).surjective p
  obtain ⟨p, hp, hmax⟩ := exists_max_support_realization z
  have hp : IsGreatest (z.1.support : Set _) p := ⟨hp, fun q hq => hmax q hq⟩
  refine (congrArg cell (compRealization_apply z)).trans ?_
  refine (cell_ofRealization_orderComplexMap _ z hp).trans (Eq.trans ?_ (cell_comp _ _).symm)
  have h₁ := cell_ofRealization_orderComplexMap
    (OrderHom.fst (α := HomCell r s) (β := HomCell s t)) z hp
  have h₂ := cell_ofRealization_orderComplexMap
    (OrderHom.snd (α := HomCell r s) (β := HomCell s t)) z hp
  exact congrArg HomCell.comp (Prod.ext h₁.symm h₂.symm)

end Realization

end HomComplex.HomSp

end TopComb
