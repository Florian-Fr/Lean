module

public import TopComb.Cohomology.DoubleCover.Characters
public import TopComb.Cohomology.ModTwo.CohomologyRing
public import TopComb.WreathSquare.CharacterCovers
public import TopComb.MassAssignments.Orthants

/-!
# Odd functions on a pullback of double covers

Let `p r : A r → B r`, `r ∈ κ`, be finitely many principal double covers, with classes
`w₁(p r) ∈ H¹(B r; 𝔽₂)`, and let `g r : Y → B r` be continuous maps. The space
`TopComb.MassAssignments.LiftSpace p g` of all pairs of a point `y ∈ Y` and a family of points
`a r ∈ A r` over `g r y` carries an action of the group of signs `κ → ℤˣ`, with orbit space `Y`.

* `TopComb.MassAssignments.sum_pull_w₁_eq_zero`: if there is a continuous function without zeros on
  this space that transforms by the character `γ ↦ ∏_{r ∈ S} γ r`, then the class
  `∑_{r ∈ S} (g r)^* w₁(p r)` is zero;
* `TopComb.MassAssignments.exists_forall_eq_zero`: finitely many functions that transform by
  characters have a common zero if the product of the classes of these characters is not zero.

For the product of the double covers themselves see
`TopComb.Height.DoubleCover.res_charClass_eq_zero`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set
open scoped Simplicial
open TopComb.Height TopComb.Height.DoubleCover
open TopComb.Postnikov (pull)

namespace TopComb.MassAssignments

variable {κ Y : Type} [TopologicalSpace Y] {A B : κ → Type} [∀ r, TopologicalSpace (A r)]
  [∀ r, TopologicalSpace (B r)] [∀ r, MulAction ℤˣ (A r)]

/-! ### The space of lifts -/

/-- The space of the pairs of a point `y` of `Y` and a family of points `a r` over `g r y`. -/
def LiftSpace (p : ∀ r, C(A r, B r)) (g : ∀ r, C(Y, B r)) : Type :=
  {z : Y × ∀ r, A r // ∀ r, p r (z.2 r) = g r z.1}

namespace LiftSpace

variable {p : ∀ r, C(A r, B r)} {g : ∀ r, C(Y, B r)}

instance : TopologicalSpace (LiftSpace p g) :=
  inferInstanceAs (TopologicalSpace {_z : Y × ∀ r, A r // _})

omit [∀ r, MulAction ℤˣ (A r)] in
theorem isInducing_val : IsInducing (fun z : LiftSpace p g => z.1) := ⟨rfl⟩

/-- The point of `Y`. -/
def base : C(LiftSpace p g, Y) := ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The point of the double cover `A r`. -/
def lift (r : κ) : C(LiftSpace p g, A r) :=
  ⟨fun z => z.1.2 r, (continuous_apply r).comp (continuous_snd.comp continuous_subtype_val)⟩

omit [∀ r, MulAction ℤˣ (A r)] in
theorem apply_lift (r : κ) (z : LiftSpace p g) : p r (z.lift r) = g r z.base := z.2 r

/-- The action of the signs. -/
def act (hp : ∀ r, IsQuotientCoveringMap (p r) ℤˣ) (γ : κ → ℤˣ) (z : LiftSpace p g) :
    LiftSpace p g :=
  ⟨(z.base, fun r => γ r • z.lift r), fun r => ((hp r).map_smul _).trans (z.2 r)⟩

variable (hp : ∀ r, IsQuotientCoveringMap (p r) ℤˣ)

@[simp] theorem base_act (γ : κ → ℤˣ) (z : LiftSpace p g) : (act hp γ z).base = z.base := rfl

@[simp] theorem lift_act (γ : κ → ℤˣ) (z : LiftSpace p g) (r : κ) :
    (act hp γ z).lift r = γ r • z.lift r := rfl

include hp

theorem surjective_base : Function.Surjective (base : LiftSpace p g → Y) := fun y =>
  ⟨⟨(y, fun r => ((hp r).surjective (g r y)).choose),
    fun r => ((hp r).surjective (g r y)).choose_spec⟩, rfl⟩

/-- Two points over the same point of `Y` differ by signs. -/
theorem exists_act_eq {z z' : LiftSpace p g} (h : z.base = z'.base) : ∃ γ, z' = act hp γ z := by
  have h1 (r : κ) : ∃ γ : ℤˣ, γ • z.lift r = z'.lift r :=
    (hp r).apply_eq_iff_mem_orbit.1 (by rw [apply_lift, apply_lift, h])
  choose γ hγ using h1
  exact ⟨γ, Subtype.ext (Prod.ext h.symm (funext fun r => (hγ r).symm))⟩

/-- The projection to `Y` is open. -/
theorem isOpenMap_base [Finite κ] : IsOpenMap (base : LiftSpace p g → Y) := by
  refine isOpenMap_iff_nhds_le.2 fun z U hU => ?_
  have hU' : base ⁻¹' U ∈ 𝓝 z := hU
  rw [isInducing_val.nhds_eq_comap] at hU'
  obtain ⟨O, hO, hOU⟩ := Filter.mem_comap.1 hU'
  obtain ⟨N, hN, M, hM, hNM⟩ := mem_nhds_prod_iff.1 hO
  obtain ⟨I, W, hW, hWM⟩ := Filter.mem_pi'.1 (show M ∈ Filter.pi fun r => 𝓝 (z.lift r) by
    rw [← nhds_pi]; exact hM)
  have hr (r : κ) : g r ⁻¹' (p r '' W r) ∈ 𝓝 z.base := by
    refine (g r).continuous.continuousAt.preimage_mem_nhds ?_
    rw [← apply_lift]
    exact (hp r).isOpenQuotientMap.isOpenMap.image_mem_nhds (hW r)
  filter_upwards [hN, Filter.iInter_mem.2 hr] with y hy hy'
  choose a ha ha' using fun r => mem_iInter.1 hy' r
  exact hOU (show (⟨(y, a), ha'⟩ : LiftSpace p g) ∈ _ from
    hNM ⟨hy, hWM fun r _ => ha r⟩)

/-- Singular edges of `Y` lift to the space of lifts. -/
theorem exists_lift_edge (s : E₁ Y) :
    ∃ t : E₁ (LiftSpace p g), (singMap base).app _ t = s := by
  choose a ha using fun r => simplex_surj (hp r) 1 ((singMap (g r)).app _ s)
  have h (r : κ) (v) : p r (path (a r) v) = g r (path s v) :=
    (DFunLike.congr_fun (TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app
      (TopCat.ofHom (p r)) (a r)) v).symm.trans ((DFunLike.congr_fun
        (congrArg ((TopCat.of (B r)).toSSetObjEquiv _) (ha r)) v).trans
          (DFunLike.congr_fun (TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app
            (TopCat.ofHom (g r)) s) v))
  let t := ((TopCat.of (LiftSpace p g)).toSSetObjEquiv (Opposite.op ⦋1⦌)).symm
    ⟨fun v => ⟨(path s v, fun r => path (a r) v), fun r => h r v⟩,
      ((path s).continuous.prodMk (continuous_pi fun r => (path (a r)).continuous)).subtype_mk _⟩
  refine ⟨t, ((TopCat.of Y).toSSetObjEquiv _).injective ?_⟩
  ext v : 1
  rfl

end LiftSpace

/-! ### Functions without zeros -/

theorem signBit_prod (S : Finset κ) (γ : κ → ℤˣ) :
    signBit (∏ r ∈ S, γ r) = ∑ r ∈ S, signBit (γ r) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, signBit_mul, ih]

theorem signLabel_unit_mul (γ : ℤˣ) {t : ℝ} (ht : t ≠ 0) :
    signLabel ((γ : ℤ) * t) = signLabel t + signBit γ := by
  rcases Int.units_eq_one_or γ with rfl | rfl
  · simp [signBit]
  · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, signLabel_neg ht]
    rfl

theorem edge_zero {X : Type} [TopologicalSpace X] : edge (0 : Z (Sing X)) = 0 := by
  unfold edge
  rw [map_zero]
  exact (valC _ 1).map_zero

theorem edge_add {X : Type} [TopologicalSpace X] (z w : Z (Sing X)) :
    edge (z + w) = edge z + edge w := by
  unfold edge
  rw [map_add]
  exact (valC _ 1).map_add _ _

theorem edge_sum {X ι : Type} [TopologicalSpace X] (s : Finset ι) (z : ι → Z (Sing X)) (σ : E₁ X) :
    edge (∑ i ∈ s, z i) σ = ∑ i ∈ s, edge (z i) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, edge_zero, Pi.zero_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, edge_add, Pi.add_apply, ih]

/-- A continuous function without zeros has the same sign at the two ends of an edge. -/
theorem signLabel_lst_eq {X : Type} [TopologicalSpace X] {φ : X → ℝ} (hφ : Continuous φ)
    (hne : ∀ x, φ x ≠ 0) (t : E₁ X) : signLabel (φ (lst t)) = signLabel (φ (fst t)) := by
  have hc : Continuous fun v => φ (path t v) := hφ.comp (path t).continuous
  have h (a b : Convexity.StdSimplex ℝ (Fin 2)) (ha : φ (path t a) < 0) : φ (path t b) < 0 := by
    by_contra hb
    obtain ⟨v, hv⟩ := intermediate_value_univ₂ (a := a) (b := b) hc continuous_const ha.le
      (not_lt.1 hb)
    exact hne _ hv
  unfold signLabel
  congr 1
  exact propext ⟨h _ _, h _ _⟩

section Vanishing

variable {p : ∀ r, C(A r, B r)} {g : ∀ r, C(Y, B r)} (hp : ∀ r, IsQuotientCoveringMap (p r) ℤˣ)

/-- **Odd functions without zeros.** If a continuous function without zeros on the space of lifts
transforms by the character `γ ↦ ∏_{r ∈ S} γ r` of the group of signs, then the class
`∑_{r ∈ S} (g r)^* w₁(p r)` of `H¹(Y; 𝔽₂)` is zero: the sign of the function trivializes the double
cover of this character. -/
theorem sum_pull_w₁_eq_zero (S : Finset κ) {φ : LiftSpace p g → ℝ} (hφ : Continuous φ)
    (hodd : ∀ γ z, φ (LiftSpace.act hp γ z) = charSign S γ * φ z) (hne : ∀ z, φ z ≠ 0) :
    ∑ r ∈ S, pull (g r) R 1 (w₁ (hp r)) = 0 := by
  let l (r : κ) := chosenLabel (hp r)
  -- The sum of the labels, corrected by the sign of `φ`, is defined on `Y`.
  let c (z : LiftSpace p g) : F := signLabel (φ z) + ∑ r ∈ S, (l r).value (z.lift r)
  have hc (γ : κ → ℤˣ) (z : LiftSpace p g) : c (LiftSpace.act hp γ z) = c z := by
    have h2 : ∀ a : F, a + a = 0 := by decide
    simp only [c, hodd, charSign_eq, LiftSpace.lift_act, Label.value_smul,
      Finset.sum_add_distrib]
    rw [signLabel_unit_mul _ (hne z), signBit_prod]
    linear_combination h2 (∑ r ∈ S, signBit (γ r))
  let corr (y : Y) : F := c (LiftSpace.surjective_base hp y).choose
  have hcorr (z : LiftSpace p g) : corr z.base = c z := by
    obtain ⟨γ, hγ⟩ := LiftSpace.exists_act_eq hp
      (LiftSpace.surjective_base hp z.base).choose_spec.symm
    exact (congrArg c hγ).trans (hc γ z)
  have hz : cl _ (∑ r ∈ S, mapZ (singMap (g r)) (cocycle (hp r) (l r))) =
      ∑ r ∈ S, pull (g r) R 1 (w₁ (hp r)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun r _ => (map_cl (singMap (g r)) _).symm
  rw [← hz]
  refine (cl_eq_cl (z' := 0) corr fun s => ?_).trans (map_zero _)
  obtain ⟨t, rfl⟩ := LiftSpace.exists_lift_edge (g := g) hp s
  have hr (r : κ) : edge (mapZ (singMap (g r)) (cocycle (hp r) (l r)))
      ((singMap LiftSpace.base).app _ t) =
        (l r).value ((lst t).lift r) - (l r).value ((fst t).lift r) := by
    rw [edge_map, ← singMap_eq_of_comp (f := LiftSpace.lift r) (g := p r) (LiftSpace.apply_lift r),
      edge_cocycle, parity_lift, target_map, source_map]
  rw [edge_zero, Pi.zero_apply, sub_zero, edge_sum, Finset.sum_congr rfl fun r _ => hr r,
    target_map, source_map, hcorr, hcorr, Finset.sum_sub_distrib]
  simp only [c]
  rw [signLabel_lst_eq hφ hne]
  ring

/-- The product of classes of degree one, in the cohomology ring. -/
theorem cls_prod {X : Type} [TopologicalSpace X] {N : ℕ} (a : Fin N → H X 1) :
    cls N (prod a) = ∏ i, cls 1 (a i) := by
  induction N with
  | zero => exact cls_one
  | succ N ih =>
    rw [Fin.prod_univ_succ, ← ih fun i => a i.succ, cls_mul (show 1 + N = N + 1 by omega)]
    rfl

/-- **Common zeros of odd functions.** Let `φ i`, `i ∈ ι`, be finitely many continuous functions on
the space of lifts such that `φ i` transforms by the character `γ ↦ ∏_{r ∈ S i} γ r`. If the
product over `i` of the classes `∑_{r ∈ S i} (g r)^* w₁(p r)` is not zero in `H*(Y; 𝔽₂)`, then the
functions have a common zero. -/
theorem exists_forall_eq_zero [Finite κ] {ι : Type*} [Fintype ι] (S : ι → Finset κ)
    {φ : ι → LiftSpace p g → ℝ} (hφ : ∀ i, Continuous (φ i))
    (hodd : ∀ i γ z, φ i (LiftSpace.act hp γ z) = charSign (S i) γ * φ i z)
    (h : ∏ i, ∑ r ∈ S i, pullRing (g r) (cls 1 (w₁ (hp r))) ≠ 0) : ∃ z, ∀ i, φ i z = 0 := by
  by_contra! hno
  refine h ?_
  let e := (Fintype.equivFin ι).symm
  let a (i : ι) : H Y 1 := ∑ r ∈ S i, pull (g r) R 1 (w₁ (hp r))
  have ha (i : ι) : ∑ r ∈ S i, pullRing (g r) (cls 1 (w₁ (hp r))) = cls 1 (a i) := by
    simp only [a, map_sum, pullRing_cls]
  let U (i : ι) : TopologicalSpace.Opens Y :=
    ⟨LiftSpace.base '' {z | φ i z ≠ 0},
      LiftSpace.isOpenMap_base hp _ (isOpen_ne_fun (hφ i) continuous_const)⟩
  have hres (i : ι) : res (U i : Set Y) (a i) = 0 := by
    let g' (r : κ) : C(U i, B r) := (g r).comp (ContinuousMap.subtypeVal (U i : Set Y))
    let j : LiftSpace p g' → LiftSpace p g := fun z => ⟨(z.base.1, z.1.2), z.2⟩
    have hj : Continuous j := Continuous.subtype_mk
      ((continuous_subtype_val.comp LiftSpace.base.continuous).prodMk
        (continuous_snd.comp continuous_subtype_val)) _
    have hne (z : LiftSpace p g') : φ i (j z) ≠ 0 := by
      obtain ⟨z', hz', h1⟩ := z.base.2
      obtain ⟨γ, hγ⟩ := LiftSpace.exists_act_eq hp (z := z') (z' := j z) h1
      rw [hγ, hodd]
      exact mul_ne_zero (charSign_ne_zero _ _) hz'
    have := sum_pull_w₁_eq_zero (g := g') hp (S i) ((hφ i).comp hj)
      (fun γ z => hodd i γ (j z)) hne
    refine Eq.trans ?_ this
    rw [map_sum]
    exact Finset.sum_congr rfl fun r _ => (Postnikov.pull_comp _ _ _ _ _).symm
  rw [Finset.prod_congr rfl fun i _ => ha i, ← Equiv.prod_comp e, ← cls_prod,
    prod_zero_of_cover (fun i => a (e i)) (fun i => U (e i)) (fun y => ?_) fun i => hres (e i),
    map_zero]
  obtain ⟨z, rfl⟩ := LiftSpace.surjective_base (g := g) hp y
  obtain ⟨i, hi⟩ := hno z
  exact ⟨e.symm i, z, by rwa [e.apply_symm_apply], rfl⟩

end Vanishing

end TopComb.MassAssignments
