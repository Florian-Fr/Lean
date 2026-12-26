module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.Discrete
public import TopComb.ConfigurationBundle.EquivariantStiefel
public import TopComb.GraphConfiguration.Realization
public import TopComb.GraphConfiguration.StratifyingPoset

/-!
# Configurations of points on an interval and on a circle

## Main results

* `TopComb.nonempty_homotopyEquiv_configuration_convex`: the space of `n` ordered points on an
  infinite convex subset of the real line, for example an interval, is homotopy equivalent to a
  discrete space with `n!` points; the components are given by the orders of the points
  (`TopComb.contractibleSpace_orderChamber`).
* `TopComb.nonempty_homotopyEquiv_configuration_circle`: the space of `n + 1` ordered points on the
  circle is homotopy equivalent to `n!` disjoint circles.
* `TopComb.Multigraph.intervalHomeomorph`, `TopComb.Multigraph.circleHomeomorph`: the realization of
  the graph with one edge and two vertices is the unit interval, and the realization of the graph
  with one loop is the circle.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace TopComb.InverseBundle
open scoped ContinuousMap

namespace TopComb

/-! ### Points on an interval -/

section Interval

variable {S : Set ℝ} {n : ℕ}

/-- The configurations on a subset of the line with the order given by a permutation. -/
def orderChamber (S : Set ℝ) (σ : Equiv.Perm (Fin n)) : Set (OrderedConfiguration S n) :=
  {x | StrictMono (x.point ∘ σ)}

theorem isOpen_orderChamber (σ : Equiv.Perm (Fin n)) : IsOpen (orderChamber S σ) := by
  have h : orderChamber S σ = ⋂ i, ⋂ j, {x | i < j → x.point (σ i) < x.point (σ j)} := by
    ext x
    simp only [orderChamber, mem_ofPred_eq, mem_iInter]
    exact Iff.rfl
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i < j
  · simp only [hij, true_imp_iff]
    exact isOpen_lt (OrderedConfiguration.continuous_point _)
      (OrderedConfiguration.continuous_point _)
  · simp [hij]

/-- **The configurations with a given order form a contractible set.** -/
theorem contractibleSpace_orderChamber (hS : Convex ℝ S) (hS' : S.Infinite)
    (σ : Equiv.Perm (Fin n)) : ContractibleSpace (orderChamber S σ) := by
  let C : Set (Fin n → ℝ) := {y | (∀ i, y i ∈ S) ∧ StrictMono (y ∘ σ)}
  have hC : Convex ℝ C := by
    rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ a b ha hb hab
    refine ⟨fun i => hS (hy i) (hz i) ha hb hab, fun i j hij => ?_⟩
    have h1 := hy' hij
    have h2 := hz' hij
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 ha, mul_le_mul_of_nonneg_left h2.le hb]
  have hne : C.Nonempty := by
    obtain ⟨t, ht, hn⟩ := hS'.exists_subset_card_eq n
    refine ⟨t.orderEmbOfFin hn ∘ σ.symm, fun i => ht (t.orderEmbOfFin_mem hn _), ?_⟩
    rw [Function.comp_assoc, Equiv.symm_comp_self]
    exact (t.orderEmbOfFin hn).strictMono
  have := hC.contractibleSpace hne
  let e : orderChamber S σ ≃ₜ C :=
    { toFun := fun x => ⟨fun i => x.1.point i, fun i => (x.1.point i).2, fun _ _ h => x.2 h⟩
      invFun := fun y => ⟨⟨fun i => ⟨y.1 i, y.2.1 i⟩, fun i j h => by
        have h1 := y.2.2.injective.comp σ.symm.injective
        rw [Function.comp_assoc, Equiv.self_comp_symm] at h1
        exact h1 (congrArg Subtype.val h)⟩, fun _ _ h => y.2.2 h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_pi fun i => continuous_subtype_val.comp
        ((OrderedConfiguration.continuous_point i).comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact Continuous.subtype_mk (continuous_pi fun i =>
          ((continuous_apply i).comp continuous_subtype_val).subtype_mk _) _ }
  exact e.contractibleSpace

/-- Every configuration on the line has exactly one order. -/
theorem existsUnique_mem_orderChamber (x : OrderedConfiguration S n) :
    ∃! σ, x ∈ orderChamber S σ := by
  have h1 : StrictMono (x.point ∘ Tuple.sort x.point) :=
    (Tuple.monotone_sort x.point).strictMono_of_injective
      (x.point_injective.comp (Tuple.sort x.point).injective)
  refine ⟨_, h1, fun τ hτ => ?_⟩
  have h2 := Tuple.unique_monotone h1.monotone (StrictMono.monotone hτ)
  exact Equiv.ext fun i => x.point_injective (congrFun h2.symm i)

/-- **Points on an interval.** The space of `n` ordered points on an infinite convex subset of the
real line is homotopy equivalent to a discrete space with `n!` points. -/
theorem nonempty_homotopyEquiv_configuration_convex (hS : Convex ℝ S) (hS' : S.Infinite) (n : ℕ) :
    Nonempty (OrderedConfiguration S n ≃ₕ Fin n.factorial) := by
  let e : Equiv.Perm (Fin n) ≃ Fin n.factorial :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])
  have hm : MetrizableSpace (OrderedConfiguration S n) :=
    (Topology.IsEmbedding.subtypeVal (p := (Function.Injective : (Fin n → S) →
      Prop))).metrizableSpace
  let s : OrderedConfiguration S n → Equiv.Perm (Fin n) := fun x =>
    (existsUnique_mem_orderChamber x).choose
  have hs : ∀ x σ, s x = σ ↔ x ∈ orderChamber S σ := fun x σ => by
    have h := (existsUnique_mem_orderChamber x).choose_spec
    refine ⟨?_, fun h' => (h.2 σ h').symm⟩
    rintro rfl
    exact h.1
  let f : C(OrderedConfiguration S n, Fin n.factorial) :=
    ⟨fun x => e (s x), continuous_discrete_rng.2 fun k => by
      convert isOpen_orderChamber (S := S) (e.symm k) using 1
      ext x
      rw [← hs, mem_preimage, mem_singleton_iff, Equiv.eq_symm_apply]⟩
  let _ : PartialOrder (Equiv.Perm (Fin n)) :=
    { le := Eq
      le_refl := fun _ => rfl
      le_trans := fun _ _ _ => Eq.trans
      le_antisymm := fun _ _ h _ => h }
  obtain ⟨g, -⟩ := StratifyingPoset.exists_homotopyEquiv f (P := Equiv.Perm (Fin n))
    (U := fun σ => {e σ}) (fun _ => isOpen_discrete _) (fun σ τ h => by
      obtain rfl : σ = τ := h
      exact le_rfl)
    (fun σ τ k hk hk' => ⟨σ, le_rfl, (e.injective ((mem_singleton_iff.1 hk).symm.trans
      (mem_singleton_iff.1 hk'))).symm, hk⟩)
    (eq_univ_of_forall fun k => mem_iUnion.2 ⟨e.symm k, (e.apply_symm_apply k).symm⟩) fun σ => by
      have h1 : f ⁻¹' {e σ} = orderChamber S σ := by
        ext x
        rw [← hs, mem_preimage, mem_singleton_iff]
        exact e.injective.eq_iff
      have h2 := contractibleSpace_orderChamber (n := n) hS hS' σ
      rw [← h1] at h2
      exact isHomotopyEquivOn_of_contractibleSpace f fun _ hx => hx
  exact ⟨g⟩

end Interval

/-! ### Points on a circle -/

/-- A homeomorphism induces a homeomorphism of configuration spaces. -/
def configurationCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (n : ℕ) : OrderedConfiguration X n ≃ₜ OrderedConfiguration Y n where
  toFun x := ⟨fun i => e (x.point i), e.injective.comp x.point_injective⟩
  invFun y := ⟨fun i => e.symm (y.point i), e.symm.injective.comp y.point_injective⟩
  left_inv x := Subtype.ext (funext fun i => e.symm_apply_apply (x.point i))
  right_inv y := Subtype.ext (funext fun i => e.apply_symm_apply (y.point i))
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun i => e.continuous.comp (OrderedConfiguration.continuous_point i)) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun i => e.symm.continuous.comp (OrderedConfiguration.continuous_point i)) _

theorem eq_one_of_arg_eq_pi {z : Circle}
    (h : Complex.arg ((Circle.exp (-Real.pi) * z : Circle) : ℂ) = Real.pi) : z = 1 := by
  have h1 := Circle.exp_arg (Circle.exp (-Real.pi) * z)
  rw [h, Circle.exp_neg, eq_inv_mul_iff_mul_eq, ← Circle.exp_add, ← two_mul,
    Circle.exp_two_pi] at h1
  exact h1.symm

/-- The circle without a point is an open interval. -/
def punctureHomeomorph : Ioo (-Real.pi) Real.pi ≃ₜ {z : Circle // z ≠ 1} where
  toFun t := ⟨Circle.exp (t + Real.pi), fun h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    have h1 := t.2.1
    have h2 := t.2.2
    have h3 : (0 : ℝ) < m := by
      by_contra! h3
      nlinarith [Real.pi_pos]
    have h4 : (m : ℝ) < 1 := by
      by_contra! h4
      nlinarith [Real.pi_pos]
    have h5 : 0 < m := by exact_mod_cast h3
    have h6 : m < 1 := by exact_mod_cast h4
    omega⟩
  invFun z := ⟨Complex.arg ((Circle.exp (-Real.pi) * z.1 : Circle) : ℂ),
    Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne fun h => z.2 (eq_one_of_arg_eq_pi h)⟩
  left_inv t := Subtype.ext (by
    change Complex.arg ((Circle.exp (-Real.pi) * Circle.exp (t + Real.pi) : Circle) : ℂ) = t
    rw [← Circle.exp_add, neg_add_cancel_comm_assoc]
    exact Circle.arg_exp t.2.1 t.2.2.le)
  right_inv z := Subtype.ext (by
    change Circle.exp (Complex.arg _ + Real.pi) = z.1
    rw [Circle.exp_add, Circle.exp_arg, mul_right_comm, ← Circle.exp_add, neg_add_cancel,
      Circle.exp_zero, one_mul])
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun z => ?_) _
    refine ContinuousAt.comp (Complex.continuousAt_arg ?_)
      (f := fun z : {z : Circle // z ≠ 1} => ((Circle.exp (-Real.pi) * z.1 : Circle) : ℂ))
      (by fun_prop)
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => z.2 (eq_one_of_arg_eq_pi h),
      Circle.coe_ne_zero _⟩

/-- The first point of a configuration on a topological group can be moved to the neutral
element. -/
def configurationGroupHomeomorph (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) : OrderedConfiguration G (n + 1) ≃ₜ G × OrderedConfiguration {g : G // g ≠ 1} n where
  toFun x := (x.point 0, ⟨fun i => ⟨(x.point 0)⁻¹ * x.point i.succ, fun h =>
    (Fin.succ_ne_zero i) (x.point_injective (inv_mul_eq_one.1 h)).symm⟩, fun i j h =>
      Fin.succ_injective n (x.point_injective (mul_left_cancel (congrArg Subtype.val h)))⟩)
  invFun y := ⟨Fin.cons y.1 fun i => y.1 * (y.2.point i).1,
    Fin.cons_injective_iff.2 ⟨by
      rintro ⟨i, hi⟩
      exact (y.2.point i).2 (mul_eq_left.1 hi), fun i j h =>
        y.2.point_injective (Subtype.ext (mul_left_cancel h))⟩⟩
  left_inv x := Subtype.ext (funext fun i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact mul_inv_cancel_left _ _)
  right_inv y := Prod.ext rfl (Subtype.ext (funext fun i => Subtype.ext
    (inv_mul_cancel_left _ _)))
  continuous_toFun := by
    refine (OrderedConfiguration.continuous_point 0).prodMk
      (Continuous.subtype_mk (continuous_pi fun i => Continuous.subtype_mk ?_ _) _)
    exact (OrderedConfiguration.continuous_point 0).inv.mul
      (OrderedConfiguration.continuous_point i.succ)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ i => exact continuous_fst.mul (continuous_subtype_val.comp
        ((OrderedConfiguration.continuous_point i).comp continuous_snd))

/-- **Points on a circle.** The space of `n + 1` ordered points on the circle is homotopy equivalent
to `n!` disjoint circles. -/
theorem nonempty_homotopyEquiv_configuration_circle (n : ℕ) :
    Nonempty (OrderedConfiguration Circle (n + 1) ≃ₕ Circle × Fin n.factorial) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_configuration_convex (convex_Ioo (-Real.pi) Real.pi)
    (Ioo_infinite (by linarith [Real.pi_pos])) n
  exact ⟨(configurationGroupHomeomorph Circle n).toHomotopyEquiv.trans
    ((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr
      ((configurationCongr punctureHomeomorph n).symm.toHomotopyEquiv.trans e))⟩

/-! ### The graphs with one edge -/

namespace Multigraph

/-- The graph with two vertices and one edge. -/
def intervalGraph : Multigraph Bool Unit := ⟨fun _ b => b⟩

/-- The graph with one vertex and one loop. -/
def loopGraph : Multigraph Unit Unit := ⟨fun _ _ => ()⟩

/-- **The realization of the graph with one edge and two vertices is the unit interval.** -/
def intervalHomeomorph : Icc (0 : ℝ) 1 ≃ₜ intervalGraph.Realization := by
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun t : Icc (0 : ℝ) 1 => intervalGraph.char () t) ⟨?_, ?_⟩)
    ((continuous_char ()).comp continuous_subtype_val)
  · rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    have key : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∧ intervalGraph.char () t = .vertex false ∨
        t = 1 ∧ intervalGraph.char () t = .vertex true ∨ t ∈ Ioo (0 : ℝ) 1 := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | h0
      · exact Or.inl ⟨rfl, char_zero _⟩
      rcases ht.2.eq_or_lt with rfl | h1
      · exact Or.inr (Or.inl ⟨rfl, char_one _⟩)
      · exact Or.inr (Or.inr ⟨h0, h1⟩)
    refine Subtype.ext ?_
    change intervalGraph.char () s = intervalGraph.char () t at h
    rcases key s hs with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | h1 <;>
      rcases key t ht with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | h2
    · rfl
    · rw [h1, h2] at h; cases vertex_injective h
    · rw [h1] at h; exact absurd h.symm (char_ne_vertex h2 _)
    · rw [h1, h2] at h; cases vertex_injective h
    · rfl
    · rw [h1] at h; exact absurd h.symm (char_ne_vertex h2 _)
    · rw [h2] at h; exact absurd h (char_ne_vertex h1 _)
    · rw [h2] at h; exact absurd h (char_ne_vertex h1 _)
    · exact ((char_eq_char_iff h1 h2).1 h).2
  · intro x
    rcases eq_vertex_or_eq_char x with ⟨v, rfl⟩ | ⟨e, t, ht, rfl⟩
    · cases v
      exacts [⟨⟨0, by simp⟩, char_zero _⟩, ⟨⟨1, by simp⟩, char_one _⟩]
    · exact ⟨⟨t, Ioo_subset_Icc_self ht⟩, rfl⟩

/-- The map from the realization of the graph with one loop to the circle. -/
def loopMap : loopGraph.Realization → Circle
  | .vertex _ => 1
  | .edge _ t => Circle.exp (2 * Real.pi * t)

theorem loopMap_char {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (e : Unit) :
    loopMap (loopGraph.char e t) = Circle.exp (2 * Real.pi * t) := by
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [char_zero, mul_zero, Circle.exp_zero]
    rfl
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [char_one, mul_one, Circle.exp_two_pi]
    rfl
  · rw [char_of_mem ⟨h0, h1⟩]
    rfl

/-- **The realization of the graph with one loop is the circle.** -/
def circleHomeomorph : loopGraph.Realization ≃ₜ Circle := by
  have hexp : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) → s = t := by
    intro s hs t ht h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h1 : s = t + m := by
      have h2 : (2 * Real.pi) * s = (2 * Real.pi) * (t + m) := by linarith
      exact mul_left_cancel₀ (by positivity) h2
    have h3 : (-1 : ℝ) < m := by linarith [hs.1, ht.2]
    have h4 : (m : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h5 : -1 < m := by exact_mod_cast h3
    have h6 : m < 1 := by exact_mod_cast h4
    obtain rfl : m = 0 := by omega
    simpa using h1
  have hpt : ∀ x : loopGraph.Realization, ∃ t ∈ Ico (0 : ℝ) 1, x = loopGraph.char () t := by
    intro x
    rcases eq_vertex_or_eq_char x with ⟨v, rfl⟩ | ⟨e, t, ht, rfl⟩
    · exact ⟨0, by simp, (char_zero _).symm⟩
    · exact ⟨t, Ioo_subset_Ico_self ht, rfl⟩
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective loopMap ⟨?_, ?_⟩)
    (continuous_of_continuousOn (g := fun _ t => Circle.exp (2 * Real.pi * t))
      (fun _ => by fun_prop) fun e t ht => loopMap_char ht e)
  · intro x y h
    obtain ⟨s, hs, rfl⟩ := hpt x
    obtain ⟨t, ht, rfl⟩ := hpt y
    rw [loopMap_char (Ico_subset_Icc_self hs), loopMap_char (Ico_subset_Icc_self ht)] at h
    rw [hexp s hs t ht h]
  · intro z
    obtain ⟨r, rfl⟩ := Circle.exp_surjective z
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    refine ⟨loopGraph.char () (Int.fract (r / (2 * Real.pi))), ?_⟩
    rw [loopMap_char ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Circle.exp_eq_exp]
    refine ⟨-⌊r / (2 * Real.pi)⌋, ?_⟩
    rw [Int.fract]
    push_cast
    field_simp
    ring

/-- **Points on the graph with one edge**: the space of `n` ordered points is homotopy equivalent to
a discrete space with `n!` points. -/
theorem nonempty_homotopyEquiv_intervalGraph (n : ℕ) :
    Nonempty (OrderedConfiguration intervalGraph.Realization n ≃ₕ Fin n.factorial) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_configuration_convex (convex_Icc (0 : ℝ) 1)
    (Icc_infinite one_pos) n
  exact ⟨(configurationCongr intervalHomeomorph n).symm.toHomotopyEquiv.trans e⟩

/-- **Points on the graph with one loop**: the space of `n + 1` ordered points is homotopy
equivalent to `n!` disjoint circles. -/
theorem nonempty_homotopyEquiv_loopGraph (n : ℕ) :
    Nonempty (OrderedConfiguration loopGraph.Realization (n + 1) ≃ₕ
      Circle × Fin n.factorial) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_configuration_circle n
  exact ⟨(configurationCongr circleHomeomorph (n + 1)).toHomotopyEquiv.trans e⟩

end Multigraph

end TopComb
