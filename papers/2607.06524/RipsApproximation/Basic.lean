module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Basic
public import TopComb.PersistenceModules.PreorderInterleavings
public import TopComb.Simplicial.FiltrationChains

@[expose] public section

/-!
# Simplicial functors, their size, and approximations

The definitions of Section 2 of arXiv:2607.06524.

* `RipsApproximation.chains`, `RipsApproximation.homology`: the persistence modules `C_i F` and
  `H_i(F)` of a functor `F : P ⥤ SCpx`.
* `RipsApproximation.IsFinitelyPresented`, `RipsApproximation.size`: finitely presented functors and
  the size `|F| = β₁(C₀ F) + ∑ i, β₀(C_i F)`.
* `RipsApproximation.IsApproximation`, `RipsApproximation.IsApproximation₂`: `c`-approximations of
  functors on `[0, ∞)` and on `T × [0, ∞)` (Definition 2.4).
* `RipsApproximation.FiniteMetricSpace`, `RipsApproximation.rips`, `RipsApproximation.cech`: the
  Vietoris–Rips filtration and the intrinsic Čech filtration of a finite metric space.
-/

open CategoryTheory TopComb TopComb.PersistenceModules
open TauCeti
open AbstractSimplicialComplex (RealizationCell)
open scoped NNReal

namespace RipsApproximation

universe u

-- The category structure of `T × [0, ∞)` is that of the product order.
attribute [local instance 2000] Preorder.smallCategory

/-- The category of simplicial complexes and simplicial maps. -/
abbrev SCpx : Type 1 := SimplicialComplexCat.{0}

variable {P : Type*} [Preorder P] (k : Type u) [Field k]

/-- The persistence module `C_i F` of the simplicial `i`-chains of a functor `F`. -/
noncomputable abbrev chains (F : P ⥤ SCpx) (i : ℕ) : P ⥤ ModuleCat.{u} k :=
  F ⋙ SimplicialComplexCat.chains k i

/-- The persistence module `H_i(F)` of a functor `F`: simplicial homology with coefficients in `k`
at every index. -/
noncomputable abbrev homology (F : P ⥤ SCpx) (i : ℕ) : P ⥤ ModuleCat.{u} k :=
  F ⋙ SimplicialComplexCat.homology k i

/-- A functor `F : P ⥤ SCpx` is **finitely presented** if `C_i F` is finitely presented for every
`i`, and `C_i F = 0` for sufficiently large `i`. -/
def IsFinitelyPresented (F : P ⥤ SCpx) : Prop :=
  (∀ i, PersistenceModules.IsFinitelyPresented (chains k F i)) ∧
    ∃ N, ∀ i, N ≤ i → ∀ p, Subsingleton ((chains k F i).obj p)

/-- The **size** of a functor: `|F| = β₁(C₀ F) + ∑ i, β₀(C_i F)`. -/
noncomputable def size (F : P ⥤ SCpx) : ℕ := betti₁ (chains k F 0) + ∑ᶠ i, betti₀ (chains k F i)

variable {k} {F : P ⥤ SCpx}

theorem IsFinitelyPresented.finite_support_betti₀ (h : IsFinitelyPresented k F) :
    (Function.support fun i => betti₀ (chains k F i)).Finite := by
  obtain ⟨-, N, hN⟩ := h
  refine (Set.finite_lt_nat N).subset fun i hi => ?_
  by_contra hlt
  exact hi (betti₀_eq_zero_of_subsingleton (hN i (not_lt.1 hlt)))

/-- The number of births of `i`-simplices is at most the size. -/
theorem IsFinitelyPresented.betti₀_le_size (h : IsFinitelyPresented k F) (i : ℕ) :
    betti₀ (chains k F i) ≤ size k F := by
  have hs := h.finite_support_betti₀
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [finsum_eq_sum_of_support_subset _ hs.coe_toFinset.superset]
  by_cases hi : betti₀ (chains k F i) = 0
  · simp [hi]
  · exact Finset.single_le_sum (f := fun i => betti₀ (chains k F i)) (fun _ _ => Nat.zero_le _)
      (hs.mem_toFinset.2 hi)

/-- The complexes of a finitely presented functor are finite. -/
theorem IsFinitelyPresented.finite_carrier (h : IsFinitelyPresented k F) (p : P) :
    Finite (F.obj p).carrier := by
  have h₁ : Module.Finite k ((SimplicialComplexCat.chains k 0).obj (F.obj p)) := (h.1 0).finite p
  have h₂ := Module.Finite.equiv
    (SimplicialComplexCat.chainsIso k 0 (F.obj p)).toLinearEquiv
  have h₃ : Finite (RealizationCell (F.obj p).complex 0) :=
    Module.Finite.finite_basis (R := k) Finsupp.basisSingleOne
  refine Finite.of_injective (fun v => (⟨⟨{v}, (F.obj p).complex.singleton_mem v⟩,
    Finset.card_singleton v⟩ : RealizationCell _ 0))
    fun v w hvw => Finset.singleton_injective (congrArg (fun c => c.1.1) hvw)

/-! ### Approximations -/

/-- The map `r ↦ c * r` of `[0, ∞)`, for `c ≥ 1`. -/
def scaling {c : ℝ≥0} (hc : 1 ≤ c) : Inflation ℝ≥0 where
  toFun r := c * r
  monotone' _ _ h := mul_le_mul_right h c
  le_map _ := le_mul_of_one_le_left zero_le hc

/-- The map `(t, r) ↦ (t, c * r)` of `T × [0, ∞)`, for `c ≥ 1`. -/
def scaling₂ (T : Type*) [Preorder T] {c : ℝ≥0} (hc : 1 ≤ c) : Inflation (T × ℝ≥0) where
  toFun p := (p.1, c * p.2)
  monotone' _ _ h := ⟨h.1, mul_le_mul_right h.2 c⟩
  le_map _ := ⟨le_rfl, le_mul_of_one_le_left zero_le hc⟩

@[simp] theorem scaling_apply {c : ℝ≥0} (hc : 1 ≤ c) (r : ℝ≥0) : scaling hc r = c * r := rfl

@[simp] theorem scaling₂_apply {T : Type*} [Preorder T] {c : ℝ≥0} (hc : 1 ≤ c) (p : T × ℝ≥0) :
    scaling₂ T hc p = (p.1, c * p.2) := rfl

variable (k)

/-- **Definition 2.4 of arXiv:2607.06524** for functors on `[0, ∞)`: `F` is a **`c`-approximation**
to `G` if `H_i(F)` and `H_i(G)` are `c`-interleaved for every `i`. -/
def IsApproximation {c : ℝ≥0} (hc : 1 ≤ c) (F G : ℝ≥0 ⥤ SCpx) : Prop :=
  ∀ i, IsInterleaved (scaling hc) (homology k F i) (homology k G i)

/-- **Definition 2.4 of arXiv:2607.06524** for functors on `T × [0, ∞)`: `F` is a
**`c`-approximation** to `G` if `H_i(F)` and `H_i(G)` are `c`-interleaved for every `i`, with a
shift of the second parameter only. -/
def IsApproximation₂ {T : Type*} [Preorder T] {c : ℝ≥0} (hc : 1 ≤ c) (F G : T × ℝ≥0 ⥤ SCpx) :
    Prop :=
  ∀ i, IsInterleaved (scaling₂ T hc) (homology k F i) (homology k G i)

/-! ### Finite metric spaces and their filtrations -/

/-- A finite metric space. -/
structure FiniteMetricSpace where
  /-- The set of points. -/
  carrier : Type
  /-- The metric. -/
  [metricSpace : MetricSpace carrier]
  /-- The set of points is finite. -/
  [fintype : Fintype carrier]

attribute [instance] FiniteMetricSpace.metricSpace FiniteMetricSpace.fintype

instance : CoeSort FiniteMetricSpace Type := ⟨FiniteMetricSpace.carrier⟩

/-- The number of points of a finite metric space. -/
def FiniteMetricSpace.card (X : FiniteMetricSpace) : ℕ := Fintype.card X

variable (X : FiniteMetricSpace)

/-- The **Vietoris–Rips complex** at scale `r`: the simplices are the nonempty sets of points of
diameter at most `r`. -/
def ripsComplexAt (r : ℝ≥0) : AbstractSimplicialComplex X where
  faces := {σ | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r}
  isRelLowerSet_faces _ h := ⟨h.1, fun _ hs hne => ⟨hne, fun x hx y hy => h.2 x (hs hx) y (hs hy)⟩⟩
  singleton_mem v := by simp

/-- The **intrinsic Čech complex** at scale `r`: the simplices are the nonempty sets `σ` such that
the closed balls of radius `r` with centers in `σ` have a point in common. -/
def cechComplexAt (r : ℝ≥0) : AbstractSimplicialComplex X where
  faces := {σ | σ.Nonempty ∧ ∃ y, ∀ x ∈ σ, y ∈ Metric.closedBall x r}
  isRelLowerSet_faces _ h := ⟨h.1, fun _ hs hne => ⟨hne, h.2.imp fun _ hy x hx => hy x (hs hx)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, v, by simp⟩

variable {X}

theorem mem_ripsComplexAt {r : ℝ≥0} {σ : Finset X} :
    σ ∈ ripsComplexAt X r ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r := Iff.rfl

theorem mem_cechComplexAt {r : ℝ≥0} {σ : Finset X} :
    σ ∈ cechComplexAt X r ↔ σ.Nonempty ∧ ∃ y, ∀ x ∈ σ, y ∈ Metric.closedBall x r := Iff.rfl

variable (X)

theorem ripsComplexAt_mono (r s : ℝ≥0) (h : r ≤ s) : ripsComplexAt X r ≤ ripsComplexAt X s :=
  fun _ hσ => ⟨hσ.1, fun x hx y hy => (hσ.2 x hx y hy).trans h⟩

theorem cechComplexAt_mono (r s : ℝ≥0) (h : r ≤ s) : cechComplexAt X r ≤ cechComplexAt X s :=
  fun _ hσ => ⟨hσ.1, hσ.2.imp fun _ hy x hx => Metric.closedBall_subset_closedBall h (hy x hx)⟩

/-- The **Vietoris–Rips filtration** of a finite metric space. -/
noncomputable def rips : ℝ≥0 ⥤ SCpx :=
  SimplicialComplexCat.ofMonotone (ripsComplexAt X) (ripsComplexAt_mono X)

/-- The **intrinsic Čech filtration** of a finite metric space. -/
noncomputable def cech : ℝ≥0 ⥤ SCpx :=
  SimplicialComplexCat.ofMonotone (cechComplexAt X) (cechComplexAt_mono X)

end RipsApproximation
