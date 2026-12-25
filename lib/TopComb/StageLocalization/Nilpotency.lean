module

public import TopComb.ClassifyingSpaces.Circle.NumerableThom
public import TopComb.Cohomology.BorelLocalization
public import TopComb.StageLocalization.SupportedClasses

/-!
# Products with a class that vanishes on the members of an open cover

Let `e ∈ H²(W)` vanish on the open sets `V₀, …, V_{M-1}` and let `a ∈ H^i(W)` vanish on an open set
`U` such that `U` and the sets `V_j` cover `W`. Then `a ⌣ e^M = 0`.

* `TopComb.StageLocalization.VanishesOn`: vanishing on a subset;
* `TopComb.StageLocalization.vanishesOn_iUnion`: vanishing on a disjoint union of open sets;
* `TopComb.StageLocalization.cupPow`: the products `a ⌣ e^j`;
* `TopComb.StageLocalization.cupPow_eq_zero_of_cover`: the statement above.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti

namespace TopComb.StageLocalization

variable {K : Type} [CommRing K] {W X : Type} [TopologicalSpace W] [TopologicalSpace X] {n : ℕ}

/-- The class `a` of `W` restricts to zero on the subset `A`. -/
def VanishesOn (A : Set W) (a : CohomologyGroup K (TopCat.of W) n) : Prop :=
  pull (ContinuousMap.subtypeVal A) n a = 0

/-- A class that vanishes on `A` vanishes on every space that is mapped to `A`. -/
theorem VanishesOn.pull_eq_zero {A : Set W} {a : CohomologyGroup K (TopCat.of W) n}
    (h : VanishesOn A a) (f : C(X, W)) (hf : ∀ x, f x ∈ A) : pull f n a = 0 := by
  let g : C(X, A) := ⟨fun x ↦ ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩
  rw [show f = (ContinuousMap.subtypeVal A).comp g from rfl, pull_comp, h, map_zero]

/-- Vanishing passes to smaller subsets. -/
theorem VanishesOn.mono {A B : Set W} {a : CohomologyGroup K (TopCat.of W) n}
    (h : VanishesOn B a) (hAB : A ⊆ B) : VanishesOn A a :=
  h.pull_eq_zero _ fun x ↦ hAB x.2

/-- A class that vanishes on the whole space is zero. -/
theorem VanishesOn.eq_zero {a : CohomologyGroup K (TopCat.of W) n}
    (h : VanishesOn (univ : Set W) a) : a = 0 :=
  (pull_id n a).symm.trans (h.pull_eq_zero (ContinuousMap.id W) fun _ ↦ mem_univ _)

/-- A class whose pullback along an open embedding is zero vanishes on the image. -/
theorem vanishesOn_range {f : C(X, W)} (hf : IsOpenEmbedding f)
    {a : CohomologyGroup K (TopCat.of W) n} (h : pull f n a = 0) : VanishesOn (range f) a := by
  have e : ContinuousMap.subtypeVal (range f) = f.comp (rangeInv hf) := (comp_rangeInv hf).symm
  rw [VanishesOn, e, pull_comp, h, map_zero]

/-- A class that vanishes on disjoint open sets vanishes on their union. -/
theorem vanishesOn_iUnion {ι : Type} {U : ι → Set W} (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise (Function.onFun Disjoint U)) {a : CohomologyGroup K (TopCat.of W) n}
    (h : ∀ i, VanishesOn (U i) a) : VanishesOn (⋃ i, U i) a := by
  have hinj := (bijective_restrict_iUnion_disjoint (K := K) (Y := TopCat.of W)
    (ModuleCat.of K K) (W := U) hU hd n).1
  refine hinj (a₁ := pull (ContinuousMap.subtypeVal (⋃ i, U i)) n a) (a₂ := 0) (funext fun i ↦ ?_)
  let k : C(U i, ↥(⋃ i, U i)) := ⟨inclusion (subset_iUnion U i), continuous_inclusion _⟩
  exact ((pull_comp (ContinuousMap.subtypeVal (⋃ i, U i)) k n a).symm.trans (h i)).trans
    (map_zero (pull k n)).symm

/-- If `a` vanishes on the open set `U` and `e` on the open set `V`, then `a ⌣ e` vanishes on
`U ∪ V`. -/
theorem VanishesOn.cup {p q m : ℕ} (h : p + q = m) {U V : Set W} (hU : IsOpen U) (hV : IsOpen V)
    {a : CohomologyGroup K (TopCat.of W) p} {e : CohomologyGroup K (TopCat.of W) q}
    (ha : VanishesOn U a) (he : VanishesOn V e) : VanishesOn (U ∪ V) (cohomologyCup h a e) := by
  let i := ContinuousMap.subtypeVal (U ∪ V)
  have hcov : (i ⁻¹' U) ∪ (i ⁻¹' V) = univ := eq_univ_of_forall fun x ↦ x.2
  rw [VanishesOn, pull_cup]
  refine singularCup_eq_zero_of_union (ModuleCat.of K K) (hU.preimage i.continuous)
    (hV.preimage i.continuous) hcov h _ _ ?_ ?_
  · exact (pull_comp i (ContinuousMap.subtypeVal (i ⁻¹' U)) p a).symm.trans
      (ha.pull_eq_zero _ fun x ↦ x.2)
  · exact (pull_comp i (ContinuousMap.subtypeVal (i ⁻¹' V)) q e).symm.trans
      (he.pull_eq_zero _ fun x ↦ x.2)

/-- The product `a ⌣ e^j ∈ H^{n+2j}` of a class `a ∈ H^n` with a power of a class `e ∈ H²`. -/
def cupPow (e : CohomologyGroup K (TopCat.of W) 2) (a : CohomologyGroup K (TopCat.of W) n) :
    ∀ j : ℕ, CohomologyGroup K (TopCat.of W) (n + 2 * j)
  | 0 => a
  | j + 1 => cohomologyCup (rfl : n + 2 * j + 2 = n + 2 * (j + 1)) (cupPow e a j) e

/-- **Nilpotency from an open cover.** Let `a` vanish on the open set `U` and let `e ∈ H²(W)` vanish
on the open sets `V_j`, `j < M`. If `U` and the sets `V_j`, `j < M`, cover `W`, then
`a ⌣ e^M = 0`. -/
theorem cupPow_eq_zero_of_cover {U : Set W} (hU : IsOpen U) {V : ℕ → Set W}
    (hV : ∀ j, IsOpen (V j)) {a : CohomologyGroup K (TopCat.of W) n}
    {e : CohomologyGroup K (TopCat.of W) 2} (ha : VanishesOn U a) {M : ℕ}
    (he : ∀ j < M, VanishesOn (V j) e) (hcov : ∀ w, w ∈ U ∨ ∃ j < M, w ∈ V j) :
    cupPow e a M = 0 := by
  have key : ∀ j ≤ M, VanishesOn (U ∪ ⋃ i ∈ Iio j, V i) (cupPow e a j) := by
    intro j
    induction j with
    | zero => exact fun _ ↦ ha.mono (by simp)
    | succ j ih =>
      intro hj
      refine ((ih (by omega)).cup rfl (hU.union (isOpen_biUnion fun i _ ↦ hV i)) (hV j)
        (he j (by omega))).mono ?_
      rintro w (hw | hw)
      · exact Or.inl (Or.inl hw)
      · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 hw
        obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
        · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, hi, hwi⟩))
        · exact Or.inr hwi
  refine ((key M le_rfl).mono fun w _ ↦ ?_).eq_zero
  obtain hw | ⟨j, hj, hw⟩ := hcov w
  · exact Or.inl hw
  · exact Or.inr (mem_iUnion₂.2 ⟨j, hj, hw⟩)

/-- If the multiplication with `e` is injective in the degrees `n + 2 i`, `i < j`, then
`a ⌣ e^j = 0` implies `a = 0`. -/
theorem eq_zero_of_cupPow_eq_zero {e : CohomologyGroup K (TopCat.of W) 2}
    {a : CohomologyGroup K (TopCat.of W) n} {j : ℕ}
    (hinj : ∀ i < j, ∀ b : CohomologyGroup K (TopCat.of W) (n + 2 * i),
      cohomologyCup (rfl : n + 2 * i + 2 = n + 2 * (i + 1)) b e = 0 → b = 0)
    (h : cupPow e a j = 0) : a = 0 := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih (fun i hi ↦ hinj i (by omega)) (hinj j (by omega) _ h)

end TopComb.StageLocalization
