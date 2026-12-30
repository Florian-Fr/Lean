module

public import TopComb.PosetSorting.OrderPolytopeVolume
public import TopComb.PosetSorting.CorrelationLowerBasic
public import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volumes after deleting minimal elements

For fixed coordinates on the remaining poset, each missing minimal element can
independently take any value from zero up to the minimum of its upper bounds.
Thus the volume of an order polytope is an integral of products of concave functions
over the order polytope with the minimal elements deleted.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Classical Nat ENNReal

namespace TopComb.PosetSorting

variable {X Q D : Type*} [Fintype X] [Fintype Q] [Fintype D]

section Minimum

/-- Minimum of the coordinates in `A` and the constant `1`. -/
def minCoord (A : Set Q) (z : Q → ℝ) : ℝ :=
  (univ : Finset (Option A)).inf' univ_nonempty (fun a => a.elim 1 fun i => z i)

theorem le_minCoord_iff {A : Set Q} {z : Q → ℝ} {t : ℝ} :
    t ≤ minCoord A z ↔ t ≤ 1 ∧ ∀ a ∈ A, t ≤ z a := by
  simp [minCoord, le_inf'_iff, Option.forall]

theorem minCoord_le_one (A : Set Q) (z : Q → ℝ) : minCoord A z ≤ 1 :=
  (le_minCoord_iff.mp le_rfl).1

theorem minCoord_le {A : Set Q} {a : Q} (ha : a ∈ A) (z : Q → ℝ) :
    minCoord A z ≤ z a :=
  (le_minCoord_iff.mp le_rfl).2 a ha

theorem minCoord_nonneg (A : Set Q) {r : Q → Q → Prop} {z : Q → ℝ}
    (hz : z ∈ orderPolytope r) : 0 ≤ minCoord A z :=
  le_minCoord_iff.mpr ⟨zero_le_one, fun a _ => (hz.1 a).1⟩

@[simp] theorem minCoord_one (A : Set Q) : minCoord A 1 = 1 :=
  le_antisymm (minCoord_le_one A _) (le_minCoord_iff.mpr ⟨le_rfl, fun _ _ => le_rfl⟩)

omit [Fintype Q] in
theorem one_mem_orderPolytope (r : Q → Q → Prop) : (1 : Q → ℝ) ∈ orderPolytope r :=
  ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ => le_rfl⟩

@[fun_prop] theorem continuous_minCoord (A : Set Q) : Continuous (minCoord A) := by
  refine Continuous.finset_inf'_apply (f := fun a : Option A => fun z : Q → ℝ =>
    a.elim 1 fun i => z i) univ_nonempty ?_
  rintro (_ | a) _
  · exact continuous_const
  · exact continuous_apply a.val

theorem concaveOn_minCoord (A : Set Q) {K : Set (Q → ℝ)} (hk : Convex ℝ K) :
    ConcaveOn ℝ K (minCoord A) := by
  refine ⟨hk, ?_⟩
  intro z _ w _ c d hc hd hcd
  rw [le_minCoord_iff]
  constructor
  · calc
      _ ≤ c * 1 + d * 1 := add_le_add (mul_le_mul_of_nonneg_left (minCoord_le_one _ _) hc)
        (mul_le_mul_of_nonneg_left (minCoord_le_one _ _) hd)
      _ = 1 := by rw [mul_one, mul_one, hcd]
  · intro a ha
    exact add_le_add (mul_le_mul_of_nonneg_left (minCoord_le ha z) hc)
      (mul_le_mul_of_nonneg_left (minCoord_le ha w) hd)

end Minimum

section Fiber

variable (r : X → X → Prop) (e : Q ⊕ D ≃ X)

private def merge : (Q → ℝ) × (D → ℝ) → (X → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) e ∘
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Q ⊕ D => ℝ)).symm

omit [Fintype X] [Fintype Q] [Fintype D] in
private theorem merge_left (z : Q → ℝ) (t : D → ℝ) (a : Q) :
    merge e (z, t) (e (.inl a)) = z a := by
  rw [merge, Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

omit [Fintype X] [Fintype Q] [Fintype D] in
private theorem merge_right (z : Q → ℝ) (t : D → ℝ) (i : D) :
    merge e (z, t) (e (.inr i)) = t i := by
  rw [merge, Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

omit [Fintype X] [Fintype D] in
/-- Deleting the minimal points indexed by `D` leaves a box over each point of the
smaller order polytope. Its side lengths are capped minima of the retained coordinates. -/
private theorem mem_merge (hm : ∀ i a, r a (e (.inr i)) → a = e (.inr i))
    (z : Q → ℝ) (t : D → ℝ) :
    merge e (z, t) ∈ orderPolytope r ↔
      z ∈ orderPolytope (fun a b => r (e (.inl a)) (e (.inl b))) ∧
      t ∈ Set.Icc 0 (fun i => minCoord {a | r (e (.inr i)) (e (.inl a))} z) := by
  constructor
  · intro h
    refine ⟨⟨fun a => ?_, fun a b hab => ?_⟩, fun i => ?_, fun i => le_minCoord_iff.mpr ?_⟩
    · simpa only [merge_left] using h.1 (e (.inl a))
    · simpa only [merge_left] using h.2 _ _ hab
    · simpa only [merge_right, Pi.zero_apply] using (h.1 (e (.inr i))).1
    · refine ⟨?_, fun a ha => ?_⟩
      · simpa only [merge_right] using (h.1 (e (.inr i))).2
      · simpa only [merge_left, merge_right] using h.2 (e (.inr i)) (e (.inl a)) ha
  · rintro ⟨hz, ht₁, ht₂⟩
    refine ⟨e.forall_congr_right.1 ?_, fun a => e.forall_congr_right.1 ?_⟩
    · rintro (a | i)
      · rw [merge_left]
        exact hz.1 a
      · rw [merge_right]
        exact ⟨ht₁ i, (ht₂ i).trans (minCoord_le_one _ _)⟩
    · rintro (b | i) hab
      · obtain ⟨a | j, rfl⟩ := e.surjective a
        · rw [merge_left, merge_left]
          exact hz.2 _ _ hab
        · rw [merge_left, merge_right]
          exact (ht₂ j).trans (minCoord_le hab z)
      · rw [hm i a hab]

/-- Integrating out any finite family of minimal elements of an order polytope. -/
theorem volume_orderPolytope_minima (hm : ∀ i a, r a (e (.inr i)) → a = e (.inr i)) :
    volume.real (orderPolytope r) =
      ∫ z in orderPolytope (fun a b => r (e (.inl a)) (e (.inl b))),
        ∏ i, minCoord {a | r (e (.inr i)) (e (.inl a))} z := by
  let K := orderPolytope (fun a b => r (e (.inl a)) (e (.inl b)))
  let u (i : D) := minCoord {a | r (e (.inr i)) (e (.inl a))}
  have hK : MeasurableSet K := measurableSet_orderPolytope _
  have hc : Continuous (fun z => ∏ i, u i z) :=
    continuous_finsetProd _ (fun i _ => continuous_minCoord _)
  have hnonneg : 0 ≤ᵐ[volume.restrict K] (fun z => ∏ i, u i z) :=
    (ae_restrict_mem hK).mono fun _ hz => prod_nonneg fun _ _ => minCoord_nonneg _ hz
  have hp : MeasurePreserving (merge e) (volume.prod volume) volume :=
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Q ⊕ D => ℝ))
  have hP := measurableSet_orderPolytope r
  rw [measureReal_def, ← hp.measure_preimage hP.nullMeasurableSet,
    Measure.prod_apply (hP.preimage hp.measurable),
    integral_eq_lintegral_of_nonneg_ae hnonneg hc.aestronglyMeasurable,
    ← lintegral_indicator hK]
  congr 1
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ K
  · have hbox : Prod.mk z ⁻¹' (merge e ⁻¹' orderPolytope r) =
        Set.Icc 0 (fun i => u i z) := by
      ext t
      exact (mem_merge r e hm z t).trans (and_iff_right hz)
    rw [Set.indicator_of_mem hz, hbox, Real.volume_Icc_pi,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => minCoord_nonneg _ hz)]
    simp only [Pi.zero_apply, sub_zero, u]
  · have hempty : Prod.mk z ⁻¹' (merge e ⁻¹' orderPolytope r) = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun t ht => hz ((mem_merge r e hm z t).mp ht).1
    rw [Set.indicator_of_notMem hz, hempty, measure_empty]

end Fiber

section TwoMinima

variable [DecidableEq X] (r : X → X → Prop) {x y : X}

private theorem card_remaining (S : Finset X) :
    Fintype.card {z // z ∉ S} = Fintype.card X - #S :=
  (Fintype.card_subtype_compl (· ∈ S)).trans (by rw [Fintype.card_coe])

/-- Integrating out two distinct minimal elements gives the integral of a product. -/
theorem volume_orderPolytope_two_minima
    (hx : ∀ z, r z x → z = x) (hy : ∀ z, r z y → z = y) (hxy : x ≠ y) :
    volume.real (orderPolytope r) =
      ∫ z in orderPolytope (deleteSet r {x, y}),
        minCoord {a | r x a.val} z * minCoord {a | r y a.val} z := by
  let S : Finset X := {x, y}
  let f : {z // z ∉ S} ⊕ Bool → X := Sum.elim Subtype.val (fun i => if i then x else y)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card, Fintype.card_sum, Fintype.card_bool,
      card_remaining]
    constructor
    · intro a
      by_cases h : a ∈ S
      · rcases mem_insert.mp h with h | h
        · exact ⟨.inr true, h.symm⟩
        · exact ⟨.inr false, (mem_singleton.mp h).symm⟩
      · exact ⟨.inl ⟨a, h⟩, rfl⟩
    · rw [← show #S = 2 from card_pair hxy]
      exact Nat.sub_add_cancel (card_le_univ S)
  let e := Equiv.ofBijective f hf
  have hmin (i : Bool) (a : X) : r a (e (.inr i)) → a = e (.inr i) := by
    cases i
    · exact hy a
    · exact hx a
  have h := volume_orderPolytope_minima r e hmin
  simp only [Fintype.prod_bool] at h
  exact h

/-- Deleting just one point gives the integral of the length corresponding to the other.
The explicit pair `S` allows application with either ordering of the two points. -/
theorem volume_orderPolytope_delete_minimum {S : Finset X} (hS : S = {x, y})
    (hy : ∀ z, r z y → z = y) (hxy : x ≠ y) :
    volume.real (orderPolytope (deleteSet r {x})) =
      ∫ z in orderPolytope (deleteSet r S), minCoord {a | r y a.val} z := by
  let T : Finset X := {x}
  have hsub : T ⊆ S := by
    rw [hS]
    exact singleton_subset_iff.mpr (mem_insert_self _ _)
  let q (a : {z // z ∉ S}) : {z // z ∉ T} :=
    ⟨a, fun h => a.property (hsub h)⟩
  let d : {z // z ∉ T} := ⟨y, notMem_singleton.mpr hxy.symm⟩
  let f : {z // z ∉ S} ⊕ Unit → {z // z ∉ T} := Sum.elim q (fun _ => d)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card, Fintype.card_sum, Fintype.card_unit,
      card_remaining, card_remaining]
    constructor
    · intro a
      by_cases h : a.val = y
      · exact ⟨.inr (), Subtype.ext h.symm⟩
      · have ha : a.val ∉ S := by
          rw [hS, mem_insert, mem_singleton]
          exact not_or_intro (notMem_singleton.mp a.property) h
        exact ⟨.inl ⟨a.val, ha⟩, rfl⟩
    · have hn : 2 ≤ Fintype.card X := (card_pair hxy).symm.le.trans (card_le_univ _)
      rw [hS, card_pair hxy, show #T = 1 from card_singleton _]
      omega
  let e := Equiv.ofBijective f hf
  have hmin (i : Unit) (a : {z // z ∉ T}) :
      deleteSet r T a (e (.inr i)) → a = e (.inr i) := fun h => Subtype.ext (hy a h)
  have h := volume_orderPolytope_minima (deleteSet r T) e hmin
  simp only [Fintype.prod_unique] at h
  exact h

private theorem moment_arithmetic (m p q a b : ℕ) :
    p * q ≤ 2 * a * b ↔
      ((m : ℝ) + 2) * ((q : ℝ) / m !) * ((p : ℝ) / (m + 2)!) ≤
        2 * ((m : ℝ) + 1) * ((b : ℝ) / (m + 1)!) * ((a : ℝ) / (m + 1)!) := by
  rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  push_cast
  rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
  field_simp
  norm_cast
  ring_nf

/-- The upper bound of Chan and Pak, Theorem 1.1, is equivalent to this mixed
moment inequality on the order polytope after both minimal points are deleted. -/
theorem correlation_upper_iff_moment [IsPartialOrder X r]
    (hx : ∀ z, r z x → z = x) (hy : ∀ z, r z y → z = y) (hxy : x ≠ y) :
    #(linearExtensions r) * deletedCount r {x, y} ≤
      2 * deletedCount r {x} * deletedCount r {y} ↔
      let K := orderPolytope (deleteSet r {x, y})
      let m : ℝ := Fintype.card {z // z ∉ ({x, y} : Finset X)}
      let U := minCoord {a : {z // z ∉ ({x, y} : Finset X)} | r x a.val}
      let V := minCoord {a : {z // z ∉ ({x, y} : Finset X)} | r y a.val}
      (m + 2) * volume.real K * (∫ z in K, U z * V z) ≤
        2 * (m + 1) * (∫ z in K, U z) * (∫ z in K, V z) := by
  let m := Fintype.card {z // z ∉ ({x, y} : Finset X)}
  have hn : Fintype.card X = m + 2 := by
    unfold m
    rw [card_remaining, ← show #({x, y} : Finset X) = 2 from card_pair hxy]
    exact (Nat.sub_add_cancel (card_le_univ _)).symm
  have hs (a : X) : Fintype.card {z // z ∉ ({a} : Finset X)} = m + 1 := by
    rw [card_remaining, card_singleton, hn]
    omega
  dsimp only
  rw [← volume_orderPolytope_two_minima r hx hy hxy,
    ← volume_orderPolytope_delete_minimum r (pair_comm x y) hx hxy.symm,
    ← volume_orderPolytope_delete_minimum r rfl hy hxy,
    volume_orderPolytope, volume_orderPolytope, volume_orderPolytope, volume_orderPolytope,
    hs x, hs y, hn]
  exact moment_arithmetic _ _ _ _ _

end TwoMinima

end TopComb.PosetSorting
