module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Basic.Real.Basic
public import TopComb.Rips.Angular
public import TopComb.OddMaps.Balanced
public import TopComb.OddMaps.ProjCode
import TopComb.Convex.LimitCombination

@[expose] public section

/-!
# The antipodal Carathéodory number

The `ℤ/2`-Carathéodory number `c_n(S^d)`. The defining infimum is attained for each
continuous odd map. Finite-dimensional Carathéodory reduces witnesses to a fixed number of
points; compactness then makes the set of feasible diameter bounds closed.
`c_n(S^d)` is nondecreasing in `n` (`caraNum_le_caraNum_succ`).

From the formalization of arXiv:2106.14677 (`papers/2106.14677`): Section 4, Corollary 4.1.
-/

noncomputable section
open scoped BigOperators
open Set Topology

namespace TopComb.OddMaps

open Rips

/-- A convex-hull witness in `ℝⁿ` can be padded to `n+1` points of the original set
(`exists_weights_of_zero_mem_convexHull` for `ℝⁿ`). -/
theorem exists_tuple_of_mem_convexHull {X : Type*} {n : ℕ}
    (f : X → Fin n → ℝ) {A : Set X}
    (h : (0 : Fin n → ℝ) ∈ convexHull ℝ (f '' A)) :
    ∃ (x : Fin (n+1) → X) (w : Fin (n+1) → ℝ),
      (∀ i, x i ∈ A) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∑ i, w i • f (x i) = 0 := by
  obtain ⟨x, w, ⟨hw0, hw1⟩, hsum, hx⟩ := exists_weights_of_zero_mem_convexHull h
  let e : Fin (n + 1) ≃ Fin (Module.finrank ℝ (Fin n → ℝ) + 1) := finCongr (by simp)
  refine ⟨x ∘ e, w ∘ e, fun i => hx _, fun i => hw0 _, ?_, ?_⟩
  · rw [← hw1]
    exact e.sum_comp w
  · rw [← hsum]
    exact e.sum_comp fun i => w i • f (x i)

/-- A radius has the antipodal Carathéodory property if every continuous odd map
has a zero convex combination on a set of at most that angular diameter. -/
def CaraProperty (d n : ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ f : C(S d, Fin n → ℝ), (∀ x, f (-x) = -f x) →
    ∃ A : Set (S d), (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ t) ∧
      (0 : Fin n → ℝ) ∈ convexHull ℝ (f '' A)

/-- The `ℤ/2`-Carathéodory number `c_n(S^d)` of arXiv:2106.14677, Section 4, over continuous
odd maps. -/
noncomputable def caraNum (d n : ℕ) : ℝ := sInf {t | CaraProperty d n t}

theorem caraProperty_pi (d n : ℕ) : CaraProperty d n Real.pi := by
  refine ⟨Real.pi_pos.le, fun f hf => ?_⟩
  obtain ⟨x⟩ := sphere_nonempty d
  refine ⟨Set.univ, fun a _ b _ => InnerProductGeometry.angle_le_pi _ _, ?_⟩
  have h₁ : f x ∈ convexHull ℝ (f '' Set.univ) :=
    subset_convexHull ℝ _ ⟨x, Set.mem_univ _, rfl⟩
  have h₂ : f (-x) ∈ convexHull ℝ (f '' Set.univ) :=
    subset_convexHull ℝ _ ⟨-x, Set.mem_univ _, rfl⟩
  have hm := (convex_convexHull ℝ (f '' Set.univ)).midpoint_mem h₁ h₂
  simpa only [hf, midpoint_self_neg] using hm

theorem caraNum_nonneg (d n : ℕ) : 0 ≤ caraNum d n :=
  le_csInf ⟨Real.pi, caraProperty_pi d n⟩ fun _ h => h.1

theorem caraNum_le_pi (d n : ℕ) : caraNum d n ≤ Real.pi :=
  csInf_le ⟨0, fun _ h => h.1⟩ (caraProperty_pi d n)

/-- A lifted projective code supplies an upper bound for the Carathéodory number. -/
theorem caraNum_le_of_lifted_code {d n : ℕ} {α : ℝ} (hα : α ≤ Real.pi / 2)
    (x : Fin (n+1) → S d) (hx : ∀ i j, i ≠ j → α ≤ sep (x i) (x j)) :
    caraNum d n ≤ Real.pi - α := by
  apply csInf_le (s := {t | CaraProperty d n t}) ⟨0, fun _ h => h.1⟩
  refine ⟨by linarith [Real.pi_pos], fun f hf => ?_⟩
  obtain ⟨A, w, _, _, hw, hm, hd, hz⟩ :=
    exists_balanced_of_code hα x hx (by simp) f hf
  refine ⟨↑A, hd, ?_⟩
  rw [← hz, ← Finset.centerMass_eq_of_sum_1 A f hm]
  exact Finset.centerMass_mem_convexHull A (fun a ha => (hw a ha).le)
    (by rw [hm]; exact zero_lt_one) (fun a ha => ⟨a, ha, rfl⟩)

/-- Corollary 4.1 of arXiv:2106.14677: the optimal projective-code separation bounds the
Carathéodory number, `c_n(S^d) ≤ π − p_{n+1}(ℝP^d)`. -/
theorem caraNum_le_of_code {d n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α ≤ projCode d (n+1)) : caraNum d n ≤ Real.pi - α := by
  have hm : 2 ≤ n + 1 := by omega
  obtain ⟨x, hx⟩ := exists_lifted_code d hm
  exact caraNum_le_of_lifted_code (hα.trans (projCode_le_pi_div_two d hm)) x
    (fun i j hij => hα.trans (hx i j hij))

private abbrev CaraConfig (d n : ℕ) :=
  (Fin (n+1) → S d) × (Fin (n+1) → Set.Icc (0 : ℝ) 1)

private theorem radius_iff_config {d n : ℕ} (f : S d → Fin n → ℝ) (t : ℝ) :
    (∃ A : Set (S d), (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ t) ∧
      (0 : Fin n → ℝ) ∈ convexHull ℝ (f '' A)) ↔
    ∃ q : CaraConfig d n, (∑ i, (q.2 i).val = 1) ∧
      (∀ i j, θ (q.1 i) (q.1 j) ≤ t) ∧
      ∑ i, (q.2 i).val • f (q.1 i) = 0 := by
  classical
  constructor
  · rintro ⟨A, hdiam, hzero⟩
    obtain ⟨x, w, hx, hw, hs, hz⟩ := exists_tuple_of_mem_convexHull f hzero
    have hw1 (i) : w i ≤ 1 := hs ▸ Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
    exact ⟨(x, fun i => ⟨w i, hw i, hw1 i⟩), hs, fun i j => hdiam _ (hx i) _ (hx j), hz⟩
  · rintro ⟨q, hs, hd, hz⟩
    refine ⟨Set.range q.1, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact hd i j
    · exact mem_convexHull_of_exists_fintype (fun i => (q.2 i).val) (fun i => f (q.1 i))
        (fun i => (q.2 i).property.1) hs
        (fun i => ⟨q.1 i, Set.mem_range_self i, rfl⟩) hz

private theorem isClosed_radii {d n : ℕ} (f : C(S d, Fin n → ℝ)) :
    IsClosed {t : ℝ | ∃ A : Set (S d), (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ t) ∧
      (0 : Fin n → ℝ) ∈ convexHull ℝ (f '' A)} := by
  let H : Set (ℝ × CaraConfig d n) := {p |
    (∑ i, (p.2.2 i).val = 1) ∧
      (∀ i j, θ (p.2.1 i) (p.2.1 j) ≤ p.1) ∧
      ∑ i, (p.2.2 i).val • f (p.2.1 i) = 0}
  have hsum : IsClosed {p : ℝ × CaraConfig d n | ∑ i, (p.2.2 i).val = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hdiam : IsClosed {p : ℝ × CaraConfig d n |
      ∀ i j, θ (p.2.1 i) (p.2.1 j) ≤ p.1} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    apply isClosed_le _ continuous_fst
    simp_rw [angle_formula]
    fun_prop
  have hzero : IsClosed {p : ℝ × CaraConfig d n |
      ∑ i, (p.2.2 i).val • f (p.2.1 i) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hc : IsClosed H := hsum.inter (hdiam.inter hzero)
  have himage : IsClosed (Prod.fst '' H) := isClosedMap_fst_of_compactSpace H hc
  convert himage using 1
  ext t
  rw [Set.mem_ofPred_eq, radius_iff_config f t]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨(t, q), hq, rfl⟩
  · rintro ⟨⟨t', q⟩, hq, rfl⟩
    exact ⟨q, hq⟩

theorem caraProperty_caraNum (d n : ℕ) : CaraProperty d n (caraNum d n) := by
  have hc : IsClosed {t | CaraProperty d n t} := by
    unfold CaraProperty
    simp only [ofPred_and, ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun f =>
      isClosed_iInter fun _ => isClosed_radii f)
  exact hc.csInf_mem ⟨Real.pi, caraProperty_pi d n⟩ ⟨0, fun _ h => h.1⟩

/-- The defining infimum is attained, with at most `n+1` points and positive weights. -/
theorem exists_at_caraNum {d n : ℕ} (f : C(S d, Fin n → ℝ))
    (hf : ∀ x, f (-x) = -f x) :
    ∃ (A : Finset (S d)) (w : S d → ℝ), A.Nonempty ∧ A.card ≤ n + 1 ∧
      (∀ a ∈ A, 0 < w a) ∧ (∑ a ∈ A, w a = 1) ∧
      (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ caraNum d n) ∧
      ∑ a ∈ A, w a • f a = 0 := by
  obtain ⟨A, hdiam, hzero⟩ := (caraProperty_caraNum d n).2 f hf
  obtain ⟨x, w, hx, hw, hs, hz⟩ := exists_tuple_of_mem_convexHull f hzero
  obtain ⟨B, v, hB, hcard, hmem, hv, hmass, hvalue⟩ :=
    exists_finset_weights x w hw hs f
  refine ⟨B, v, hB, by simpa using hcard, hv, hmass, ?_, hvalue.trans hz⟩
  intro a ha b hb
  obtain ⟨i, rfl, _⟩ := hmem a ha
  obtain ⟨j, rfl, _⟩ := hmem b hb
  exact hdiam _ (hx i) _ (hx j)

/-- `c_n(S^d) ≤ c_{n+1}(S^d)`: an odd map to `ℝ^n` followed by the inclusion `ℝ^n ⊂ ℝ^{n+1}`. -/
theorem caraNum_le_caraNum_succ (d n : ℕ) : caraNum d n ≤ caraNum d (n + 1) := by
  refine csInf_le_csInf ⟨0, fun _ h => h.1⟩ ⟨Real.pi, caraProperty_pi d (n + 1)⟩ ?_
  rintro t ⟨ht0, ht⟩
  refine ⟨ht0, fun f hf => ?_⟩
  let F : C(S d, Fin (n + 1) → ℝ) := ⟨fun x => Fin.snoc (f x) 0, by
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; exact continuous_const
    · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp f.continuous⟩
  obtain ⟨A, hA, h0⟩ := ht F fun x => by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [F]
    · simp [F, hf]
  refine ⟨A, hA, ?_⟩
  let P : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v j => v j.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hP : P '' (F '' A) = f '' A := by
    rw [← image_comp]
    refine image_congr fun x _ => ?_
    funext j
    simp [P, F]
  rw [← hP, ← LinearMap.image_convexHull]
  exact ⟨0, h0, map_zero P⟩

end TopComb.OddMaps
