module

public import BeyondPrimePowers.Basic
public import TopComb.Planar.SimpleLoop
public import TauCeti.Topology.JordanCurve.Subcontinuum
import Mathlib.Topology.Algebra.Module.Equiv.Pi

@[expose] public section

/-!
# Paths in a drawing of the complete graph

The graph is the one-skeleton of the coordinate simplex. Each face on two vertices has a canonical
linear parametrization. The image paths can have arbitrary continuous parametrizations.
-/

namespace BeyondPrimePowers.Birch

open Finset Set TopComb TopComb.Planar
open scoped unitInterval

noncomputable section

variable {N : ℕ}

/-- The coordinate vertex indexed by `i`. -/
def coordinateVertex (i : Fin (N + 1)) : Fin (N + 1) → ℝ := Pi.single i 1

/-- Linear parametrization of the edge from `i` to `j`. -/
def edgePoint (i j : Fin (N + 1)) (t : I) : Fin (N + 1) → ℝ :=
  (1 - (t : ℝ)) • coordinateVertex i + (t : ℝ) • coordinateVertex j

@[simp] theorem edgePoint_zero (i j : Fin (N + 1)) : edgePoint i j 0 = coordinateVertex i := by
  simp [edgePoint]

@[simp] theorem edgePoint_one (i j : Fin (N + 1)) : edgePoint i j 1 = coordinateVertex j := by
  simp [edgePoint]

theorem continuous_edgePoint (i j : Fin (N + 1)) : Continuous (edgePoint i j) :=
  (continuous_const.sub continuous_subtype_val).smul continuous_const |>.add
    (continuous_subtype_val.smul continuous_const)

theorem edgePoint_reverse (i j : Fin (N + 1)) (t : I) :
    edgePoint j i (unitInterval.symm t) = edgePoint i j t := by
  ext l
  simp only [edgePoint, unitInterval.coe_symm_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem edgePoint_mem_face (i j : Fin (N + 1)) (t : I) :
    edgePoint i j t ∈ face ({i, j} : Finset (Fin (N + 1))) := by
  classical
  refine ⟨⟨fun l => ?_, ?_⟩, ?_⟩
  · simp only [edgePoint, coordinateVertex, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.prop.2) (by rw [Pi.single_apply]; split_ifs <;> norm_num))
      (mul_nonneg t.prop.1 (by rw [Pi.single_apply]; split_ifs <;> norm_num))
  · simp only [edgePoint, coordinateVertex, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ,
      ite_true, mul_one]
    ring
  · intro l hl
    by_contra hn
    have hi : l ≠ i := fun h => hn (by simp [h])
    have hj : l ≠ j := fun h => hn (by simp [h])
    exact (mem_supp.mp hl) (by simp [edgePoint, coordinateVertex, hi, hj])

theorem edgePoint_mem_skeleton (i j : Fin (N + 1)) (t : I) :
    edgePoint i j t ∈ graphSkeleton N := by
  classical
  refine ⟨(edgePoint_mem_face i j t).1, (Finset.card_le_card (edgePoint_mem_face i j t).2).trans ?_⟩
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem edgePoint_mem_threeCycle {i j : Fin (N + 1)} {T : Finset (Fin (N + 1))}
    (hi : i ∈ T) (hj : j ∈ T) (t : I) : edgePoint i j t ∈ threeCycle T :=
  ⟨⟨(edgePoint_mem_face i j t).1, (edgePoint_mem_face i j t).2.trans (by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact hi
    · rwa [Finset.mem_singleton.mp hl])⟩,
    (edgePoint_mem_skeleton i j t).2⟩

theorem edgePoint_injective {i j : Fin (N + 1)} (hij : i ≠ j) :
    Function.Injective (edgePoint i j) := by
  classical
  intro s t h
  apply Subtype.ext
  have hj (v : I) : edgePoint i j v j = v := by
    simp [edgePoint, coordinateVertex, hij.symm]
  exact (hj s).symm.trans ((congrFun h j).trans (hj t))

theorem range_edgePoint {i j : Fin (N + 1)} (hij : i ≠ j) :
    range (edgePoint i j) = face ({i, j} : Finset (Fin (N + 1))) := by
  classical
  refine subset_antisymm (by rintro _ ⟨t, rfl⟩; exact edgePoint_mem_face i j t) ?_
  intro u hu
  have hv (l : Fin (N + 1)) (hli : l ≠ i) (hlj : l ≠ j) : u l = 0 :=
    notMem_supp.mp (fun hl => by simpa [hli, hlj] using hu.2 hl)
  have hsum : u i + u j = 1 := by
    have h := Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin (N + 1))))
      (f := u) (fun l _ hl => hv l (by simpa using fun h : l = i => hl (by simp [h]))
        (by simpa using fun h : l = j => hl (by simp [h])))
    rwa [Finset.sum_insert (by simp [hij]), Finset.sum_singleton, hu.1.2] at h
  let t : I := ⟨u j, hu.1.1 j, by linarith [hu.1.1 i]⟩
  refine ⟨t, funext fun l => ?_⟩
  rcases eq_or_ne l i with rfl | hli
  · simp [edgePoint, coordinateVertex, hij, t]
    linarith
  rcases eq_or_ne l j with rfl | hlj
  · simp [edgePoint, coordinateVertex, hli, t]
  · simp [edgePoint, coordinateVertex, hli, hlj, hv l hli hlj]

/-- A continuous planar drawing on the one-skeleton, expressed in complex coordinates. -/
structure Drawing (N : ℕ) where
  toFun : (Fin (N + 1) → ℝ) → ℂ
  continuousOn : ContinuousOn toFun (graphSkeleton N)
  injectiveOn : ∀ T : Finset (Fin (N + 1)), T.card = 3 → InjOn toFun (threeCycle T)

/-- The position of a vertex. -/
def Drawing.vertex (D : Drawing N) (i : Fin (N + 1)) : ℂ :=
  D.toFun (coordinateVertex i)

/-- The drawn path from the first vertex to the second vertex. -/
def Drawing.edge (D : Drawing N) (i j : Fin (N + 1)) : Path (D.vertex i) (D.vertex j) where
  toFun t := D.toFun (edgePoint i j t)
  continuous_toFun := D.continuousOn.comp_continuous (continuous_edgePoint i j)
    (edgePoint_mem_skeleton i j)
  source' := by simp [Drawing.vertex]
  target' := by simp [Drawing.vertex]

@[simp] theorem Drawing.edge_apply (D : Drawing N) (i j : Fin (N + 1)) (t : I) :
    D.edge i j t = D.toFun (edgePoint i j t) := rfl

@[simp] theorem Drawing.edge_symm (D : Drawing N) (i j : Fin (N + 1)) :
    (D.edge i j).symm = D.edge j i := by
  apply Path.ext
  funext t
  change D.toFun (edgePoint i j (unitInterval.symm t)) = D.toFun (edgePoint j i t)
  rw [edgePoint_reverse]

theorem Drawing.range_edge (D : Drawing N) {i j : Fin (N + 1)} (hij : i ≠ j) :
    range (D.edge i j) = D.toFun '' face ({i, j} : Finset (Fin (N + 1))) := by
  rw [← range_edgePoint hij, ← range_comp]
  rfl

/-- The oriented boundary loop of a triangle. -/
def Drawing.triangle (D : Drawing N) (i j k : Fin (N + 1)) : Path (D.vertex i) (D.vertex i) :=
  (D.edge i j).trans ((D.edge j k).trans (D.edge k i))


private theorem card_three_vertices {i j k : Fin (N + 1)} (hij : i ≠ j) (hjk : j ≠ k)
    (hki : k ≠ i) : ({i, j, k} : Finset (Fin (N + 1))).card = 3 := by
  rw [card_insert_of_notMem (by simp [hij, hki.symm]), card_insert_of_notMem (by simp [hjk]),
    Finset.card_singleton]

private theorem edgePoint_eq_of_adjacent {i j k : Fin (N + 1)}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) {s t : I}
    (h : edgePoint i j s = edgePoint j k t) : s = 1 ∧ t = 0 := by
  have h₁ : 1 - (s : ℝ) = 0 := by
    simpa [edgePoint, coordinateVertex, hij, hki.symm] using congrFun h i
  have h₂ : 0 = (t : ℝ) := by
    simpa [edgePoint, coordinateVertex, hki, hjk.symm] using congrFun h k
  exact ⟨Subtype.ext (by change (s : ℝ) = 1; linarith), Subtype.ext h₂.symm⟩

/-- Drawn edges on two successive sides of an embedded triangle meet only at their common vertex. -/
theorem Drawing.edge_meet_of_adjacent (D : Drawing N) {i j k : Fin (N + 1)}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) {s t : I}
    (h : D.edge i j s = D.edge j k t) : s = 1 ∧ t = 0 := by
  apply edgePoint_eq_of_adjacent hij hjk hki
  exact D.injectiveOn {i, j, k} (card_three_vertices hij hjk hki)
    (edgePoint_mem_threeCycle (by simp) (by simp) s)
    (edgePoint_mem_threeCycle (by simp) (by simp) t) h

/-- A triangle side is embedded when its three vertex labels are distinct. -/
theorem Drawing.edge_injective_of_third (D : Drawing N) {i j k : Fin (N + 1)}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) : Function.Injective (D.edge i j) := by
  intro s t h
  exact edgePoint_injective hij (D.injectiveOn {i, j, k} (card_three_vertices hij hjk hki)
    (edgePoint_mem_threeCycle (by simp) (by simp) s)
    (edgePoint_mem_threeCycle (by simp) (by simp) t) h)

/-- The loop that follows the three edges is a simple closed path. -/
theorem Drawing.isSimpleLoop_triangle (D : Drawing N) {i j k : Fin (N + 1)}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) : IsSimpleLoop (D.triangle i j k) := by
  have hIJ := D.edge_injective_of_third hij hjk hki
  have hJK := D.edge_injective_of_third hjk hki hij
  have hKI := D.edge_injective_of_third hki hij hjk
  have hc := trans_injective_of_meet hJK hKI (fun _ _ h => D.edge_meet_of_adjacent hjk hki hij h)
  apply isSimpleLoop_trans_of_meet hIJ hc
  intro s t hst
  rw [Path.trans_apply] at hst
  split_ifs at hst
  · obtain ⟨hs, ht⟩ := D.edge_meet_of_adjacent hij hjk hki hst
    have ht' : (2 : ℝ) * t = 0 := congrArg Subtype.val ht
    exact Or.inr ⟨hs, Subtype.ext (by change (t : ℝ) = 0; linarith)⟩
  · obtain ⟨ht, hs⟩ := D.edge_meet_of_adjacent hki hij hjk hst.symm
    have ht' : (2 : ℝ) * t - 1 = 1 := congrArg Subtype.val ht
    exact Or.inl ⟨hs, Subtype.ext (by change (t : ℝ) = 1; linarith)⟩

private theorem face_pair_subset_threeCycle {i j : Fin (N + 1)} {T : Finset (Fin (N + 1))}
    (hi : i ∈ T) (hj : j ∈ T) : face ({i, j} : Finset (Fin (N + 1))) ⊆ threeCycle T := by
  intro y hy
  refine ⟨⟨hy.1, hy.2.trans ?_⟩, (Finset.card_le_card hy.2).trans ?_⟩
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact hi
    · rwa [Finset.mem_singleton.mp hl]
  · exact (Finset.card_insert_le _ _).trans (by simp)

theorem threeCycle_eq_union (i j k : Fin (N + 1)) (hij : i ≠ j) (hjk : j ≠ k)
    (hki : k ≠ i) :
    threeCycle {i, j, k} = face {i, j} ∪ (face {j, k} ∪ face {k, i}) := by
  classical
  refine subset_antisymm ?_ (union_subset (face_pair_subset_threeCycle (by simp) (by simp))
    (union_subset (face_pair_subset_threeCycle (by simp) (by simp))
      (face_pair_subset_threeCycle (by simp) (by simp))))
  intro y hy
  have hs (l : Fin (N + 1)) (hl : l ∈ supp y) : l = i ∨ l = j ∨ l = k := by
    simpa using hy.1.2 hl
  by_cases hi : i ∈ supp y
  · by_cases hj : j ∈ supp y
    · have hk : k ∉ supp y := fun hk => by
        have hc : ({i, j, k} : Finset (Fin (N + 1))) ⊆ supp y := by
          intro l hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl <;> assumption
        have := Finset.card_le_card hc
        rw [card_three_vertices hij hjk hki] at this
        have hycard := hy.2
        omega
      exact Or.inl ⟨hy.1.1, fun l hl => by
        rcases hs l hl with rfl | rfl | rfl
        · simp
        · simp
        · exact (hk hl).elim⟩
    · exact Or.inr (Or.inr ⟨hy.1.1, fun l hl => by
        rcases hs l hl with rfl | rfl | rfl
        · simp
        · exact (hj hl).elim
        · simp⟩)
  · exact Or.inr (Or.inl ⟨hy.1.1, fun l hl => by
      rcases hs l hl with rfl | rfl | rfl
      · exact (hi hl).elim
      · simp
      · simp⟩)

@[simp]
theorem Drawing.range_triangle (D : Drawing N) {i j k : Fin (N + 1)}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    range (D.triangle i j k) = D.toFun '' threeCycle {i, j, k} := by
  rw [Drawing.triangle, Path.trans_range, Path.trans_range, D.range_edge hij,
    D.range_edge hjk, D.range_edge hki, threeCycle_eq_union i j k hij hjk hki, image_union,
    image_union]

theorem Drawing.isJordanCurve_image_threeCycle (D : Drawing N) {T : Finset (Fin (N + 1))}
    (hT : T.card = 3) : TauCeti.IsJordanCurve (D.toFun '' threeCycle T) := by
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hT
  rw [← D.range_triangle hij hjk hik.symm]
  exact (D.isSimpleLoop_triangle hij hjk hik.symm).isJordanCurve

/-- Every point of the one-skeleton lies on a three-cycle, when there are at least three vertices. -/
theorem graphSkeleton_eq_iUnion_threeCycle (hN : 3 ≤ N + 1) :
    graphSkeleton N = ⋃ T : {T : Finset (Fin (N + 1)) // T.card = 3}, threeCycle T.val := by
  classical
  ext y
  simp only [Set.mem_iUnion, Subtype.exists]
  constructor
  · intro hy
    obtain ⟨T, hsub, -, hc⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (supp y)) (show (supp y).card ≤ 3 from hy.2.trans (by omega))
      (by simpa using hN : 3 ≤ (Finset.univ : Finset (Fin (N + 1))).card)
    exact ⟨T, hc, ⟨hy.1, hsub⟩, hy.2⟩
  · rintro ⟨_, _, ⟨hy, -⟩, hc⟩
    exact ⟨hy, hc⟩

/-- The trace of the entire drawing. -/
def Drawing.trace (D : Drawing N) : Set ℂ := D.toFun '' graphSkeleton N

theorem Drawing.trace_eq_iUnion_threeCycle (D : Drawing N) (hN : 3 ≤ N + 1) :
    D.trace = ⋃ T : {T : Finset (Fin (N + 1)) // T.card = 3}, D.toFun '' threeCycle T.val := by
  rw [Drawing.trace, graphSkeleton_eq_iUnion_threeCycle hN, Set.image_iUnion]

theorem Drawing.isCompact_trace (D : Drawing N) (hN : 3 ≤ N + 1) : IsCompact D.trace := by
  classical
  rw [D.trace_eq_iUnion_threeCycle hN]
  exact isCompact_iUnion (fun T => (D.isJordanCurve_image_threeCycle T.prop).isCompact)

/-- The complement of the drawing is dense, even when independent edges overlap. -/
theorem Drawing.dense_compl_trace (D : Drawing N) (hN : 3 ≤ N + 1) : Dense D.traceᶜ := by
  classical
  have hdim : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  rw [D.trace_eq_iUnion_threeCycle hN, Set.compl_iUnion]
  refine dense_iInter_of_isOpen (fun T => ?_) (fun T => ?_)
  · exact (D.isJordanCurve_image_threeCycle T.prop).isCompact.isClosed.isOpen_compl
  · exact interior_eq_empty_iff_dense_compl.mp
      ((D.isJordanCurve_image_threeCycle T.prop).interior_eq_empty hdim)

/-- The coordinate equivalence used to express the plane as `ℂ`. -/
def planeEquiv : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm

/-- Convert the drawing hypothesis of Corollary 1.2 to complex coordinates. -/
def Drawing.ofReal (f : (Fin (N + 1) → ℝ) → Fin 2 → ℝ)
    (hf : ContinuousOn f (graphSkeleton N))
    (hinj : ∀ T : Finset (Fin (N + 1)), T.card = 3 → InjOn f (threeCycle T)) : Drawing N where
  toFun x := planeEquiv (f x)
  continuousOn := planeEquiv.continuous.comp_continuousOn hf
  injectiveOn T hT _ hx _ hy h := hinj T hT hx hy (planeEquiv.injective h)

theorem Drawing.edge_mem_trace (D : Drawing N) (i j : Fin (N + 1)) (t : I) :
    D.edge i j t ∈ D.trace := ⟨_, edgePoint_mem_skeleton i j t, rfl⟩

theorem Drawing.vertex_mem_trace (D : Drawing N) (i : Fin (N + 1)) : D.vertex i ∈ D.trace := by
  simpa only [Path.source] using D.edge_mem_trace i i (0 : I)

theorem Drawing.edge_injective (D : Drawing N) (hN : 3 ≤ N + 1)
    {i j : Fin (N + 1)} (hij : i ≠ j) : Function.Injective (D.edge i j) := by
  classical
  obtain ⟨T, hsub, -, hT⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ ({i, j} : Finset (Fin (N + 1)))) (by simp [hij])
    (by simpa using hN : 3 ≤ (Finset.univ : Finset (Fin (N + 1))).card)
  intro s t hst
  exact edgePoint_injective hij (D.injectiveOn T hT
    (edgePoint_mem_threeCycle (hsub (by simp)) (hsub (by simp)) s)
    (edgePoint_mem_threeCycle (hsub (by simp)) (hsub (by simp)) t) hst)

theorem Drawing.vertex_injective (D : Drawing N) (hN : 3 ≤ N + 1) :
    Function.Injective D.vertex := by
  intro i j h
  by_contra hij
  have hparam : (0 : I) = 1 :=
    D.edge_injective hN hij ((Path.source (D.edge i j)).trans (h.trans (Path.target _).symm))
  exact zero_ne_one hparam

theorem Drawing.vertex_notMem_range_edge (D : Drawing N) {i j k : Fin (N + 1)}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) : D.vertex i ∉ range (D.edge j k) := by
  rintro ⟨t, ht⟩
  have hi : coordinateVertex i ∈ threeCycle ({i, j, k} : Finset (Fin (N + 1))) := by
    simpa only [edgePoint_zero] using
      (edgePoint_mem_threeCycle (i := i) (j := i) (T := {i, j, k}) (by simp) (by simp) 0)
  have heq := D.injectiveOn {i, j, k} (card_three_vertices hij hjk hki)
    (edgePoint_mem_threeCycle (by simp) (by simp) t) hi ht
  have hc : (0 : ℝ) = 1 := by
    simpa [edgePoint, coordinateVertex, hij, hki.symm] using congrFun heq i
  exact zero_ne_one hc

end

end BeyondPrimePowers.Birch
