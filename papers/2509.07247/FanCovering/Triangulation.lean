module

public import FanCovering.Main
public import TopComb.Simplicial.CSTriangulation
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-!
# Remark 2.3: labels on a centrally symmetric triangulation

Remark 2.3 of arXiv:2509.07247. Given an antipodal covering `A₀, …, A_M` of `S^{e+1}`, points
`x₀, …, x_M ∈ ℝᵉ` and a centrally symmetric triangulation `Σ` of `S^{e+1}`, label each vertex `v`
by the smallest `i` with `v ∈ Aᵢ ∪ (−Aᵢ)`, as `(xᵢ, 1)` if `v ∈ Aᵢ` and `(−xᵢ, −1)` if
`v ∈ −Aᵢ`. The linear extension is odd, so by Borsuk–Ulam it has a zero; a facet containing the
zero carries a partition `S ⊔ T` of its vertices with intersecting convex hulls
(`FanCovering.remark_2_3`).
-/

noncomputable section

open Set Finset TopComb TopComb.Examples AbstractSimplicialComplex

attribute [local instance] Classical.decEq Classical.propDecidable

namespace FanCovering

variable {d M e : ℕ}

/-- The smallest index `i` with `p ∈ Aᵢ ∪ (−Aᵢ)`. -/
def AntipodalCover.firstIndex (C : AntipodalCover d M) (p : Sphere d) : Fin (M + 1) :=
  (univ.filter fun i => p ∈ C.A i ∨ -p ∈ C.A i).min' (by
    obtain ⟨i, hi⟩ := C.cover p
    exact ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩)

theorem AntipodalCover.firstIndex_mem (C : AntipodalCover d M) (p : Sphere d) :
    p ∈ C.A (C.firstIndex p) ∨ -p ∈ C.A (C.firstIndex p) :=
  (mem_filter.1 (min'_mem (univ.filter fun i => p ∈ C.A i ∨ -p ∈ C.A i) _)).2

theorem AntipodalCover.firstIndex_neg (C : AntipodalCover d M) (p : Sphere d) :
    C.firstIndex (-p) = C.firstIndex p := by
  simp only [AntipodalCover.firstIndex, neg_neg, or_comm]

/-- The label of Remark 2.3: `(xᵢ, 1)` if `p ∈ Aᵢ` and `(−xᵢ, −1)` otherwise, for the smallest `i`
with `p ∈ Aᵢ ∪ (−Aᵢ)`. -/
def AntipodalCover.label (C : AntipodalCover d M) (x : Fin (M + 1) → Fin e → ℝ) (p : Sphere d) :
    (Fin e → ℝ) × ℝ :=
  if p ∈ C.A (C.firstIndex p) then (x (C.firstIndex p), 1) else (-x (C.firstIndex p), -1)

/-- The labelling is odd. -/
theorem AntipodalCover.label_neg (C : AntipodalCover d M) (x : Fin (M + 1) → Fin e → ℝ)
    (p : Sphere d) : C.label x (-p) = -C.label x p := by
  unfold AntipodalCover.label
  rw [C.firstIndex_neg]
  by_cases hp : p ∈ C.A (C.firstIndex p)
  · rw [ite_eq_left hp, ite_eq_right (C.disj _ p hp)]
    simp
  · have hn : -p ∈ C.A (C.firstIndex p) := (C.firstIndex_mem p).resolve_left hp
    rw [ite_eq_right hp, ite_eq_left hn]
    simp

/-- **Remark 2.3**, existence part. Let `A₀, …, A_M ⊆ S^{e+1}` be closed with `Aᵢ ∩ −Aᵢ = ∅`
whose copies `±Aᵢ` cover the sphere, let `x₀, …, x_M ∈ ℝᵉ`, and let `Σ` be a centrally symmetric
triangulation of `S^{e+1}`. For a vertex `v` let `i_v` be the smallest `i` with
`v ∈ Aᵢ ∪ (−Aᵢ)`. Then some facet `σ` of `Σ` has a partition `σ = S ⊔ T` with `v ∈ A_{i_v}` for
`v ∈ S`, `v ∈ −A_{i_v}` for `v ∈ T`, and `conv{x_{i_v} | v ∈ S} ∩ conv{x_{i_v} | v ∈ T} ≠ ∅`.
Remark 2.3 of arXiv:2509.07247. -/
theorem remark_2_3 {V : Type*} (Tr : CSTriangulation (e + 1) V) (C : AntipodalCover (e + 1) M)
    (x : Fin (M + 1) → Fin e → ℝ) :
    ∃ σ : Finset V, Maximal (fun τ => τ ∈ Tr.K) σ ∧ ∃ S T : Finset V, Disjoint S T ∧
      S ∪ T = σ ∧
      (∀ v ∈ S, Tr.h (vertex Tr.K v) ∈ C.A (C.firstIndex (Tr.h (vertex Tr.K v)))) ∧
      (∀ v ∈ T, -Tr.h (vertex Tr.K v) ∈ C.A (C.firstIndex (Tr.h (vertex Tr.K v)))) ∧
      (convexHull ℝ ((fun v => x (C.firstIndex (Tr.h (vertex Tr.K v)))) '' S) ∩
        convexHull ℝ ((fun v => x (C.firstIndex (Tr.h (vertex Tr.K v)))) '' T)).Nonempty := by
  have : Finite V := Tr.finite_vertices
  let : Fintype V := Fintype.ofFinite V
  set p : V → Sphere (e + 1) := fun v => Tr.h (vertex Tr.K v) with hpdef
  set lab : V → (Fin e → ℝ) × ℝ := fun v => C.label x (p v) with hlab
  set idx : V → Fin (M + 1) := fun v => C.firstIndex (p v) with hidx
  have hlabι : ∀ v, lab (Tr.ι v) = -lab v := fun v => by
    simp only [hlab, hpdef]
    rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex, Tr.equivariant,
      C.label_neg]
  -- the linear extension `F` of the labels
  let F : Tr.K.Realization → (Fin e → ℝ) × ℝ := fun y => ∑ v, y.1 v • lab v
  have hFc : Continuous F := continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp (continuous_realization_coe Tr.K)).smul continuous_const
  have hFι : ∀ y, F (Tr.ι.realizationMap y) = -F y := fun y => by
    simp only [F, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
    have hsum : ∀ g : V →₀ ℝ, ∑ v, g v • lab v = g.sum fun v a => a • lab v := fun g =>
      (Finsupp.sum_fintype g (fun v a => a • lab v) fun _ => zero_smul _ _).symm
    rw [hsum, hsum, Finsupp.sum_mapDomain_index (h := fun v a => a • lab v)
      (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)]
    simp only [hlabι, smul_neg, Finsupp.sum, sum_neg_distrib]
  let G : Sphere (e + 1) → Fin (e + 1) → ℝ := fun q => snocMap (F (Tr.h.symm q))
  have hGc : Continuous G := continuous_snocMap.comp (hFc.comp Tr.h.symm.continuous)
  have hGo : ∀ q, G (-q) = -G q := fun q => by
    simp only [G, Tr.symm_neg, hFι, snocMap_neg]
  obtain ⟨q, hq⟩ := BorsukUlam.exists_zero_of_odd le_rfl hGc hGo
  set y := Tr.h.symm q
  have hF0 : F y = 0 := snocMap_eq_zero hq
  obtain ⟨σ, hsupp, hmax⟩ :=
    Finite.exists_le_maximal (p := fun τ : Finset V => τ ∈ Tr.K) (support_mem Tr.K y)
  refine ⟨σ, hmax, σ.filter fun v => p v ∈ C.A (idx v), σ.filter fun v => p v ∉ C.A (idx v),
    disjoint_filter_filter_not _ _ _, filter_union_filter_not_eq _ _,
    fun v hv => (mem_filter.1 hv).2,
    fun v hv => (C.firstIndex_mem (p v)).resolve_left (mem_filter.1 hv).2, ?_⟩
  -- the zero of `F` splits into the positive and the negative labels
  set P := y.1.support.filter fun v => p v ∈ C.A (idx v)
  set N := y.1.support.filter fun v => p v ∉ C.A (idx v)
  have hlabP : ∀ v, p v ∈ C.A (idx v) → lab v = (x (idx v), 1) := fun v hv => by
    simp only [hlab, AntipodalCover.label]; rw [ite_eq_left hv]
  have hlabN : ∀ v, p v ∉ C.A (idx v) → lab v = (-x (idx v), -1) := fun v hv => by
    simp only [hlab, AntipodalCover.label]; rw [ite_eq_right hv]
  have hsplit : F y = ∑ v ∈ P, y.1 v • lab v + ∑ v ∈ N, y.1 v • lab v := by
    rw [sum_filter_add_sum_filter_not]
    exact (sum_subset (subset_univ _) fun v _ hv => by
      rw [Finsupp.notMem_support_iff.1 hv, zero_smul]).symm
  have hP : ∑ v ∈ P, y.1 v • lab v = (∑ v ∈ P, y.1 v • x (idx v), ∑ v ∈ P, y.1 v) := by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    exact ⟨sum_congr rfl fun v hv => by rw [hlabP v (mem_filter.1 hv).2]; rfl,
      sum_congr rfl fun v hv => by rw [hlabP v (mem_filter.1 hv).2]; simp⟩
  have hN : ∑ v ∈ N, y.1 v • lab v = (-∑ v ∈ N, y.1 v • x (idx v), -∑ v ∈ N, y.1 v) := by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, ← sum_neg_distrib, ← sum_neg_distrib]
    exact ⟨sum_congr rfl fun v hv => by rw [hlabN v (mem_filter.1 hv).2]; simp,
      sum_congr rfl fun v hv => by rw [hlabN v (mem_filter.1 hv).2]; simp⟩
  rw [hsplit, hP, hN, Prod.mk_add_mk, Prod.mk_eq_zero] at hF0
  obtain ⟨hx0, hs0⟩ := hF0
  have hsum1 : ∑ v ∈ P, y.1 v + ∑ v ∈ N, y.1 v = 1 := by
    rw [sum_filter_add_sum_filter_not, ← Realization.sum_eq_one Tr.K y, Finsupp.sum]
  have hPpos : 0 < ∑ v ∈ P, y.1 v := by linarith
  have hNpos : 0 < ∑ v ∈ N, y.1 v := by linarith
  have hnn : ∀ v, 0 ≤ y.1 v := Realization.nonneg Tr.K y
  refine ⟨P.centerMass (fun v => y.1 v) (fun v => x (idx v)), ?_, ?_⟩
  · refine convexHull_mono (image_mono (coe_subset.2 fun v hv => ?_))
      (P.centerMass_mem_convexHull (fun v _ => hnn v) hPpos
        fun v hv => mem_image_of_mem _ (mem_coe.2 hv))
    exact mem_filter.2 ⟨hsupp (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩
  · have hc : P.centerMass (fun v => y.1 v) (fun v => x (idx v)) =
        N.centerMass (fun v => y.1 v) (fun v => x (idx v)) := by
      simp only [centerMass]
      rw [show ∑ v ∈ P, y.1 v = ∑ v ∈ N, y.1 v by linarith,
        show ∑ v ∈ P, y.1 v • x (idx v) = ∑ v ∈ N, y.1 v • x (idx v) by
          rw [← sub_eq_zero]; rw [← hx0]; abel]
    rw [hc]
    refine convexHull_mono (image_mono (coe_subset.2 fun v hv => ?_))
      (N.centerMass_mem_convexHull (fun v _ => hnn v) hNpos
        fun v hv => mem_image_of_mem _ (mem_coe.2 hv))
    exact mem_filter.2 ⟨hsupp (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩

end FanCovering
