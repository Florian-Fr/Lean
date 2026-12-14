module

public import TopComb.Obstruction.Chart
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# The edge-vector chart of a cell and the target map

Let `σ = σ₀ × ⋯ × σ_m` with `#(edgeSet σ) = md`. `chart σ hE : ℝ^{md} → (ℝ^{N+1})^{m+1}` sends
`s` to the points `xᵢ = e_{v₀(i)} + ∑_{v ∈ σᵢ, v ≠ v₀(i)} s_{(i,v)} (e_v - e_{v₀(i)})`. Its
coordinates are indexed by the edge labels in the order of `colSet` (`edgeEquiv`). The target map
is `tgt f y = (f yᵢ - f y_m)_{i < m} ∈ ℝ^{md}`. Its zeros are the `(m+1)`-fold coincidences.

`hasFDerivAt_tgt_chart`: at a coincidence `x = chart s₀` in the open faces, where `f` is affine
near each `xᵢ`, the map `tgt f ∘ chart` has derivative `jacMat f σ x`. By `det_interMatrix`,
its determinant is the intersection determinant.
-/

noncomputable section

open Finset Matrix Filter Topology

namespace TopComb

namespace Obstruction

variable {N m d : ℕ}

/-! ### Edge labels as a sigma type -/

/-- The edges `(j, v)`, `v ∈ σⱼ \ {min σⱼ}`. -/
abbrev Edge (σ : Fin (m + 1) → Finset (Fin (N + 1))) :=
  Σ j : Fin (m + 1), ↥((σ j).erase (minV (σ j)))

/-- The column label of an edge. -/
def edgeLbl (σ : Fin (m + 1) → Finset (Fin (N + 1))) (p : Edge σ) : ↥(edgeSet σ) :=
  ⟨toLex ((p.1 : WithTop (Fin (m + 1))), ((p.2 : Fin (N + 1)) : ℕ)),
    mem_edgeSet.2 ⟨p.1, p.2, p.2.2, rfl⟩⟩

theorem edgeLbl_bijective (σ : Fin (m + 1) → Finset (Fin (N + 1))) :
    Function.Bijective (edgeLbl σ) := by
  constructor
  · rintro ⟨j, v⟩ ⟨j', v'⟩ h
    simp only [edgeLbl, Subtype.mk.injEq, toLex_inj, Prod.mk.injEq, WithTop.coe_inj] at h
    obtain ⟨rfl, h2⟩ := h
    obtain rfl : v = v' := Subtype.ext (Fin.ext h2)
    rfl
  · rintro ⟨c, hc⟩
    obtain ⟨j, v, hv, rfl⟩ := mem_edgeSet.1 hc
    exact ⟨⟨j, ⟨v, hv⟩⟩, rfl⟩

/-- Edges are numbered in the order of `colSet`. -/
def edgeEquiv (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k) :
    Edge σ ≃ Fin k :=
  (Equiv.ofBijective _ (edgeLbl_bijective σ)).trans ((edgeSet σ).orderIsoOfFin hE).toEquiv.symm

theorem orderEmbOfFin_edgeEquiv (σ : Fin (m + 1) → Finset (Fin (N + 1)))
    {k : ℕ} (hE : #(edgeSet σ) = k) (p : Edge σ) :
    (edgeSet σ).orderEmbOfFin hE (edgeEquiv σ hE p) =
      toLex ((p.1 : WithTop (Fin (m + 1))), ((p.2 : Fin (N + 1)) : ℕ)) := by
  rw [← coe_orderIsoOfFin_apply]
  simp [edgeEquiv, edgeLbl]

theorem sum_fin_eq (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (Φ : Fin k → ℝ) :
    ∑ q, Φ q = ∑ j, ∑ v : ↥((σ j).erase (minV (σ j))), Φ (edgeEquiv σ hE ⟨j, v⟩) := by
  rw [← (edgeEquiv σ hE).sum_comp, Fintype.sum_sigma]

/-! ### The chart and the target map -/

/-- The displacement `∑_v t_{(i,v)} (e_v - e_{v₀(i)})` in the `i`-th factor. -/
def disp (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (t : Fin k → ℝ) (i : Fin (m + 1)) : Fin (N + 1) → ℝ :=
  ∑ v : ↥((σ i).erase (minV (σ i))),
    t (edgeEquiv σ hE ⟨i, v⟩) • (vertVec ((v : Fin (N + 1)) : ℕ) - vertVec (minV (σ i) : ℕ))

/-- The edge-vector chart of `σ₀ × ⋯ × σ_m`. -/
def chart (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (s : Fin k → ℝ) : Fin (m + 1) → Fin (N + 1) → ℝ :=
  fun i => vertVec (minV (σ i) : ℕ) + disp σ hE s i

/-- The target map `y ↦ (f yᵢ - f y_m)_{i < m}`. -/
def tgt (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (y : Fin (m + 1) → Fin (N + 1) → ℝ) :
    Fin (m * d) → ℝ :=
  fun p => f (y (rowOf p).1) (rowOf p).2 - f (y (Fin.last m)) (rowOf p).2

theorem disp_add (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (s t : Fin k → ℝ) (i : Fin (m + 1)) :
    disp σ hE (s + t) i = disp σ hE s i + disp σ hE t i := by
  simp [disp, add_smul, sum_add_distrib]

theorem chart_add (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (s t : Fin k → ℝ) (i : Fin (m + 1)) :
    chart σ hE (s + t) i = chart σ hE s i + disp σ hE t i := by
  simp only [chart, disp_add, add_assoc]

theorem continuous_disp (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (i : Fin (m + 1)) : Continuous fun s => disp σ hE s i := by
  unfold disp
  fun_prop

theorem continuous_chart (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (i : Fin (m + 1)) : Continuous fun s => chart σ hE s i :=
  continuous_const.add (continuous_disp σ hE i)

/-! ### Coordinates of the chart -/

theorem vertVec_apply_fin (v w : Fin (N + 1)) : vertVec (v : ℕ) w = if w = v then 1 else 0 := by
  simp [vertVec, Fin.val_inj]

theorem sum_vertVec_sub (u v : Fin (N + 1)) :
    ∑ w, (vertVec (v : ℕ) - vertVec (u : ℕ) : Fin (N + 1) → ℝ) w = 0 := by
  simp [vertVec_apply_fin, sum_sub_distrib]

theorem sum_chart (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (s : Fin k → ℝ) (i : Fin (m + 1)) : ∑ w, chart σ hE s i w = 1 := by
  simp only [chart, disp, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_vertVec_sub, mul_zero, sum_const_zero, add_zero]
  simp [vertVec_apply_fin]

theorem chart_apply_of_notMem (σ : Fin (m + 1) → Finset (Fin (N + 1)))
    {k : ℕ} (hE : #(edgeSet σ) = k) (s : Fin k → ℝ) {i : Fin (m + 1)}
    (hmin : minV (σ i) ∈ σ i) {w : Fin (N + 1)} (hw : w ∉ σ i) : chart σ hE s i w = 0 := by
  have h1 : w ≠ minV (σ i) := fun h => hw (h ▸ hmin)
  simp only [chart, disp, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, vertVec_apply_fin, h1, ite_false, zero_add, sub_zero]
  refine Finset.sum_eq_zero fun v _ => ?_
  have h2 : w ≠ (v : Fin (N + 1)) := fun h => hw (h ▸ mem_of_mem_erase v.2)
  simp [h2]

/-! ### The Jacobian -/

/-- The `(i, k)` entry of the edge columns, summed against `t`, is the derivative of `f` at `xᵢ`
along the displacement. -/
theorem sum_colVec_mul (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin (m + 1) → Finset (Fin (N + 1)))
    (hE : #(edgeSet σ) = m * d) (x : Fin (m + 1) → Fin (N + 1) → ℝ)
    (L : Fin (m + 1) → (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hL : ∀ i, ∀ v ∈ σ i, lineDeriv ℝ f (x i) (vertVec (v : ℕ) - vertVec (minV (σ i) : ℕ)) =
      L i (vertVec (v : ℕ) - vertVec (minV (σ i) : ℕ)))
    (t : Fin (m * d) → ℝ) (i : Fin (m + 1)) (k : Fin d) :
    ∑ q, colVec f σ x ((edgeSet σ).orderEmbOfFin hE q) (i, k) * t q = L i (disp σ hE t i) k := by
  rw [sum_fin_eq σ hE]
  simp only [orderEmbOfFin_edgeEquiv]
  rw [Finset.sum_eq_single i]
  · simp only [disp, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_comm]
    congr 1
    simp only [colVec, ofLex_toLex, WithTop.coe_ne_top, ite_false, ite_true]
    rw [hL i v (Finset.mem_of_mem_erase v.2)]
  · intro j _ hj
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [colVec, hj]
  · simp

/-- `jacMat` applied to `t` is the difference of the derivatives along the displacements. -/
theorem jacMat_mulVec (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin (m + 1) → Finset (Fin (N + 1)))
    (hE : #(edgeSet σ) = m * d) (x : Fin (m + 1) → Fin (N + 1) → ℝ)
    (L : Fin (m + 1) → (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hL : ∀ i, ∀ v ∈ σ i, lineDeriv ℝ f (x i) (vertVec (v : ℕ) - vertVec (minV (σ i) : ℕ)) =
      L i (vertVec (v : ℕ) - vertVec (minV (σ i) : ℕ)))
    (t : Fin (m * d) → ℝ) (p : Fin (m * d)) :
    (jacMat f σ x hE *ᵥ t) p =
      L (rowOf p).1 (disp σ hE t (rowOf p).1) (rowOf p).2 -
        L (Fin.last m) (disp σ hE t (Fin.last m)) (rowOf p).2 := by
  rw [← sum_colVec_mul f σ hE x L hL, ← sum_colVec_mul f σ hE x L hL, ← sum_sub_distrib]
  simp only [mulVec, dotProduct, jacMat, of_apply, sub_mul]

/-- **The derivative of the target map in the chart** at a coincidence in the open faces where
`f` is affine nearby. -/
theorem hasFDerivAt_tgt_chart (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (σ : Fin (m + 1) → Finset (Fin (N + 1))) (hE : #(edgeSet σ) = m * d) (s₀ : Fin (m * d) → ℝ)
    (hopen : ∀ i, chart σ hE s₀ i ∈ openFace (σ i))
    (haff : ∀ i, IsAffineNear f (σ i) (chart σ hE s₀ i)) :
    HasFDerivAt (fun s => tgt f (chart σ hE s))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacMat f σ (chart σ hE s₀) hE))) s₀ := by
  set x := chart σ hE s₀ with hx
  choose ε hε g hg using haff
  have hne : ∀ i, (σ i).Nonempty := fun i => by
    obtain ⟨⟨_, hx1⟩, hsupp⟩ := hopen i
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, supp] at hsupp
    have : ∀ v, x i v = 0 := fun v => by
      by_contra hv
      have : v ∈ (∅ : Finset (Fin (N + 1))) := hsupp ▸ (by simp [hv])
      simp at this
    simp [this] at hx1
  have hminV : ∀ i, minV (σ i) ∈ σ i := fun i => by
    simp only [minV, hne i, dite_true]; exact min'_mem _ _
  have hL : ∀ i, ∀ v ∈ σ i, lineDeriv ℝ f (x i) (vertVec (v : ℕ) - vertVec (minV (σ i) : ℕ)) =
      (g i).linear (vertVec (v : ℕ) - vertVec (minV (σ i) : ℕ)) := fun i v hv =>
    lineDeriv_eq_of_isAffineNear (hopen i) (hε i) (hg i) (hminV i) hv
  -- near `s₀`, every `chart s i` lies in `face (σ i)` within `ε i` of `x i`
  have hnear : ∀ᶠ s in 𝓝 s₀, ∀ i, chart σ hE s i ∈ face (σ i) ∧ dist (chart σ hE s i) (x i) < ε i := by
    rw [eventually_all]
    intro i
    have hpos : ∀ᶠ s in 𝓝 s₀, ∀ w ∈ σ i, 0 < chart σ hE s i w := by
      rw [eventually_all_finset]
      intro w hw
      have h0 : 0 < x i w := by
        obtain ⟨⟨hx0, _⟩, hsupp⟩ := hopen i
        have : w ∈ supp (x i) := hsupp ▸ hw
        simp only [supp, mem_filter, mem_univ, true_and] at this
        exact lt_of_le_of_ne (hx0 w) (Ne.symm this)
      exact ((continuous_apply w).comp (continuous_chart σ hE i)).continuousAt.eventually
        (lt_mem_nhds h0)
    have hdist : ∀ᶠ s in 𝓝 s₀, dist (chart σ hE s i) (x i) < ε i :=
      (continuous_chart σ hE i).continuousAt.eventually (Metric.ball_mem_nhds _ (hε i))
    filter_upwards [hpos, hdist] with s hs hd
    refine ⟨⟨⟨fun w => ?_, sum_chart σ hE s i⟩, fun w hw => ?_⟩, hd⟩
    · by_cases hw : w ∈ σ i
      · exact (hs w hw).le
      · exact (chart_apply_of_notMem σ hE s (hminV i) hw).ge
    · by_contra hwσ
      simp only [supp, mem_filter, mem_univ, true_and] at hw
      exact hw (chart_apply_of_notMem σ hE s (hminV i) hwσ)
  have hfx : ∀ i, f (x i) = g i (x i) := fun i =>
    hg i (x i) ⟨(hopen i).1, (hopen i).2.le⟩ (by rw [dist_self]; exact hε i)
  set A := LinearMap.toContinuousLinearMap (Matrix.toLin' (jacMat f σ x hE)) with hA
  have hmodel : HasFDerivAt (fun s => tgt f x + (A s - A s₀)) A s₀ :=
    (A.hasFDerivAt.sub_const _).const_add _
  refine hmodel.congr_of_eventuallyEq ?_
  filter_upwards [hnear] with s hs
  have hcs : ∀ i, chart σ hE s i = x i + disp σ hE (s - s₀) i := fun i => by
    rw [hx, ← chart_add]; congr 1; abel
  ext p
  rw [← map_sub, hA, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Pi.add_apply,
    jacMat_mulVec f σ hE x (fun i => (g i).linear) hL]
  simp only [tgt]
  rw [hg _ _ (hs _).1 (hs _).2, hg _ _ (hs _).1 (hs _).2, hcs, hcs, hfx, hfx]
  have hgv : ∀ i (δ : Fin (N + 1) → ℝ), g i (x i + δ) = g i (x i) + (g i).linear δ := by
    intro i δ
    rw [show x i + δ = δ +ᵥ x i from (vadd_eq_add _ _).trans (add_comm _ _).symm,
      AffineMap.map_vadd, vadd_eq_add, add_comm]
  simp only [hgv, Pi.add_apply]
  ring

end Obstruction

end TopComb
