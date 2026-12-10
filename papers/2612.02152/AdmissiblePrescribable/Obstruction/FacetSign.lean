module

public import AdmissiblePrescribable.Obstruction.Facet
public import AdmissiblePrescribable.PL.Coboundary

@[expose] public section

/-!
# The orientation of a facet in the chart of a top cell

Let `μ` be a cell with `#(edgeSet μ) = n + 1` and `τ = delFacet μ k v` a facet (`v ∈ μₖ`,
`#μₖ ≥ 2`). The edges of `τ` are the edges of `μ` except one, `(k, lost (μ k) v)` (`lost_mem`):
`(k, v)` if `v` is not the least vertex of `μₖ`, and `(k, v₁)` for the second least vertex `v₁`
otherwise. In the chart of `μ`, the edge coordinates of `τ` are the coordinates other than
`q = edgeEquiv μ ⟨k, lost⟩`, in order (`unchart_succAbove`).

The collar map of `Collar.lean` has a derivative whose matrix has the time column
`c = J u - cpt μ` and the edge columns `a • (J eⱼ - J 0)`, where `J u = unchart μ (chart τ u)`
embeds the chart of `τ` into the chart of `μ`. `sign_det_facet`: its determinant has the sign
`incid μ k v`.

The proof: the edge columns have the shape of `det_shape`, so the determinant is
`a^n (-1)^q X` with `X` the `q`-th coordinate of `c` reduced modulo the edge columns. The linear
form `ℓ = disp μ · k v` kills the edge columns (the vertex `v` is not in `τ`), takes the value
`-1/#μₖ` on `c`, and the value `±1` on the `q`-th basis vector. The position of `q` is
`∑_{i<k} dim μᵢ + vpos μₖ v - 1` or `∑_{i<k} dim μᵢ` (`edgeEquiv_val`).
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

namespace Obstruction

variable {N m : ℕ}

/-! ### A determinant with sparse columns -/

/-- A matrix whose columns `1, …, n` are `a (e_{q.succAbove j} + βⱼ e_q)` has determinant
`aⁿ (-1)^q (M q 0 - ∑ⱼ βⱼ M (q.succAbove j) 0)`. -/
theorem det_shape {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (q : Fin (n + 1))
    (β : Fin n → ℝ) (a : ℝ)
    (hs : ∀ p j, M p j.succ = a * ((if p = q.succAbove j then 1 else 0) + if p = q then β j else 0)) :
    M.det = a ^ n * ((-1) ^ (q : ℕ) * (M q 0 - ∑ j, β j * M (q.succAbove j) 0)) := by
  set M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun p j =>
    Fin.cases (M p 0) (fun j => (if p = q.succAbove j then 1 else 0) + if p = q then β j else 0) j
    with hM₁
  have hM : M = M₁ * Matrix.diagonal (Fin.cons 1 fun _ => a) := by
    ext p j
    rw [Matrix.mul_diagonal]
    cases j using Fin.cases with
    | zero => simp [hM₁]
    | succ j => simp [hM₁, hs, mul_comm]
  have hdiag : (Matrix.diagonal (Fin.cons (1 : ℝ) fun _ : Fin n => a)).det = a ^ n := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp
  set γ : Fin (n + 1) → ℝ := Fin.cons 1 fun j => -M (q.succAbove j) 0 with hγ
  have hcol := Matrix.det_updateCol_sum M₁ 0 γ
  set c' : Fin (n + 1) → ℝ := fun p => ∑ i, γ i • M₁ p i with hc'
  have hc'q : c' q = M q 0 - ∑ j, β j * M (q.succAbove j) 0 := by
    simp [hc', Fin.sum_univ_succ, hγ, hM₁, sub_eq_add_neg, ← sum_neg_distrib, mul_comm]
  have hc'0 : ∀ j, c' (q.succAbove j) = 0 := by
    intro j
    simp [hc', Fin.sum_univ_succ, hγ, hM₁]
  have hsub : (M₁.updateCol 0 c').submatrix q.succAbove Fin.succ = 1 := by
    ext a b
    simp [Fin.succ_ne_zero, hM₁, Matrix.one_apply, Fin.succAbove_ne]
  have hlap : (M₁.updateCol 0 c').det = (-1) ^ (q : ℕ) * c' q := by
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single q]
    · simp [Matrix.updateCol_self, hsub]
    · intro i _ hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [Matrix.updateCol_self, hc'0]
    · simp
  have h1 : M₁.det = (-1) ^ (q : ℕ) * c' q := by
    rw [← hlap, hcol]
    simp [hγ]
  conv_lhs => rw [hM]
  rw [Matrix.det_mul, hdiag, h1, hc'q]
  ring

/-! ### Positions in a sorted finset -/

theorem card_filter_lt_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α) {k : ℕ}
    (h : #s = k) (i : Fin k) : #(s.filter (· < s.orderEmbOfFin h i)) = i := by
  have hs : s.filter (· < s.orderEmbOfFin h i) = (Iio i).map (s.orderEmbOfFin h).toEmbedding := by
    ext y
    simp only [mem_filter, mem_map, mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hy, hlt⟩
      have hr : y ∈ Set.range (s.orderEmbOfFin h) := by
        rw [range_orderEmbOfFin]
        exact hy
      obtain ⟨j, rfl⟩ := hr
      exact ⟨j, (s.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, (s.orderEmbOfFin h).lt_iff_lt.2 hj⟩
  rw [hs, card_map, Fin.card_Iio]

/-- The position of the edge `(i, w)` in the chart of `σ`. -/
theorem edgeEquiv_val (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (i : Fin (m + 1)) (w : ↥((σ i).erase (minV (σ i)))) :
    (edgeEquiv σ hE ⟨i, w⟩ : ℕ) =
      (∑ j ∈ univ.filter (· < i), dims σ j) + #(((σ i).erase (minV (σ i))).filter (· < (w : Fin (N + 1)))) := by
  rw [← card_filter_lt_orderEmbOfFin (edgeSet σ) hE, orderEmbOfFin_edgeEquiv, edgeSet,
    filter_biUnion, card_biUnion]
  · have hblk : ∀ j : Fin (m + 1),
        #((((σ j).erase (minV (σ j))).image fun v : Fin (N + 1) =>
          toLex ((j : WithTop (Fin (m + 1))), (v : ℕ))).filter
            (· < toLex ((i : WithTop (Fin (m + 1))), ((w : Fin (N + 1)) : ℕ)))) =
          (if j < i then dims σ j else 0) +
            if j = i then #(((σ i).erase (minV (σ i))).filter (· < (w : Fin (N + 1)))) else 0 := by
      intro j
      rw [filter_image, card_image_of_injective _ (fun a b h => by simpa [Fin.val_inj] using h)]
      simp only [Prod.Lex.toLex_lt_toLex, WithTop.coe_lt_coe, WithTop.coe_inj,
        Fin.val_fin_lt]
      rcases lt_trichotomy j i with hji | rfl | hji
      · simp only [hji, true_or, filter_true, ite_true, hji.ne, ite_false, add_zero]
        rw [card_erase_minV]
        rfl
      · simp
      · simp only [hji.not_gt, hji.ne', false_and, or_self, filter_false, card_empty, ite_false,
          add_zero]
    simp only [hblk, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [← sum_filter]
  · intro a _ b _ hab
    simp only [Function.onFun]
    refine disjoint_left.2 fun c hca hcb => hab ?_
    simp only [mem_filter, mem_image] at hca hcb
    obtain ⟨⟨x, _, rfl⟩, _⟩ := hca
    obtain ⟨⟨y, _, hy⟩, _⟩ := hcb
    simp only [toLex_inj, Prod.mk.injEq, WithTop.coe_inj] at hy
    exact hy.1.symm

/-! ### Minimal vertices after deleting a vertex -/

theorem minV_le {s : Finset (Fin (N + 1))} {w : Fin (N + 1)} (hw : w ∈ s) : minV s ≤ w := by
  have hs : s.Nonempty := ⟨w, hw⟩
  simp only [minV, hs, dite_true]
  exact min'_le _ _ hw

theorem minV_erase_of_ne {s : Finset (Fin (N + 1))} {v : Fin (N + 1)} (hmin : minV s ∈ s)
    (hv : v ≠ minV s) : minV (s.erase v) = minV s := by
  have hm : minV s ∈ s.erase v := mem_erase.2 ⟨hv.symm, hmin⟩
  exact le_antisymm (minV_le hm) (minV_le (mem_of_mem_erase (minV_mem_of_nonempty ⟨_, hm⟩)))

/-- The vertex `ℓ` such that `(k, ℓ)` is the edge of `μ` that `delFacet μ k v` loses (`s = μₖ`):
`v` if `v` is not the least vertex, the second least vertex otherwise. -/
def lost (s : Finset (Fin (N + 1))) (v : Fin (N + 1)) : Fin (N + 1) :=
  if v = minV s then minV (s.erase v) else v

theorem lost_mem {s : Finset (Fin (N + 1))} {v : Fin (N + 1)} (hv : v ∈ s) (h2 : 2 ≤ #s) :
    lost s v ∈ s.erase (minV s) := by
  unfold lost
  split_ifs with h
  · have hne : (s.erase v).Nonempty := by
      rw [← card_pos, card_erase_of_mem hv]
      omega
    have hm := minV_mem_of_nonempty hne
    exact mem_erase.2 ⟨fun h' => (mem_erase.1 hm).1 (h'.trans h.symm), mem_of_mem_erase hm⟩
  · exact mem_erase.2 ⟨h, hv⟩

theorem erase_minV_erase {s : Finset (Fin (N + 1))} {v : Fin (N + 1)} (hmin : minV s ∈ s) :
    (s.erase v).erase (minV (s.erase v)) = (s.erase (minV s)).erase (lost s v) := by
  unfold lost
  split_ifs with h
  · subst h
    rfl
  · rw [minV_erase_of_ne hmin h, erase_right_comm]

/-! ### The edges of a facet -/

section Facet

variable {μ : Fin (m + 1) → Finset (Fin (N + 1))} {k : Fin (m + 1)} {v : Fin (N + 1)}

theorem minV_delFacet_mem (hv : v ∈ μ k) (h2 : 2 ≤ #(μ k)) (hmin : ∀ i, minV (μ i) ∈ μ i)
    (i : Fin (m + 1)) : minV (delFacet μ k v i) ∈ delFacet μ k v i := by
  by_cases hi : i = k
  · subst hi
    rw [delFacet_self]
    refine minV_mem_of_nonempty ?_
    rw [← card_pos, card_erase_of_mem hv]
    omega
  · rw [delFacet_of_ne _ _ hi]
    exact hmin i

theorem mem_edgeSet_delFacet (hmin : minV (μ k) ∈ μ k) {c : ColIdx (m + 1)} (hc : c ∈ edgeSet μ)
    (hne : c ≠ toLex (((k : Fin (m + 1)) : WithTop (Fin (m + 1))),
      ((lost (μ k) v : Fin (N + 1)) : ℕ))) :
    c ∈ edgeSet (delFacet μ k v) := by
  obtain ⟨j, w, hw, rfl⟩ := mem_edgeSet.1 hc
  refine mem_edgeSet.2 ⟨j, w, ?_, rfl⟩
  by_cases hj : j = k
  · subst hj
    rw [delFacet_self, erase_minV_erase hmin]
    exact mem_erase.2 ⟨fun h => hne (by rw [h]), hw⟩
  · rw [delFacet_of_ne _ _ hj]
    exact hw

variable {n : ℕ} (hE : #(edgeSet μ) = n + 1) (hτ : #(edgeSet (delFacet μ k v)) = n)
  (hv : v ∈ μ k) (h2 : 2 ≤ #(μ k))

/-- The chart index of the lost edge. -/
def lostIdx : Fin (n + 1) := edgeEquiv μ hE ⟨k, ⟨lost (μ k) v, lost_mem hv h2⟩⟩

theorem orderEmbOfFin_delFacet (hmin : minV (μ k) ∈ μ k) (j : Fin n) :
    (edgeSet μ).orderEmbOfFin hE ((lostIdx hE hv h2).succAbove j) =
      (edgeSet (delFacet μ k v)).orderEmbOfFin hτ j := by
  have hq : (edgeSet μ).orderEmbOfFin hE (lostIdx hE hv h2) =
      toLex (((k : Fin (m + 1)) : WithTop (Fin (m + 1))), ((lost (μ k) v : Fin (N + 1)) : ℕ)) :=
    orderEmbOfFin_edgeEquiv μ hE _
  have := orderEmbOfFin_unique hτ
    (f := fun j => (edgeSet μ).orderEmbOfFin hE ((lostIdx hE hv h2).succAbove j)) ?_ ?_
  · exact congrFun this j
  · intro j
    refine mem_edgeSet_delFacet hmin (orderEmbOfFin_mem _ _ _) ?_
    rw [← hq]
    exact fun h => Fin.succAbove_ne _ j (((edgeSet μ).orderEmbOfFin hE).injective h)
  · exact ((edgeSet μ).orderEmbOfFin hE).strictMono.comp (Fin.strictMono_succAbove _)

theorem edge_eq_of_lbl {σ σ' : Fin (m + 1) → Finset (Fin (N + 1))} {p : Edge σ} {p' : Edge σ'}
    (h : toLex ((p.1 : WithTop (Fin (m + 1))), ((p.2 : Fin (N + 1)) : ℕ)) =
      toLex ((p'.1 : WithTop (Fin (m + 1))), ((p'.2 : Fin (N + 1)) : ℕ))) :
    p.1 = p'.1 ∧ (p.2 : Fin (N + 1)) = p'.2 := by
  simp only [toLex_inj, Prod.mk.injEq, WithTop.coe_inj] at h
  exact ⟨h.1, Fin.ext h.2⟩

/-- The coordinates of the chart of `μ` other than the lost one are the coordinates of the
chart of `τ`. -/
theorem unchart_succAbove (hmin : minV (μ k) ∈ μ k) (y : Fin (m + 1) → Fin (N + 1) → ℝ)
    (j : Fin n) :
    unchart μ hE y ((lostIdx hE hv h2).succAbove j) = unchart (delFacet μ k v) hτ y j := by
  set p := (edgeEquiv μ hE).symm ((lostIdx hE hv h2).succAbove j)
  set p' := (edgeEquiv (delFacet μ k v) hτ).symm j
  have h1 : (edgeSet μ).orderEmbOfFin hE (edgeEquiv μ hE p) =
      toLex ((p.1 : WithTop (Fin (m + 1))), ((p.2 : Fin (N + 1)) : ℕ)) :=
    orderEmbOfFin_edgeEquiv μ hE p
  have h2' : (edgeSet (delFacet μ k v)).orderEmbOfFin hτ (edgeEquiv (delFacet μ k v) hτ p') =
      toLex ((p'.1 : WithTop (Fin (m + 1))), ((p'.2 : Fin (N + 1)) : ℕ)) :=
    orderEmbOfFin_edgeEquiv _ hτ p'
  simp only [p, p', Equiv.apply_symm_apply] at h1 h2'
  rw [orderEmbOfFin_delFacet hE hτ hv h2 hmin, h2'] at h1
  obtain ⟨he1, he2⟩ := edge_eq_of_lbl h1.symm
  simp only [unchart]
  rw [he2]
  exact congrArg (fun i => y i _) he1

theorem unchart_lostIdx (y : Fin (m + 1) → Fin (N + 1) → ℝ) :
    unchart μ hE y (lostIdx hE hv h2) = y k (lost (μ k) v) := by
  simp only [unchart, lostIdx]
  rw [Equiv.symm_apply_apply]

/-! ### The chart of the facet inside the chart of the cell -/

theorem chart_unchart_of_supp (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ}
    (hE : #(edgeSet σ) = k) (hmin : ∀ i, minV (σ i) ∈ σ i) {y : Fin (m + 1) → Fin (N + 1) → ℝ}
    (hs : ∀ i, ∀ w ∉ σ i, y i w = 0) (hsum : ∀ i, ∑ w, y i w = 1) :
    chart σ hE (unchart σ hE y) = y := by
  funext i
  have hother : ∀ w ≠ minV (σ i), chart σ hE (unchart σ hE y) i w = y i w := by
    intro w hw
    by_cases hwσ : w ∈ σ i
    · have := chart_apply_edge σ hE (unchart σ hE y) i ⟨w, mem_erase.2 ⟨hw, hwσ⟩⟩
      rw [this, unchart, Equiv.symm_apply_apply]
    · rw [chart_apply_of_notMem σ hE _ (hmin i) hwσ, hs i w hwσ]
  funext w
  by_cases hw : w = minV (σ i)
  · have h1 := sum_chart σ hE (unchart σ hE y) i
    have h2 := hsum i
    rw [← add_sum_erase _ _ (mem_univ w)] at h1 h2
    have h3 : ∑ w' ∈ univ.erase w, chart σ hE (unchart σ hE y) i w' =
        ∑ w' ∈ univ.erase w, y i w' :=
      sum_congr rfl fun w' hw' => hother w' (hw ▸ ne_of_mem_erase hw')
    linarith
  · exact hother w hw

include hv h2 in
theorem chart_unchart_delFacet (hmin : ∀ i, minV (μ i) ∈ μ i) (u : Fin n → ℝ) :
    chart μ hE (unchart μ hE (chart (delFacet μ k v) hτ u)) = chart (delFacet μ k v) hτ u := by
  refine chart_unchart_of_supp μ hE hmin (fun i w hw => ?_) (fun i => sum_chart _ hτ u i)
  exact chart_apply_of_notMem _ hτ u (minV_delFacet_mem hv h2 hmin i)
    (fun h => hw (delFacet_subset μ k i v h))

include hv h2 in
theorem chart_delFacet_self (hmin : ∀ i, minV (μ i) ∈ μ i) (u : Fin n → ℝ) :
    chart (delFacet μ k v) hτ u k v = 0 :=
  chart_apply_of_notMem _ hτ u (minV_delFacet_mem hv h2 hmin k)
    (by rw [delFacet_self]; exact notMem_erase v _)

end Facet

/-- The displacement as a linear map. -/
def dispL (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (i : Fin (m + 1)) : (Fin k → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) where
  toFun t := disp σ hE t i
  map_add' s t := disp_add σ hE s t i
  map_smul' c t := disp_smul σ hE c t i

theorem dispL_apply (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (i : Fin (m + 1)) (t : Fin k → ℝ) : dispL σ hE i t = disp σ hE t i := rfl

theorem disp_eq_chart_sub (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ}
    (hE : #(edgeSet σ) = k) (t : Fin k → ℝ) (i : Fin (m + 1)) :
    disp σ hE t i = chart σ hE t i - chart σ hE 0 i := by
  have := chart_add σ hE 0 t i
  rw [zero_add] at this
  rw [this, add_sub_cancel_left]

/-! ### The sign of the facet -/

section Sign

variable {μ : Fin (m + 1) → Finset (Fin (N + 1))} {k : Fin (m + 1)} {v : Fin (N + 1)}
  {n : ℕ} (hE : #(edgeSet μ) = n + 1) (hτ : #(edgeSet (delFacet μ k v)) = n)
  (hv : v ∈ μ k) (h2 : 2 ≤ #(μ k))

theorem disp_single_lostIdx :
    disp μ hE (Pi.single (lostIdx hE hv h2) 1) k v =
      (if v = lost (μ k) v then 1 else 0) - if v = minV (μ k) then 1 else 0 := by
  have hl := lost_mem hv h2
  simp only [disp, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single ⟨lost (μ k) v, hl⟩]
  · simp [lostIdx, vertVec_apply_fin]
  · intro w hw
    have : edgeEquiv μ hE ⟨k, w⟩ ≠ lostIdx hE hv h2 := by
      intro h
      exact hw (by simpa [lostIdx] using (edgeEquiv μ hE).injective h)
    simp [this]

include hv h2 in
/-- **The orientation of a facet.** -/
theorem sign_det_facet (hmin : ∀ i, minV (μ i) ∈ μ i) (u : Fin n → ℝ) {a : ℝ} (ha : 0 < a)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (h0 : ∀ p, M p 0 = unchart μ hE (chart (delFacet μ k v) hτ u) p - cpt μ hE p)
    (hs : ∀ p j, M p j.succ = a * (unchart μ hE (chart (delFacet μ k v) hτ (Pi.single j 1)) p -
      unchart μ hE (chart (delFacet μ k v) hτ 0) p)) :
    ((SignType.sign M.det : SignType) : ℤ) = incid μ k v := by
  set q := lostIdx hE hv h2 with hq
  set J : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun u => unchart μ hE (chart (delFacet μ k v) hτ u)
    with hJ
  have hJs : ∀ u j, J u (q.succAbove j) = u j := fun u j => by
    rw [hJ]
    dsimp only
    rw [unchart_succAbove hE hτ hv h2 (hmin k), unchart_chart]
  set β : Fin n → ℝ := fun j => J (Pi.single j 1) q - J 0 q with hβ
  have hs' : ∀ p j, M p j.succ =
      a * ((if p = q.succAbove j then 1 else 0) + if p = q then β j else 0) := by
    intro p j
    rw [hs]
    rcases eq_or_ne p q with rfl | hp
    · simp [hβ, hJ]
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hp
      have h1 := hJs (Pi.single j 1) j'
      have h2 := hJs 0 j'
      simp only [hJ] at h1 h2
      rw [h1, h2]
      simp [Pi.single_apply, hp]
  rw [det_shape M q β a hs']
  set X := M q 0 - ∑ j, β j * M (q.succAbove j) 0 with hX
  -- the reduced time column is `X • e_q`
  have hc' : (fun p => M p 0) - ∑ j, M (q.succAbove j) 0 • (J (Pi.single j 1) - J 0) =
      Pi.single q X := by
    funext p
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne p q with rfl | hp
    · simp only [Pi.single_eq_same, hX, hβ]
      congr 1
      exact sum_congr rfl fun j _ => mul_comm _ _
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hp
      simp only [hJs, Pi.single_apply, Pi.zero_apply, sub_zero, mul_ite, mul_one, mul_zero,
        sum_ite_eq, mem_univ, ite_true, sub_self, Fin.succAbove_ne, ite_false]
  -- the linear form `ℓ = disp μ · k v`
  have hDJ : ∀ u, dispL μ hE k (J u) v = -chart μ hE 0 k v := by
    intro u
    rw [dispL_apply, disp_eq_chart_sub, Pi.sub_apply, hJ]
    dsimp only
    rw [chart_unchart_delFacet hE hτ hv h2 hmin, chart_delFacet_self hτ hv h2 hmin, zero_sub]
  have hcpt : dispL μ hE k (cpt μ hE) v = ((#(μ k) : ℝ))⁻¹ - chart μ hE 0 k v := by
    rw [dispL_apply, disp_eq_chart_sub, Pi.sub_apply, chart_cpt hE hmin]
    simp [bary, hv]
  have hkey : X * ((if v = lost (μ k) v then 1 else 0) - if v = minV (μ k) then 1 else 0) =
      -((#(μ k) : ℝ))⁻¹ := by
    have := congrArg (fun z => dispL μ hE k z v) hc'
    simp only [map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hDJ, sub_self, mul_zero, sum_const_zero, sub_zero] at this
    have hM0 : (fun p => M p 0) = J u - cpt μ hE := funext fun p => by rw [h0, hJ]; rfl
    have hsingle : (Pi.single q X : Fin (n + 1) → ℝ) = X • Pi.single q 1 := by
      funext p
      simp [Pi.single_apply]
    rw [hM0, map_sub, Pi.sub_apply, hDJ, hcpt, hsingle, map_smul, Pi.smul_apply, dispL_apply,
      disp_single_lostIdx, smul_eq_mul] at this
    rw [← this]
    ring
  have hpos : (0 : ℝ) < #(μ k) := by exact_mod_cast card_pos.2 ⟨v, hv⟩
  have hqv : (q : ℕ) = (∑ j ∈ univ.filter (· < k), dims μ j) +
      #(((μ k).erase (minV (μ k))).filter (· < lost (μ k) v)) :=
    edgeEquiv_val μ hE k ⟨lost (μ k) v, lost_mem hv h2⟩
  rw [incid]
  set S := ∑ j ∈ univ.filter (· < k), dims μ j
  by_cases hvm : v = minV (μ k)
  · -- `v` is the least vertex: the lost edge is the first edge of the block
    have hl : lost (μ k) v = minV ((μ k).erase v) := by simp [lost, hvm]
    have hvl : v ≠ lost (μ k) v := by
      intro h
      have := lost_mem hv h2
      rw [← h] at this
      exact (mem_erase.1 this).1 hvm
    have hX' : X = ((#(μ k) : ℝ))⁻¹ := by
      rw [ite_eq_right hvl, ite_eq_left hvm] at hkey
      linarith
    have hfilt : ((μ k).erase (minV (μ k))).filter (· < lost (μ k) v) = ∅ := by
      refine filter_eq_empty_iff.2 fun w hw => not_lt.2 ?_
      rw [hl]
      exact minV_le (by rwa [hvm])
    have hvpos : vpos (μ k) v = 0 := by
      rw [vpos, card_eq_zero]
      refine filter_eq_empty_iff.2 fun w hw => not_lt.2 ?_
      rw [hvm]
      exact minV_le hw
    simp only [hfilt, card_empty, add_zero] at hqv
    rw [hvpos, add_zero, hX', ← hqv]
    have : a ^ n * ((-1) ^ (q : ℕ) * ((#(μ k) : ℝ))⁻¹) =
        (a ^ n * ((#(μ k) : ℝ))⁻¹) * (-1) ^ (q : ℕ) := by ring
    rw [this, sign_mul, sign_pos (by positivity), one_mul, sign_pow]
    simp
  · -- `v` is not the least vertex: the lost edge is `(k, v)`
    have hl : lost (μ k) v = v := by simp [lost, hvm]
    have hX' : X = -((#(μ k) : ℝ))⁻¹ := by
      rw [ite_eq_left hl.symm, ite_eq_right hvm] at hkey
      linarith
    have hminlt : minV (μ k) < v := lt_of_le_of_ne (minV_le hv) (Ne.symm hvm)
    have hvpos : vpos (μ k) v =
        #(((μ k).erase (minV (μ k))).filter (· < lost (μ k) v)) + 1 := by
      rw [hl, vpos, filter_erase, card_erase_of_mem (mem_filter.2 ⟨hmin k, hminlt⟩),
        Nat.sub_add_cancel (card_pos.2 ⟨_, mem_filter.2 ⟨hmin k, hminlt⟩⟩)]
    rw [hvpos, ← add_assoc, ← hqv, hX']
    have : a ^ n * ((-1) ^ (q : ℕ) * -((#(μ k) : ℝ))⁻¹) =
        (a ^ n * ((#(μ k) : ℝ))⁻¹) * (-1) ^ ((q : ℕ) + 1) := by ring
    rw [this, sign_mul, sign_pos (by positivity), one_mul, sign_pow]
    simp

end Sign

end Obstruction

end AdmissiblePrescribable
