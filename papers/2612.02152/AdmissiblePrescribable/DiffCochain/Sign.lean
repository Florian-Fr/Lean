module

public import AdmissiblePrescribable.PLTop.Crossing
public import AdmissiblePrescribable.Obstruction.Degree

@[expose] public section

/-!
# The crossing matrix as a time Jacobian

Let `τ` be a cell of `Π_{m+1}` with `#(edgeSet τ) + 1 = md`, so `dim (I × τ) = md`. The crossing
matrix `crossMatrix H τ p` of `PLTop/Crossing.lean` has the columns of `crossColSet d τ` in
increasing order: the `md - 1` edges, the `d` diagonal columns `(⊤, k)`, and the time column
`timeIdx = (⊤, d)`. The time chart of `Obstruction/Facet.lean` (`tchart`, `Gt`) puts time first,
then the edges.

* `tLbl τ hk q`: the column label of the time-chart coordinate `q` (time for `q = tz`, the `q'`-th
  edge for `q = q' + 1`); `cLbl` adds the diagonal labels.
* `tJac H τ p hk`: the `md × md` matrix of the derivatives of `(H t xᵢ - H t x_m)_{i < m}` in the
  time-chart coordinates.
* `det_crossMatrix`: `det (crossMatrix H τ p) = crossSgn τ hk * det (tJac H τ p hk)`. Here
  `crossSgn τ hk = ±1` is the sign of the column permutation that sorts the labels `cLbl`. The
  Schur step is that of `det_interMatrix` (`Obstruction/Chart.lean`). The sign depends on `τ` only,
  not on `H` or `p`.
-/

noncomputable section

open Finset Matrix

namespace AdmissiblePrescribable

namespace DiffCochain

open Obstruction

variable {N m d : ℕ}

/-! ### Column labels in time-chart order -/

section Labels

variable (τ : Fin (m + 1) → Finset (Fin (N + 1))) (hk : #(edgeSet τ) + 1 = m * d)

/-- The column label of the time-chart coordinate `q`: time for `q = tz`, the `q'`-th edge (in
the order of `colSet`) for `q = q' + 1`. -/
def tLbl (q : Fin (m * d)) : ColIdx (m + 1) :=
  Fin.cases (timeIdx (m + 1) d) (fun q' => (edgeSet τ).orderEmbOfFin rfl q') (Fin.cast hk.symm q)

/-- The column labels: time-chart coordinates, then the diagonal. -/
def cLbl : Fin (m * d) ⊕ Fin d → ColIdx (m + 1) :=
  Sum.elim (tLbl τ hk) fun k => toLex ((⊤ : WithTop (Fin (m + 1))), (k : ℕ))

theorem edgeSet_subset_colSet : edgeSet τ ⊆ colSet d τ := by
  rw [colSet_eq_union]; exact subset_union_left

theorem timeIdx_notMem_edgeSet : timeIdx (m + 1) d ∉ edgeSet τ := fun h =>
  timeIdx_notMem_colSet (d := d) τ (edgeSet_subset_colSet τ h)

theorem diag_notMem_edgeSet (k : Fin d) :
    toLex ((⊤ : WithTop (Fin (m + 1))), (k : ℕ)) ∉ edgeSet τ := by
  rw [mem_edgeSet]
  rintro ⟨j, v, -, h⟩
  simp at h

theorem cLbl_mem (z : Fin (m * d) ⊕ Fin d) : cLbl τ hk z ∈ crossColSet d τ := by
  rcases z with q | k
  · simp only [cLbl, Sum.elim_inl, tLbl]
    induction Fin.cast hk.symm q using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ q' =>
      exact mem_insert_of_mem (edgeSet_subset_colSet τ (orderEmbOfFin_mem _ _ _))
  · refine mem_insert_of_mem ?_
    rw [colSet_eq_union]
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ k))

theorem tLbl_injective : Function.Injective (tLbl τ hk) := by
  intro q q' h
  have key : ∀ a b : Fin (#(edgeSet τ) + 1),
      Fin.cases (motive := fun _ => ColIdx (m + 1)) (timeIdx (m + 1) d)
        (fun q' => (edgeSet τ).orderEmbOfFin rfl q') a =
      Fin.cases (motive := fun _ => ColIdx (m + 1)) (timeIdx (m + 1) d)
        (fun q' => (edgeSet τ).orderEmbOfFin rfl q') b → a = b := by
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ b =>
        simp only [Fin.cases_zero, Fin.cases_succ] at hab
        exact absurd (hab ▸ orderEmbOfFin_mem _ _ _) (timeIdx_notMem_edgeSet τ)
    | succ a =>
      induction b using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero, Fin.cases_succ] at hab
        exact absurd (hab ▸ orderEmbOfFin_mem _ _ _) (timeIdx_notMem_edgeSet τ)
      | succ b =>
        simp only [Fin.cases_succ] at hab
        rw [(edgeSet τ).orderEmbOfFin rfl |>.injective hab]
  have := key _ _ h
  exact (Fin.cast_injective _) this

theorem cLbl_injective : Function.Injective (cLbl τ hk) := by
  rintro (q | k) (q' | k') h
  · exact congrArg Sum.inl (tLbl_injective τ hk h)
  · exfalso
    simp only [cLbl, Sum.elim_inl, Sum.elim_inr, tLbl] at h
    revert h
    induction Fin.cast hk.symm q using Fin.cases with
    | zero => simp [timeIdx]; omega
    | succ q'' =>
      intro h
      exact diag_notMem_edgeSet τ k' (h ▸ orderEmbOfFin_mem _ _ _)
  · exfalso
    simp only [cLbl, Sum.elim_inl, Sum.elim_inr, tLbl] at h
    revert h
    induction Fin.cast hk.symm q' using Fin.cases with
    | zero => simp [timeIdx]; omega
    | succ q'' =>
      intro h
      exact diag_notMem_edgeSet τ k (h.symm ▸ orderEmbOfFin_mem _ _ _)
  · simp only [cLbl, Sum.elim_inr, toLex_inj, Prod.mk.injEq, true_and, Fin.val_inj] at h
    rw [h]

include hk in
theorem card_crossColSet_eq : #(crossColSet d τ) = (m + 1) * d := by
  rw [card_crossColSet, ← card_edgeSet τ, card_eq]
  omega

/-- The labels `cLbl`, as an equivalence onto `crossColSet`. -/
def cEquiv : Fin (m * d) ⊕ Fin d ≃ ↥(crossColSet d τ) :=
  Equiv.ofBijective (fun z => ⟨cLbl τ hk z, cLbl_mem τ hk z⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun z z' h => cLbl_injective τ hk (congrArg Subtype.val h), ?_⟩
    simp [card_crossColSet_eq τ hk]
    ring

/-- The column index of a crossing-matrix column in the time-chart order. -/
def colE (h : #(crossColSet d τ) = (m + 1) * d) : Fin (m + 1) × Fin d ≃ Fin (m * d) ⊕ Fin d :=
  finProdFinEquiv.trans (((crossColSet d τ).orderIsoOfFin h).toEquiv.trans (cEquiv τ hk).symm)

theorem orderEmbOfFin_colE (h : #(crossColSet d τ) = (m + 1) * d) (b : Fin (m + 1) × Fin d) :
    (crossColSet d τ).orderEmbOfFin h (finProdFinEquiv b) = cLbl τ hk (colE τ hk h b) := by
  have h1 := (cEquiv τ hk).apply_symm_apply
    ((crossColSet d τ).orderIsoOfFin h (finProdFinEquiv b))
  rw [← coe_orderIsoOfFin_apply]
  have h2 := congrArg Subtype.val h1
  exact h2.symm

/-- The column permutation sorting the labels `cLbl` (rows in the block order `blockEquiv`). -/
def crossPerm (h : #(crossColSet d τ) = (m + 1) * d) : Equiv.Perm (Fin (m + 1) × Fin d) :=
  (blockEquiv m d).trans (colE τ hk h).symm

end Labels

/-- The sign of `crossPerm` (`1` if `τ` has the wrong dimension). -/
def crossSgn (τ : Fin (m + 1) → Finset (Fin (N + 1))) : ℤ :=
  if hk : #(edgeSet τ) + 1 = m * d then
    ((Equiv.Perm.sign (crossPerm τ hk (card_crossColSet_eq τ hk)) : ℤˣ) : ℤ)
  else 1

theorem crossSgn_eq_one_or (τ : Fin (m + 1) → Finset (Fin (N + 1))) :
    crossSgn (d := d) τ = 1 ∨ crossSgn (d := d) τ = -1 := by
  unfold crossSgn
  split_ifs with hk
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (crossPerm τ hk (card_crossColSet_eq τ hk)))
      with h | h <;> simp [h]
  · exact Or.inl rfl


/-! ### The time Jacobian -/

/-- The `md × md` matrix of the derivatives of `(H t xᵢ - H t x_m)_{i < m}` in the time-chart
coordinates (time first, then the edges in the order of `colSet`). -/
def tJac (H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ) (τ : Fin (m + 1) → Finset (Fin (N + 1)))
    (p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ)) (hk : #(edgeSet τ) + 1 = m * d) :
    Matrix (Fin (m * d)) (Fin (m * d)) ℝ :=
  Matrix.of fun a q =>
    crossVec H τ p (tLbl τ hk q) (rowOf a) - crossVec H τ p (tLbl τ hk q) (Fin.last m, (rowOf a).2)

/-- **The crossing determinant is the time-chart Jacobian determinant**, up to the sign
`crossSgn τ` of the column order. -/
theorem det_crossMatrix (H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (τ : Fin (m + 1) → Finset (Fin (N + 1))) (p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ))
    (hk : #(edgeSet τ) + 1 = m * d) (h : #(crossColSet d τ) = (m + 1) * d) :
    (crossMatrix H τ p h).det = crossSgn (d := d) τ * (tJac H τ p hk).det := by
  set M := crossMatrix H τ p h
  set e := blockEquiv m d
  set c := colE τ hk h
  -- the matrix in time-chart column order, with block rows
  set M' : Matrix (Fin (m * d) ⊕ Fin d) (Fin (m * d) ⊕ Fin d) ℝ :=
    Matrix.of fun z w => crossVec H τ p (cLbl τ hk w) (e.symm z) with hM'
  have hsub : M' = (M.submatrix id (crossPerm τ hk h)).submatrix e.symm e.symm := by
    ext z w
    simp only [hM', of_apply, submatrix_apply, id, crossPerm, Equiv.trans_apply,
      Equiv.apply_symm_apply, M, crossMatrix, orderEmbOfFin_colE τ hk h]
    show _ = crossVec H τ p (cLbl τ hk (e (e.symm w))) _
    rw [Equiv.apply_symm_apply]
  have hdet' : M'.det = (Equiv.Perm.sign (crossPerm τ hk h) : ℤ) * M.det := by
    rw [hsub, det_submatrix_equiv_self, det_permute']
  have h22 : M'.toBlocks₂₂ = 1 := by
    refine Matrix.ext fun k k' => ?_
    simp only [toBlocks₂₂, hM', of_apply, e, blockEquiv_symm_inr, cLbl, Sum.elim_inr, crossVec,
      timeIdx, toLex_inj, Prod.mk.injEq, true_and]
    rw [ite_eq_right_iff.2 (fun h => absurd h (Nat.ne_of_lt k'.isLt)), colVec]
    simp only [ofLex_toLex, ite_true, Fin.val_inj]
    by_cases hkk : k = k' <;> simp [hkk, Matrix.one_apply]
  have hS : M'.det = (tJac H τ p hk).det := by
    rw [← fromBlocks_toBlocks M', h22, det_fromBlocks_one₂₂]
    congr 1
    ext a q
    simp only [Matrix.sub_apply, Matrix.mul_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, of_apply,
      hM', e, blockEquiv_symm_inl, blockEquiv_symm_inr, cLbl, Sum.elim_inl, Sum.elim_inr, tJac]
    congr 1
    rw [Finset.sum_eq_single (rowOf a).2]
    · simp [crossVec, colVec, timeIdx, Nat.ne_of_lt (rowOf a).2.isLt]
    · intro k _ hk'
      simp [crossVec, colVec, timeIdx, Nat.ne_of_lt k.isLt, Fin.val_inj, Ne.symm hk']
    · simp
  have hsgn : crossSgn (d := d) τ = (Equiv.Perm.sign (crossPerm τ hk h) : ℤ) := by
    simp only [crossSgn, hk, dite_true]
  rw [hsgn, ← hS, hdet', ← mul_assoc]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (crossPerm τ hk h)) with hs | hs <;> simp [hs]


/-! ### The derivative of the homotopy in the time chart -/

/-- The target map of the homotopy: `Kt H t y = tgt (H t) y = (H t yᵢ - H t y_m)_{i < m}`. -/
def Kt (H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ) :
    ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ :=
  fun t y => tgt (H t) y

/-- `sum_colVec_mul` (`Obstruction/ChartMap.lean`) for any number of edges. -/
theorem sum_colVec_mul' (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin (m + 1) → Finset (Fin (N + 1)))
    {k : ℕ} (hE : #(edgeSet σ) = k) (x : Fin (m + 1) → Fin (N + 1) → ℝ)
    (L : Fin (m + 1) → (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hL : ∀ i, ∀ v ∈ σ i, lineDeriv ℝ f (x i) (vertVec (v : ℕ) - vertVec (minV (σ i) : ℕ)) =
      L i (vertVec (v : ℕ) - vertVec (minV (σ i) : ℕ)))
    (t : Fin k → ℝ) (i : Fin (m + 1)) (c : Fin d) :
    ∑ q, colVec f σ x ((edgeSet σ).orderEmbOfFin hE q) (i, c) * t q = L i (disp σ hE t i) c := by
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

/-- The affine map `z ↦ A (t₀, z)`. -/
def sliceA {E : Type*} [AddCommGroup E] [Module ℝ E] {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : ℝ × E →ᵃ[ℝ] F) (t₀ : ℝ) : E →ᵃ[ℝ] F where
  toFun z := A (t₀, z)
  linear := A.linear.comp (LinearMap.inr ℝ ℝ E)
  map_vadd' z v := by
    show A (t₀, v + z) = A.linear (0, v) + A (t₀, z)
    rw [show ((t₀, v + z) : ℝ × E) = ((0 : ℝ), v) +ᵥ (t₀, z) by
      simp [vadd_eq_add, Prod.mk_add_mk], AffineMap.map_vadd, vadd_eq_add]

theorem affine_pair {E : Type*} [AddCommGroup E] [Module ℝ E] {F : Type*} [AddCommGroup F]
    [Module ℝ F] (A : ℝ × E →ᵃ[ℝ] F) (t₀ t : ℝ) (z w : E) :
    A (t, z + w) = A (t₀, z) + A.linear (t - t₀, w) := by
  rw [show ((t, z + w) : ℝ × E) = (t - t₀, w) +ᵥ (t₀, z) by
    simp [vadd_eq_add, Prod.mk_add_mk, add_comm], AffineMap.map_vadd, vadd_eq_add, add_comm]

section Deriv

variable (H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ) (τ : Fin (m + 1) → Finset (Fin (N + 1)))
  (hk : #(edgeSet τ) + 1 = m * d)

/-- The columns of `tJac` against a vector: the derivative of `H` at `(t₀, xᵢ)` along the time
component and the displacement. -/
theorem sum_tcol_mul (hmin : ∀ i, minV (τ i) ∈ τ i) {s₀ : Fin (m * d) → ℝ}
    (hopen : ∀ i, tchart τ hk s₀ i ∈ openFace (τ i))
    (A : Fin (m + 1) → ℝ × (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (ε : Fin (m + 1) → ℝ)
    (hε : ∀ i, 0 < ε i)
    (hA : ∀ i t z, |t - s₀ (tz hk)| < ε i → z ∈ face (τ i) → dist z (tchart τ hk s₀ i) < ε i →
      H t z = A i (t, z))
    (v : Fin (m * d) → ℝ) (i : Fin (m + 1)) (c : Fin d) :
    ∑ q, crossVec H τ (s₀ (tz hk), tchart τ hk s₀) (tLbl τ hk q) (i, c) * v q =
      (A i).linear (v (tz hk), disp τ rfl (ecoord hk v) i) c := by
  set t₀ := s₀ (tz hk)
  set x := tchart τ hk s₀
  -- the time column
  have htime : deriv (fun t => H t (x i) c) t₀ = (A i).linear (1, 0) c := by
    have hmod : HasDerivAt (fun t => A i (t₀, x i) c + (t - t₀) * (A i).linear (1, 0) c)
        ((A i).linear (1, 0) c) t₀ := by
      simpa using ((hasDerivAt_id t₀).sub_const t₀).mul_const ((A i).linear (1, 0) c)
        |>.const_add (A i (t₀, x i) c)
    refine (hmod.congr_of_eventuallyEq ?_).deriv
    have hball : ∀ᶠ t in nhds t₀, |t - t₀| < ε i := by
      have := Metric.ball_mem_nhds t₀ (hε i)
      filter_upwards [this] with t ht
      rwa [Metric.mem_ball, Real.dist_eq] at ht
    filter_upwards [hball] with t ht
    have hx : x i ∈ face (τ i) := ⟨(hopen i).1, (hopen i).2.le⟩
    rw [hA i t (x i) ht hx (by rw [dist_self]; exact hε i)]
    have := affine_pair (A i) t₀ t (x i) 0
    rw [add_zero] at this
    rw [this, Pi.add_apply]
    congr 1
    rw [show ((t - t₀, (0 : Fin (N + 1) → ℝ)) : ℝ × _) = (t - t₀) • ((1 : ℝ), (0 : Fin (N + 1) → ℝ))
      by simp, map_smul, Pi.smul_apply, smul_eq_mul]
  -- the edge columns
  have hL : ∀ j, ∀ w ∈ τ j, lineDeriv ℝ (H t₀) (x j)
      (vertVec (w : ℕ) - vertVec (minV (τ j) : ℕ)) =
      (sliceA (A j) t₀).linear (vertVec (w : ℕ) - vertVec (minV (τ j) : ℕ)) := by
    intro j w hw
    refine lineDeriv_eq_of_isAffineNear (hopen j) (hε j) (fun z hz hd => ?_) (hmin j) hw
    rw [hA j t₀ z (by simp [hε j]) hz hd]
    rfl
  have hedge := sum_colVec_mul' (H t₀) τ rfl x (fun j => (sliceA (A j) t₀).linear) hL
    (ecoord hk v) i c
  rw [← (finCongr hk).sum_comp, Fin.sum_univ_succ]
  have h0 : tLbl τ hk ((finCongr hk) 0) = timeIdx (m + 1) d := by
    simp [tLbl]
  have hs : ∀ q' : Fin #(edgeSet τ), tLbl τ hk ((finCongr hk) q'.succ) =
      (edgeSet τ).orderEmbOfFin rfl q' := by
    intro q'
    simp [tLbl]
  simp only [h0, hs]
  have hne : ∀ q' : Fin #(edgeSet τ), (edgeSet τ).orderEmbOfFin rfl q' ≠ timeIdx (m + 1) d :=
    fun q' h => timeIdx_notMem_edgeSet τ (h ▸ orderEmbOfFin_mem _ _ _)
  simp only [crossVec, ite_true, hne, ite_false]
  have hev : ∀ q' : Fin #(edgeSet τ), v ((finCongr hk) q'.succ) = ecoord hk v q' := fun _ => rfl
  simp only [hev, hedge, htime]
  have htz : v ((finCongr hk) 0) = v (tz hk) := rfl
  rw [htz]
  have : ((v (tz hk), disp τ rfl (ecoord hk v) i) : ℝ × _) =
      v (tz hk) • ((1 : ℝ), (0 : Fin (N + 1) → ℝ)) + ((0 : ℝ), disp τ rfl (ecoord hk v) i) := by
    simp
  rw [this, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- **The derivative of the homotopy in the time chart** at a transverse crossing: `Gt (Kt H)` has
derivative `tJac`. -/
theorem hasFDerivAt_Gt (hmin : ∀ i, minV (τ i) ∈ τ i) {s₀ : Fin (m * d) → ℝ}
    (hopen : ∀ i, tchart τ hk s₀ i ∈ openFace (τ i))
    (haff : ∀ i, ∃ ε > 0, ∃ A : ℝ × (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ),
      ∀ t z, |t - s₀ (tz hk)| < ε → z ∈ face (τ i) → dist z (tchart τ hk s₀ i) < ε →
        H t z = A (t, z)) :
    HasFDerivAt (Gt (Kt H) τ hk)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (tJac H τ (s₀ (tz hk), tchart τ hk s₀) hk))) s₀ := by
  choose ε hε A hA using haff
  set t₀ := s₀ (tz hk)
  set x := tchart τ hk s₀
  set J := tJac H τ (t₀, x) hk
  set Lc := LinearMap.toContinuousLinearMap (Matrix.toLin' J) with hLc
  have hJ : ∀ (v : Fin (m * d) → ℝ) (a : Fin (m * d)), (J *ᵥ v) a =
      (A (rowOf a).1).linear (v (tz hk), disp τ rfl (ecoord hk v) (rowOf a).1) (rowOf a).2 -
        (A (Fin.last m)).linear (v (tz hk), disp τ rfl (ecoord hk v) (Fin.last m)) (rowOf a).2 := by
    intro v a
    simp only [mulVec, dotProduct, J, tJac, of_apply, sub_mul, sum_sub_distrib]
    rw [sum_tcol_mul H τ hk hmin hopen A ε hε hA, sum_tcol_mul H τ hk hmin hopen A ε hε hA]
  have hmodel : HasFDerivAt (fun s => Gt (Kt H) τ hk s₀ + (Lc s - Lc s₀)) Lc s₀ :=
    (Lc.hasFDerivAt.sub_const _).const_add _
  refine hmodel.congr_of_eventuallyEq ?_
  -- near `s₀`, the time is `ε`-close and every point lies in its face, `ε`-close
  have hcont : ∀ i, Continuous fun s : Fin (m * d) → ℝ => tchart τ hk s i := fun i =>
    (continuous_chart τ rfl i).comp (continuous_ecoord hk)
  have hnear : ∀ᶠ s in nhds s₀, ∀ i, |s (tz hk) - t₀| < ε i ∧ tchart τ hk s i ∈ face (τ i) ∧
      dist (tchart τ hk s i) (x i) < ε i := by
    rw [Filter.eventually_all]
    intro i
    have ht : ∀ᶠ s in nhds s₀, |s (tz hk) - t₀| < ε i := by
      have := (continuous_apply (tz hk)).continuousAt (x := s₀) |>.eventually
        (Metric.ball_mem_nhds t₀ (hε i))
      filter_upwards [this] with s hs
      rwa [Real.dist_eq] at hs
    have hpos : ∀ᶠ s in nhds s₀, ∀ w ∈ τ i, 0 < tchart τ hk s i w := by
      rw [Filter.eventually_all_finset]
      intro w hw
      have h0 : 0 < x i w := by
        obtain ⟨⟨hx0, _⟩, hsupp⟩ := hopen i
        have : w ∈ supp (x i) := hsupp ▸ hw
        simp only [supp, mem_filter, mem_univ, true_and] at this
        exact lt_of_le_of_ne (hx0 w) (Ne.symm this)
      exact ((continuous_apply w).comp (hcont i)).continuousAt.eventually (lt_mem_nhds h0)
    have hdist : ∀ᶠ s in nhds s₀, dist (tchart τ hk s i) (x i) < ε i :=
      (hcont i).continuousAt.eventually (Metric.ball_mem_nhds _ (hε i))
    filter_upwards [ht, hpos, hdist] with s hts hs hd
    refine ⟨hts, ⟨⟨fun w => ?_, sum_chart τ rfl _ i⟩, fun w hw => ?_⟩, hd⟩
    · by_cases hw : w ∈ τ i
      · exact (hs w hw).le
      · exact (chart_apply_of_notMem τ rfl _ (hmin i) hw).ge
    · by_contra hwτ
      simp only [supp, mem_filter, mem_univ, true_and] at hw
      exact hw (chart_apply_of_notMem τ rfl _ (hmin i) hwτ)
  have hx : ∀ i, x i ∈ face (τ i) := fun i => ⟨(hopen i).1, (hopen i).2.le⟩
  have hHx : ∀ i, H t₀ (x i) = A i (t₀, x i) := fun i =>
    hA i t₀ (x i) (by simp [hε i]) (hx i) (by rw [dist_self]; exact hε i)
  filter_upwards [hnear] with s hs
  have hcs : ∀ i, tchart τ hk s i = x i + disp τ rfl (ecoord hk (s - s₀)) i := fun i => by
    simp only [x, tchart]
    rw [← chart_add, ← ecoord_add]
    congr 2
    abel
  have hval : ∀ i, H (s (tz hk)) (tchart τ hk s i) =
      A i (t₀, x i) + (A i).linear (s (tz hk) - t₀, disp τ rfl (ecoord hk (s - s₀)) i) := by
    intro i
    rw [hA i _ _ (hs i).1 (hs i).2.1 (hs i).2.2, hcs, affine_pair (A i) t₀]
  ext a
  rw [← map_sub, hLc, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Pi.add_apply, hJ]
  simp only [Gt, Kt, tgt]
  rw [hval, hval]
  simp only [x] at hHx
  rw [hHx, hHx]
  have htz : (s - s₀) (tz hk) = s (tz hk) - t₀ := rfl
  rw [htz]
  simp only [Pi.add_apply]
  ring

end Deriv

end DiffCochain

end AdmissiblePrescribable

end
