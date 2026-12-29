module

public import TopComb.PL.Intersection
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Local signs of maps that are linear near the points of a coincidence

Let `f` have the derivatives of linear maps `L i` along the edges of `σ i` at the points `x i`. The
columns of the intersection matrix of `TopComb.localSign` are combined with the coordinates of
vectors `u i` in the directions of `σ i` and of a vector `q` (`kerVec`); the result is
`L i (u i) - q` in block `i` (`interMatrix_mulVec_kerVec`).

* `localSign_ne_zero_of_injective`: the local sign is not zero if `L i (u i) = q` for all `i` has
  only the trivial solution.
* `localSign_eq_neg`: comparison of the signs at two coincidences whose linear maps differ in one
  block by a map of rank one.
-/

@[expose] public section

noncomputable section

open Finset TopComb Matrix

namespace TopComb.TolerantTverberg.Dimension

variable {r N d : ℕ}

/-! ### Columns -/

/-- The edge direction `e_v - e_{v₀}`, where `v₀` is the least vertex of `A`. -/
def edgeVec (A : Finset (Fin (N + 1))) (v : Fin (N + 1)) : Fin (N + 1) → ℝ :=
  vertVec (v : ℕ) - vertVec (minV A : ℕ)

theorem vertVec_apply (v w : Fin (N + 1)) :
    (vertVec (v : ℕ) : Fin (N + 1) → ℝ) w = if w = v then 1 else 0 := by
  simp [vertVec, Fin.val_inj]

theorem minV_mem {A : Finset (Fin (N + 1))} (hA : A.Nonempty) : minV A ∈ A := by
  simp only [minV, hA, dite_true]
  exact min'_mem A hA

/-- A vector `u` on `A` with coordinate sum `0` is the combination of the edge directions with
coefficients `u v`. -/
theorem sum_smul_edgeVec {A : Finset (Fin (N + 1))} (hA : A.Nonempty) {u : Fin (N + 1) → ℝ}
    (hu : ∀ v ∉ A, u v = 0) (hu0 : ∑ v, u v = 0) :
    ∑ v ∈ A.erase (minV A), u v • edgeVec A v = u := by
  have h1 : ∑ v ∈ A.erase (minV A), u v • edgeVec A v = ∑ v, u v • edgeVec A v := by
    rw [← sum_subset (subset_univ A) fun v _ hv => by rw [hu v hv, zero_smul],
      ← add_sum_erase _ _ (minV_mem hA)]
    simp [edgeVec]
  rw [h1]
  funext w
  simp only [edgeVec, smul_sub, sum_sub_distrib, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, vertVec_apply, mul_ite, mul_one, mul_zero]
  by_cases h : w = minV A <;> simp [h, hu0]

/-- A sum over the column labels, block by block. -/
theorem sum_colSet (σ : Fin r → Finset (Fin (N + 1))) (F : ColIdx r → ℝ) :
    ∑ c ∈ colSet d σ, F c =
      (∑ j : Fin r, ∑ v ∈ (σ j).erase (minV (σ j)), F (toLex ((j : WithTop (Fin r)), (v : ℕ)))) +
        ∑ k : Fin d, F (toLex ((⊤ : WithTop (Fin r)), (k : ℕ))) := by
  have hdisj : Disjoint (univ.biUnion fun j : Fin r =>
      ((σ j).erase (minV (σ j))).image fun v : Fin (N + 1) =>
        toLex ((j : WithTop (Fin r)), (v : ℕ)))
      ((univ : Finset (Fin d)).image fun k : Fin d => toLex ((⊤ : WithTop (Fin r)), (k : ℕ))) := by
    rw [disjoint_left]
    simp only [mem_biUnion, mem_image, mem_univ, true_and]
    rintro _ ⟨j, v, _, rfl⟩ ⟨k, hk⟩
    simp at hk
  have hpd : ((univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint fun j =>
      ((σ j).erase (minV (σ j))).image fun v : Fin (N + 1) =>
        toLex ((j : WithTop (Fin r)), (v : ℕ)) := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]
    simp only [mem_image]
    rintro _ ⟨v, _, rfl⟩ ⟨w, _, h⟩
    simp only [toLex_inj, Prod.mk.injEq, WithTop.coe_inj] at h
    exact hij h.1.symm
  rw [colSet, sum_union hdisj, sum_biUnion hpd, sum_image fun k _ k' _ h => by
    simpa [Fin.val_inj] using h]
  refine congrArg₂ _ (sum_congr rfl fun j _ => ?_) rfl
  exact sum_image fun v _ w _ h => by simpa [Fin.val_inj] using h

/-- The label of column `b` of the intersection matrix. -/
def colLabel (σ : Fin r → Finset (Fin (N + 1))) (h : #(colSet d σ) = r * d) (b : Fin r × Fin d) :
    ColIdx r := (colSet d σ).orderEmbOfFin h (finProdFinEquiv b)

theorem colLabel_mem (σ : Fin r → Finset (Fin (N + 1))) (h : #(colSet d σ) = r * d)
    (b : Fin r × Fin d) : colLabel σ h b ∈ colSet d σ := orderEmbOfFin_mem _ _ _

theorem exists_colLabel_eq {σ : Fin r → Finset (Fin (N + 1))} (h : #(colSet d σ) = r * d)
    {c : ColIdx r} (hc : c ∈ colSet d σ) : ∃ b, colLabel σ h b = c := by
  rw [← mem_coe, ← range_orderEmbOfFin _ h] at hc
  obtain ⟨m, hm⟩ := hc
  exact ⟨finProdFinEquiv.symm m, by rw [colLabel, Equiv.apply_symm_apply, hm]⟩

theorem colLabel_injective (σ : Fin r → Finset (Fin (N + 1))) (h : #(colSet d σ) = r * d) :
    Function.Injective (colLabel σ h) :=
  ((colSet d σ).orderEmbOfFin h).injective.comp finProdFinEquiv.injective

theorem sum_colLabel (σ : Fin r → Finset (Fin (N + 1))) (h : #(colSet d σ) = r * d)
    (F : ColIdx r → ℝ) : ∑ b, F (colLabel σ h b) = ∑ c ∈ colSet d σ, F c :=
  sum_bij (fun b _ => colLabel σ h b) (fun b _ => colLabel_mem σ h b)
    (fun _ _ _ _ hbb => colLabel_injective σ h hbb)
    (fun _ hc => (exists_colLabel_eq h hc).imp fun _ hb => ⟨mem_univ _, hb⟩) fun _ _ => rfl

/-- The coefficients `u i v` for the column `(i, v)` and `- q k` for the diagonal column `k`. -/
def kerVec (u : Fin r → Fin (N + 1) → ℝ) (q : Fin d → ℝ) (c : ColIdx r) : ℝ :=
  WithTop.recTopCoe (C := fun _ => ℝ) (if h : (ofLex c).2 < d then - q ⟨_, h⟩ else 0)
    (fun i => if h : (ofLex c).2 < N + 1 then u i ⟨_, h⟩ else 0) (ofLex c).1

@[simp]
theorem kerVec_coe (u : Fin r → Fin (N + 1) → ℝ) (q : Fin d → ℝ) (i : Fin r) (v : Fin (N + 1)) :
    kerVec u q (toLex ((i : WithTop (Fin r)), (v : ℕ))) = u i v := by
  simp only [kerVec, ofLex_toLex, WithTop.recTopCoe_coe]
  exact dite_eq_left v.isLt

@[simp]
theorem kerVec_top (u : Fin r → Fin (N + 1) → ℝ) (q : Fin d → ℝ) (k : Fin d) :
    kerVec u q (toLex ((⊤ : WithTop (Fin r)), (k : ℕ))) = - q k := by
  simp only [kerVec, ofLex_toLex, WithTop.recTopCoe_top]
  exact dite_eq_left k.isLt

/-- If all coefficients are zero then `u = 0`. -/
theorem eq_zero_of_kerVec {σ : Fin r → Finset (Fin (N + 1))} (hne : ∀ i, (σ i).Nonempty)
    {u : Fin r → Fin (N + 1) → ℝ} (hu : ∀ i, ∀ v ∉ σ i, u i v = 0) (hu0 : ∀ i, ∑ v, u i v = 0)
    {q : Fin d → ℝ} (h : ∀ c ∈ colSet d σ, kerVec u q c = 0) : u = 0 := by
  funext i
  rw [← sum_smul_edgeVec (hne i) (hu i) (hu0 i)]
  refine sum_eq_zero fun v hv => ?_
  rw [← kerVec_coe u q i v, h _ (mem_colSet.2 (Or.inl ⟨i, v, hv, rfl⟩)), zero_smul]

/-! ### The intersection matrix -/

section Mat

variable {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {σ : Fin r → Finset (Fin (N + 1))}
  {x y : Fin r → Fin (N + 1) → ℝ} {L L' : Fin r → (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ)}

theorem interMatrix_apply (h : #(colSet d σ) = r * d) (a b : Fin r × Fin d) :
    interMatrix f σ x h a b = colVec f σ x (colLabel σ h b) a := rfl

theorem colVec_coe (hL : ∀ i, ∀ v ∈ σ i, lineDeriv ℝ f (x i) (edgeVec (σ i) v) =
      L i (edgeVec (σ i) v)) (j i : Fin r) {v : Fin (N + 1)} (hv : v ∈ σ j) (k : Fin d) :
    colVec f σ x (toLex ((j : WithTop (Fin r)), (v : ℕ))) (i, k) =
      if j = i then L i (edgeVec (σ i) v) k else 0 := by
  simp only [colVec, ofLex_toLex, WithTop.coe_ne_top, ite_false, WithTop.coe_inj]
  split_ifs with hij
  · subst hij
    exact congrFun (hL j v hv) k
  · rfl

theorem colVec_top (k k' : Fin d) (i : Fin r) :
    colVec f σ x (toLex ((⊤ : WithTop (Fin r)), (k' : ℕ))) (i, k) = if k = k' then 1 else 0 := by
  simp [colVec, Fin.val_inj]

/-- The intersection matrix applied to the coefficients `kerVec u q`: the block `i` of the result
is `L i (u i) - q`. -/
theorem interMatrix_mulVec_kerVec (h : #(colSet d σ) = r * d) (hne : ∀ i, (σ i).Nonempty)
    (hL : ∀ i, ∀ v ∈ σ i, lineDeriv ℝ f (x i) (edgeVec (σ i) v) = L i (edgeVec (σ i) v))
    {u : Fin r → Fin (N + 1) → ℝ} (hu : ∀ i, ∀ v ∉ σ i, u i v = 0) (hu0 : ∀ i, ∑ v, u i v = 0)
    (q : Fin d → ℝ) (i : Fin r) (k : Fin d) :
    (interMatrix f σ x h *ᵥ fun b => kerVec u q (colLabel σ h b)) (i, k) = L i (u i) k - q k := by
  simp only [Matrix.mulVec, dotProduct, interMatrix_apply]
  rw [sum_colLabel σ h fun c => colVec f σ x c (i, k) * kerVec u q c, sum_colSet]
  simp only [kerVec_coe, kerVec_top, colVec_top]
  rw [Fintype.sum_eq_single i fun j hj => sum_eq_zero fun v hv => by
    rw [colVec_coe hL j i (mem_of_mem_erase hv), ite_eq_right hj, zero_mul]]
  have h1 : ∑ v ∈ (σ i).erase (minV (σ i)),
      colVec f σ x (toLex ((i : WithTop (Fin r)), (v : ℕ))) (i, k) * u i v = L i (u i) k := by
    conv_rhs => rw [← sum_smul_edgeVec (hne i) (hu i) (hu0 i)]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun v hv => ?_
    rw [colVec_coe hL i i (mem_of_mem_erase hv), ite_eq_left rfl, mul_comm]
  rw [h1]
  simp [sub_eq_add_neg]

theorem localSign_eq (h : #(colSet d σ) = r * d) :
    localSign f σ x = ((SignType.sign (interMatrix f σ x h).det : SignType) : ℤ) := by
  simp [localSign, h]

theorem localSign_ne_zero_iff (h : #(colSet d σ) = r * d) :
    localSign f σ x ≠ 0 ↔ (interMatrix f σ x h).det ≠ 0 := by
  rw [localSign_eq h]
  rcases lt_trichotomy (interMatrix f σ x h).det 0 with h | h | h
  · simp [sign_neg h, h.ne]
  · simp [h]
  · simp [sign_pos h, h.ne']

/-- The local sign at `x` is not zero if the equations `L i (u i) = q` for vectors `u i` in the
directions of the faces `σ i` have only the trivial solution. -/
theorem localSign_ne_zero_of_injective (hr : 1 ≤ r) (h : #(colSet d σ) = r * d)
    (hne : ∀ i, (σ i).Nonempty)
    (hL : ∀ i, ∀ v ∈ σ i, lineDeriv ℝ f (x i) (edgeVec (σ i) v) = L i (edgeVec (σ i) v))
    (hinj : ∀ (u : Fin r → Fin (N + 1) → ℝ) (q : Fin d → ℝ), (∀ i, ∀ v ∉ σ i, u i v = 0) →
      (∀ i, ∑ v, u i v = 0) → (∀ i, L i (u i) = q) → u = 0) : localSign f σ x ≠ 0 := by
  classical
  rw [localSign_ne_zero_iff h]
  intro hdet
  obtain ⟨c, hc, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  -- the coefficients as a function of the label
  obtain ⟨c', hc'⟩ : ∃ c' : ColIdx r → ℝ, ∀ b, c' (colLabel σ h b) = c b :=
    ⟨Function.extend (colLabel σ h) c 0, fun b => (colLabel_injective σ h).extend_apply _ _ _⟩
  let S : Fin r → ℝ := fun i =>
    ∑ v ∈ (σ i).erase (minV (σ i)), c' (toLex ((i : WithTop (Fin r)), (v : ℕ)))
  let u : Fin r → Fin (N + 1) → ℝ := fun i v =>
    if v ∈ (σ i).erase (minV (σ i)) then c' (toLex ((i : WithTop (Fin r)), (v : ℕ)))
    else if v = minV (σ i) then - S i else 0
  let q : Fin d → ℝ := fun k => - c' (toLex ((⊤ : WithTop (Fin r)), (k : ℕ)))
  have hker : ∀ e ∈ colSet d σ, kerVec u q e = c' e := by
    intro e he
    rcases mem_colSet.1 he with ⟨j, v, hv, rfl⟩ | ⟨k, rfl⟩
    · rw [kerVec_coe]
      simp only [u, hv, ite_true]
    · rw [kerVec_top]
      simp only [q, neg_neg]
  have hu : ∀ i, ∀ v ∉ σ i, u i v = 0 := fun i v hv => by
    have h1 : v ∉ (σ i).erase (minV (σ i)) := fun h => hv (mem_of_mem_erase h)
    have h2 : v ≠ minV (σ i) := fun h => hv (h ▸ minV_mem (hne i))
    simp only [u, h1, h2, ite_false]
  have hu0 : ∀ i, ∑ v, u i v = 0 := fun i => by
    rw [← sum_subset (subset_univ (σ i)) fun v _ hv => hu i v hv,
      ← add_sum_erase _ _ (minV_mem (hne i))]
    have h1 : u i (minV (σ i)) = - S i := by
      simp only [u, notMem_erase, ite_false, ite_true]
    have h2 : ∑ v ∈ (σ i).erase (minV (σ i)), u i v = S i :=
      sum_congr rfl fun v hv => by simp only [u, hv, ite_true]
    rw [h1, h2, neg_add_cancel]
  have hMk : (fun b => kerVec u q (colLabel σ h b)) = c := by
    funext b
    rw [hker _ (colLabel_mem σ h b), hc']
  have hLu : ∀ i, L i (u i) = q := fun i => by
    funext k
    have := interMatrix_mulVec_kerVec (q := q) h hne hL hu hu0 i k
    rw [hMk, hMc] at this
    exact (sub_eq_zero.1 this.symm)
  have hu1 := hinj u q hu hu0 hLu
  have hq : q = 0 := by
    rw [← hLu ⟨0, hr⟩, hu1]
    simp
  apply hc
  rw [← hMk]
  funext b
  rcases mem_colSet.1 (colLabel_mem σ h b) with ⟨j, v, -, hv⟩ | ⟨k, hk⟩
  · rw [hv, kerVec_coe, hu1]; rfl
  · rw [hk, kerVec_top, hq]; simp

/-- Change of a determinant by a matrix of rank one, in terms of a solution of `M κ = t b`. -/
theorem mul_det_add_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.det ≠ 0) {b κ : ι → ℝ} (l : ι → ℝ) {t : ℝ} (h : M *ᵥ κ = t • b) :
    t * (M + Matrix.replicateCol Unit b * Matrix.replicateRow Unit l).det =
      (t + l ⬝ᵥ κ) * M.det := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hM
  have h1 : κ = t • (M⁻¹ *ᵥ b) := by
    rw [← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec]
  rw [Matrix.det_add_replicateCol_mul_replicateRow hu, Matrix.det_unique (n := Unit),
    Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc, ← Matrix.replicateCol_mulVec,
    Matrix.replicateRow_mul_replicateCol_apply]
  conv_rhs => rw [h1, dotProduct_smul, smul_eq_mul]
  ring

/-- **Opposite signs.** Let `x` and `y` be coincidences of `f` near which `f` is given by linear
maps `L i` and `L' i`. Suppose that `L' i = L i` except for one index `i₀`, where
`L' z = L z + (z w' - z w) b`. If `u ≠ 0` solves `L i (u i) = q` for `i ≠ i₀` and
`L (u i₀) = q + t b` with `t ≤ 0 ≤ t + u i₀ w' - u i₀ w`, then the signs at `x` and `y` are
opposite. -/
theorem localSign_eq_neg (h : #(colSet d σ) = r * d) (hne : ∀ i, (σ i).Nonempty)
    (hL : ∀ i, ∀ v ∈ σ i, lineDeriv ℝ f (x i) (edgeVec (σ i) v) = L i (edgeVec (σ i) v))
    (hL' : ∀ i, ∀ v ∈ σ i, lineDeriv ℝ f (y i) (edgeVec (σ i) v) = L' i (edgeVec (σ i) v))
    {i₀ : Fin r} (hLL : ∀ i ≠ i₀, L' i = L i) {b : Fin d → ℝ} {w w' : Fin (N + 1)}
    (hb : ∀ z, L' i₀ z = L i₀ z + (z w' - z w) • b)
    {u : Fin r → Fin (N + 1) → ℝ} (hu : ∀ i, ∀ v ∉ σ i, u i v = 0) (hu0 : ∀ i, ∑ v, u i v = 0)
    (hune : u ≠ 0) {q : Fin d → ℝ} {t : ℝ} (hq : ∀ i ≠ i₀, L i (u i) = q)
    (hq₀ : L i₀ (u i₀) = q + t • b) (ht : t ≤ 0) (ht' : 0 ≤ t + (u i₀ w' - u i₀ w))
    (hx : localSign f σ x ≠ 0) (hy : localSign f σ y ≠ 0) :
    localSign f σ y = - localSign f σ x := by
  have hMx := (localSign_ne_zero_iff h).1 hx
  have hMy := (localSign_ne_zero_iff h).1 hy
  set M := interMatrix f σ x h with hM
  set b' : Fin r × Fin d → ℝ := fun a => if a.1 = i₀ then b a.2 else 0 with hb'
  -- the row vector of the difference
  set l' : ColIdx r → ℝ := kerVec (fun i v => if i = i₀ then
    edgeVec (σ i₀) v w' - edgeVec (σ i₀) v w else 0) (0 : Fin d → ℝ) with hl'
  set l : Fin r × Fin d → ℝ := fun c => l' (colLabel σ h c) with hl
  set c : Fin r × Fin d → ℝ := fun c => kerVec u q (colLabel σ h c) with hc
  have hMM : interMatrix f σ y h =
      M + Matrix.replicateCol Unit b' * Matrix.replicateRow Unit l := by
    ext ⟨i, k⟩ e
    rw [Matrix.add_apply, Matrix.mul_apply]
    simp only [univ_unique, sum_singleton, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      hM, interMatrix_apply, hl]
    rcases mem_colSet.1 (colLabel_mem σ h e) with ⟨j, v, hv, hc⟩ | ⟨k', hc⟩
    · rw [hc, colVec_coe hL j i (mem_of_mem_erase hv), colVec_coe hL' j i (mem_of_mem_erase hv),
        hl', kerVec_coe]
      by_cases hji : j = i
      · subst hji
        by_cases hj : j = i₀
        · subst hj
          simp [hb', hb, mul_comm]
        · simp [hb', hj, hLL j hj]
      · by_cases hj : j = i₀
        · have : i ≠ i₀ := fun h => hji (hj.trans h.symm)
          simp [hb', hji, this]
        · simp [hji, hj]
    · rw [hc, colVec_top, colVec_top, hl', kerVec_top]
      simp
  have hMc : M *ᵥ c = t • b' := by
    funext ⟨i, k⟩
    rw [hM, hc, interMatrix_mulVec_kerVec h hne hL hu hu0]
    by_cases hi : i = i₀
    · subst hi
      simp [hq₀, hb']
    · simp [hq i hi, hb', hi]
  have hlc : l ⬝ᵥ c = u i₀ w' - u i₀ w := by
    simp only [dotProduct, hl, hc]
    rw [sum_colLabel σ h fun c => l' c * kerVec u q c, sum_colSet]
    simp only [hl', kerVec_coe, kerVec_top, Pi.zero_apply, neg_zero, zero_mul, sum_const_zero,
      add_zero]
    rw [Fintype.sum_eq_single i₀ fun j hj => sum_eq_zero fun v _ => by simp [hj]]
    have h1 := sum_smul_edgeVec (hne i₀) (hu i₀) (hu0 i₀)
    conv_rhs => rw [← h1]
    simp only [ite_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by ring
  have key := mul_det_add_vecMulVec hMx l hMc
  rw [← hMM, hlc] at key
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hMc
    apply hune
    refine eq_zero_of_kerVec hne hu hu0 (q := q) fun e he => ?_
    obtain ⟨a, rfl⟩ := exists_colLabel_eq h he
    by_contra hne0
    exact hMx (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, fun h0 => hne0 (congrFun h0 a), hMc⟩)
  have htneg : t < 0 := lt_of_le_of_ne ht ht0
  have htpos : 0 < t + (u i₀ w' - u i₀ w) := lt_of_le_of_ne ht' fun h0 => by
    rw [← h0, zero_mul] at key
    exact mul_ne_zero ht0 hMy key
  rw [localSign_eq h, localSign_eq h]
  have h2 := congrArg SignType.sign key
  rw [sign_mul, sign_mul, sign_neg htneg, sign_pos htpos, one_mul] at h2
  rw [← hM, ← h2]
  simp

end Mat

end TopComb.TolerantTverberg.Dimension
