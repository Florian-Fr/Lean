module

public import TopComb.TolerantTverberg.Dimension.PrismSigns
public import TopComb.TolerantTverberg.Dimension.Interfaces

/-!
# Formula (B.5): the sign of an `r`-fold point of prisms

Let `p` be a crossing of a homotopy `G` in `H` on the facets `A_i ∖ {w_i}`, and let `x` be the
corresponding `r`-fold point of a map to the half-space that carries the prisms over the facets with
the height as time. `IsPrismPoint` collects what is needed about the derivatives.

* `exists_prismSign`: the local sign at `x` is `κ · ∏ (-1)^{position of w_i in A_i}` times the
  crossing sign at `p`, where `κ = ±1` depends only on `r`, `s` and `e`.

The matrix of the local sign is multiplied by the matrix `coordMat` of a change of basis: the new
columns are the edges of the facets, the directions `bary A_i - bary (A_i ∖ {w_i})` and the diagonal
directions. The product is the crossing matrix with a unit block added.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

noncomputable section

open Finset TopComb Matrix

namespace TopComb.TolerantTverberg.Dimension

variable {r N e t : ℕ}

/-! ### Signs of real numbers -/

/-- The sign of a real number as an integer, as a homomorphism. -/
def sgn : ℝ →*₀ ℤ := (SignType.castHom (α := ℤ)).comp signHom

theorem sgn_apply (x : ℝ) : sgn x = ((SignType.sign x : SignType) : ℤ) := rfl

theorem sgn_of_pos {x : ℝ} (hx : 0 < x) : sgn x = 1 := by simp [sgn_apply, sign_pos hx]

theorem sgn_neg_one : sgn (-1) = -1 := by simp [sgn_apply]

theorem sgn_eq_one_or {x : ℝ} (hx : x ≠ 0) : sgn x = 1 ∨ sgn x = -1 := by
  rcases hx.lt_or_gt with h | h
  · exact Or.inr (by simp [sgn_apply, sign_neg h])
  · exact Or.inl (sgn_of_pos h)

/-! ### Barycenters and edges -/

theorem sum_bary {A : Finset (Fin (N + 1))} (hA : A.Nonempty) : ∑ v, bary A v = 1 :=
  (bary_mem_simplex hA).2

theorem sum_edgeVec (A : Finset (Fin (N + 1))) (v : Fin (N + 1)) : ∑ u, edgeVec A v u = 0 := by
  simp [edgeVec, vertVec_apply]

theorem edgeVec_eq_zero {A : Finset (Fin (N + 1))} {v u : Fin (N + 1)} (hv : v ∈ A) (hu : u ∉ A) :
    edgeVec A v u = 0 := by
  have h1 : u ≠ v := fun h => hu (h ▸ hv)
  have h2 : u ≠ minV A := fun h => hu (h ▸ minV_mem ⟨v, hv⟩)
  simp [edgeVec, vertVec_apply, h1, h2]

/-! ### Prism points -/

/-- The derivatives of `f` at `x` and of `G` at `p` are related as at the point of the prisms over
the facets `A_i ∖ {w_i}` that belongs to the crossing `p`: `f` maps the edges of the facet as `G`
does, at height `0`, and in the direction from the barycenter of the facet to that of `A_i` the
height grows with speed `1` and the time decreases with speed `c > 0`. -/
structure IsPrismPoint (t : ℕ) (f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ)
    (G : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ) (A : Fin r → Finset (Fin (N + 1)))
    (w : Fin r → Fin (N + 1)) (x : Fin r → Fin (N + 1) → ℝ)
    (p : ℝ × (Fin r → Fin (N + 1) → ℝ)) (L : Fin r → (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (e + 1) → ℝ))
    (M : Fin r → (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin e → ℝ)) (τ : Fin r → Fin e → ℝ) (c : ℝ) :
    Prop where
  card : ∀ i, #(A i) = t + 2
  mem : ∀ i, w i ∈ A i
  lineDeriv_f : ∀ i, ∀ v ∈ A i,
    lineDeriv ℝ f (x i) (edgeVec (A i) v) = L i (edgeVec (A i) v)
  lineDeriv_G : ∀ i, ∀ v ∈ facets A w i,
    lineDeriv ℝ (G p.1) (p.2 i) (edgeVec (facets A w i) v) = M i (edgeVec (facets A w i) v)
  deriv_G : ∀ i k, deriv (fun u => G u (p.2 i) k) p.1 = τ i k
  pos : 0 < c
  edge : ∀ i, ∀ v ∈ facets A w i,
    L i (edgeVec (facets A w i) v) = lift (M i (edgeVec (facets A w i) v)) 0
  center : ∀ i, L i (bary (A i) - bary (facets A w i)) = lift (-(c • τ i)) 1

/-! ### Splitting off the last positions -/

/-- `Fin r × Fin (t + 1)` with the pairs `(i, t)` split off. -/
def lastEquiv (r t : ℕ) : Fin r × Fin (t + 1) ≃ (Fin r × Fin t) ⊕ Fin r where
  toFun c := Fin.lastCases (motive := fun _ => (Fin r × Fin t) ⊕ Fin r) (Sum.inr c.1)
    (fun j => Sum.inl (c.1, j)) c.2
  invFun := Sum.elim (fun c => (c.1, c.2.castSucc)) fun i => (i, Fin.last t)
  left_inv c := by
    obtain ⟨i, j⟩ := c
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  right_inv c := by rcases c with ⟨i, j⟩ | i <;> simp

@[simp]
theorem lastEquiv_castSucc (i : Fin r) (j : Fin t) :
    lastEquiv r t (i, j.castSucc) = Sum.inl (i, j) := by simp [lastEquiv]

@[simp]
theorem lastEquiv_last (i : Fin r) : lastEquiv r t (i, Fin.last t) = Sum.inr i := by
  simp [lastEquiv]

/-- The positions of the columns of the local sign, with the last edges of the faces split off. -/
def colSplit (r t m : ℕ) : ColPos r (t + 1) m ≃ ColPos r t m ⊕ Fin r where
  toFun := Sum.elim (fun c => (lastEquiv r t c).map Sum.inl id) fun k => Sum.inl (Sum.inr k)
  invFun := Sum.elim (Sum.elim (fun c => Sum.inl (c.1, c.2.castSucc)) Sum.inr)
    fun i => Sum.inl (i, Fin.last t)
  left_inv c := by
    rcases c with ⟨i, j⟩ | k
    · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    · rfl
  right_inv c := by rcases c with (⟨i, j⟩ | k) | i <;> simp

/-! ### The change of basis -/

section Basis

variable (A : Fin r → Finset (Fin (N + 1))) (w : Fin r → Fin (N + 1)) (c : ℝ)
  (b : Fin r → Fin (t + 1) → Fin (N + 1))

/-- The edge components of the new basis; `b i` enumerates the facet `A_i ∖ {w_i}`. -/
def basisU : ColPos r (t + 1) (e + 1) → Fin r → Fin (N + 1) → ℝ :=
  Sum.elim (fun a i => if i = a.1 then
      (Fin.snoc (fun j : Fin t => edgeVec (facets A w i) (b i j.succ))
        (bary (A i) - bary (facets A w i)) : Fin (t + 1) → Fin (N + 1) → ℝ) a.2 else 0)
    fun k i => if k = Fin.last e then -(c⁻¹ • (bary (A i) - bary (facets A w i))) else 0

/-- The diagonal components of the new basis. -/
def basisQ (r t e : ℕ) (c : ℝ) : ColPos r (t + 1) (e + 1) → Fin (e + 1) → ℝ :=
  Sum.elim (fun _ => 0) fun k => -(Pi.single k (if k = Fin.last e then c⁻¹ else 1))

/-- The matrix of the change of basis; `a i` enumerates the face `A_i`. -/
def coordMat (a : Fin r → Fin (t + 2) → Fin (N + 1)) :
    Matrix (ColPos r (t + 1) (e + 1)) (ColPos r (t + 1) (e + 1)) ℝ :=
  Matrix.of fun l l' => kerVec (basisU A w c b l') (basisQ r t e c l') (posLabel a l)

end Basis

theorem basisU_castSucc (A : Fin r → Finset (Fin (N + 1))) (w : Fin r → Fin (N + 1)) (c : ℝ)
    (b : Fin r → Fin (t + 1) → Fin (N + 1)) (i i' : Fin r) (j : Fin t) :
    basisU (e := e) A w c b (Sum.inl (i', j.castSucc)) i =
      if i = i' then edgeVec (facets A w i) (b i j.succ) else 0 := by
  simp only [basisU, Sum.elim_inl]
  congr 1
  exact Fin.snoc_castSucc (α := fun _ => Fin (N + 1) → ℝ) _ _ _

theorem basisU_last (A : Fin r → Finset (Fin (N + 1))) (w : Fin r → Fin (N + 1)) (c : ℝ)
    (b : Fin r → Fin (t + 1) → Fin (N + 1)) (i i' : Fin r) :
    basisU (e := e) A w c b (Sum.inl (i', Fin.last t)) i =
      if i = i' then bary (A i) - bary (facets A w i) else 0 := by
  simp only [basisU, Sum.elim_inl]
  congr 1
  exact Fin.snoc_last (α := fun _ => Fin (N + 1) → ℝ) _ _

/-- The determinant of the change of basis. -/
theorem det_coordMat {A : Fin r → Finset (Fin (N + 1))} {w : Fin r → Fin (N + 1)} (c : ℝ)
    (hA : ∀ i, #(A i) = t + 2) (q : Fin r → Fin (t + 2))
    (hq : ∀ i, (A i).orderEmbOfFin (hA i) (q i) = w i) (hU : ∀ i, #(facets A w i) = t + 1) :
    (coordMat (e := e) A w c (fun i => (facets A w i).orderEmbOfFin (hU i))
      fun i => (A i).orderEmbOfFin (hA i)).det = (∏ i, (blockMat t (q i)).det) * c⁻¹ := by
  set a : Fin r → Fin (t + 2) → Fin (N + 1) := fun i => (A i).orderEmbOfFin (hA i) with ha
  set b : Fin r → Fin (t + 1) → Fin (N + 1) := fun i => (facets A w i).orderEmbOfFin (hU i) with hb
  have hinj : ∀ i, Function.Injective (a i) := fun i => ((A i).orderEmbOfFin (hA i)).injective
  have hba : ∀ i j, b i j = a i ((q i).succAbove j) := fun i j => by
    have hw : facets A w i = (A i).erase ((A i).orderEmbOfFin (hA i) (q i)) := by rw [hq, facets]
    have h1 := hU i
    rw [hw] at h1
    simp only [hb, ha]
    rw [← orderEmbOfFin_erase (hA i) (q i) h1 j]
    congr 1
    simp only [hw]
  have hmin : ∀ i, minV (facets A w i) = a i ((q i).succAbove 0) := fun i => by
    rw [minV_eq (hU i), ← hba]
  have hbA : ∀ i l, bary (A i) (a i l) = ((t + 2 : ℕ) : ℝ)⁻¹ := fun i l => by
    rw [bary_of_mem (orderEmbOfFin_mem _ _ _), hA]
  have hbU : ∀ i l, bary (facets A w i) (a i l) =
      if l = q i then 0 else ((t + 1 : ℕ) : ℝ)⁻¹ := fun i l => by
    split_ifs with h
    · exact bary_of_notMem (by rw [h, facets, ← hq i]; exact notMem_erase _ _)
    · rw [bary_of_mem, hU]
      rw [facets, ← hq i]
      exact mem_erase.2 ⟨fun h' => h (hinj i h'), orderEmbOfFin_mem _ _ _⟩
  have hblock : coordMat (e := e) A w c b a =
      Matrix.fromBlocks ((blockDiagonal fun i => blockMat t (q i)).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _))
        ((coordMat (e := e) A w c b a).submatrix Sum.inl Sum.inr) 0
        (diagonal fun k => if k = Fin.last e then c⁻¹ else 1) := by
    ext (⟨i, j⟩ | k) (⟨i', j'⟩ | k')
    · simp only [coordMat, of_apply, posLabel, Sum.elim_inl, kerVec_coe, fromBlocks_apply₁₁,
        submatrix_apply, Equiv.prodComm_apply, Prod.swap, blockDiagonal_apply]
      refine Fin.lastCases ?_ (fun j' => ?_) j'
      · rw [basisU_last, blockMat_last]
        by_cases h : i = i'
        · rw [ite_eq_left h, ite_eq_left h, Pi.sub_apply, hbA, hbU]
        · rw [ite_eq_right h, ite_eq_right h]
          rfl
      · rw [basisU_castSucc, blockMat_castSucc]
        by_cases h : i = i'
        · simp only [h, ite_true]
          simp only [edgeVec, Pi.sub_apply, vertVec_apply, hmin, hba, (hinj i').eq_iff]
        · simp only [h, ite_false]
          rfl
    · rfl
    · simp [coordMat, posLabel, basisQ]
    · simp only [coordMat, of_apply, posLabel, Sum.elim_inr, kerVec_top, basisQ, Pi.neg_apply,
        neg_neg, fromBlocks_apply₂₂, diagonal_apply, Pi.single_apply]
      by_cases h : k = k'
      · simp [h]
      · simp [h]
  rw [hblock, det_fromBlocks_zero₂₁, det_submatrix_equiv_self, det_blockDiagonal, det_diagonal,
    Fin.prod_univ_castSucc]
  simp [(Fin.castSucc_lt_last _).ne]

/-! ### The product with the matrix of the local sign -/

section Product

variable {f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ} {G : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ}
  {A : Fin r → Finset (Fin (N + 1))} {w : Fin r → Fin (N + 1)} {x : Fin r → Fin (N + 1) → ℝ}
  {p : ℝ × (Fin r → Fin (N + 1) → ℝ)} {L : Fin r → (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (e + 1) → ℝ)}
  {M : Fin r → (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin e → ℝ)} {τ : Fin r → Fin e → ℝ} {c : ℝ}

theorem IsPrismPoint.card_facets (H : IsPrismPoint t f G A w x p L M τ c) (i : Fin r) :
    #(facets A w i) = t + 1 := by
  rw [facets, card_erase_of_mem (H.mem i), H.card]
  rfl

/-- The new basis consists of vectors in the directions of the faces. -/
theorem IsPrismPoint.basisU_mem (H : IsPrismPoint t f G A w x p L M τ c)
    (b : Fin r → Fin (t + 1) → Fin (N + 1)) (hb : ∀ i j, b i j ∈ facets A w i)
    (l : ColPos r (t + 1) (e + 1)) (i : Fin r) :
    (∀ v ∉ A i, basisU A w c b l i v = 0) ∧ ∑ v, basisU A w c b l i v = 0 := by
  have hAne : (A i).Nonempty := ⟨_, H.mem i⟩
  have hUne : (facets A w i).Nonempty := ⟨_, hb i 0⟩
  have hbar : (∀ v ∉ A i, (bary (A i) - bary (facets A w i)) v = 0) ∧
      ∑ v, (bary (A i) - bary (facets A w i)) v = 0 := by
    refine ⟨fun v hv => ?_, ?_⟩
    · rw [Pi.sub_apply, bary_of_notMem hv,
        bary_of_notMem (s := facets A w i) fun h => hv (mem_of_mem_erase h), sub_zero]
    · simp only [Pi.sub_apply, sum_sub_distrib, sum_bary hAne, sum_bary hUne, sub_self]
  rcases l with ⟨i', j⟩ | k
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [basisU_last]
      split_ifs
      · exact hbar
      · simp
    · rw [basisU_castSucc]
      split_ifs
      · exact ⟨fun v hv => edgeVec_eq_zero (hb i _) fun h => hv (mem_of_mem_erase h),
          sum_edgeVec _ _⟩
      · simp
  · simp only [basisU, Sum.elim_inr]
    split_ifs
    · refine ⟨fun v hv => ?_, ?_⟩
      · rw [Pi.neg_apply, Pi.smul_apply, hbar.1 v hv, smul_zero, neg_zero]
      · simp only [Pi.neg_apply, Pi.smul_apply, sum_neg_distrib, ← smul_sum, hbar.2, smul_zero,
          neg_zero]
    · simp

/-- The last columns of the product: `time × speed`, above the unit block. -/
def prismCol (τ : Fin r → Fin e → ℝ) (c : ℝ) : Matrix (Fin r × Fin e) (Fin r) ℝ :=
  Matrix.of fun a i => if a.1 = i then -(c * τ a.1 a.2) else 0

/-- The images of the new basis vectors are the columns of the crossing matrix with a unit block
added. -/
theorem IsPrismPoint.apply_basis (H : IsPrismPoint t f G A w x p L M τ c)
    (hU : ∀ i, #(facets A w i) = t + 1) (h' : #(crossColSet e (facets A w)) = r * e)
    (ρ' : Fin r × Fin e ≃ ColPos r t (e + 1))
    (hρ' : ∀ b, (crossColSet e (facets A w)).orderEmbOfFin h' (finProdFinEquiv b) =
      posLabel (fun i => (facets A w i).orderEmbOfFin (hU i)) (ρ' b))
    (l : ColPos r (t + 1) (e + 1)) (i : Fin r) (k : Fin (e + 1)) :
    L i (basisU A w c (fun i => (facets A w i).orderEmbOfFin (hU i)) l i) k -
        basisQ r t e c l k =
      fromBlocks (crossMatrix G (facets A w) p h') (prismCol τ c) 0 1 (lastEquiv r e (i, k))
        ((colSplit r t (e + 1)).trans (Equiv.sumCongr ρ'.symm (Equiv.refl _)) l) := by
  set b : Fin r → Fin (t + 1) → Fin (N + 1) := fun i => (facets A w i).orderEmbOfFin (hU i) with hb
  have hbm : ∀ i j, b i j ∈ facets A w i := fun i j => orderEmbOfFin_mem _ _ _
  have hC : ∀ (a : Fin r × Fin e) (m : ColPos r t (e + 1)),
      crossMatrix G (facets A w) p h' a (ρ'.symm m) =
        crossVec G (facets A w) p (posLabel b m) a := fun a m => by
    rw [crossMatrix, of_apply, hρ', Equiv.apply_symm_apply]
  rcases l with ⟨i', j⟩ | k'
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · -- the directions between the barycenters
      rw [basisU_last]
      refine Fin.lastCases ?_ (fun k => ?_) k
      · by_cases hi : i = i'
        · simp [hi, H.center, colSplit, basisQ]
        · simp [hi, colSplit, basisQ]
      · by_cases hi : i = i'
        · simp only [hi, ite_true, H.center, lift, colSplit, basisQ, prismCol]
          simp
        · simp [hi, colSplit, basisQ, prismCol]
    · -- the edges of the facets
      rw [basisU_castSucc]
      have h1 : posLabel (m := e + 1) b (Sum.inl (i', j)) ≠ timeIdx r e := by
        simp [posLabel, timeIdx]
      refine Fin.lastCases ?_ (fun k => ?_) k
      · by_cases hi : i = i'
        · simp [hi, H.edge i' _ (hbm i' _), colSplit, basisQ]
        · simp [hi, colSplit, basisQ]
      · have h2 : crossVec G (facets A w) p (posLabel (m := e + 1) b (Sum.inl (i', j))) (i, k) =
            if i' = i then M i (edgeVec (facets A w i) (b i' j.succ)) k else 0 := by
          rw [crossVec, ite_eq_right h1]
          exact colVec_coe H.lineDeriv_G i' i (hbm i' j.succ) k
        simp only [colSplit, basisQ, Equiv.trans_apply, Equiv.coe_fn_mk, Sum.elim_inl,
          lastEquiv_castSucc, Sum.map_inl, Equiv.sumCongr_apply, fromBlocks_apply₁₁, hC, h2,
          Pi.zero_apply, sub_zero]
        by_cases hi : i = i'
        · subst hi
          simp only [ite_true]
          rw [H.edge i _ (hbm i _)]
          exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
        · simp [hi, Ne.symm hi]
  · refine Fin.lastCases ?_ (fun k' => ?_) k'
    · -- the time column
      have h1 : posLabel (m := e + 1) b (Sum.inr (Fin.last e)) = timeIdx r e := by
        simp [posLabel, timeIdx]
      have hc := H.pos.ne'
      simp only [basisU, Sum.elim_inr, ite_true, map_neg, map_smul, H.center, basisQ, Pi.neg_apply,
        Pi.smul_apply, sub_neg_eq_add]
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp [colSplit]
      · simp only [colSplit, Equiv.trans_apply, Equiv.coe_fn_mk, Sum.elim_inr,
          lastEquiv_castSucc, Equiv.sumCongr_apply, Sum.map_inl, fromBlocks_apply₁₁, hC, h1]
        rw [crossVec, ite_eq_left rfl, H.deriv_G]
        have h2 : lift (-(c • τ i)) 1 k.castSucc = -(c * τ i k) :=
          Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
        rw [h2, Pi.single_eq_of_ne (Fin.castSucc_lt_last k).ne, smul_eq_mul]
        field_simp
        ring
    · -- the diagonal columns
      have hk' : k'.castSucc ≠ Fin.last e := (Fin.castSucc_lt_last k').ne
      have h1 : posLabel (m := e + 1) b (Sum.inr k'.castSucc) ≠ timeIdx r e := by
        simp [posLabel, timeIdx, k'.isLt.ne]
      have h3 : posLabel (m := e + 1) b (Sum.inr k'.castSucc) =
        toLex ((⊤ : WithTop (Fin r)), (k' : ℕ)) := rfl
      simp only [basisU, Sum.elim_inr, hk', ite_false, map_zero, basisQ, Pi.neg_apply,
        Pi.zero_apply, zero_sub, neg_neg]
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp [colSplit, hk'.symm]
      · simp only [colSplit, Equiv.trans_apply, Equiv.coe_fn_mk, Sum.elim_inr,
          lastEquiv_castSucc, Equiv.sumCongr_apply, Sum.map_inl, fromBlocks_apply₁₁, hC]
        rw [crossVec, ite_eq_right h1, h3, colVec_top]
        simp [Pi.single_apply]

/-! ### The comparison -/

/-- The local sign is `∏ (-1)^{q_i}` times the crossing sign, up to a sign that is the same for all
data. Here `q i` is the position of `w_i` in `A_i`. -/
theorem IsPrismPoint.sgn_det (H : IsPrismPoint t f G A w x p L M τ c)
    (h : #(colSet (e + 1) A) = r * (e + 1)) (h' : #(crossColSet e (facets A w)) = r * e)
    (hU : ∀ i, #(facets A w i) = t + 1) (q : Fin r → Fin (t + 2))
    (hq : ∀ i, (A i).orderEmbOfFin (H.card i) (q i) = w i)
    (ρ : Fin r × Fin (e + 1) ≃ ColPos r (t + 1) (e + 1))
    (hρ : ∀ b, colLabel A h b = posLabel (fun i => (A i).orderEmbOfFin (H.card i)) (ρ b))
    (ρ' : Fin r × Fin e ≃ ColPos r t (e + 1))
    (hρ' : ∀ b, (crossColSet e (facets A w)).orderEmbOfFin h' (finProdFinEquiv b) =
      posLabel (fun i => (facets A w i).orderEmbOfFin (hU i)) (ρ' b)) :
    sgn (interMatrix f A x h).det * ((∏ i, (-1) ^ (q i : ℕ)) * sgn (blockMat t 0).det ^ r) =
      (Equiv.Perm.sign ((ρ.symm.trans (lastEquiv r e)).symm.trans
        ((colSplit r t (e + 1)).trans (Equiv.sumCongr ρ'.symm (Equiv.refl _)))) : ℤˣ) *
        sgn (crossMatrix G (facets A w) p h').det := by
  set b : Fin r → Fin (t + 1) → Fin (N + 1) := fun i => (facets A w i).orderEmbOfFin (hU i) with hb
  set a : Fin r → Fin (t + 2) → Fin (N + 1) := fun i => (A i).orderEmbOfFin (H.card i) with ha
  set e₁ := ρ.symm.trans (lastEquiv r e) with he₁
  set e₂ := (colSplit r t (e + 1)).trans (Equiv.sumCongr ρ'.symm (Equiv.refl _)) with he₂
  set F := fromBlocks (crossMatrix G (facets A w) p h') (prismCol τ c)
    (0 : Matrix (Fin r) (Fin r × Fin e) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ) with hF
  have hbm : ∀ i j, b i j ∈ facets A w i := fun i j => orderEmbOfFin_mem _ _ _
  have hprod : (interMatrix f A x h).submatrix ρ.symm ρ.symm * coordMat A w c b a =
      F.submatrix e₁ e₂ := by
    ext l l'
    obtain ⟨⟨i, k⟩, rfl⟩ := ρ.surjective l
    have h1 := interMatrix_mulVec_kerVec (x := x) h (fun i => ⟨_, H.mem i⟩) H.lineDeriv_f
      (fun i => (H.basisU_mem b hbm l' i).1) (fun i => (H.basisU_mem b hbm l' i).2)
      (basisQ r t e c l') i k
    rw [H.apply_basis hU h' ρ' hρ' l' i k] at h1
    rw [submatrix_apply, he₁, Equiv.trans_apply, Equiv.symm_apply_apply]
    refine Eq.trans ?_ h1
    rw [Matrix.mul_apply, ← Equiv.sum_comp ρ]
    simp only [submatrix_apply, Equiv.symm_apply_apply, mulVec, dotProduct, coordMat, of_apply, hρ]
  have hsub : F.submatrix e₁ e₂ = (F.submatrix id (e₁.symm.trans e₂)).submatrix e₁ e₁ := by
    ext l l'
    simp
  have hdet := congrArg det hprod
  rw [det_mul, det_submatrix_equiv_self, hsub, det_submatrix_equiv_self, det_permute', hF,
    det_fromBlocks_zero₂₁, det_one, mul_one, ha, hb, det_coordMat c H.card q hq hU,
    prod_congr rfl fun i _ => det_blockMat t (q i)] at hdet
  have hs := congrArg sgn hdet
  simp only [map_mul, map_prod, map_pow, sgn_neg_one, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin, sgn_of_pos (inv_pos.2 H.pos), mul_one] at hs
  rw [hs]
  congr 1
  exact sign_units_cast _

end Product

/-- **Formula (B.5) of arXiv:2612.30206, the signs.** For fixed `r`, `s = t + 1` and `e` there is a
sign `κ` such that at every prism point the local sign is `κ · facetSign` times the sign of the
crossing. -/
theorem exists_prismSign (hrs : r * (t + 1) + (e + 1) = r * (e + 1)) :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧ ∀ (N : ℕ) (f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ)
      (G : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ) (A : Fin r → Finset (Fin (N + 1)))
      (w : Fin r → Fin (N + 1)) (x : Fin r → Fin (N + 1) → ℝ)
      (p : ℝ × (Fin r → Fin (N + 1) → ℝ))
      (L : Fin r → (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (e + 1) → ℝ))
      (M : Fin r → (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin e → ℝ)) (τ : Fin r → Fin e → ℝ) (c : ℝ),
      IsPrismPoint t f G A w x p L M τ c →
        localSign f A x = κ * (facetSign A w * crossSign G (facets A w) p) := by
  have hrs' : r * t + (e + 1) = r * e := by
    have h1 : r * (t + 1) = r * t + r := by ring
    have h2 : r * (e + 1) = r * e + r := by ring
    omega
  obtain ⟨ρ, hρ⟩ := exists_colEnum r (t + 1) (e + 1) (r * (e + 1)) hrs
  obtain ⟨ρ', hρ'⟩ := exists_colEnum r t (e + 1) (r * e) hrs'
  set ρ₁ : Fin r × Fin (e + 1) ≃ ColPos r (t + 1) (e + 1) := finProdFinEquiv.trans ρ with hρ₁
  set ρ₂ : Fin r × Fin e ≃ ColPos r t (e + 1) := finProdFinEquiv.trans ρ' with hρ₂
  set ε : ℤˣ := Equiv.Perm.sign ((ρ₁.symm.trans (lastEquiv r e)).symm.trans
    ((colSplit r t (e + 1)).trans (Equiv.sumCongr ρ₂.symm (Equiv.refl _)))) with hε
  have hδ := sgn_eq_one_or (det_blockMat_zero_ne_zero t)
  set δ : ℤ := sgn (blockMat t 0).det ^ r with hδr
  have hδ1 : δ = 1 ∨ δ = -1 := by
    rcases hδ with h | h
    · exact Or.inl (by rw [hδr, h, one_pow])
    · rw [hδr, h]
      exact neg_one_pow_eq_or ℤ r
  refine ⟨ε * δ, ?_, fun N f G A w x p L M τ c H => ?_⟩
  · rcases Int.units_eq_one_or ε with h | h <;> rcases hδ1 with h' | h' <;> simp [h, h']
  have hU := H.card_facets
  have h : #(colSet (e + 1) A) = r * (e + 1) := by
    rw [card_colSet, ← hrs]
    simp [prodDim, dims, H.card]
  have h' : #(crossColSet e (facets A w)) = r * e := by
    rw [card_crossColSet, ← hrs', add_assoc]
    simp [prodDim, dims, hU]
  choose q hq using fun i => exists_orderEmbOfFin_eq (H.card i) (H.mem i)
  have hf : facetSign A w = ∏ i, (-1) ^ (q i : ℕ) := by
    refine prod_congr rfl fun i _ => ?_
    rw [posSign, ← card_filter_lt_orderEmbOfFin (H.card i) (q i), hq i]
  have key := H.sgn_det h h' hU q hq ρ₁
    (fun b => hρ N _ (fun i => ((A i).orderEmbOfFin (H.card i)).strictMono) _ h (fun c => ?_) _) ρ₂
    (fun b => hρ' N _ (fun i => ((facets A w i).orderEmbOfFin (hU i)).strictMono) _ h'
      (fun c => ?_) _)
  · rw [localSign_eq h, ← sgn_apply, crossSign, dite_eq_left h', ← sgn_apply, hf]
    rw [← hε, ← hδr] at key
    have h1 : (∏ i, (-1 : ℤ) ^ (q i : ℕ)) * ∏ i, (-1 : ℤ) ^ (q i : ℕ) = 1 := by
      rw [← prod_mul_distrib]
      exact prod_eq_one fun i _ => by rw [← mul_pow]; simp
    have h2 : δ * δ = 1 := by rcases hδ1 with h | h <;> simp [h]
    linear_combination (δ * ∏ i, (-1 : ℤ) ^ (q i : ℕ)) * key -
      sgn (interMatrix f A x h).det * h1 * (δ * δ) - sgn (interMatrix f A x h).det * h2
  · rcases c with ⟨i, j⟩ | k
    · exact mem_colSet.2 (Or.inl ⟨i, _, orderEmbOfFin_succ_mem (H.card i) j, rfl⟩)
    · exact mem_colSet.2 (Or.inr ⟨k, rfl⟩)
  · rcases c with ⟨i, j⟩ | k
    · exact mem_insert_of_mem
        (mem_colSet.2 (Or.inl ⟨i, _, orderEmbOfFin_succ_mem (hU i) j, rfl⟩))
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_colSet.2 (Or.inr ⟨k, rfl⟩))

end TopComb.TolerantTverberg.Dimension
