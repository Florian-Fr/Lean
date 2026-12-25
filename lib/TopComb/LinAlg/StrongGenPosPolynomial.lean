module

public import TopComb.LinAlg.StrongGenPosCriterion
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-!
# A polynomial whose nonvanishing implies strong general position (Perles–Sigron)

`exists_mvPolynomial_strongGenPos`: for all `d ≥ 1` and `n` there is a nonzero polynomial `P` in
`n d` variables such that any `n` points of `ℝ^d` are distinct and in strong general position
unless `P` vanishes at the vector of their coordinates. This is the statement of Section 3 of
M. A. Perles and M. Sigron, *Strong general position*, arXiv:1409.2899.

## Proof outline

A family of vectors is linearly independent, and spans of families meet trivially, if a matrix
with polynomial entries has trivial kernel. For a real matrix `A` this means `det (Aᵀ A) ≠ 0`
(`exists_mvPolynomial_forall_injective`). For finitely many such matrices, which suffice by
`TopComb.strongGenPos_iff_of_genPos`, `P` is the product of these determinants. It does not
vanish at the points of `TopComb.StrongGP.exists_linSGP`.
-/

noncomputable section

open Finset Module Submodule MvPolynomial

namespace TopComb

namespace StrongGP

/-- For a matrix `A` with polynomial entries whose value at `q` has trivial kernel there is a
polynomial `P` with `P(q) ≠ 0` such that `A(x)` has trivial kernel whenever `P(x) ≠ 0`. -/
theorem exists_mvPolynomial_forall_injective {σ α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β (MvPolynomial σ ℝ)) (q : σ → ℝ)
    (hq : ∀ v, (A.map (eval q)).mulVec v = 0 → v = 0) :
    ∃ P : MvPolynomial σ ℝ, eval q P ≠ 0 ∧
      ∀ x, eval x P ≠ 0 → ∀ v, (A.map (eval x)).mulVec v = 0 → v = 0 := by
  classical
  have key : ∀ x, eval x (A.transpose * A).det =
      ((A.map (eval x)).transpose * A.map (eval x)).det := by
    intro x
    rw [RingHom.map_det]
    congr 1
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.transpose_map]
  refine ⟨(A.transpose * A).det, ?_, fun x hx v hv => ?_⟩
  · rw [key]
    intro h
    obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    refine hv (hq v ?_)
    rw [← Matrix.mulVec_mulVec] at h0
    have h1 : dotProduct ((A.map (eval q)).mulVec v) ((A.map (eval q)).mulVec v) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_mulVec, h0, dotProduct_zero]
    exact dotProduct_self_eq_zero.1 h1
  · rw [key] at hx
    by_contra hne
    refine hx (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hne, ?_⟩)
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

variable {n d r : ℕ}

/-- The matrix of the equations `z_i = z_{i'}` (and `(z_i)_0 = 0` if `b` is true) for the vectors
`z_i = ∑_{j ∈ F_i} λ_{ij} (1, x_j)` in the unknowns `λ_{ij}`. -/
def relMatrix (d : ℕ) (F : Fin r → Finset (Fin n)) (b : Bool) :
    Matrix ((Fin r × Fin r × Fin (d + 1)) ⊕ Fin r) (Σ i, F i) (MvPolynomial (Fin n × Fin d) ℝ) :=
  fun a k => match a with
    | .inl (i, i', c) => ((if k.1 = i then 1 else 0) - (if k.1 = i' then 1 else 0)) *
        (Fin.cons 1 (fun e => MvPolynomial.X (k.2.1, e)) :
          Fin (d + 1) → MvPolynomial (Fin n × Fin d) ℝ) c
    | .inr i => if b then if k.1 = i then 1 else 0 else 0

/-- The coordinates of `n` points as one vector. -/
def coords (x : Fin n → Fin d → ℝ) : Fin n × Fin d → ℝ := fun e => x e.1 e.2

/-- The vector `∑_{j ∈ F_i} λ_{ij} (1, x_j)`. -/
def relSum (x : Fin n → Fin d → ℝ) (F : Fin r → Finset (Fin n)) (v : (Σ i, F i) → ℝ)
    (i : Fin r) : W d :=
  ∑ j : F i, v ⟨i, j⟩ • ιA d (x j)

theorem relSum_mem (x : Fin n → Fin d → ℝ) (F : Fin r → Finset (Fin n)) (v : (Σ i, F i) → ℝ)
    (i : Fin r) : relSum x F v i ∈ hullLift x (F i) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (subset_span ⟨j, j.2, rfl⟩)

theorem relMatrix_mulVec_eq_zero (x : Fin n → Fin d → ℝ) (F : Fin r → Finset (Fin n)) (b : Bool)
    (v : (Σ i, F i) → ℝ) :
    ((relMatrix d F b).map (eval (coords x))).mulVec v = 0 ↔
      (∀ i i', relSum x F v i = relSum x F v i') ∧ (b → ∀ i, relSum x F v i 0 = 0) := by
  have hL : ∀ (j : Fin n) (c : Fin (d + 1)), eval (coords x)
      ((Fin.cons 1 (fun e => MvPolynomial.X (j, e)) :
        Fin (d + 1) → MvPolynomial (Fin n × Fin d) ℝ) c) =
        ιA d (x j) c := by
    intro j c
    refine Fin.cases ?_ (fun e => ?_) c <;> simp [coords]
  have hs : ∀ i c, relSum x F v i c =
      ∑ k : (Σ i, F i), (if k.1 = i then 1 else 0) * ιA d (x k.2) c * v k := by
    intro i c
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp only [relSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_true, one_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · intro k _ hk
      simp [hk]
    · simp
  have h1 : ∀ i i' c, ((relMatrix d F b).map (eval (coords x))).mulVec v (.inl (i, i', c)) =
      relSum x F v i c - relSum x F v i' c := by
    intro i i' c
    rw [hs, hs, ← Finset.sum_sub_distrib, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.map_apply, relMatrix]
    simp only [map_mul, map_sub, hL]
    split_ifs <;> simp
  have h2 : ∀ i, ((relMatrix d F b).map (eval (coords x))).mulVec v (.inr i) =
      if b then relSum x F v i 0 else 0 := by
    intro i
    rw [hs, Matrix.mulVec, dotProduct]
    cases b
    · simp [relMatrix]
    · simp only [ite_true]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.map_apply, relMatrix]
      simp only [ite_true]
      split_ifs <;> simp
  constructor
  · intro h
    refine ⟨fun i i' => funext fun c => ?_, fun hb i => ?_⟩
    · have := congrFun h (.inl (i, i', c))
      rw [h1] at this
      exact sub_eq_zero.1 this
    · have := congrFun h (.inr i)
      rwa [h2, hb, ite_eq_left rfl] at this
  · rintro ⟨h, h'⟩
    funext a
    rcases a with ⟨i, i', c⟩ | i
    · rw [h1, h i i', sub_self, Pi.zero_apply]
    · rw [h2]
      split_ifs with hb
      · exact h' hb i
      · rfl

/-- If the equations have only the trivial solution, the spans meet (in `x₀ = 0` if `b` is true)
only in `0`. -/
theorem iInf_inf_Hb_eq_bot {x : Fin n → Fin d → ℝ} {F : Fin r → Finset (Fin n)} {b : Bool}
    (h : ∀ v, ((relMatrix d F b).map (eval (coords x))).mulVec v = 0 → v = 0) (hr : 0 < r) :
    (⨅ i, hullLift x (F i)) ⊓ Hb d b = ⊥ := by
  rw [eq_bot_iff]
  rintro z ⟨hz, hzb⟩
  have hz' : ∀ i, ∃ c : F i → ℝ, ∑ j, c j • ιA d (x j) = z := by
    intro i
    have h1 := (Submodule.mem_iInf _).1 hz i
    rw [hullLift, Submodule.mem_span_image_iff_exists_fun] at h1
    obtain ⟨t, ht, c, hc⟩ := h1
    classical
    refine ⟨fun j => if hj : j.1 ∈ t then c ⟨j, hj⟩ else 0, ?_⟩
    rw [← hc]
    simp only [Function.comp_apply]
    have ht' : t ⊆ F i := fun j hj => ht hj
    rw [Finset.sum_coe_sort (F i) fun j =>
      (if hj : j ∈ t then c ⟨j, hj⟩ else 0) • ιA d (x j), ← Finset.sum_subset ht' fun j _ hj => by
        rw [dite_eq_right hj, zero_smul], ← Finset.sum_coe_sort t]
    exact Finset.sum_congr rfl fun j _ => by rw [dite_eq_left j.2]
  choose c hc using hz'
  have hrel : ∀ i, relSum x F (fun k => c k.1 k.2) i = z := hc
  have h0 := h (fun k => c k.1 k.2) ((relMatrix_mulVec_eq_zero x F b _).2
    ⟨fun i i' => (hrel i).trans (hrel i').symm, fun hb i => by
      rw [hrel]
      subst hb
      exact mem_H0.1 hzb⟩)
  rw [Submodule.mem_bot, ← hrel ⟨0, hr⟩, relSum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [show c ⟨0, hr⟩ j = 0 from congrFun h0 ⟨⟨0, hr⟩, j⟩, zero_smul]

/-- The converse of `iInf_inf_Hb_eq_bot`, if the points of every `F_i` are affinely
independent. -/
theorem relMatrix_injective {x : Fin n → Fin d → ℝ} {F : Fin r → Finset (Fin n)} {b : Bool}
    (hx : GenPos x) (hF : ∀ i, #(F i) ≤ d + 1) (h : (⨅ i, hullLift x (F i)) ⊓ Hb d b = ⊥)
    (v : (Σ i, F i) → ℝ) (hv : ((relMatrix d F b).map (eval (coords x))).mulVec v = 0) :
    v = 0 := by
  obtain ⟨h1, h2⟩ := (relMatrix_mulVec_eq_zero x F b v).1 hv
  funext ⟨i, j⟩
  have h0 : relSum x F v i = 0 := by
    rw [← Submodule.mem_bot (R := ℝ), ← h]
    refine ⟨(Submodule.mem_iInf _).2 fun i' => h1 i i' ▸ relSum_mem x F v i', ?_⟩
    cases b
    · exact Submodule.mem_top
    · exact mem_H0.2 (h2 rfl i)
  have hli : LinearIndependent ℝ fun j : F i => ιA d (x j) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe]
    have := hx.finrank_hullLift (F i)
    rw [min_eq_left (hF i)] at this
    have hr : Set.range (fun j : F i => ιA d (x j)) = (ιA d ∘ x) '' ↑(F i) := by
      ext z
      simp
    rw [← this, Set.finrank, hullLift, hr]
  exact Fintype.linearIndependent_iff.1 hli (fun j => v ⟨i, j⟩) h0 j

end StrongGP

open StrongGP

/-- Section 3 of M. A. Perles and M. Sigron, *Strong general position*, arXiv:1409.2899: for
`d ≥ 1` and every `n` there is a polynomial `P ≠ 0` in the `n d` coordinates of `n` points of
`ℝ^d` such that the points are distinct and in strong general position unless `P` vanishes. -/
theorem exists_mvPolynomial_strongGenPos {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∃ P : MvPolynomial (Fin n × Fin d) ℝ, P ≠ 0 ∧ ∀ x : Fin n → Fin d → ℝ,
      eval (fun e => x e.1 e.2) P ≠ 0 → Function.Injective x ∧ StrongGenPos x := by
  classical
  obtain ⟨Q, hQ1, hQ⟩ := exists_linSGP d n
  set q : Fin n → Fin d → ℝ := fun j => Fin.tail (Q j) with hq
  have hqs : StrongGenPos q := strongGenPos_of_linSGP hQ1 hQ
  have hqg := hqs.genPos
  have hQq : ιA d ∘ q = Q := by
    funext j
    simp only [Function.comp_apply, ιA_apply, hq]
    rw [← hQ1 j, Fin.cons_self_tail]
  -- the families that are used
  let I := Σ r : Fin (d + 3), (Fin r → Finset (Fin n)) × Bool
  let good : I → Prop := fun t => (∀ i j, i ≠ j → Disjoint (t.2.1 i) (t.2.1 j)) ∧
    (∀ i, #(t.2.1 i) ≤ d + 1) ∧
    d + 1 ≤ ∑ i, (d + 1 - #(t.2.1 i)) + if t.2.2 then 1 else 0
  have hgood : ∀ t : I, good t → ∃ P : MvPolynomial (Fin n × Fin d) ℝ, eval (coords q) P ≠ 0 ∧
      ∀ x : Fin n → Fin d → ℝ, eval (coords x) P ≠ 0 →
        ∀ v, ((relMatrix d t.2.1 t.2.2).map (eval (coords x))).mulVec v = 0 → v = 0 := by
    intro t ht
    obtain ⟨P, hP, hP'⟩ := exists_mvPolynomial_forall_injective (relMatrix d t.2.1 t.2.2)
      (coords q) (relMatrix_injective hqg ht.2.1 (by
        have h := hQ _ t.2.1 ht.1 t.2.2
        rw [← hQq] at h
        have hs : ∑ i, codim d (span ℝ ((ιA d ∘ q) '' ↑(t.2.1 i))) =
            ∑ i, (d + 1 - #(t.2.1 i)) :=
          Finset.sum_congr rfl fun i _ => hqg.codim_hullLift _
        rw [hs, min_eq_right ht.2.2] at h
        exact codim_eq_succ_iff.1 h))
    exact ⟨P, hP, fun x => hP' (coords x)⟩
  choose! P hP hP' using hgood
  refine ⟨∏ t : I, if good t then P t else 1, ?_, fun x hx => ?_⟩
  · intro h0
    have h1 := congrArg (eval (coords q)) h0
    rw [map_zero, map_prod, Finset.prod_eq_zero_iff] at h1
    obtain ⟨t, -, ht⟩ := h1
    split_ifs at ht with hg
    · exact hP t hg ht
    · simp at ht
  change eval (coords x) _ ≠ 0 at hx
  rw [map_prod, Finset.prod_ne_zero_iff] at hx
  have key : ∀ (r : ℕ) (hr0 : 0 < r) (hr : r ≤ d + 2) (F : Fin r → Finset (Fin n)) (b : Bool),
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i, #(F i) ≤ d + 1) →
      d + 1 ≤ ∑ i, (d + 1 - #(F i)) + (if b then 1 else 0) →
      (∀ v, ((relMatrix d F b).map (eval (coords x))).mulVec v = 0 → v = 0) ∧
        (⨅ i, hullLift x (F i)) ⊓ Hb d b = ⊥ := by
    intro r hr0 hr F b h1 h2 h3
    have hg : good ⟨⟨r, by omega⟩, F, b⟩ := ⟨h1, h2, h3⟩
    have h4 := hx ⟨⟨r, by omega⟩, F, b⟩ (mem_univ _)
    rw [ite_eq_left hg] at h4
    have h5 := hP' _ hg x h4
    exact ⟨h5, iInf_inf_Hb_eq_bot h5 hr0⟩
  -- general position
  have hxg : GenPos x := by
    intro T hT
    have h := (key 2 (by omega) (by omega) ![T, ∅] false (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all) (by
      intro i
      fin_cases i
      · exact hT
      · simp) (by simp [Fin.sum_univ_two])).1
    rw [affineIndependent_iff_of_fintype]
    intro w hw hw0 j
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hw0
    let v : (Σ i, ((![T, ∅] : Fin 2 → Finset (Fin n)) i)) → ℝ := fun k =>
      if hk : k.2.1 ∈ T then w ⟨k.2.1, hk⟩ else 0
    have hv0 : relSum x ![T, ∅] v 0 = 0 := by
      have e : relSum x ![T, ∅] v 0 = ∑ j : T, w j • ιA d (x j) :=
        Finset.sum_congr rfl fun j _ => by
          have hj : (j : Fin n) ∈ T := j.2
          simp only [v, dite_eq_left hj]
          rfl
      rw [e]
      funext c
      refine Fin.cases ?_ (fun c => ?_) c
      · simpa [Finset.sum_apply] using hw
      · simpa [Finset.sum_apply] using congrFun hw0 c
    have hv1 : relSum x ![T, ∅] v 1 = 0 :=
      Finset.sum_eq_zero fun j _ => absurd j.2 (by simp)
    have hv := h v ((relMatrix_mulVec_eq_zero x _ false v).2 ⟨fun i i' => by
      fin_cases i <;> fin_cases i' <;> simp only [Fin.zero_eta, Fin.mk_one, hv0, hv1],
      fun hb => absurd hb (by simp)⟩)
    have h0 := congrFun hv ⟨0, j⟩
    have hj : (j : Fin n) ∈ T := j.2
    simp only [v, dite_eq_left hj] at h0
    exact h0
  refine ⟨fun i j hij => ?_, ?_⟩
  · by_contra hne
    have h := hxg {i, j} (by rw [card_pair hne]; omega)
    have := h.injective (a₁ := ⟨i, by simp⟩) (a₂ := ⟨j, by simp⟩) hij
    exact hne (congrArg Subtype.val this)
  have hre : ∀ {κ : Type} [Fintype κ] (F : κ → Finset (Fin n)) (b : Bool), StrongGP.Admissible d F →
      2 ≤ Fintype.card κ → Fintype.card κ ≤ d + 1 →
      d + 1 ≤ defect d F + (if b then 1 else 0) →
      (⨅ i, hullLift x (F i)) ⊓ Hb d b = ⊥ := by
    intro κ _ F b hF h2 hd' hs
    let e := Fintype.equivFin κ
    have hinf : (⨅ i, hullLift x (F i)) = ⨅ i, hullLift x (F (e.symm i)) :=
      (e.symm.iInf_comp (g := fun i => hullLift x (F i))).symm
    have hsum : ∑ i, (d + 1 - #(F (e.symm i))) = defect d F :=
      e.symm.sum_comp fun i => d + 1 - #(F i)
    rw [hinf]
    exact (key _ (by omega) (by omega) (fun i => F (e.symm i)) b
      (fun i j hij => hF.disjoint fun h => hij (e.symm.injective h))
      (fun i => (hF.card_le _).trans (Nat.le_succ d)) (hsum.symm ▸ hs)).2
  refine Conditions.strongGenPos ⟨?_, ?_, ?_⟩ hxg
  · intro κ _ F hF h2 hd' hs
    have h1 := hre F true hF h2 hd' (by simp [hs])
    rw [Hb_true] at h1
    have h3 := codim_iInf_le fun i => hullLift x (F i)
    rw [GenPos.sum_codim hxg, hs] at h3
    set Z := ⨅ i, hullLift x (F i)
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq Z (H0 d)
    rw [h1, finrank_bot, finrank_H0] at h4
    have h5 := finrank_le_W (Z ⊔ H0 d)
    unfold codim at h3 ⊢
    refine ⟨fun h => ?_, by omega⟩
    rw [inf_eq_left.2 h] at h1
    rw [h1, finrank_bot] at h3
    omega
  · intro κ _ F hF h2 hd' hs
    have h1 := hre F false hF h2 hd' (by simp [hs])
    rw [Hb_false, inf_top_eq] at h1
    exact h1 ▸ bot_le
  · intro κ _ F hF h2 hd' hs _ _
    have h1 := hre F false hF h2 hd' (by simp; omega)
    rw [Hb_false, inf_top_eq] at h1
    exact h1 ▸ bot_le

end TopComb
