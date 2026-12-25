module

public import TopComb.WreathSquare.HomologyClasses

@[expose] public section

/-!
# An additive basis of the homology of `(X × X × S^k)/±`

Let `X` be a space with finite dimensional cohomology groups `Hⁱ(X; 𝔽₂)`, let `k ≥ 1` and let
`W = WreathSquare X k = (X × X × S^k)/±`.

* `homologyBasis`: let `u_i ∈ H_{d_i}(X; 𝔽₂)`, `i ∈ I`, be a homogeneous basis of the total homology
  of `X`, with a linear order on `I`. Then the classes
  1. `(u_i ⊗ u_i) ⊗ f_j` (`squareClass k j (u i)`), `i ∈ I`, `0 ≤ j ≤ k`, of degree `2 d_i + j`,
  2. `(u_i ⊗ u_j) ⊗ 1` (`fibreHomology`), `i < j`, of degree `d_i + d_j`,
  3. `(u_i ⊗ u_j) ⊗ h_k` (`sphereHomology`), `i < j`, of degree `d_i + d_j + k`,

  form a basis of `H_*(W; 𝔽₂)`. It is the dual basis of the basis `powerBasis` of `H*(W; 𝔽₂)` that
  belongs to the dual basis of `H*(X; 𝔽₂)` (`evalRing_powerBasis_homologyBasis`).
* `surjective_pushHomology_map`: if `g : X → Y` is surjective in homology, then so is the map
  `(X × X × S^k)/± → (Y × Y × S^k)/±` induced by `g`, for all `k ≥ 0`.

These are Theorem 3.7 and Corollary 3.9 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück,
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, with
`d = k + 1` finite. The classes in 1. are taken for all `0 ≤ j ≤ d - 1`; for a point `X` they are
the generators of the groups `H_j(ℝP^k; 𝔽₂)`. In 2. and 3. there is one class for each set of two
elements of the basis of `H_*(X; 𝔽₂)`.
-/

noncomputable section

namespace TopComb.WreathSquare

open Topology Examples Module Height Height.DoubleCover IsSwapSequence
open TopComb.Postnikov (pull pull_comp)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}

section Basis

variable {I : Type*} [LinearOrder I] {d : I → ℕ}

/-- The classes `(u_i ⊗ u_i) ⊗ f_j`, `(u_i ⊗ u_j) ⊗ 1` and `(u_i ⊗ u_j) ⊗ h_k`. -/
def homologyFamily (s : Sphere k) (u : ∀ i, HomologyGroup X (d i)) :
    (I × Fin (k + 1)) ⊕ (Pairs I × Fin 2) → HomologySum (WreathSquare X k) :=
  Sum.elim (fun t ↦ squareClass k t.2 (u t.1)) fun t ↦
    if t.2 = 0 then fibreHomology X s (crossSum (hcls _ (u t.1.1.1)) (hcls _ (u t.1.1.2)))
    else sphereHomology X k (crossSum (hcls _ (u t.1.1.1)) (hcls _ (u t.1.1.2)))

/-- The classes `homologyFamily` for a basis of `H_*(X)` are dual to the elements of the basis
`powerBasis` for the dual basis of `H*(X)`. -/
theorem evalRing_powerBasis_homologyFamily (hk : 1 ≤ k) (hX : ∀ p, Module.Finite F (H X p))
    (s : Sphere k) (u : ∀ i, HomologyGroup X (d i)) {v : ∀ i, H X (d i)} (B : Basis I F (HRing X))
    (hB : ∀ i, B i = cls (d i) (v i))
    (h : ∀ i j, evalRing (B i) (hcls (d j) (u j)) = if i = j then 1 else 0)
    (a b : (I × Fin (k + 1)) ⊕ (Pairs I × Fin 2)) :
    evalRing (powerBasis hk hX B hB a) (homologyFamily s u b) = if a = b then 1 else 0 := by
  have hne (q : Pairs I) (i : I) : evalRing (B q.1.1) (hcls (d i) (u i)) *
      evalRing (B q.1.2) (hcls (d i) (u i)) = 0 := by
    rw [h, h]
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) q.2.ne
    all_goals simp
  have hne' (q : Pairs I) (i : I) : evalRing (B i) (hcls (d q.1.1) (u q.1.1)) *
      evalRing (B i) (hcls (d q.1.2) (u q.1.2)) = 0 := by
    rw [h, h]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) q.2.ne
    all_goals simp
  have hpair (q q' : Pairs I) : evalRing (crossRing (B q.1.1) (B q.1.2) +
      pullRing .prodSwap (crossRing (B q.1.1) (B q.1.2)))
        (crossSum (hcls _ (u q'.1.1)) (hcls _ (u q'.1.2))) = if q = q' then 1 else 0 := by
    rw [pullRing_swap_crossRing, map_add, LinearMap.add_apply, evalRing_crossRing,
      evalRing_crossRing, h, h, h, h]
    have h0 : (if q.1.2 = q'.1.1 then (1 : F) else 0) * (if q.1.1 = q'.1.2 then 1 else 0) = 0 := by
      split_ifs with h1 h2
      · exact absurd (h1 ▸ h2 ▸ q'.2) (lt_asymm q.2)
      all_goals simp
    rw [h0, add_zero]
    by_cases hq : q = q'
    · subst hq
      simp
    · rw [ite_eq_right hq]
      split_ifs with h1 h2
      · exact absurd (Subtype.ext (Prod.ext h1 h2)) hq
      all_goals simp
  obtain ⟨i, l⟩ | ⟨q, e⟩ := a <;> obtain ⟨i', j⟩ | ⟨q', e'⟩ := b
  · have hs := isSquareClass_squareClass hk (Nat.le_of_lt_succ j.2) hX (u i')
    rw [powerBasis_inl]
    refine (hs.powerOp _ _).trans ?_
    rw [← hB, h, ← ite_and]
    refine ite_congr (propext ?_) (fun _ ↦ rfl) fun _ ↦ rfl
    rw [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, and_comm]
  · rw [powerBasis_inl, ite_eq_right Sum.inl_ne_inr]
    fin_cases e'
    · refine (evalRing_powerOp_fibreHomology s _ _ _).trans ?_
      rw [← hB, evalRing_crossRing, hne', ite_self]
    · exact evalRing_powerOp_sphereHomology hk _ _ _
  · have hs := isSquareClass_squareClass hk (Nat.le_of_lt_succ j.2) hX (u i')
    rw [powerBasis_inr, ← hB, ← hB, ite_eq_right Sum.inr_ne_inl]
    fin_cases e
    · exact hs.transferProd _
    · refine (hs.transferSphere _).trans ?_
      rw [evalRing_crossRing, hne, ite_self]
  · rw [powerBasis_inr, ← hB, ← hB]
    have hinj : ((Sum.inr (q, e) : (I × Fin (k + 1)) ⊕ (Pairs I × Fin 2)) = .inr (q', e')) ↔
        q = q' ∧ e = e' := by rw [Sum.inr.injEq, Prod.mk.injEq]
    fin_cases e'
    · refine (evalRing_transferClass_fibreHomology hk s e _ _).trans ?_
      rw [hpair, ← ite_and]
      exact ite_congr (propext (and_comm.trans hinj.symm)) (fun _ ↦ rfl) fun _ ↦ rfl
    · refine (evalRing_transferClass_sphereHomology hk e _ _).trans ?_
      rw [hpair, ← ite_and]
      exact ite_congr (propext (and_comm.trans hinj.symm)) (fun _ ↦ rfl) fun _ ↦ rfl

variable (hk : 1 ≤ k) (hX : ∀ p, Module.Finite F (H X p)) (s : Sphere k)
  (b : Basis I F (HomologySum X)) {u : ∀ i, HomologyGroup X (d i)}
  (hb : ∀ i, b i = hcls (d i) (u i))

/-- **The additive basis of `H_*((X × X × S^k)/±; 𝔽₂)`** (Theorem 3.7 of arXiv:2004.12350): the
classes `(u_i ⊗ u_i) ⊗ f_j`, `0 ≤ j ≤ k`, and `(u_i ⊗ u_j) ⊗ 1`, `(u_i ⊗ u_j) ⊗ h_k`, `i < j`, for a
homogeneous basis `u_i` of `H_*(X; 𝔽₂)`; see `homologyBasis_inl`, `homologyBasis_inr_zero` and
`homologyBasis_inr_one`. -/
def homologyBasis :
    Basis ((I × Fin (k + 1)) ⊕ (Pairs I × Fin 2)) F (HomologySum (WreathSquare X k)) :=
  have h (i j) := (congrArg (evalRing (dualCohomologyBasis hX b hb i)) (hb j)).symm.trans
    (evalRing_dualCohomologyBasis hX b hb i j)
  homologyBasisOfDual (finite_cohomology hX)
    (powerBasis hk hX (dualCohomologyBasis hX b hb) (dualCohomologyBasis_apply hX b hb))
    (exists_powerBasis_eq_cls hk hX _ _) (homologyFamily s u)
    (fun i ↦ (evalRing_powerBasis_homologyFamily hk hX s u _ _ h i i).trans (ite_eq_left rfl))
    fun i j hij ↦ (evalRing_powerBasis_homologyFamily hk hX s u _ _ h j i).trans
      (ite_eq_right (Ne.symm hij))

theorem homologyBasis_apply (t : (I × Fin (k + 1)) ⊕ (Pairs I × Fin 2)) :
    homologyBasis hk hX s b hb t = homologyFamily s u t := by
  rw [homologyBasis, homologyBasisOfDual_apply]

/-- The elements `(u_i ⊗ u_i) ⊗ f_j` of the basis. -/
@[simp] theorem homologyBasis_inl (i : I) (j : Fin (k + 1)) :
    homologyBasis hk hX s b hb (.inl (i, j)) = squareClass k j (u i) :=
  homologyBasis_apply _ _ _ _ _ _

/-- The elements `(u_i ⊗ u_j) ⊗ 1` of the basis: the images of `u_i × u_j` under the inclusion of a
fibre. -/
@[simp] theorem homologyBasis_inr_zero (q : Pairs I) : homologyBasis hk hX s b hb (.inr (q, 0)) =
    fibreHomology X s (crossSum (b q.1.1) (b q.1.2)) := by
  rw [homologyBasis_apply, hb, hb]
  rfl

/-- The elements `(u_i ⊗ u_j) ⊗ h_k` of the basis: the images of `u_i × u_j × [S^k]` under the
double cover `X × X × S^k → (X × X × S^k)/±`. -/
@[simp] theorem homologyBasis_inr_one (q : Pairs I) : homologyBasis hk hX s b hb (.inr (q, 1)) =
    sphereHomology X k (crossSum (b q.1.1) (b q.1.2)) := by
  rw [homologyBasis_apply, hb, hb]
  rfl

/-- **The basis `homologyBasis` is dual to the basis `powerBasis` of the cohomology.** -/
theorem evalRing_powerBasis_homologyBasis (t t' : (I × Fin (k + 1)) ⊕ (Pairs I × Fin 2)) :
    evalRing (powerBasis hk hX (dualCohomologyBasis hX b hb) (dualCohomologyBasis_apply hX b hb) t)
      (homologyBasis hk hX s b hb t') = if t = t' then 1 else 0 := by
  rw [homologyBasis_apply]
  exact evalRing_powerBasis_homologyFamily hk hX s u _ _ (fun i j ↦
    (congrArg (evalRing (dualCohomologyBasis hX b hb i)) (hb j)).symm.trans
      (evalRing_dualCohomologyBasis hX b hb i j))
    t t'

/-- The elements of the basis are homogeneous, of the degrees `2 d_i + j`, `d_i + d_j` and
`d_i + d_j + k`. -/
theorem exists_homologyBasis_eq_hcls (t : (I × Fin (k + 1)) ⊕ (Pairs I × Fin 2)) :
    ∃ w, homologyBasis hk hX s b hb t = hcls (basisDegree d k t) w := by
  obtain ⟨i, j⟩ | ⟨q, e⟩ := t
  · rw [homologyBasis_inl]
    exact exists_squareClass_eq_hcls hk (Nat.le_of_lt_succ j.2) hX (u i)
  · have h (n m : ℕ) (hnm : n = m) (x : HomologySum (WreathSquare X k)) (hx : ∃ w, x = hcls n w) :
        ∃ w, x = hcls m w := hnm ▸ hx
    fin_cases e
    · refine h (d q.1.1 + d q.1.2) _ (by simp [basisDegree]) _ ?_
      refine ⟨pushHomology (fibre X s) _ (homologyCross _ _ (u q.1.1) (u q.1.2)),
        (homologyBasis_inr_zero hk hX s b hb q).trans ?_⟩
      rw [hb, hb, fibreHomology_crossSum_hcls]
    · refine h (d q.1.1 + d q.1.2 + k) _ (by simp [basisDegree]) _ ?_
      obtain ⟨w, hw⟩ := exists_sphereHomology_crossSum_hcls (k := k) (u q.1.1) (u q.1.2)
      refine ⟨w, (homologyBasis_inr_one hk hX s b hb q).trans ?_⟩
      rw [hb, hb, hw]

end Basis

/-- **Corollary 3.9 of arXiv:2004.12350.** If `g : X → Y` is surjective in mod-2 homology, then so
is the map `(X × X × S^k)/± → (Y × Y × S^k)/±` induced by `g`, for all `k ≥ 0`, if the cohomology
groups of `X` are finite dimensional. -/
theorem surjective_pushHomology_map (hX : ∀ p, Module.Finite F (H X p)) (g : C(X, Y))
    (hg : ∀ p, Function.Surjective (pushHomology g p)) (k n : ℕ) :
    Function.Surjective (pushHomology (map (k := k) g) n) :=
  (surjective_pushHomology_iff_injective_pull _ n).2 (pull_map_injective hX g
    (fun p ↦ (surjective_pushHomology_iff_injective_pull g p).1 (hg p)) k n)

end TopComb.WreathSquare
