module

public import TopComb.Index.Hyperoctahedral.Join

/-!
# Determinants of the `W_k`-action on the target

The group `W_k = (ℤ/2)^k ⋊ S_k` acts on the target `W_k ⊕ U_k^{⊕j}` of the join map: `jtActSub`
is the restriction of `jtAct` to `joinTgtSub`. arXiv:1509.02959, Remark 4.3, determines how the
generators act on the top homotopy group of the unit sphere of the target, that is, the signs of
their determinants:

* `det_jtActSub_flip`: `det ε_i = 1` for `k ≥ 2`;
* `det_jtActSub_swap`: `det τ_{i,t} = −1` for `k ≥ 3`;
* `det_jtActSub_swap_two`: `det τ_{1,2} = (−1)^{j+1}` for `k = 2`.

The action fixes the constant vectors, which complement `W_k` in `ℝ^k` and `U_k` in
`ℝ^{(ℤ/2)^k}`, so these are the determinants on `ℝ^k ⊕ (ℝ^{(ℤ/2)^k})^j`
(`det_restrict_of_sub_mem`): the sign of the permutation of the coordinates of `ℝ^k` times the
`j`-th power of the sign of the permutation of the labels `(ℤ/2)^k`. The translation by `e_i`
swaps `2^{k−1}` pairs of labels (`sign_addRight_single`), the transposition of `i` and `t` swaps
`2^{k−2}` pairs (`sign_labelPerm_swap`).
-/

@[expose] public section

noncomputable section

open Function

namespace TopComb.Hyperoctahedral

open TopComb.MassPartition

variable {j k : ℕ}

/-! ### Determinants of restrictions and of permutations of coordinates -/

/-- If `e` moves every vector by an element of `W`, its determinant on `W` is its determinant. -/
theorem det_restrict_of_sub_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℝ V) (e : V →ₗ[ℝ] V) (h : ∀ v, e v - v ∈ W)
    (he : W ≤ W.comap e) : (e.restrict he).det = e.det := by
  rw [LinearMap.det_eq_det_mul_det W e he]
  have hid : W.mapQ W e he = LinearMap.id := by
    refine Submodule.linearMap_qext W (LinearMap.ext fun v => ?_)
    simp only [LinearMap.coe_comp, comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      LinearMap.id_comp]
    exact (Submodule.Quotient.eq W).mpr (h v)
  rw [hid, LinearMap.det_id, mul_one]

/-- A permutation of the coordinates has the sign of the permutation as determinant. -/
theorem det_funLeft_perm {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    (LinearMap.funLeft ℝ ℝ σ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)).det = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  rw [← LinearMap.det_toMatrix', ← Matrix.det_permutation (R := ℝ) σ]
  congr 1
  ext a b
  simp [LinearMap.toMatrix'_apply, LinearMap.funLeft_apply, Pi.single_apply,
    PEquiv.toMatrix_apply, eq_comm]

/-! ### Permutations of the labels -/

/-- The permutation `α ↦ α ∘ σ` of the labels. -/
def labelPerm (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k → ZMod 2) where
  toFun α := α ∘ σ
  invFun α := α ∘ σ.symm
  left_inv α := by funext i; simp
  right_inv α := by funext i; simp

theorem labelPerm_apply (σ : Equiv.Perm (Fin k)) (α : Fin k → ZMod 2) :
    labelPerm σ α = α ∘ σ := rfl

/-- The translation of the labels by `e_i` swaps `2^{k−1}` pairs. -/
theorem sign_addRight_single (i : Fin k) :
    Equiv.Perm.sign (Equiv.addRight (Pi.single i 1 : Fin k → ZMod 2)) = (-1) ^ (2 ^ (k - 1)) := by
  classical
  let e := Equiv.piSplitAt i (fun _ : Fin k => ZMod 2)
  rw [Equiv.Perm.sign_eq_sign_of_equiv _ (Equiv.prodCongrLeft fun _ => Equiv.addRight 1) e
    fun α => ?_]
  · rw [Equiv.Perm.sign_prodCongrLeft, Finset.prod_const, Finset.card_univ]
    have h1 : Equiv.Perm.sign (Equiv.addRight (1 : ZMod 2)) = -1 := by decide
    rw [h1]
    congr 1
    simp [ZMod.card]
  · refine Prod.ext ?_ (funext fun t => ?_)
    · simp [e]
    · simp [e, Pi.single_apply, t.2]

/-- The transposition of `i ≠ t` swaps `2^{k−2}` pairs of labels. -/
theorem sign_labelPerm_swap {i t : Fin k} (hit : i ≠ t) :
    Equiv.Perm.sign (labelPerm (Equiv.swap i t)) = (-1) ^ (2 ^ (k - 2)) := by
  classical
  let t' : {s // s ≠ i} := ⟨t, hit.symm⟩
  let e : (Fin k → ZMod 2) ≃ (ZMod 2 × ZMod 2) × ({s : {s // s ≠ i} // s ≠ t'} → ZMod 2) :=
    (Equiv.piSplitAt i (fun _ : Fin k => ZMod 2)).trans
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt t' (fun _ => ZMod 2))).trans
        (Equiv.prodAssoc _ _ _).symm)
  rw [Equiv.Perm.sign_eq_sign_of_equiv _
    (Equiv.prodCongrLeft fun _ => Equiv.prodComm (ZMod 2) (ZMod 2)) e fun α => ?_]
  · rw [Equiv.Perm.sign_prodCongrLeft, Finset.prod_const, Finset.card_univ]
    have h1 : Equiv.Perm.sign (Equiv.prodComm (ZMod 2) (ZMod 2)) = -1 := by decide
    rw [h1]
    congr 1
    simp [ZMod.card]
    omega
  · simp only [e, labelPerm_apply]
    simp only [Equiv.trans_apply, Equiv.piSplitAt_apply, Equiv.prodCongr_apply,
      Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.prodAssoc_symm_apply, Equiv.prodCongrLeft_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Function.comp_apply, Prod.mk.injEq]
    refine ⟨⟨by simp [t'], by simp [t']⟩, funext fun s => ?_⟩
    have h1 : ((s : {s // s ≠ i}) : Fin k) ≠ i := s.1.2
    have h2 : ((s : {s // s ≠ i}) : Fin k) ≠ t := fun h => s.2 (Subtype.ext h)
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-! ### The determinants -/

theorem tgtAct_eq_pi {g : Wk k} (π : Equiv.Perm (Fin k → ZMod 2))
    (hg : ∀ (v : WkTarget j k) l α, tgtAct g v l α = v l (π α)) :
    tgtAct (j := j) g = LinearMap.pi fun l => (LinearMap.funLeft ℝ ℝ π).comp (LinearMap.proj l) :=
  LinearMap.ext fun v => funext fun l => funext fun α => by
    rw [hg]
    rfl

theorem det_tgtAct_of {g : Wk k} (π : Equiv.Perm (Fin k → ZMod 2))
    (hg : ∀ (v : WkTarget j k) l α, tgtAct g v l α = v l (π α)) :
    (tgtAct (j := j) g).det = ((Equiv.Perm.sign π : ℤ) : ℝ) ^ j := by
  rw [tgtAct_eq_pi π hg, LinearMap.det_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    det_funLeft_perm]

theorem jtAct_sub_mem (g : Wk k) (v : JTgt j k) : jtAct g v - v ∈ joinTgtSub j k := by
  refine Submodule.mem_prod.mpr ⟨?_, fun l => ?_⟩
  · show ∑ i, (v.1 (g.right.symm i) - v.1 i) = 0
    rw [Finset.sum_sub_distrib, Equiv.sum_comp g.right.symm v.1, sub_self]
  · show ∑ β, (tgtAct g v.2 l β - v.2 l β) = 0
    rw [Finset.sum_sub_distrib, sum_tgtAct, sub_self]

theorem joinTgtSub_le_comap_jtAct (g : Wk k) :
    joinTgtSub j k ≤ (joinTgtSub j k).comap (jtAct g) := fun v hv => by
  have := (joinTgtSub j k).add_mem (jtAct_sub_mem g v) hv
  simpa using this

/-- `W_k` acting on `W_k ⊕ U_k^{⊕j}`. -/
def jtActSub (g : Wk k) : joinTgtSub j k →ₗ[ℝ] joinTgtSub j k :=
  (jtAct g).restrict (joinTgtSub_le_comap_jtAct g)

theorem det_jtActSub (g : Wk k) :
    (jtActSub (j := j) g).det = (permAct g).det * (tgtAct (j := j) g).det := by
  rw [jtActSub, det_restrict_of_sub_mem _ _ (jtAct_sub_mem g), jtAct, LinearMap.det_prodMap]

theorem permAct_flip (i : Fin k) : permAct (Wk.flip i) = LinearMap.id :=
  LinearMap.ext fun a => funext fun r => by simp [permAct, Wk.flip]

theorem permAct_perm (σ : Equiv.Perm (Fin k)) :
    permAct (Wk.perm σ) = LinearMap.funLeft ℝ ℝ σ.symm :=
  LinearMap.ext fun a => funext fun r => by simp [permAct, Wk.perm, LinearMap.funLeft_apply]

/-- **arXiv:1509.02959, Remark 4.3**: for `k ≥ 2`, `ε_i` acts on `W_k ⊕ U_k^{⊕j}` with
determinant `1`. -/
theorem det_jtActSub_flip (hk : 2 ≤ k) (i : Fin k) : (jtActSub (j := j) (Wk.flip i)).det = 1 := by
  rw [det_jtActSub, permAct_flip, LinearMap.det_id, one_mul,
    det_tgtAct_of (Equiv.addRight (Pi.single i 1)) fun v l α => tgtAct_flip i v l α,
    sign_addRight_single]
  have he : Even (2 ^ (k - 1)) := (Nat.even_pow' (by omega)).mpr even_two
  simp [he.neg_one_pow]

theorem det_jtActSub_perm (σ : Equiv.Perm (Fin k)) :
    (jtActSub (j := j) (Wk.perm σ)).det =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign (labelPerm σ) : ℤ) : ℝ) ^ j := by
  rw [det_jtActSub, permAct_perm, det_funLeft_perm, Equiv.Perm.sign_symm,
    det_tgtAct_of (labelPerm σ) fun v l α => tgtAct_perm σ v l α]

/-- **arXiv:1509.02959, Remark 4.3**: for `k ≥ 3`, `τ_{i,t}` acts on `W_k ⊕ U_k^{⊕j}` with
determinant `−1`. -/
theorem det_jtActSub_swap (hk : 3 ≤ k) {i t : Fin k} (hit : i ≠ t) :
    (jtActSub (j := j) (Wk.perm (Equiv.swap i t))).det = -1 := by
  rw [det_jtActSub_perm, Equiv.Perm.sign_swap hit, sign_labelPerm_swap hit]
  have he : Even (2 ^ (k - 2)) := (Nat.even_pow' (by omega)).mpr even_two
  simp [he.neg_one_pow]

/-- **arXiv:1509.02959, Remark 4.3**: for `k = 2`, `τ_{1,2}` acts on `W_2 ⊕ U_2^{⊕j}` with
determinant `(−1)^{j+1}`. -/
theorem det_jtActSub_swap_two {i t : Fin 2} (hit : i ≠ t) :
    (jtActSub (j := j) (Wk.perm (Equiv.swap i t))).det = (-1) ^ (j + 1) := by
  rw [det_jtActSub_perm, Equiv.Perm.sign_swap hit, sign_labelPerm_swap hit]
  simp [pow_succ]

end TopComb.Hyperoctahedral
