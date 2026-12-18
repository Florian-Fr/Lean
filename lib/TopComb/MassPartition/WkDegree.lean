module

public import TopComb.Index.EquivHopf.Spheres
public import TopComb.MassPartition.Scheme

@[expose] public section

/-!
# Degrees of `W_k`-maps `(S^n)^k → S(U_k^{⊕j})` modulo `|W_k| = 2^k k!`

The hyperoctahedral group `W_k = (ℤ/2)^k ⋊ 𝔖_k` acts on `W = (ℝ^{n+1})^k` by signed permutations
of the factors (`wkAmb`), and on the test space `U_k^{⊕j} = testSpace j k` by permuting the
labels of the orthants (`wkTest`); both are linear isometries, and the first commutes with the
factorwise normalization (`wkSphAct`). The theorem of Kushkuley and Balanov for products of
spheres (`TopComb.EquivHopf.card_dvd_degree_sub`) gives, for `n ≥ 2` and `W_k`-maps
`φ, ψ : (S^n)^k → S(U_k^{⊕j})` with `φ(x) ≠ −ψ(x)` on the non-free part,
`2^k k! ∣ deg φ − deg ψ` (`card_wk_dvd_degree_sub`). This is the form of Theorem 5.3 of
arXiv:1502.02975 used in its Corollary 5.4.

* `card_wk`: `|W_k| = 2^k k!`;
* `not_mem_freeConfig_of_wkAct_eq`: a point of `(S^n)^k` with a nontrivial stabilizer has two
  factors `x_r = ±x_s`, `r ≠ s`;
* `toTest`: the encoding of `U_k^{⊕j}` by `WkTarget j k` (vectors with block sums zero) in the
  Euclidean test space `testSpace j k`.
-/

noncomputable section

open Set Metric Function Module TopComb.SphereDegree TopComb.EquivHopf

namespace TopComb.MassPartition

variable {j k n : ℕ}

/-! ### `|W_k|` -/

theorem card_wk (k : ℕ) : Fintype.card (Wk k) = 2 ^ k * k.factorial := by
  rw [Fintype.card_congr SemidirectProduct.equivProd, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin]
  simp [Fintype.card_multiplicative, ZMod.card]

/-! ### Signed permutations of `W = (ℝ^{n+1})^k` -/

theorem signFlip_add_vec {V : Type*} [AddCommGroup V] (b : ZMod 2) (u v : V) :
    signFlip b (u + v) = signFlip b u + signFlip b v := by
  rcases zmod2_cases b with rfl | rfl
  · simp
  · simp only [signFlip_one]; abel

theorem signFlip_smul_vec {V : Type*} [AddCommGroup V] [Module ℝ V] (b : ZMod 2) (c : ℝ) (v : V) :
    signFlip b (c • v) = c • signFlip b v := by
  rcases zmod2_cases b with rfl | rfl <;> simp

theorem norm_signFlip {V : Type*} [SeminormedAddCommGroup V] (b : ZMod 2) (v : V) :
    ‖signFlip b v‖ = ‖v‖ := by
  rcases zmod2_cases b with rfl | rfl <;> simp

/-- `W_k` acting linearly on `(ℝ^{n+1})^k`. -/
def wkLin (g : Wk k) : Amb k n →ₗ[ℝ] Amb k n where
  toFun := wkAct g
  map_add' _ _ := funext fun _ => signFlip_add_vec _ _ _
  map_smul' _ _ := funext fun _ => signFlip_smul_vec _ _ _

/-- `W_k` acting on `(ℝ^{n+1})^k` by continuous linear equivalences. -/
def wkAmb (k n : ℕ) : Wk k →* (Amb k n ≃L[ℝ] Amb k n) where
  toFun g := LinearEquiv.toContinuousLinearEquiv
    { wkLin g with
      invFun := wkAct g⁻¹
      left_inv := fun v => by
        show wkAct g⁻¹ (wkAct g v) = v
        rw [← isGroupAct_wkAct.mul, inv_mul_cancel, isGroupAct_wkAct.one]
      right_inv := fun v => by
        show wkAct g (wkAct g⁻¹ v) = v
        rw [← isGroupAct_wkAct.mul, mul_inv_cancel, isGroupAct_wkAct.one] }
  map_one' := ContinuousLinearEquiv.ext (funext fun v => isGroupAct_wkAct.one v)
  map_mul' g h := ContinuousLinearEquiv.ext (funext fun v => isGroupAct_wkAct.mul g h v)

theorem wkAmb_apply (g : Wk k) (v : Amb k n) : wkAmb k n g v = wkAct g v := rfl

theorem norm_wkAct (g : Wk k) (v : Amb k n) : ‖wkAct g v‖ = ‖v‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · simp only [wkAct, norm_signFlip]
    exact norm_le_pi_norm v _
  · have h := norm_le_pi_norm (wkAct g v) (g.right i)
    simp only [wkAct, norm_signFlip, Equiv.symm_apply_apply] at h
    exact h

/-! ### Permuting the labels of `U_k^{⊕j}` -/

/-- The label permutation of `g ∈ W_k` on `[j] × (ℤ/2)^k`. -/
def labelPerm (g : Wk k) : Equiv.Perm (Fin j × (Fin k → ZMod 2)) :=
  Equiv.prodCongrRight fun _ => Equiv.ofBijective _ (bijective_label (Multiplicative.toAdd g.left)
    g.right)

/-- `tgtAct` on the Euclidean space `ℝ^{[j] × (ℤ/2)^k}`. -/
def tgtLin (g : Wk k) : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2)) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2)) where
  toFun v := WithLp.toLp 2 fun p => v (labelPerm g p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tgtLin_apply (g : Wk k) (v : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2)))
    (l : Fin j) (α : Fin k → ZMod 2) :
    tgtLin g v (l, α) = v (l, (α + Multiplicative.toAdd g.left) ∘ g.right) := rfl

theorem tgtLin_mem {g : Wk k} {v : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2))}
    (hv : v ∈ testSpace j k) : tgtLin g v ∈ testSpace j k := by
  rw [mem_testSpace] at hv ⊢
  intro l
  rw [← hv l]
  exact Fintype.sum_bijective _ (bijective_label _ _) _ _ fun _ => rfl

theorem tgtLin_mul (g h : Wk k) (v : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2))) :
    tgtLin (g * h) v = tgtLin g (tgtLin h v) := by
  ext ⟨l, α⟩
  have := congrFun (congrFun (isLinearGroupAct_tgtAct.mul g h (fun l α => v (l, α)) ) l) α
  simpa [tgtLin_apply, tgtAct_apply] using this

theorem tgtLin_one (v : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2))) : tgtLin 1 v = v := by
  ext ⟨l, α⟩
  simp [tgtLin_apply]

theorem norm_tgtLin (g : Wk k) (v : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2))) :
    ‖tgtLin g v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Fintype.sum_equiv (labelPerm g) _ _ fun _ => rfl

/-- `W_k` acting on `U_k^{⊕j}` by continuous linear equivalences. -/
def wkTest (j k : ℕ) : Wk k →* (testSpace j k ≃L[ℝ] testSpace j k) where
  toFun g := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ⟨tgtLin (j := j) g (v : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2))),
        tgtLin_mem v.2⟩
      invFun := fun v => ⟨tgtLin (j := j) g⁻¹ (v : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2))),
        tgtLin_mem v.2⟩
      map_add' u v := Subtype.ext (map_add _ _ _)
      map_smul' c v := Subtype.ext (map_smul _ _ _)
      left_inv := fun v => Subtype.ext (by
        show tgtLin g⁻¹ (tgtLin g (v : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2)))) = v
        rw [← tgtLin_mul, inv_mul_cancel, tgtLin_one])
      right_inv := fun v => Subtype.ext (by
        show tgtLin g (tgtLin g⁻¹ (v : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2)))) = v
        rw [← tgtLin_mul, mul_inv_cancel, tgtLin_one]) }
  map_one' := ContinuousLinearEquiv.ext (funext fun v => Subtype.ext (tgtLin_one _))
  map_mul' g h := ContinuousLinearEquiv.ext (funext fun v => Subtype.ext (tgtLin_mul g h _))

theorem coe_wkTest_apply (g : Wk k) (v : testSpace j k) :
    ((wkTest j k g v : testSpace j k) : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2))) =
      tgtLin g (v : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2))) := rfl

/-- **The `W_k`-action** on `(ℝ^{n+1})^k` and on `U_k^{⊕j}`, as an action for the theorem of
Kushkuley and Balanov. -/
def wkSphAct (j k n : ℕ) : SphAct (Wk k) k n (testSpace j k) where
  act := wkAmb k n
  norm_act g w := norm_wkAct g w
  act_mem_dom g w hw i := by
    show signFlip (Multiplicative.toAdd g.left i) (w (g.right.symm i)) ≠ 0
    rcases zmod2_cases (Multiplicative.toAdd g.left i) with h | h <;> rw [h]
    · rw [signFlip_zero]; exact hw _
    · rw [signFlip_one, neg_ne_zero]; exact hw _
  nrm_act g w _ := by
    funext i
    simp only [wkAmb_apply, wkAct, nrm, norm_signFlip, signFlip_smul_vec]
  rep := wkTest j k
  norm_rep g v := by
    show ‖((wkTest j k g v : testSpace j k) : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2)))‖ =
      ‖(v : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2)))‖
    rw [coe_wkTest_apply, norm_tgtLin]

theorem coe_signFlip_sphere (b : ZMod 2) (v : Examples.Sphere n) :
    ((signFlip b v : Examples.Sphere n) : EuclideanSpace ℝ (Fin (n + 1))) =
      signFlip b (v : EuclideanSpace ℝ (Fin (n + 1))) := by
  rcases zmod2_cases b with rfl | rfl <;> simp [Examples.Sphere, coe_neg_sphere]

/-- The action of `wkSphAct` on `(S^n)^k` is `wkAct`. -/
theorem actM_wkSphAct (g : Wk k) (x : Fin k → Examples.Sphere n) :
    (wkSphAct j k n).actM g x = wkAct g x := by
  funext i
  apply Subtype.ext
  show signFlip (Multiplicative.toAdd g.left i)
    ((x (g.right.symm i) : EuclideanSpace ℝ (Fin (n + 1)))) = _
  rw [wkAct, coe_signFlip_sphere]

/-- **A point with a nontrivial stabilizer is not free**: if `g ≠ 1` fixes `x ∈ (S^n)^k`, two
factors of `x` agree up to sign. -/
theorem not_mem_freeConfig_of_wkAct_eq {g : Wk k} (hg : g ≠ 1) {x : Fin k → Examples.Sphere n}
    (hx : wkAct g x = x) : x ∉ freeConfig n k := by
  intro hfree
  by_cases hσ : g.right = 1
  · -- `g` only changes signs; some sign is changed, and a point of the sphere is not `-` itself.
    have hβ : Multiplicative.toAdd g.left ≠ 0 := by
      intro h0
      apply hg
      ext i
      · simp [show g.left = 1 from by simpa using congrArg Multiplicative.ofAdd h0]
      · simp [hσ]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
    have h1 : Multiplicative.toAdd g.left i = 1 := by
      rcases zmod2_cases (Multiplicative.toAdd g.left i) with h | h
      · exact absurd h hi
      · exact h
    have h2 := congrFun hx i
    simp only [wkAct, hσ, h1, signFlip_one] at h2
    rw [show (1 : Equiv.Perm (Fin k)).symm i = i from rfl] at h2
    have h3 : ((x i : Examples.Sphere n) : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
      have := congrArg (fun v : Examples.Sphere n => (v : EuclideanSpace ℝ (Fin (n + 1)))) h2
      simp only [Examples.Sphere, coe_neg_sphere] at this
      have h4 : (2 : ℝ) • ((x i : Examples.Sphere n) : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
        rw [two_smul]; nth_rewrite 1 [← this]; exact neg_add_cancel _
      exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
    exact sphere_ne_zero (x i) h3
  · -- `g` moves some factor `s = σ⁻¹ i` to `i ≠ s`, and `x_i = ±x_s`.
    obtain ⟨i, hi⟩ : ∃ i, g.right.symm i ≠ i := by
      by_contra h
      push Not at h
      exact hσ (Equiv.ext fun i => by simpa using (congrArg g.right (h i)).symm)
    have h2 := congrFun hx i
    simp only [wkAct] at h2
    have h5 := hfree (g.right.symm i) i hi
    rcases zmod2_cases (Multiplicative.toAdd g.left i) with h | h <;> rw [h] at h2
    · rw [signFlip_zero] at h2; exact h5.1 h2
    · rw [signFlip_one] at h2
      exact h5.2 (by rw [← h2, neg_neg])

/-- **Degrees of `W_k`-maps modulo `2^k k!`** (Theorem 5.3 of arXiv:1502.02975, Kushkuley and
Balanov, for `(S^n)^k → S(U_k^{⊕j})`, `n ≥ 2`). If `φ, ψ : (S^n)^k → S(U_k^{⊕j})` are
`W_k`-equivariant and `φ(x) ≠ −ψ(x)` at the points of `(S^n)^k` outside `Z_{n,k}`, then
`2^k k!` divides `deg φ − deg ψ`, for all orientations. The dimensions are written `D = kn` for
the orientations and `D'` for the model of the sphere, with `D' = D`. -/
theorem card_wk_dvd_degree_sub (hn : 2 ≤ n) {D D' : ℕ} (hDD : D' = D) (hD : k * n = D)
    [Fact (finrank ℝ (testSpace j k) = D' + 1)]
    (o : TauCeti.HomologicalOrientation (Fin k → Examples.Sphere n)
      (Fin k → EuclideanSpace ℝ (Fin n)) D)
    (hE : finrank ℝ (Fin k → EuclideanSpace ℝ (Fin n)) = D)
    (oS : TauCeti.HomologicalOrientation (testSphere j k) (EuclideanSpace ℝ (Fin D')) D)
    (φ ψ : C(Fin k → Examples.Sphere n, testSphere j k))
    (hφ : ∀ g x, (φ (wkAct g x) : testSpace j k) = wkTest j k g (φ x))
    (hψ : ∀ g x, (ψ (wkAct g x) : testSpace j k) = wkTest j k g (ψ x))
    (hN : ∀ x, x ∉ freeConfig n k → (φ x : testSpace j k) ≠ -(ψ x : testSpace j k)) :
    ((2 ^ k * k.factorial : ℕ) : ℤ) ∣ o.degree oS hE φ - o.degree oS hE ψ := by
  subst D'
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨N, rfl⟩ : ∃ N, D = N + 1 := ⟨D - 1, by
    have : 1 ≤ k * n := Nat.mul_le_mul hk (by omega : 1 ≤ n)
    omega⟩
  rw [← card_wk]
  refine card_dvd_degree_sub (wkSphAct j k n) hn hD o hE oS φ ψ ?_ ?_ ?_
  · intro g x; rw [actM_wkSphAct]; exact hφ g x
  · intro g x; rw [actM_wkSphAct]; exact hψ g x
  · rintro x ⟨g, hg, hgx⟩
    rw [actM_wkSphAct] at hgx
    exact hN x (not_mem_freeConfig_of_wkAct_eq hg hgx)

end TopComb.MassPartition
