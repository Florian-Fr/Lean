module

public import TopComb.MassPartition.MomentCurve.SliceChart
public import TopComb.MassPartition.MomentCurve.RootJacobian
public import TopComb.MassPartition.MomentCurve.Shuffle

/-!
# The derivative of the inverse chart on the slice

Near the zero of a set `S` with `2|S| = m + 1` (arXiv:1509.02959, Section 4, `ℓ = 1`), the
inverse chart `sliceInv S` of the reference map is, up to the fixed linear identification
`assembleEquiv`, the map `sliceMap S`:
`y ↦ ((|u₀| slc_c (ρ₁), |u₁| slc_{c+1} (ρ₂)), y.2)`, where `ρ = sliceRoots y` are the roots,
listed in lexicographic order and split into the roots `ρ₁` of the first polynomial and `ρ₂` of
the second (`rootSplit`, a shuffle), and `slc` are the normalized coefficients
(`assembleEquiv_sliceMap`). Its derivative at `0` is computed from `rootLin`, the derivatives
of `slc` at the reference roots, and the shuffle (`hasFDerivAt_sliceMap`).
-/

@[expose] public section

noncomputable section

open Finset Polynomial Topology
open TopComb.Dihedral TopComb.Products

namespace TopComb.MassPartition

variable {c e m : ℕ}

/-! ### Roots in lexicographic order -/

/-- The roots `(l, j)` listed in the lexicographic order `3l + j`. -/
def lexEquiv (m : ℕ) : (Fin m → Fin 3 → ℝ) ≃ₗ[ℝ] (Fin (m * 3) → ℝ) :=
  (LinearEquiv.curry ℝ ℝ (Fin m) (Fin 3)).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv.symm)

theorem lexEquiv_apply (w : Fin m → Fin 3 → ℝ) (i : Fin (m * 3)) :
    lexEquiv m w i = w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := rfl

/-- Splitting `ℝ^N = ℝ^{k + k'}` into `ℝ^k × ℝ^{k'}`. -/
def splitEquiv {k k' N : ℕ} (hN : k + k' = N) : (Fin N → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) × (Fin k' → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finSumFinEquiv.trans (finCongr hN))).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin k') ℝ ℝ)

/-- The roots of `own S` and of `own Sᶜ`, each in lexicographic order: the lexicographic list
followed by the shuffle of `ownLex S`. -/
def rootSplit (S : Finset (Fin m)) (hk : (ownLex S).card = c) (hk' : (ownLex S)ᶜ.card = c + 1)
    (hN : c + (c + 1) = m * 3) : (Fin m → Fin 3 → ℝ) ≃ₗ[ℝ] (Fin c → ℝ) × (Fin (c + 1) → ℝ) :=
  ((lexEquiv m).trans (LinearEquiv.funCongrLeft ℝ ℝ (shufflePerm (ownLex S) hk hk' hN))).trans
    (splitEquiv hN)

section RootSplit

variable {S : Finset (Fin m)} (hk : (ownLex S).card = c) (hk' : (ownLex S)ᶜ.card = c + 1)
  (hN : c + (c + 1) = m * 3)

theorem rootSplit_apply (w : Fin m → Fin 3 → ℝ) :
    (∀ a, (rootSplit S hk hk' hN w).1 a = lexEquiv m w ((ownLex S).orderEmbOfFin hk a)) ∧
      ∀ b, (rootSplit S hk hk' hN w).2 b = lexEquiv m w ((ownLex S)ᶜ.orderEmbOfFin hk' b) := by
  have h : ∀ u, shufflePerm (ownLex S) hk hk' hN ((finSumFinEquiv.trans (finCongr hN)) u) =
      shuffle (ownLex S) hk hk' u := fun u => by
    simp only [shufflePerm, Equiv.trans_apply, Equiv.symm_trans_apply]
    simp
  refine ⟨fun a => ?_, fun b => ?_⟩
  · have := h (Sum.inl a)
    rw [shuffle_inl] at this
    rw [← this]
    rfl
  · have := h (Sum.inr b)
    rw [shuffle_inr] at this
    rw [← this]
    rfl

theorem prod_orderEmbOfFin {N k : ℕ} {M : Type*} [CommMonoid M] (A : Finset (Fin N))
    (hA : A.card = k) (g : Fin N → M) :
    ∏ a : Fin k, g (A.orderEmbOfFin hA a) = ∏ x ∈ A, g x := by
  rw [← prod_coe_sort A g]
  exact Fintype.prod_equiv (A.orderIsoOfFin hA).toEquiv _ _ fun _ => rfl

theorem rootsPoly_eq_lex (ρ : Fin m → Fin 3 → ℝ) (O : Finset (Fin m × Fin 3)) :
    rootsPoly ρ O = ∏ x ∈ O.map finProdFinEquiv.toEmbedding, (X - C (lexEquiv m ρ x)) := by
  rw [rootsPoly, prod_map]
  simp [lexEquiv_apply]

theorem ownLex_compl (S : Finset (Fin m)) :
    (ownLex S)ᶜ = (own Sᶜ).map finProdFinEquiv.toEmbedding := by
  ext x
  simp [ownLex, own_compl, Finset.mem_map_equiv]

/-- The first polynomial has the roots `(rootSplit ρ).1`. -/
theorem rootsPoly_own_eq (ρ : Fin m → Fin 3 → ℝ) :
    rootsPoly ρ (own S) = prodRoots univ (rootSplit S hk hk' hN ρ).1 := by
  rw [rootsPoly_eq_lex, prodRoots, ← ownLex, ← prod_orderEmbOfFin _ hk]
  exact prod_congr rfl fun a _ => by rw [(rootSplit_apply hk hk' hN ρ).1 a]

/-- The second polynomial has the roots `(rootSplit ρ).2`. -/
theorem rootsPoly_own_compl_eq (ρ : Fin m → Fin 3 → ℝ) :
    rootsPoly ρ (own Sᶜ) = prodRoots univ (rootSplit S hk hk' hN ρ).2 := by
  rw [rootsPoly_eq_lex, prodRoots, ← ownLex_compl, ← prod_orderEmbOfFin _ hk']
  exact prod_congr rfl fun a _ => by rw [(rootSplit_apply hk hk' hN ρ).2 a]

theorem Intervals.quarterRoots_lex_strictMono {a b : Fin m → ℝ} (hI : Intervals a b) :
    StrictMono (lexEquiv m (quarterRoots a b)) := by
  intro i i' h
  obtain ⟨⟨l, j⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨l', j'⟩, rfl⟩ := finProdFinEquiv.surjective i'
  rw [lexEquiv_apply, lexEquiv_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [finProdFinEquiv_lt_iff] at h
  have hj := j.isLt
  have hj' := j'.isLt
  rcases lt_trichotomy l l' with hl | rfl | hl
  · have h1 := (hI.quarter_mem l (k := j + 1) (by omega) (by omega)).2
    have h2 := (hI.quarter_mem l' (k := j' + 1) (by omega) (by omega)).1
    exact h1.trans_le ((hI.ord _ _ hl).trans h2.le)
  · have hjj : (j : ℕ) < j' := by omega
    have hab := sub_pos.2 (hI.lt l)
    simp only [quarterRoots, quarter]
    have : ((j : ℕ) : ℝ) + 1 < ((j' : ℕ) : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hjj
    push_cast
    nlinarith
  · have := Fin.lt_def.mp hl
    omega

theorem rootSplit_mem_rootChamber {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l) :
    (rootSplit S hk hk' hN (quarterRoots a b)).1 ∈ rootChamber c ∧
      (rootSplit S hk hk' hN (quarterRoots a b)).2 ∈ rootChamber (c + 1) := by
  have hpos : ∀ i, 0 < lexEquiv m (quarterRoots a b) i := fun i =>
    hI.quarterRoots_pos ha _ _
  obtain ⟨h1, h2⟩ := rootSplit_apply hk hk' hN (quarterRoots a b)
  refine ⟨⟨fun x y hxy => ?_, fun x => ?_⟩, ⟨fun x y hxy => ?_, fun x => ?_⟩⟩
  · rw [h1, h1]
    exact hI.quarterRoots_lex_strictMono (((ownLex S).orderEmbOfFin hk).strictMono hxy)
  · rw [h1]; exact hpos _
  · rw [h2, h2]
    exact hI.quarterRoots_lex_strictMono (((ownLex S)ᶜ.orderEmbOfFin hk').strictMono hxy)
  · rw [h2]; exact hpos _

end RootSplit

/-! ### Assembling the slice coordinates -/

/-- `(p, v) ↦ (p₀, …, p_{k−1}, v₀, …, v_{e−1})`. -/
def appendEquiv (k e : ℕ) : ((Fin k → ℝ) × (Fin e → ℝ)) ≃ₗ[ℝ] (Fin (k + e) → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin e) ℝ ℝ).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm)

theorem appendEquiv_apply {k : ℕ} (p : Fin k → ℝ) (g : Fin e → ℝ) (j : Fin (k + e)) :
    appendEquiv k e (p, g) j = if h : (j : ℕ) < k then p ⟨j, h⟩ else g ⟨j - k, by omega⟩ := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [appendEquiv]
  · simp [appendEquiv]

/-- **The assembly** `((p, q), g) ↦ ((p, g₀), (q, g₁))` of slice coordinates. -/
def assembleEquiv (c e : ℕ) :
    (((Fin c → ℝ) × (Fin (c + 1) → ℝ)) × (Fin 2 → Fin e → ℝ)) ≃ₗ[ℝ] Sl (c + e) :=
  ((LinearEquiv.refl ℝ _).prodCongr (LinearEquiv.piFinTwo ℝ fun _ => Fin e → ℝ)).trans <|
    (LinearEquiv.prodProdProdComm ℝ _ _ _ _).trans <|
      (appendEquiv c e).prodCongr
        ((appendEquiv (c + 1) e).trans (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (slice_dim c e))))

theorem assembleEquiv_apply (p : Fin c → ℝ) (q : Fin (c + 1) → ℝ) (g : Fin 2 → Fin e → ℝ) :
    (∀ j : Fin (c + e), (assembleEquiv c e ((p, q), g)).1 j =
      if h : (j : ℕ) < c then p ⟨j, h⟩ else g 0 ⟨j - c, by omega⟩) ∧
    ∀ j : Fin (c + e + 1), (assembleEquiv c e ((p, q), g)).2 j =
      if h : (j : ℕ) < c + 1 then q ⟨j, h⟩ else g 1 ⟨j - (c + 1), by omega⟩ := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · exact appendEquiv_apply p (g 0) j
  · exact appendEquiv_apply q (g 1) (finCongr (slice_dim c e) j)

/-! ### Coordinates of the lifted polynomials -/

theorem coefNorm_X_mul (d : ℕ) (P : ℝ[X]) : coefNorm (d + 1) (X * P) = coefNorm d P := by
  unfold coefNorm
  rw [Fin.sum_univ_succ]
  simp [coeff_X_mul]

theorem coefNorm_prodRoots {d : ℕ} (r : Fin d → ℝ) :
    coefNorm d (prodRoots univ r) = √(hatSq (lowCoef d r)) := by
  simp only [coefNorm, hatSq, hatP_lowCoef]

theorem slc_apply {d : ℕ} (r : Fin d → ℝ) (j : Fin d) :
    slc d r j = (-1) ^ d * (prodRoots univ r).coeff (j + 1) / √(hatSq (lowCoef d r)) := by
  simp only [slc, nrmTail, hatP_lowCoef]

theorem liftPt_X_mul_apply (σ : ℝ) (R : ℝ[X]) (g : Fin e → ℝ) (j : Fin (c + e)) :
    liftPt (c + 1) e σ (X * R) g ⟨j + 2, by omega⟩ =
      if h : (j : ℕ) < c then σ * √(1 - gNormSq g) / coefNorm c R * R.coeff (j + 1)
      else g ⟨j - c, by omega⟩ := by
  simp only [liftPt, embedPoly, vEmbed, coefNorm_X_mul, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  split_ifs with h1 h2 h3 h3 <;> try omega
  · rw [coeff_X_mul]; ring
  · simp only [mul_zero, zero_add]
    congr 1
    ext
    simp only
    omega

theorem liftPt_apply_succ (σ : ℝ) (R : ℝ[X]) (g : Fin e → ℝ) (j : Fin (c + e + 1)) :
    liftPt (c + 1) e σ R g ⟨j + 1, by omega⟩ =
      if h : (j : ℕ) < c + 1 then σ * √(1 - gNormSq g) / coefNorm (c + 1) R * R.coeff (j + 1)
      else g ⟨j - (c + 1), by omega⟩ := by
  simp only [liftPt, embedPoly, vEmbed, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  split_ifs with h1 h2 h3 h3 <;> try omega
  · ring
  · simp only [mul_zero, zero_add]
    congr 1
    ext
    simp only
    omega

/-! ### The inverse chart in coordinates -/

/-- **The inverse chart in coordinates**: `y ↦ ((|u₀| slc_c (ρ₁), |u₁| slc_{c+1} (ρ₂)), y.2)`
for the roots `ρ = sliceRoots y`, split by `rootSplit`. -/
def sliceMap (c : ℕ) (a b : Fin m → ℝ) (S : Finset (Fin m)) (hk : (ownLex S).card = c)
    (hk' : (ownLex S)ᶜ.card = c + 1) (hN : c + (c + 1) = m * 3) (y : Crd m e) :
    ((Fin c → ℝ) × (Fin (c + 1) → ℝ)) × (Fin 2 → Fin e → ℝ) :=
  ((√(1 - gNormSq (y.2 0)) • slc c (rootSplit S hk hk' hN (sliceRoots c a b S y)).1,
    √(1 - gNormSq (y.2 1)) • slc (c + 1) (rootSplit S hk hk' hN (sliceRoots c a b S y)).2), y.2)

theorem assembleEquiv_sliceMap (a b : Fin m → ℝ) {S : Finset (Fin m)}
    (hk : (ownLex S).card = c) (hk' : (ownLex S)ᶜ.card = c + 1) (hN : c + (c + 1) = m * 3)
    (y : Crd m e) : assembleEquiv c e (sliceMap c a b S hk hk' hN y) = sliceInv c a b S y := by
  set ρ := sliceRoots c a b S y
  set r := rootSplit S hk hk' hN ρ
  have e1 := rootsPoly_own_eq hk hk' hN ρ
  have e2 := rootsPoly_own_compl_eq hk hk' hN ρ
  obtain ⟨A1, A2⟩ := assembleEquiv_apply (c := c) (e := e)
    (√(1 - gNormSq (y.2 0)) • slc c r.1) (√(1 - gNormSq (y.2 1)) • slc (c + 1) r.2) y.2
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · rw [sliceMap, A1]
    simp only [sliceInv]
    rw [liftPt_X_mul_apply]
    split_ifs with h
    · rw [e1, coefNorm_prodRoots, Pi.smul_apply, slc_apply, smul_eq_mul]
      ring
    · rfl
  · rw [sliceMap, A2]
    simp only [sliceInv]
    rw [liftPt_apply_succ]
    split_ifs with h
    · rw [e2, coefNorm_prodRoots, Pi.smul_apply, slc_apply, smul_eq_mul]
      ring
    · rfl

/-! ### The derivative at the zero -/

theorem differentiableAt_sqrt_one_sub_gNormSq (i : Fin 2) :
    DifferentiableAt ℝ (fun y : Crd m e => √(1 - gNormSq (y.2 i))) 0 := by
  refine DifferentiableAt.sqrt ?_ (by simp [gNormSq])
  unfold gNormSq
  fun_prop

/-- `|uᵢ| = √(1 − |vᵢ|²)` is maximal at `vᵢ = 0`, so its derivative there is zero. -/
theorem hasFDerivAt_sqrt_one_sub_gNormSq (i : Fin 2) :
    HasFDerivAt (fun y : Crd m e => √(1 - gNormSq (y.2 i))) (0 : Crd m e →L[ℝ] ℝ) 0 := by
  have h := (differentiableAt_sqrt_one_sub_gNormSq (m := m) (e := e) i).hasFDerivAt
  have h0 : gNormSq ((0 : Crd m e).2 i) = 0 := by simp [gNormSq]
  have hmax : IsLocalMax (fun y : Crd m e => √(1 - gNormSq (y.2 i))) 0 :=
    Filter.Eventually.of_forall fun y => by
      show √(1 - gNormSq (y.2 i)) ≤ √(1 - gNormSq ((0 : Crd m e).2 i))
      exact Real.sqrt_le_sqrt (by rw [h0]; linarith [gNormSq_nonneg (y.2 i)])
  rwa [hmax.hasFDerivAt_eq_zero h] at h

theorem sNorm_zero : sNorm (0 : Fin 2 → Fin e → ℝ) = 1 := by simp [sNorm, gNormSq]

/-- The roots move linearly to first order: the derivative of `sliceRoots` at `0` is
`rootLin` on the Walsh part. -/
theorem hasFDerivAt_sliceRoots (a b : Fin m → ℝ) (S : Finset (Fin m)) :
    HasFDerivAt (sliceRoots c a b S)
      (rootLin a b S ((-1) ^ c) ((-1) ^ (c + 1)) ∘L ContinuousLinearMap.fst ℝ _ _)
      (0 : Crd m e) := by
  have hfun : sliceRoots c a b S = fun y : Crd m e =>
      quarterRoots a b + rootLin a b S ((-1) ^ c) ((-1) ^ (c + 1)) ((sNorm y.2)⁻¹ • y.1) :=
    funext fun y => chartRoots_eq _ _ _ _ _ _ _
  have hd : DifferentiableAt ℝ (fun y : Crd m e => sNorm y.2) 0 :=
    (differentiableAt_sqrt_one_sub_gNormSq 0).mul (differentiableAt_sqrt_one_sub_gNormSq 1)
  have hinv := (hd.inv (by simp [sNorm_zero])).hasFDerivAt
  have hsm := hinv.smul (hasFDerivAt_fst (p := (0 : Crd m e)))
  have heq : (fun y : Crd m e => (sNorm y.2)⁻¹) 0 • ContinuousLinearMap.fst ℝ _ _ +
      (fderiv ℝ (fun y : Crd m e => (sNorm y.2)⁻¹) 0).smulRight ((0 : Crd m e).1) =
      ContinuousLinearMap.fst ℝ (Fin m → Fin 3 → ℝ) (Fin 2 → Fin e → ℝ) := by
    ext <;> simp [sNorm_zero]
  rw [hfun]
  exact ((rootLin a b S _ _).hasFDerivAt.comp 0 (hsm.congr_fderiv heq)).const_add _

/-- `rootSplit` as a continuous linear map. -/
def rootSplitL (S : Finset (Fin m)) (hk : (ownLex S).card = c) (hk' : (ownLex S)ᶜ.card = c + 1)
    (hN : c + (c + 1) = m * 3) : (Fin m → Fin 3 → ℝ) →L[ℝ] (Fin c → ℝ) × (Fin (c + 1) → ℝ) :=
  (rootSplit S hk hk' hN).toContinuousLinearEquiv

/-- The derivative of the roots `rootSplit (sliceRoots y)` at `0`. -/
def rootDeriv (c : ℕ) (a b : Fin m → ℝ) (S : Finset (Fin m)) (hk : (ownLex S).card = c)
    (hk' : (ownLex S)ᶜ.card = c + 1) (hN : c + (c + 1) = m * 3) :
    Crd m e →L[ℝ] (Fin c → ℝ) × (Fin (c + 1) → ℝ) :=
  rootSplitL S hk hk' hN ∘L rootLin a b S ((-1) ^ c) ((-1) ^ (c + 1)) ∘L
    ContinuousLinearMap.fst ℝ _ _

/-- **The derivative of the inverse chart** at the zero of `S`, in coordinates. -/
def sliceDeriv (c : ℕ) (a b : Fin m → ℝ) (S : Finset (Fin m)) (hk : (ownLex S).card = c)
    (hk' : (ownLex S)ᶜ.card = c + 1) (hN : c + (c + 1) = m * 3) :
    Crd m e →L[ℝ] ((Fin c → ℝ) × (Fin (c + 1) → ℝ)) × (Fin 2 → Fin e → ℝ) :=
  ((fderiv ℝ (slc c) (rootSplit S hk hk' hN (quarterRoots a b)).1 ∘L
      ContinuousLinearMap.fst ℝ _ _ ∘L rootDeriv c a b S hk hk' hN).prod
    (fderiv ℝ (slc (c + 1)) (rootSplit S hk hk' hN (quarterRoots a b)).2 ∘L
      ContinuousLinearMap.snd ℝ _ _ ∘L rootDeriv c a b S hk hk' hN)).prod
    (ContinuousLinearMap.snd ℝ _ _)

theorem hasFDerivAt_sliceMap (a b : Fin m → ℝ) {S : Finset (Fin m)} (hk : (ownLex S).card = c)
    (hk' : (ownLex S)ᶜ.card = c + 1) (hN : c + (c + 1) = m * 3) :
    HasFDerivAt (sliceMap c a b S hk hk' hN) (sliceDeriv c a b S hk hk' hN) (0 : Crd m e) := by
  set R := rootSplit S hk hk' hN
  have hR : HasFDerivAt (fun y : Crd m e => R (sliceRoots c a b S y))
      (rootDeriv c a b S hk hk' hN) 0 :=
    (rootSplitL S hk hk' hN).hasFDerivAt.comp 0
      (hasFDerivAt_sliceRoots (c := c) (e := e) a b S)
  have hq : R (sliceRoots c a b S (0 : Crd m e)) = R (quarterRoots a b) := by
    rw [sliceRoots_zero]
  have hA : HasFDerivAt (fun y : Crd m e => slc c (R (sliceRoots c a b S y)).1)
      (fderiv ℝ (slc c) (R (quarterRoots a b)).1 ∘L ContinuousLinearMap.fst ℝ _ _ ∘L
        rootDeriv c a b S hk hk' hN) 0 := by
    have h := ((contDiff_slc (d := c) (n := 1)).differentiable (by norm_num)
      (R (quarterRoots a b)).1).hasFDerivAt
    rw [← hq] at h
    rw [← hq]
    have hf : HasFDerivAt (fun y : Crd m e => (R (sliceRoots c a b S y)).1)
        (ContinuousLinearMap.fst ℝ _ _ ∘L rootDeriv c a b S hk hk' hN) 0 :=
      hasFDerivAt_fst.comp 0 hR
    exact HasFDerivAt.comp (g := slc _) 0 h hf
  have hB : HasFDerivAt (fun y : Crd m e => slc (c + 1) (R (sliceRoots c a b S y)).2)
      (fderiv ℝ (slc (c + 1)) (R (quarterRoots a b)).2 ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
        rootDeriv c a b S hk hk' hN) 0 := by
    have h := ((contDiff_slc (d := c + 1) (n := 1)).differentiable (by norm_num)
      (R (quarterRoots a b)).2).hasFDerivAt
    rw [← hq] at h
    rw [← hq]
    have hf : HasFDerivAt (fun y : Crd m e => (R (sliceRoots c a b S y)).2)
        (ContinuousLinearMap.snd ℝ _ _ ∘L rootDeriv c a b S hk hk' hN) 0 :=
      hasFDerivAt_snd.comp 0 hR
    exact HasFDerivAt.comp (g := slc _) 0 h hf
  have hA' := (hasFDerivAt_sqrt_one_sub_gNormSq (m := m) (e := e) 0).smul hA
  have hB' := (hasFDerivAt_sqrt_one_sub_gNormSq (m := m) (e := e) 1).smul hB
  have h1 : ∀ i : Fin 2, √(1 - gNormSq ((0 : Crd m e).2 i)) = 1 := fun i => by simp [gNormSq]
  rw [h1, one_smul] at hA' hB'
  have hA'' : HasFDerivAt (fun y : Crd m e => √(1 - gNormSq (y.2 0)) •
      slc c (R (sliceRoots c a b S y)).1) (fderiv ℝ (slc c) (R (quarterRoots a b)).1 ∘L
        ContinuousLinearMap.fst ℝ _ _ ∘L rootDeriv c a b S hk hk' hN) 0 :=
    hA'.congr_fderiv (by ext <;> simp)
  have hB'' : HasFDerivAt (fun y : Crd m e => √(1 - gNormSq (y.2 1)) •
      slc (c + 1) (R (sliceRoots c a b S y)).2) (fderiv ℝ (slc (c + 1)) (R (quarterRoots a b)).2 ∘L
        ContinuousLinearMap.snd ℝ _ _ ∘L rootDeriv c a b S hk hk' hN) 0 :=
    hB'.congr_fderiv (by ext <;> simp)
  exact (hA''.prodMk hB'').prodMk hasFDerivAt_snd

/-! ### The determinant -/

theorem det_conj_comp {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (K : W ≃ₗ[R] V) (M : W →ₗ[R] W) (J : V →ₗ[R] W) :
    LinearMap.det (K.toLinearMap ∘ₗ M ∘ₗ J) =
      LinearMap.det M * LinearMap.det (J ∘ₗ K.toLinearMap) := by
  have h : K.toLinearMap ∘ₗ M ∘ₗ J =
      K.toLinearMap ∘ₗ (M ∘ₗ (J ∘ₗ K.toLinearMap)) ∘ₗ K.symm.toLinearMap := by
    ext v; simp
  rw [h, LinearMap.det_conj, LinearMap.det_comp]

/-- The fixed part of the derivative: list the roots lexicographically, then split and assemble.
It does not depend on `S`. -/
def fixedLin (c e m : ℕ) (hN : c + (c + 1) = m * 3) (hdim : 2 * (c + e + 1) = 3 * m + 2 * e + 1) :
    ((Fin (m * 3) → ℝ) × (Fin 2 → Fin e → ℝ)) →ₗ[ℝ] ((Fin (m * 3) → ℝ) × (Fin 2 → Fin e → ℝ)) :=
  ((crdSl hdim).symm.toLinearEquiv.trans
      ((lexEquiv m).prodCongr (LinearEquiv.refl ℝ (Fin 2 → Fin e → ℝ)))).toLinearMap ∘ₗ
    (((splitEquiv hN).prodCongr (LinearEquiv.refl ℝ (Fin 2 → Fin e → ℝ))).trans
      (assembleEquiv c e)).toLinearMap

/-- The derivative of the inverse chart at the zero of `S`, as an endomorphism of the slice
coordinates. -/
def sliceDerivSl (c : ℕ) (a b : Fin m → ℝ) (S : Finset (Fin m)) (hk : (ownLex S).card = c)
    (hk' : (ownLex S)ᶜ.card = c + 1) (hN : c + (c + 1) = m * 3)
    (hdim : 2 * (c + e + 1) = 3 * m + 2 * e + 1) : Sl (c + e) →L[ℝ] Sl (c + e) :=
  ((assembleEquiv c e).toContinuousLinearEquiv :
      (((Fin c → ℝ) × (Fin (c + 1) → ℝ)) × (Fin 2 → Fin e → ℝ)) →L[ℝ] Sl (c + e)) ∘L
    sliceDeriv c a b S hk hk' hN ∘L ((crdSl hdim).symm : Sl (c + e) →L[ℝ] Crd m e)

/-- **The determinant of the derivative**: the derivatives of the normalized coefficients, the
shuffle, the linear part `rootLin` of the roots, and a fixed factor. -/
theorem det_sliceDerivSl (a b : Fin m → ℝ) {S : Finset (Fin m)} (hk : (ownLex S).card = c)
    (hk' : (ownLex S)ᶜ.card = c + 1) (hN : c + (c + 1) = m * 3)
    (hdim : 2 * (c + e + 1) = 3 * m + 2 * e + 1) :
    (sliceDerivSl c a b S hk hk' hN hdim).det =
      (fderiv ℝ (slc c) (rootSplit S hk hk' hN (quarterRoots a b)).1).det *
        (fderiv ℝ (slc (c + 1)) (rootSplit S hk hk' hN (quarterRoots a b)).2).det *
          ((Equiv.Perm.sign (shufflePerm (ownLex S) hk hk' hN) : ℤ) : ℝ) *
            (rootLin a b S ((-1) ^ c) ((-1) ^ (c + 1))).det *
              LinearMap.det (fixedLin c e m hN hdim) := by
  set A₁ := fderiv ℝ (slc c) (rootSplit S hk hk' hN (quarterRoots a b)).1
  set A₂ := fderiv ℝ (slc (c + 1)) (rootSplit S hk hk' hN (quarterRoots a b)).2
  set Φ := lexEquiv m
  set Ψ := splitEquiv (k := c) (k' := c + 1) hN
  set P := LinearEquiv.funCongrLeft ℝ ℝ (shufflePerm (ownLex S) hk hk' hN)
  set L := rootLin a b S ((-1) ^ c) ((-1) ^ (c + 1))
  set X : (Fin (m * 3) → ℝ) →ₗ[ℝ] (Fin (m * 3) → ℝ) :=
    (Ψ.symm.toLinearMap ∘ₗ LinearMap.prodMap (A₁ : (Fin c → ℝ) →ₗ[ℝ] _)
      (A₂ : (Fin (c + 1) → ℝ) →ₗ[ℝ] _) ∘ₗ Ψ.toLinearMap) ∘ₗ
      (P.toLinearMap ∘ₗ (Φ.toLinearMap ∘ₗ (L : _ →ₗ[ℝ] _) ∘ₗ Φ.symm.toLinearMap))
  set K := ((splitEquiv hN).prodCongr (LinearEquiv.refl ℝ (Fin 2 → Fin e → ℝ))).trans
    (assembleEquiv c e)
  set J : Sl (c + e) →ₗ[ℝ] (Fin (m * 3) → ℝ) × (Fin 2 → Fin e → ℝ) :=
    ((crdSl hdim).symm.toLinearEquiv.trans
      ((lexEquiv m).prodCongr (LinearEquiv.refl ℝ (Fin 2 → Fin e → ℝ)))).toLinearMap
  have hfac : ((sliceDerivSl c a b S hk hk' hN hdim : Sl (c + e) →L[ℝ] Sl (c + e)) :
      Sl (c + e) →ₗ[ℝ] Sl (c + e)) =
      K.toLinearMap ∘ₗ LinearMap.prodMap X LinearMap.id ∘ₗ J := by
    apply LinearMap.ext
    intro v
    simp [sliceDerivSl, sliceDeriv, rootDeriv, rootSplitL, K, J, X, Φ, Ψ, P, L]
    exact ⟨rfl, rfl⟩
  rw [ContinuousLinearMap.det, hfac, det_conj_comp, LinearMap.det_prodMap, LinearMap.det_id,
    mul_one]
  have hX : LinearMap.det X = A₁.det * A₂.det * LinearMap.det P.toLinearMap * L.det := by
    rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_conj (e := Φ),
      show Ψ.symm.toLinearMap ∘ₗ LinearMap.prodMap (A₁ : (Fin c → ℝ) →ₗ[ℝ] _)
        (A₂ : (Fin (c + 1) → ℝ) →ₗ[ℝ] _) ∘ₗ Ψ.toLinearMap =
        Ψ.symm.toLinearMap ∘ₗ LinearMap.prodMap (A₁ : (Fin c → ℝ) →ₗ[ℝ] _)
          (A₂ : (Fin (c + 1) → ℝ) →ₗ[ℝ] _) ∘ₗ Ψ.symm.symm.toLinearMap from rfl,
      LinearMap.det_conj, LinearMap.det_prodMap]
    simp only [ContinuousLinearMap.det]
    ring
  rw [hX, det_funCongrLeft]
  rfl

/-- The roots `1, 2, …, d`, a point of the root chamber. -/
def stdRoots (d : ℕ) : Fin d → ℝ := fun i => (i : ℝ) + 1

theorem stdRoots_mem (d : ℕ) : stdRoots d ∈ rootChamber d :=
  ⟨fun i j h => by simp only [stdRoots]; exact_mod_cast Nat.succ_lt_succ h,
    fun i => by simp only [stdRoots]; positivity⟩

/-- The part of the sign of the local index that does not depend on `S`. -/
def sliceSign (c e m : ℕ) (hN : c + (c + 1) = m * 3)
    (hdim : 2 * (c + e + 1) = 3 * m + 2 * e + 1) : SignType :=
  SignType.sign (fderiv ℝ (slc c) (stdRoots c)).det *
    SignType.sign (fderiv ℝ (slc (c + 1)) (stdRoots (c + 1))).det *
      SignType.sign (LinearMap.det (fixedLin c e m hN hdim))

theorem sliceSign_eq_or (hc : 0 < c) (hN : c + (c + 1) = m * 3)
    (hdim : 2 * (c + e + 1) = 3 * m + 2 * e + 1) :
    sliceSign c e m hN hdim = 1 ∨ sliceSign c e m hN hdim = -1 := by
  have h1 := det_fderiv_slc_ne_zero hc (stdRoots_mem c)
  have h2 := det_fderiv_slc_ne_zero (by omega : 0 < c + 1) (stdRoots_mem (c + 1))
  have h3 : LinearMap.det (fixedLin c e m hN hdim) ≠ 0 := by
    rw [fixedLin, ← LinearEquiv.coe_trans]
    exact (LinearEquiv.isUnit_det' _).ne_zero
  have key : ∀ x : ℝ, x ≠ 0 → SignType.sign x = 1 ∨ SignType.sign x = -1 := fun x hx => by
    rcases hx.lt_or_gt with h | h
    · exact Or.inr (sign_neg h)
    · exact Or.inl (sign_pos h)
  unfold sliceSign
  rcases key _ h1 with h | h <;> rcases key _ h2 with h' | h' <;> rcases key _ h3 with h'' | h'' <;>
    simp [h, h', h'']

theorem sign_units_cast (u : ℤˣ) (a b : ℕ) (h : u = (-1) ^ a * (-1) ^ b) :
    SignType.sign ((u : ℤ) : ℝ) = (-1) ^ a * (-1) ^ b := by
  subst h
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [sign_mul, sign_pow, sign_pow]
  simp

/-- **The sign of the local index** at the zero of `S`: `sliceSign` times
`(-1)^{m + |S|(m − |S|) + |S|}` times `(-1)^{inv S}`. -/
theorem sign_det_sliceDerivSl {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    (hc : 0 < c) {S : Finset (Fin m)} (hk : (ownLex S).card = c) (hk' : (ownLex S)ᶜ.card = c + 1)
    (hN : c + (c + 1) = m * 3) (hdim : 2 * (c + e + 1) = 3 * m + 2 * e + 1) :
    SignType.sign (sliceDerivSl c a b S hk hk' hN hdim).det =
      sliceSign c e m hN hdim * ((-1) ^ (m + S.card * (m - S.card)) * (-1) ^ S.card) *
        (-1) ^ invCount S := by
  obtain ⟨hc1, hc2⟩ := rootSplit_mem_rootChamber hk hk' hN hI ha
  rw [det_sliceDerivSl, sign_mul, sign_mul, sign_mul, sign_mul,
    sign_det_fderiv_slc_eq hc hc1 (stdRoots_mem c),
    sign_det_fderiv_slc_eq (by omega : 0 < c + 1) hc2 (stdRoots_mem (c + 1)),
    sign_units_cast _ _ _ ((sign_shufflePerm _ hk hk' hN).trans (ownSign_eq S)),
    sign_det_rootLin hI S (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)), sliceSign]
  have key : ∀ x y z w u v : SignType, x * y * (z * w) * u * v = x * y * v * (z * u) * w := by
    intros; ac_rfl
  exact key _ _ _ _ _ _

end TopComb.MassPartition
