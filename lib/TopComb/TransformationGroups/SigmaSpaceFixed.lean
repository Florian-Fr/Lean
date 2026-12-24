module

public import TopComb.TransformationGroups.SigmaSpaceDisk

/-!
# Fixed point sets of `Σ_k^{2n-1}`

Section I.7 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 53: `φ^k` preserves `S^{r-1} × S^{r-1}` for `Dʳ ⊆ Dⁿ` and restricts to the `φ^k` of
`O(r)`, since `θ_x(y)` lies in the span of `x` and `y`. Thus if `H ⊆ O(n)` is a subgroup with
`F(H, Dⁿ) = Dʳ`, then `F(H, Σ_k^{2n-1}) = Σ_k^{2r-1}`.

* `TopComb.coordExtend`: the inclusion `ℝʳ → ℝⁿ` as the first `r` coordinates, a linear isometry
  commuting with `θ` (`TopComb.coordExtend_sigmaTheta`).
* `TopComb.SigmaSpace.extendMap`: the induced map `Σ_k^{2r-1} → Σ_k^{2n-1}`, injective.
* `TopComb.SigmaSpace.fixedHomeomorph`: for a subgroup `H ⊆ O(n)` whose fixed vectors in `ℝⁿ`
  are those of `ℝʳ`, `Σ_k^{2r-1} ≅ F(H, Σ_k^{2n-1})`.
* `TopComb.SigmaSpace.fixedOrthogonalHomeomorph`: the case `H = O(n - r)`
  (`TopComb.orthogonalStabilizer n r`, the matrices fixing the first `r` basis vectors).
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

open scoped RealInnerProductSpace

namespace TopComb

variable {r n : ℕ}

/-! ### The inclusion `ℝʳ ⊆ ℝⁿ` -/

/-- The inclusion `ℝʳ → ℝⁿ` as the first `r` coordinates. -/
def coordExtend (r n : ℕ) (v : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => if h : (i : ℕ) < r then v ⟨i, h⟩ else 0

theorem coordExtend_apply (v : EuclideanSpace ℝ (Fin r)) (i : Fin n) :
    coordExtend r n v i = if h : (i : ℕ) < r then v ⟨i, h⟩ else 0 :=
  rfl

theorem coordExtend_castLE (hr : r ≤ n) (v : EuclideanSpace ℝ (Fin r)) (j : Fin r) :
    coordExtend r n v (Fin.castLE hr j) = v j := by
  rw [coordExtend_apply]
  split_ifs with h
  · rfl
  · exact absurd j.2 h

theorem inner_coordExtend (hr : r ≤ n) (u v : EuclideanSpace ℝ (Fin r)) :
    ⟪coordExtend r n u, coordExtend r n v⟫ = ⟪u, v⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine (Fintype.sum_of_injective (Fin.castLE hr) (Fin.castLE_injective hr) _ _ ?_ ?_).symm
  · intro i hi
    have : ¬ (i : ℕ) < r := fun h => hi ⟨⟨i, h⟩, rfl⟩
    simp only [coordExtend_apply, this, ↓reduceDIte, inner_zero_left]
  · intro j
    rw [coordExtend_castLE, coordExtend_castLE]

theorem norm_coordExtend (hr : r ≤ n) (v : EuclideanSpace ℝ (Fin r)) :
    ‖coordExtend r n v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, inner_coordExtend hr, ← norm_eq_sqrt_real_inner]

theorem coordExtend_injective (hr : r ≤ n) : Function.Injective (coordExtend r n) := by
  intro u v h
  ext j
  rw [← coordExtend_castLE hr u j, ← coordExtend_castLE hr v j, h]

theorem continuous_coordExtend : Continuous (coordExtend r n) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : (i : ℕ) < r
  · simp only [h, ↓reduceDIte]
    exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)
  · simp only [h, ↓reduceDIte]
    exact continuous_const

theorem coordExtend_sigmaTheta (hr : r ≤ n) (x y : EuclideanSpace ℝ (Fin r)) :
    coordExtend r n (sigmaTheta x y) = sigmaTheta (coordExtend r n x) (coordExtend r n y) := by
  ext i
  rw [sigmaTheta, sigmaTheta, inner_coordExtend hr, coordExtend_apply]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, coordExtend_apply]
  split_ifs <;> simp

/-- The restriction `ℝⁿ → ℝʳ` to the first `r` coordinates. -/
def coordRestrict (hr : r ≤ n) (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun j => w (Fin.castLE hr j)

/-- A vector whose coordinates of index `≥ r` vanish lies in `ℝʳ`. -/
theorem coordExtend_coordRestrict (hr : r ≤ n) {w : EuclideanSpace ℝ (Fin n)}
    (hw : ∀ i : Fin n, r ≤ (i : ℕ) → w i = 0) : coordExtend r n (coordRestrict hr w) = w := by
  ext i
  rw [coordExtend_apply]
  split_ifs with h
  · rfl
  · exact (hw i (not_lt.1 h)).symm

/-! ### Fixed vectors of `O(n - r)` -/

/-- **The vectors of `ℝʳ` are fixed by `O(n - r)`.** -/
theorem smul_eq_of_mem_orthogonalStabilizer {A : orthogonalGroup (Fin n) ℝ}
    (hA : A ∈ orthogonalStabilizer n r) {w : EuclideanSpace ℝ (Fin n)}
    (hw : ∀ i : Fin n, r ≤ (i : ℕ) → w i = 0) : A • w = w := by
  have hcol : ∀ j : Fin n, (j : ℕ) < r → ∀ i, (A : Matrix (Fin n) (Fin n) ℝ) i j =
      (Pi.single j 1 : Fin n → ℝ) i := by
    intro j hj i
    have h := (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hA j) hj : _ ∈ stabilizer _ _)
    rw [mem_stabilizer_iff] at h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp i) h
    simp only [ofLp_orthogonalGroup_smul] at this
    change ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ (Pi.single j 1 : Fin n → ℝ)) i =
      (Pi.single j 1 : Fin n → ℝ) i at this
    rwa [Matrix.mulVec_single_one, Matrix.col_apply] at this
  ext i
  change ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ w.ofLp) i = w i
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · by_cases hi : (i : ℕ) < r
    · rw [hcol i hi, Pi.single_eq_same, one_mul]
    · rw [show w.ofLp i = 0 from hw i (not_lt.1 hi), mul_zero]
  · intro j _ hji
    by_cases hj : (j : ℕ) < r
    · rw [hcol j hj, Pi.single_eq_of_ne hji.symm, zero_mul]
    · rw [show w.ofLp j = 0 from hw j (not_lt.1 hj), mul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The reflection of `ℝⁿ` in the hyperplane orthogonal to the `j`-th basis vector. -/
def coordReflection (j : Fin n) : orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.diagonal fun i => if i = j then -1 else 1, by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin n) (α := ℝ) using 2
    funext i
    split_ifs <;> norm_num⟩

theorem coordReflection_mem (j : Fin n) (hj : r ≤ (j : ℕ)) :
    coordReflection j ∈ orthogonalStabilizer n r := by
  refine Subgroup.mem_iInf.2 fun i => Subgroup.mem_iInf.2 fun hi => ?_
  rw [mem_stabilizer_iff]
  refine WithLp.ofLp_injective 2 ?_
  rw [ofLp_orthogonalGroup_smul]
  change Matrix.diagonal _ *ᵥ (Pi.single i 1 : Fin n → ℝ) = Pi.single i 1
  have hij : i ≠ j := fun h => by rw [h] at hi; omega
  rw [diagonal_mulVec_single]
  simp [hij]

/-- **The vectors fixed by `O(n - r)` are those of `ℝʳ`.** -/
theorem coord_eq_zero_of_forall_smul_eq {w : EuclideanSpace ℝ (Fin n)}
    (hw : ∀ A ∈ orthogonalStabilizer n r, A • w = w) (i : Fin n) (hi : r ≤ (i : ℕ)) :
    w i = 0 := by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp i)
    (hw _ (coordReflection_mem i hi))
  simp only [ofLp_orthogonalGroup_smul] at h
  change (Matrix.diagonal _ *ᵥ w.ofLp) i = w.ofLp i at h
  rw [mulVec_diagonal] at h
  simp only [ite_true, neg_one_mul] at h
  change w.ofLp i = 0
  linarith

/-- **`F(O(n - r), ℝⁿ) = ℝʳ`.** -/
theorem forall_smul_eq_iff (n r : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    (∀ A ∈ orthogonalStabilizer n r, A • w = w) ↔ ∀ i : Fin n, r ≤ (i : ℕ) → w i = 0 :=
  ⟨fun h => coord_eq_zero_of_forall_smul_eq h,
    fun h _ hA => smul_eq_of_mem_orthogonalStabilizer hA h⟩

/-! ### The inclusion `Σ_k^{2r-1} ⊆ Σ_k^{2n-1}` -/

theorem coord_coordExtend_eq_zero (v : EuclideanSpace ℝ (Fin r)) (i : Fin n) (hi : r ≤ (i : ℕ)) :
    coordExtend r n v i = 0 := by
  simp only [coordExtend_apply, not_lt.2 hi, ↓reduceDIte]

variable (hr : r ≤ n)

/-- The inclusion `S^{r-1} × Dʳ → S^{n-1} × Dⁿ`. -/
def SigmaPiece.extend (p : SigmaPiece r) : SigmaPiece n :=
  SigmaPiece.mk (coordExtend r n p.fst) (coordExtend r n p.snd)
    ((norm_coordExtend hr _).trans p.norm_fst) ((norm_coordExtend hr _).trans_le p.norm_snd_le)

theorem SigmaPiece.continuous_extend : Continuous (SigmaPiece.extend (n := n) hr) :=
  SigmaPiece.continuous_mk (continuous_coordExtend.comp SigmaPiece.continuous_fst)
    (continuous_coordExtend.comp SigmaPiece.continuous_snd) _ _

theorem SigmaPiece.extend_injective : Function.Injective (SigmaPiece.extend (n := n) hr) :=
  fun _ _ h => SigmaPiece.ext (coordExtend_injective hr (congrArg SigmaPiece.fst h))
    (coordExtend_injective hr (congrArg SigmaPiece.snd h))

theorem SigmaPiece.extend_mem_sigmaTorus_iff (p : SigmaPiece r) :
    SigmaPiece.extend hr p ∈ sigmaTorus n ↔ p ∈ sigmaTorus r := by
  change ‖coordExtend r n p.snd‖ = 1 ↔ ‖p.snd‖ = 1
  rw [norm_coordExtend hr]

/-- The inclusion of tori. -/
def SigmaTorus.extend (a : SigmaTorus r) : SigmaTorus n :=
  SigmaTorus.ofMem (SigmaPiece.extend hr a.val) ((SigmaPiece.extend_mem_sigmaTorus_iff hr _).2
    a.val_mem)

theorem SigmaTorus.extend_fst (a : SigmaTorus r) :
    (SigmaTorus.extend (n := n) hr a).fst = coordExtend r n a.fst := rfl

theorem SigmaTorus.extend_snd (a : SigmaTorus r) :
    (SigmaTorus.extend (n := n) hr a).snd = coordExtend r n a.snd := rfl

theorem SigmaTorus.extend_sigmaPhi (a : SigmaTorus r) :
    SigmaTorus.extend hr (sigmaPhi r a) = sigmaPhi n (SigmaTorus.extend hr a) :=
  SigmaTorus.ext
    (by rw [SigmaTorus.extend_fst, sigmaPhi_fst, sigmaPhi_fst, SigmaTorus.extend_fst,
      SigmaTorus.extend_snd, coordExtend_sigmaTheta hr])
    (by rw [SigmaTorus.extend_snd, sigmaPhi_snd, sigmaPhi_snd, SigmaTorus.extend_fst])

/-- **`φ^k` restricts to the `φ^k` of `O(r)`** (Bredon, p. 53). -/
theorem SigmaTorus.extend_sigmaPhi_zpow (k : ℤ) (a : SigmaTorus r) :
    SigmaTorus.extend hr ((sigmaPhi r ^ k) a) = (sigmaPhi n ^ k) (SigmaTorus.extend hr a) := by
  have hinv : ∀ b, SigmaTorus.extend hr ((sigmaPhi r)⁻¹ b) =
      (sigmaPhi n)⁻¹ (SigmaTorus.extend hr b) := fun b => by
    conv_rhs => rw [← (sigmaPhi r).apply_symm_apply b]
    rw [SigmaTorus.extend_sigmaPhi, Homeomorph.inv_apply, Homeomorph.inv_apply,
      Homeomorph.symm_apply_apply]
  induction k using Int.induction_on generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [_root_.zpow_add_one, _root_.zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih,
      SigmaTorus.extend_sigmaPhi]
  | pred k ih =>
    rw [_root_.zpow_sub_one, _root_.zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih,
      hinv]

namespace SigmaSpace

variable (k : ℤ)

/-- **The inclusion `Σ_k^{2r-1} → Σ_k^{2n-1}`** induced by `S^{r-1} × Dʳ ⊆ S^{n-1} × Dⁿ` on both
copies. -/
def extendMap : C(SigmaSpace r k, SigmaSpace n k) :=
  AdjunctionSpace.map ⟨SigmaPiece.extend hr, SigmaPiece.continuous_extend hr⟩
    ⟨SigmaPiece.extend hr, SigmaPiece.continuous_extend hr⟩
    (fun p hp => (SigmaPiece.extend_mem_sigmaTorus_iff hr p).2 hp) fun a =>
      congrArg SigmaTorus.val (SigmaTorus.extend_sigmaPhi_zpow hr k (SigmaTorus.ofMem a.1 a.2))

@[simp] theorem extendMap_inl (p : SigmaPiece r) :
    extendMap hr k (inl p) = inl (SigmaPiece.extend hr p) :=
  rfl

@[simp] theorem extendMap_inr (p : SigmaPiece r) :
    extendMap hr k (inr p) = inr (SigmaPiece.extend hr p) :=
  rfl

theorem extendMap_injective : Function.Injective (extendMap (n := n) hr k) := by
  unfold extendMap AdjunctionSpace.map
  apply AdjunctionSpace.injective_desc
  · exact AdjunctionSpace.inr_injective.comp (SigmaPiece.extend_injective hr)
  · intro p hp q _ h
    have hp' : SigmaPiece.extend hr p ∉ sigmaTorus n :=
      fun h' => hp ((SigmaPiece.extend_mem_sigmaTorus_iff hr p).1 h')
    exact SigmaPiece.extend_injective hr ((inl_eq_inl_iff (k := k) hp').1 h)
  · intro p hp q
    exact inl_ne_inr (k := k)
      (fun h' => hp ((SigmaPiece.extend_mem_sigmaTorus_iff hr p).1 h')) _

theorem extendMap_smul (A : orthogonalGroup (Fin n) ℝ) (hA : ∀ w : EuclideanSpace ℝ (Fin n),
    (∀ i : Fin n, r ≤ (i : ℕ) → w i = 0) → A • w = w) (z : SigmaSpace r k) :
    A • extendMap hr k z = extendMap hr k z := by
  have hp : ∀ p : SigmaPiece r, A • SigmaPiece.extend hr p = SigmaPiece.extend hr p := fun p =>
    SigmaPiece.ext (hA _ (coord_coordExtend_eq_zero _)) (hA _ (coord_coordExtend_eq_zero _))
  rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [extendMap_inl, smul_inl, hp]
  · rw [extendMap_inr, smul_inr, hp]

/-- A point of `S^{n-1} × Dⁿ` with both coordinates in `ℝʳ` comes from `S^{r-1} × Dʳ`. -/
theorem exists_extend_eq {q : SigmaPiece n} (h₁ : ∀ i : Fin n, r ≤ (i : ℕ) → q.fst i = 0)
    (h₂ : ∀ i : Fin n, r ≤ (i : ℕ) → q.snd i = 0) : ∃ p, SigmaPiece.extend hr p = q := by
  have e₁ := coordExtend_coordRestrict hr h₁
  have e₂ := coordExtend_coordRestrict hr h₂
  refine ⟨SigmaPiece.mk (coordRestrict hr q.fst) (coordRestrict hr q.snd) ?_ ?_, ?_⟩
  · rw [← norm_coordExtend hr, e₁, q.norm_fst]
  · rw [← norm_coordExtend hr, e₂]
    exact q.norm_snd_le
  · exact SigmaPiece.ext e₁ e₂

/-- **`F(H, Σ_k^{2n-1}) = Σ_k^{2r-1}`** (Bredon, p. 53): for a subgroup `H ⊆ O(n)` whose fixed
vectors in `ℝⁿ` are those of `ℝʳ`, the fixed point set of `H` is the image of `Σ_k^{2r-1}`. -/
theorem range_extendMap (H : Subgroup (orthogonalGroup (Fin n) ℝ))
    (hH : ∀ w : EuclideanSpace ℝ (Fin n),
      (∀ A ∈ H, A • w = w) ↔ ∀ i : Fin n, r ≤ (i : ℕ) → w i = 0) :
    range (extendMap hr k) = fixedPoints H (SigmaSpace n k) := by
  ext z
  constructor
  · rintro ⟨z, rfl⟩ A
    exact extendMap_smul hr k A (fun w hw => (hH w).2 hw A A.2) z
  · intro hz
    have hfix : ∀ q : SigmaPiece n, (∀ A ∈ H, A • q = q) → ∃ p, SigmaPiece.extend hr p = q :=
      fun q hq => exists_extend_eq hr
        ((hH _).1 fun A hA => congrArg SigmaPiece.fst (hq A hA))
        ((hH _).1 fun A hA => congrArg SigmaPiece.snd (hq A hA))
    rcases inl_or_inr_compl z with ⟨q, hq, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨p, rfl⟩ := hfix q fun A hA => by
        have h := hz ⟨A, hA⟩
        change inl (A • q) = inl q at h
        have hAq : A • q ∉ sigmaTorus n := fun h' => hq (by
          have := smul_mem_sigmaTorus A⁻¹ h'
          rwa [inv_smul_smul] at this)
        exact (inl_eq_inl_iff hAq).1 h
      exact ⟨inl p, rfl⟩
    · obtain ⟨p, rfl⟩ := hfix q fun A hA => inr_injective (hz ⟨A, hA⟩)
      exact ⟨inr p, rfl⟩

/-- **`F(H, Σ_k^{2n-1}) ≅ Σ_k^{2r-1}`** (Bredon, p. 53): for a subgroup `H ⊆ O(n)` whose fixed
vectors in `ℝⁿ` are those of `ℝʳ ⊆ ℝⁿ`, the inclusion `Σ_k^{2r-1} → Σ_k^{2n-1}` is a
homeomorphism onto the fixed point set of `H`. -/
def fixedHomeomorph (H : Subgroup (orthogonalGroup (Fin n) ℝ))
    (hH : ∀ w : EuclideanSpace ℝ (Fin n),
      (∀ A ∈ H, A • w = w) ↔ ∀ i : Fin n, r ≤ (i : ℕ) → w i = 0) :
    SigmaSpace r k ≃ₜ fixedPoints H (SigmaSpace n k) := by
  let f : SigmaSpace r k → fixedPoints H (SigmaSpace n k) := fun z =>
    ⟨extendMap hr k z, (range_extendMap hr k H hH).subset ⟨z, rfl⟩⟩
  have hf : Continuous f := (extendMap hr k).continuous.subtype_mk _
  have hb : Function.Bijective f := by
    refine ⟨fun z z' h => extendMap_injective hr k (congrArg Subtype.val h), fun w => ?_⟩
    obtain ⟨z, hz⟩ := (range_extendMap hr k H hH).symm.subset w.2
    exact ⟨z, Subtype.ext hz⟩
  exact (Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hf hf.isClosedMap

theorem fixedHomeomorph_apply (H : Subgroup (orthogonalGroup (Fin n) ℝ))
    (hH : ∀ w : EuclideanSpace ℝ (Fin n),
      (∀ A ∈ H, A • w = w) ↔ ∀ i : Fin n, r ≤ (i : ℕ) → w i = 0) (z : SigmaSpace r k) :
    (fixedHomeomorph hr k H hH z : SigmaSpace n k) = extendMap hr k z :=
  rfl

/-- **`F(O(n - r), Σ_k^{2n-1}) ≅ Σ_k^{2r-1}`** (Bredon, p. 53), for the subgroup `O(n - r)` of
the matrices fixing the first `r` basis vectors. -/
def fixedOrthogonalHomeomorph :
    SigmaSpace r k ≃ₜ fixedPoints (orthogonalStabilizer n r) (SigmaSpace n k) :=
  fixedHomeomorph hr k _ (forall_smul_eq_iff n r)

end SigmaSpace

end TopComb
