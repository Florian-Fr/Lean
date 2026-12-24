module

public import TopComb.TransformationGroups.SpecialOrthogonalOverDiskRotation
public import TopComb.TransformationGroups.TwistedProduct

/-!
# The `O(n + 1)`-spaces `O(n + 1) ×_{O(n)} Σ_k^{2n-1}` depend only on the parity of `k`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Exercise V.7
(p. 295). Let `O(n) ⊆ O(n + 1)` be the isotropy group of `e₀`, acting on `Σ_k^{2n-1}` through
`TopComb.stabilizerSphereMulEquiv`, and let `X_k = O(n + 1) ×_{O(n)} Σ_k^{2n-1}`
(`TopComb.TwistedSigma n k`).

The map `[g, (x, y)] ↦ [g R(x, y), (x, y)]` on the first copy of `S^{n-1} × Dⁿ` and the identity on
the second copy, with the rotations `R(x, y) ∈ O(n + 1)` of
`TopComb.TransformationGroups.SpecialOrthogonalOverDiskRotation`, is an equivalence
`X_k ≅ X_{k+2}` of `O(n + 1)`-spaces (`TopComb.twistedSigmaShift`): on the torus `R(x, y)` lies in
`O(n)` and acts as `φ⁻²`, which matches the gluing maps `φ^k` and `φ^{k+2}`. Hence the `X_k` are
mutually equivalent for all odd `k` and for all even `k`
(`TopComb.nonempty_equivariantHomeomorph_twistedSigma`).
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

namespace TopComb

variable {n : ℕ} {k : ℤ}

/-! ### `O(n) ⊆ O(n + 1)` acting on `Σ_k^{2n-1}` -/

/-- `O(n) ≅ O(n + 1)_{e₀}` acts on `Σ_k^{2n-1}`. -/
instance stabilizerMulActionSigmaSpace :
    MulAction (stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n))
      (SigmaSpace n k) :=
  MulAction.compHom _ (stabilizerSphereMulEquiv (n := n)).toMonoidHom

theorem stabilizer_smul_sigmaSpace
    (h : stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n)) (z : SigmaSpace n k) :
    h • z = stabilizerSphereMulEquiv h • z :=
  rfl

instance : ContinuousConstSMul (stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n))
    (SigmaSpace n k) :=
  ⟨fun h => continuous_const_smul (stabilizerSphereMulEquiv h)⟩

variable (n k) in
/-- **The `O(n + 1)`-space `X_k = O(n + 1) ×_{O(n)} Σ_k^{2n-1}`** of Exercise V.7. -/
abbrev TwistedSigma : Type :=
  TwistedProduct (stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n))
    (SigmaSpace n k)

/-! ### The maps `X_k → X_{k+2}` and `X_{k+2} → X_k` on `Σ_k^{2n-1}` -/

local notation "O₊" => orthogonalGroup (Fin (n + 1)) ℝ

theorem sigmaPhi_zpow_add_two_mul (j : ℤ) (a : SigmaTorus n) :
    (sigmaPhi n ^ (j + 2)) (((sigmaPhi n)⁻¹ * (sigmaPhi n)⁻¹) a) = (sigmaPhi n ^ j) a := by
  rw [← Homeomorph.mul_apply, _root_.zpow_add, mul_assoc, ← mul_assoc (sigmaPhi n ^ (2 : ℤ)),
    zpow_two, mul_assoc (sigmaPhi n), mul_inv_cancel, mul_one, mul_inv_cancel, mul_one]

theorem sigmaPhi_zpow_mul_two (j : ℤ) (a : SigmaTorus n) :
    (sigmaPhi n ^ j) ((sigmaPhi n * sigmaPhi n) a) = (sigmaPhi n ^ (j + 2)) a := by
  rw [← Homeomorph.mul_apply, _root_.zpow_add, zpow_two]

/-- The first copy: `(x, y) ↦ [R(x, y), (x, y)]`. -/
def shiftInl (k : ℤ) : C(SigmaPiece n, TwistedSigma n (k + 2)) :=
  ⟨fun p => TwistedProduct.mk (twistRotation p) (SigmaSpace.inl p),
    TwistedProduct.continuous_mk'.comp
      (continuous_twistRotation.prodMk SigmaSpace.continuous_inl)⟩

/-- The second copy: `(x, y) ↦ [e, (x, y)]`. -/
def shiftInr (k : ℤ) : C(SigmaPiece n, TwistedSigma n k) :=
  ⟨fun p => TwistedProduct.mk 1 (SigmaSpace.inr p),
    TwistedProduct.continuous_mk_one.comp SigmaSpace.continuous_inr⟩

/-- The first copy, backwards: `(x, y) ↦ [R(x, y)⁻¹, (x, y)]`. -/
def unshiftInl (k : ℤ) : C(SigmaPiece n, TwistedSigma n k) :=
  ⟨fun p => TwistedProduct.mk (twistRotation p)⁻¹ (SigmaSpace.inl p),
    TwistedProduct.continuous_mk'.comp
      (continuous_twistRotation.inv.prodMk SigmaSpace.continuous_inl)⟩

theorem mk_twistRotation_inl {j : ℤ} {p : SigmaPiece n} (hp : p ∈ sigmaTorus n) :
    (TwistedProduct.mk (twistRotation p) (SigmaSpace.inl p) : TwistedSigma n j) =
      TwistedProduct.mk 1 (SigmaSpace.inl
        (((sigmaPhi n)⁻¹ * (sigmaPhi n)⁻¹) (SigmaTorus.ofMem p hp)).val) := by
  rw [← stabilizerSphereMulEquiv_twistRotation_smul hp, ← SigmaSpace.smul_inl,
    ← stabilizer_smul_sigmaSpace, ← TwistedProduct.mk_mul_smul, one_mul]
  rfl

theorem mk_twistRotation_inv_inl {j : ℤ} {p : SigmaPiece n} (hp : p ∈ sigmaTorus n) :
    (TwistedProduct.mk (twistRotation p)⁻¹ (SigmaSpace.inl p) : TwistedSigma n j) =
      TwistedProduct.mk 1 (SigmaSpace.inl
        ((sigmaPhi n * sigmaPhi n) (SigmaTorus.ofMem p hp)).val) := by
  rw [← stabilizerSphereMulEquiv_twistRotation_inv_smul hp, ← map_inv, ← SigmaSpace.smul_inl,
    ← stabilizer_smul_sigmaSpace, ← TwistedProduct.mk_mul_smul, one_mul]
  rfl

theorem shiftInl_torus (a : SigmaTorus n) :
    shiftInl k a.val = shiftInr (k + 2) ((sigmaPhi n ^ k) a).val := by
  change (TwistedProduct.mk (twistRotation a.val) (SigmaSpace.inl a.val) : TwistedSigma n _) =
    TwistedProduct.mk 1 (SigmaSpace.inr ((sigmaPhi n ^ k) a).val)
  rw [mk_twistRotation_inl a.val_mem, SigmaSpace.inl_torus]
  congr 3
  rw [← sigmaPhi_zpow_add_two_mul k a]
  rfl

theorem unshiftInl_torus (a : SigmaTorus n) :
    unshiftInl k a.val = shiftInr k ((sigmaPhi n ^ (k + 2)) a).val := by
  change (TwistedProduct.mk (twistRotation a.val)⁻¹ (SigmaSpace.inl a.val) : TwistedSigma n _) =
    TwistedProduct.mk 1 (SigmaSpace.inr ((sigmaPhi n ^ (k + 2)) a).val)
  rw [mk_twistRotation_inv_inl a.val_mem, SigmaSpace.inl_torus]
  congr 3
  rw [← sigmaPhi_zpow_mul_two k a]
  rfl

variable (k) in
/-- The map `Σ_k^{2n-1} → X_{k+2}`. -/
def shiftMap : C(SigmaSpace n k, TwistedSigma n (k + 2)) :=
  SigmaSpace.desc (shiftInl k) (shiftInr (k + 2)) shiftInl_torus

variable (k) in
/-- The map `Σ_{k+2}^{2n-1} → X_k`. -/
def unshiftMap : C(SigmaSpace n (k + 2), TwistedSigma n k) :=
  SigmaSpace.desc (unshiftInl k) (shiftInr k) unshiftInl_torus

theorem stabilizer_smul_inl (h : stabilizer O₊ (sphereBasePoint n)) (p : SigmaPiece n) :
    h • (SigmaSpace.inl p : SigmaSpace n k) = SigmaSpace.inl (stabilizerSphereMulEquiv h • p) :=
  rfl

theorem stabilizer_smul_inr (h : stabilizer O₊ (sphereBasePoint n)) (p : SigmaPiece n) :
    h • (SigmaSpace.inr p : SigmaSpace n k) = SigmaSpace.inr (stabilizerSphereMulEquiv h • p) :=
  rfl

theorem shiftMap_smul (h : stabilizer O₊ (sphereBasePoint n)) (z : SigmaSpace n k) :
    shiftMap k (h • z) = (h : O₊) • shiftMap k z := by
  rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [stabilizer_smul_inl]
    change (TwistedProduct.mk (twistRotation (stabilizerSphereMulEquiv h • p))
      (SigmaSpace.inl (stabilizerSphereMulEquiv h • p)) : TwistedSigma n (k + 2)) =
      (h : O₊) • TwistedProduct.mk (twistRotation p) (SigmaSpace.inl p)
    rw [twistRotation_smul, ← stabilizer_smul_inl, ← TwistedProduct.mk_mul_smul,
      TwistedProduct.smul_mk, inv_mul_cancel_right]
  · rw [stabilizer_smul_inr]
    change (TwistedProduct.mk 1 (SigmaSpace.inr (stabilizerSphereMulEquiv h • p)) :
      TwistedSigma n (k + 2)) = (h : O₊) • TwistedProduct.mk 1 (SigmaSpace.inr p)
    rw [← stabilizer_smul_inr, ← TwistedProduct.mk_mul_smul, TwistedProduct.smul_mk, one_mul,
      mul_one]

theorem unshiftMap_smul (h : stabilizer O₊ (sphereBasePoint n)) (z : SigmaSpace n (k + 2)) :
    unshiftMap k (h • z) = (h : O₊) • unshiftMap k z := by
  rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [stabilizer_smul_inl]
    change (TwistedProduct.mk (twistRotation (stabilizerSphereMulEquiv h • p))⁻¹
      (SigmaSpace.inl (stabilizerSphereMulEquiv h • p)) : TwistedSigma n k) =
      (h : O₊) • TwistedProduct.mk (twistRotation p)⁻¹ (SigmaSpace.inl p)
    rw [twistRotation_smul, ← stabilizer_smul_inl, ← TwistedProduct.mk_mul_smul,
      TwistedProduct.smul_mk, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_assoc,
      inv_mul_cancel, mul_one]
  · rw [stabilizer_smul_inr]
    change (TwistedProduct.mk 1 (SigmaSpace.inr (stabilizerSphereMulEquiv h • p)) :
      TwistedSigma n k) = (h : O₊) • TwistedProduct.mk 1 (SigmaSpace.inr p)
    rw [← stabilizer_smul_inr, ← TwistedProduct.mk_mul_smul, TwistedProduct.smul_mk, one_mul,
      mul_one]

/-! ### The equivalence `X_k ≅ X_{k+2}` -/

variable (k) in
/-- `X_k → X_{k+2}`, `[g, z] ↦ g • shiftMap z`. -/
def shiftFun : TwistedSigma n k → TwistedSigma n (k + 2) :=
  TwistedProduct.lift (fun g z => g • shiftMap k z) fun g h z => by
    rw [shiftMap_smul, mul_smul]

variable (k) in
/-- `X_{k+2} → X_k`, `[g, z] ↦ g • unshiftMap z`. -/
def unshiftFun : TwistedSigma n (k + 2) → TwistedSigma n k :=
  TwistedProduct.lift (fun g z => g • unshiftMap k z) fun g h z => by
    rw [unshiftMap_smul, mul_smul]

theorem shiftFun_mk (g : O₊) (z : SigmaSpace n k) :
    shiftFun k (TwistedProduct.mk g z) = g • shiftMap k z :=
  TwistedProduct.lift_mk _ _ _ _

theorem unshiftFun_mk (g : O₊) (z : SigmaSpace n (k + 2)) :
    unshiftFun k (TwistedProduct.mk g z) = g • unshiftMap k z :=
  TwistedProduct.lift_mk _ _ _ _

theorem unshiftFun_smul (g : O₊) (x : TwistedSigma n (k + 2)) :
    unshiftFun k (g • x) = g • unshiftFun k x := by
  induction x using TwistedProduct.ind with
  | hp g' z => rw [TwistedProduct.smul_mk, unshiftFun_mk, unshiftFun_mk, mul_smul]

theorem shiftFun_smul (g : O₊) (x : TwistedSigma n k) :
    shiftFun k (g • x) = g • shiftFun k x := by
  induction x using TwistedProduct.ind with
  | hp g' z => rw [TwistedProduct.smul_mk, shiftFun_mk, shiftFun_mk, mul_smul]

variable (n k) in
/-- **`X_k ≅ X_{k+2}` as `O(n + 1)`-spaces** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise V.7 (p. 295)). -/
def twistedSigmaShift :
    EquivariantHomeomorph (orthogonalGroup (Fin (n + 1)) ℝ) (TwistedSigma n k)
      (TwistedSigma n (k + 2)) where
  toFun := shiftFun k
  invFun := unshiftFun k
  left_inv := TwistedProduct.ind fun g z => by
    rw [shiftFun_mk, unshiftFun_smul]
    rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · change g • unshiftFun k (TwistedProduct.mk (twistRotation p) (SigmaSpace.inl p)) = _
      rw [unshiftFun_mk]
      change g • twistRotation p • TwistedProduct.mk (twistRotation p)⁻¹ (SigmaSpace.inl p) = _
      rw [TwistedProduct.smul_mk, TwistedProduct.smul_mk, mul_inv_cancel, mul_one]
    · change g • unshiftFun k (TwistedProduct.mk 1 (SigmaSpace.inr p)) = _
      rw [unshiftFun_mk, one_smul]
      change g • TwistedProduct.mk 1 (SigmaSpace.inr p) = _
      rw [TwistedProduct.smul_mk, mul_one]
  right_inv := TwistedProduct.ind fun g z => by
    rw [unshiftFun_mk, shiftFun_smul]
    rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · change g • shiftFun k (TwistedProduct.mk (twistRotation p)⁻¹ (SigmaSpace.inl p)) = _
      rw [shiftFun_mk]
      change g • (twistRotation p)⁻¹ • TwistedProduct.mk (twistRotation p) (SigmaSpace.inl p) = _
      rw [TwistedProduct.smul_mk, TwistedProduct.smul_mk, inv_mul_cancel, mul_one]
    · change g • shiftFun k (TwistedProduct.mk 1 (SigmaSpace.inr p)) = _
      rw [shiftFun_mk, one_smul]
      change g • TwistedProduct.mk 1 (SigmaSpace.inr p) = _
      rw [TwistedProduct.smul_mk, mul_one]
  continuous_toFun := TwistedProduct.continuous_lift
    (continuous_fst.smul ((shiftMap k).continuous.comp continuous_snd))
  continuous_invFun := TwistedProduct.continuous_lift
    (continuous_fst.smul ((unshiftMap k).continuous.comp continuous_snd))
  map_smul' := shiftFun_smul

/-- **The `X_k` depend only on the parity of `k`** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise V.7 (p. 295)): `X_k ≅ X_l` as `O(n + 1)`-spaces when `l - k` is
even. -/
theorem nonempty_equivariantHomeomorph_twistedSigma {k l : ℤ} (h : Even (l - k)) :
    Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin (n + 1)) ℝ) (TwistedSigma n k)
      (TwistedSigma n l)) := by
  obtain ⟨m, hm⟩ := h
  obtain rfl : l = k + 2 * m := by linarith
  induction m using Int.induction_on with
  | zero => rw [mul_zero, add_zero]; exact ⟨EquivariantHomeomorph.refl _ _⟩
  | succ m ih =>
    obtain ⟨e⟩ := ih (by ring)
    rw [show k + 2 * (m + 1) = k + 2 * m + 2 by ring]
    exact ⟨e.trans (twistedSigmaShift n _)⟩
  | pred m ih =>
    obtain ⟨e⟩ := ih (by ring)
    have e' := twistedSigmaShift n (k + 2 * (-m - 1))
    rw [show k + 2 * (-m - 1) + 2 = k + 2 * -m by ring] at e'
    exact ⟨e.trans e'.symm⟩

end TopComb
