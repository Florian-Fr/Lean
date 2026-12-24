module

public import TopComb.TransformationGroups.SigmaSpaceAdjunction
public import TopComb.TransformationGroups.BrieskornOrthogonal
public import TopComb.TransformationGroups.EquivariantHomeomorphGroup

/-!
# The `O(n)`-spaces `Σ_k^{2n-1}`

Section I.7 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 49–55. For `x ∈ S^{n-1}` let `θ_x` be the reflection of `ℝⁿ` through the line `ℝx`,
`θ_x(y) = 2 (x · y) x - y`. The map `φ(x, y) = (θ_x(y), x)` is an `O(n)`-equivariant
self-homeomorphism of `S^{n-1} × S^{n-1}`, and `Σ_k^{2n-1}` is the `O(n)`-space obtained by
attaching `S^{n-1} × Dⁿ` to itself by `φ^k` (`k ∈ ℤ`), with the diagonal action.

* `TopComb.sigmaTheta x y = θ_x(y)`, with `TopComb.norm_sigmaTheta`,
  `TopComb.sigmaTheta_sigmaTheta` (`θ_x` is an involution), `TopComb.inner_sigmaTheta` and
  `TopComb.smul_sigmaTheta` (`A θ_x(y) = θ_{Ax}(Ay)` for `A ∈ O(n)`).
* `TopComb.SigmaPiece n`: the `O(n)`-space `S^{n-1} × Dⁿ ⊆ ℝⁿ × ℝⁿ` (compact, Hausdorff), and
  `TopComb.sigmaTorus n`: its closed invariant subspace `S^{n-1} × S^{n-1}`.
* `TopComb.sigmaPhi n`: the homeomorphism `φ` of `S^{n-1} × S^{n-1}`; its powers `φ^k` are
  equivariant (`TopComb.sigmaPhi_zpow_smul`) and preserve `x · y`
  (`TopComb.inner_sigmaPhi_zpow`).
* `TopComb.SigmaSpace n k`: the adjunction space `Σ_k^{2n-1}` of `S^{n-1} × Dⁿ` with itself
  along `φ^k`; a point `a` of the torus in the first copy (`TopComb.SigmaSpace.inl`) is glued to
  `φ^k(a)` in the second copy (`TopComb.SigmaSpace.inr`, `TopComb.SigmaSpace.inl_torus`). It is a
  compact Hausdorff space with a continuous action of `O(n)`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

open scoped RealInnerProductSpace

namespace TopComb

/-! ### The reflection `θ_x` -/

section Reflection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The reflection `θ_x` through the line `ℝx`** (Bredon, p. 50): `θ_x(y) = 2 (x · y) x - y`. -/
def sigmaTheta (x y : V) : V := (2 * ⟪x, y⟫) • x - y

theorem sigmaTheta_def (x y : V) : sigmaTheta x y = (2 * ⟪x, y⟫) • x - y :=
  rfl

theorem continuous_sigmaTheta : Continuous fun p : V × V => sigmaTheta p.1 p.2 := by
  unfold sigmaTheta
  fun_prop

variable {x : V}

theorem inner_sigmaTheta (hx : ‖x‖ = 1) (y : V) : ⟪x, sigmaTheta x y⟫ = ⟪x, y⟫ := by
  rw [sigmaTheta, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
  ring

theorem sigmaTheta_self (hx : ‖x‖ = 1) : sigmaTheta x x = x := by
  rw [sigmaTheta, real_inner_self_eq_norm_sq, hx]
  module

theorem sigmaTheta_sigmaTheta (hx : ‖x‖ = 1) (y : V) : sigmaTheta x (sigmaTheta x y) = y := by
  rw [sigmaTheta_def x (sigmaTheta x y), inner_sigmaTheta hx, sigmaTheta]
  module

theorem norm_sigmaTheta (hx : ‖x‖ = 1) (y : V) : ‖sigmaTheta x y‖ = ‖y‖ := by
  have h : ‖sigmaTheta x y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [sigmaTheta, norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_eq_abs, hx,
      mul_one, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- `θ_x(y)` lies in every subspace containing `x` and `y`. -/
theorem sigmaTheta_mem {W : Submodule ℝ V} {y : V} (hxW : x ∈ W) (hyW : y ∈ W) :
    sigmaTheta x y ∈ W :=
  W.sub_mem (W.smul_mem _ hxW) hyW

end Reflection

section Orthogonal

variable {n : ℕ}

/-- **`θ` is `O(n)`-equivariant**: `A θ_x(y) = θ_{Ax}(Ay)`. -/
theorem smul_sigmaTheta (A : orthogonalGroup (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    A • sigmaTheta x y = sigmaTheta (A • x) (A • y) := by
  rw [sigmaTheta, sigmaTheta, smul_sub, smul_comm, inner_orthogonalGroup_smul]

end Orthogonal

/-! ### The piece `S^{n-1} × Dⁿ` and the torus `S^{n-1} × S^{n-1}` -/

variable (n : ℕ)

/-- The subspace `S^{n-1} × Dⁿ` of `ℝⁿ × ℝⁿ`. -/
def sigmaPieceSet : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ 1}

/-- **The `O(n)`-space `S^{n-1} × Dⁿ`**, with the diagonal action (Bredon, p. 49). -/
def SigmaPiece : Type := sigmaPieceSet n

variable {n}

instance : TopologicalSpace (SigmaPiece n) := inferInstanceAs (TopologicalSpace (sigmaPieceSet n))

instance : T2Space (SigmaPiece n) := inferInstanceAs (T2Space (sigmaPieceSet n))

theorem isCompact_sigmaPieceSet : IsCompact (sigmaPieceSet n) := by
  have : sigmaPieceSet n = sphere 0 1 ×ˢ closedBall 0 1 := by
    ext p
    simp only [mem_prod, mem_sphere_zero_iff_norm, mem_closedBall_zero_iff]
    rfl
  rw [this]
  exact (isCompact_sphere 0 1).prod (isCompact_closedBall 0 1)

instance : CompactSpace (SigmaPiece n) :=
  have := isCompact_iff_compactSpace.1 (isCompact_sigmaPieceSet (n := n))
  inferInstanceAs (CompactSpace (sigmaPieceSet n))

namespace SigmaPiece

/-- The point `(x, y) ∈ ℝⁿ × ℝⁿ`. -/
def val (p : SigmaPiece n) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  Subtype.val (p : sigmaPieceSet n)

/-- The first coordinate `x ∈ S^{n-1}`. -/
def fst (p : SigmaPiece n) : EuclideanSpace ℝ (Fin n) := p.val.1

/-- The second coordinate `y ∈ Dⁿ`. -/
def snd (p : SigmaPiece n) : EuclideanSpace ℝ (Fin n) := p.val.2

theorem norm_fst (p : SigmaPiece n) : ‖p.fst‖ = 1 := (p : sigmaPieceSet n).2.1

theorem norm_snd_le (p : SigmaPiece n) : ‖p.snd‖ ≤ 1 := (p : sigmaPieceSet n).2.2

/-- The point `(x, y)` of `S^{n-1} × Dⁿ`. -/
def mk (x y : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) : SigmaPiece n :=
  (⟨(x, y), hx, hy⟩ : sigmaPieceSet n)

@[simp] theorem mk_fst (x y : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) :
    (mk x y hx hy).fst = x := rfl

@[simp] theorem mk_snd (x y : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) :
    (mk x y hx hy).snd = y := rfl

@[ext] theorem ext {p q : SigmaPiece n} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂ : Subtype.val (p : sigmaPieceSet n) = Subtype.val q)

theorem continuous_val : Continuous (val : SigmaPiece n → _) :=
  continuous_subtype_val

theorem continuous_fst : Continuous (fst : SigmaPiece n → _) :=
  _root_.continuous_fst.comp continuous_val

theorem continuous_snd : Continuous (snd : SigmaPiece n → _) :=
  _root_.continuous_snd.comp continuous_val

/-- A map into `S^{n-1} × Dⁿ` given by continuous coordinates is continuous. -/
theorem continuous_mk {Z : Type*} [TopologicalSpace Z] {u v : Z → EuclideanSpace ℝ (Fin n)}
    (hu : Continuous u) (hv : Continuous v) (hu1 : ∀ z, ‖u z‖ = 1) (hv1 : ∀ z, ‖v z‖ ≤ 1) :
    Continuous fun z => mk (u z) (v z) (hu1 z) (hv1 z) :=
  (hu.prodMk hv).subtype_mk (p := fun q => q ∈ sigmaPieceSet n) _

end SigmaPiece

/-- The diagonal action of `O(n)` on `S^{n-1} × Dⁿ`. -/
instance : MulAction (orthogonalGroup (Fin n) ℝ) (SigmaPiece n) where
  smul A p := SigmaPiece.mk (A • p.fst) (A • p.snd)
    ((norm_orthogonalGroup_smul A _).trans p.norm_fst)
    ((norm_orthogonalGroup_smul A _).trans_le p.norm_snd_le)
  one_smul p := SigmaPiece.ext (one_smul _ p.fst) (one_smul _ p.snd)
  mul_smul A B p := SigmaPiece.ext (mul_smul A B p.fst) (mul_smul A B p.snd)

@[simp] theorem SigmaPiece.smul_fst (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    (A • p).fst = A • p.fst := rfl

@[simp] theorem SigmaPiece.smul_snd (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    (A • p).snd = A • p.snd := rfl

instance : ContinuousSMul (orthogonalGroup (Fin n) ℝ) (SigmaPiece n) := by
  have := continuousSMul_orthogonalGroup_euclideanSpace n
  exact ⟨SigmaPiece.continuous_mk
    (_root_.continuous_fst.smul (SigmaPiece.continuous_fst.comp _root_.continuous_snd))
    (_root_.continuous_fst.smul (SigmaPiece.continuous_snd.comp _root_.continuous_snd)) _ _⟩

variable (n) in
/-- **The torus `S^{n-1} × S^{n-1} ⊆ S^{n-1} × Dⁿ`**, a closed invariant subset. -/
def sigmaTorus : Set (SigmaPiece n) := {p | ‖p.snd‖ = 1}

theorem isClosed_sigmaTorus : IsClosed (sigmaTorus n) :=
  isClosed_eq (continuous_norm.comp SigmaPiece.continuous_snd) continuous_const

theorem smul_mem_sigmaTorus (A : orthogonalGroup (Fin n) ℝ) {p : SigmaPiece n}
    (hp : p ∈ sigmaTorus n) : A • p ∈ sigmaTorus n := by
  change ‖A • p.snd‖ = 1
  rwa [norm_orthogonalGroup_smul]

variable (n) in
/-- The torus `S^{n-1} × S^{n-1}` as a type. -/
def SigmaTorus : Type := sigmaTorus n

instance : TopologicalSpace (SigmaTorus n) := inferInstanceAs (TopologicalSpace (sigmaTorus n))

namespace SigmaTorus

/-- The point of `S^{n-1} × Dⁿ` underlying a point of the torus. -/
def val (a : SigmaTorus n) : SigmaPiece n := Subtype.val (a : sigmaTorus n)

theorem val_mem (a : SigmaTorus n) : a.val ∈ sigmaTorus n := (a : sigmaTorus n).2

/-- A point of `S^{n-1} × Dⁿ` on the torus. -/
def ofMem (p : SigmaPiece n) (hp : p ∈ sigmaTorus n) : SigmaTorus n :=
  (⟨p, hp⟩ : sigmaTorus n)

@[simp] theorem val_ofMem (p : SigmaPiece n) (hp : p ∈ sigmaTorus n) : (ofMem p hp).val = p :=
  rfl

theorem val_injective : Function.Injective (val : SigmaTorus n → SigmaPiece n) :=
  Subtype.val_injective

theorem continuous_val : Continuous (val : SigmaTorus n → SigmaPiece n) :=
  continuous_subtype_val

end SigmaTorus

instance : MulAction (orthogonalGroup (Fin n) ℝ) (SigmaTorus n) where
  smul A a := SigmaTorus.ofMem (A • a.val) (smul_mem_sigmaTorus A a.val_mem)
  one_smul a := SigmaTorus.val_injective (one_smul _ a.val)
  mul_smul A B a := SigmaTorus.val_injective (mul_smul A B a.val)

@[simp] theorem SigmaTorus.val_smul (A : orthogonalGroup (Fin n) ℝ) (a : SigmaTorus n) :
    (A • a).val = A • a.val := rfl

namespace SigmaTorus

/-- The point `(x, y)` of `S^{n-1} × S^{n-1}`. -/
def mk (x y : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : SigmaTorus n :=
  ofMem (SigmaPiece.mk x y hx hy.le) hy

/-- The first coordinate of a point of the torus. -/
def fst (a : SigmaTorus n) : EuclideanSpace ℝ (Fin n) := a.val.fst

/-- The second coordinate of a point of the torus. -/
def snd (a : SigmaTorus n) : EuclideanSpace ℝ (Fin n) := a.val.snd

theorem norm_fst (a : SigmaTorus n) : ‖a.fst‖ = 1 := a.val.norm_fst

theorem norm_snd (a : SigmaTorus n) : ‖a.snd‖ = 1 := a.val_mem

@[simp] theorem mk_fst (x y : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (mk x y hx hy).fst = x := rfl

@[simp] theorem mk_snd (x y : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (mk x y hx hy).snd = y := rfl

@[simp] theorem smul_fst (A : orthogonalGroup (Fin n) ℝ) (a : SigmaTorus n) :
    (A • a).fst = A • a.fst := rfl

@[simp] theorem smul_snd (A : orthogonalGroup (Fin n) ℝ) (a : SigmaTorus n) :
    (A • a).snd = A • a.snd := rfl

@[ext] theorem ext {a b : SigmaTorus n} (h₁ : a.fst = b.fst) (h₂ : a.snd = b.snd) : a = b :=
  val_injective (SigmaPiece.ext h₁ h₂)

theorem continuous_fst : Continuous (fst : SigmaTorus n → _) :=
  SigmaPiece.continuous_fst.comp continuous_val

theorem continuous_snd : Continuous (snd : SigmaTorus n → _) :=
  SigmaPiece.continuous_snd.comp continuous_val

/-- A map into the torus given by continuous coordinates is continuous. -/
theorem continuous_mk {Z : Type*} [TopologicalSpace Z] {u v : Z → EuclideanSpace ℝ (Fin n)}
    (hu : Continuous u) (hv : Continuous v) (hu1 : ∀ z, ‖u z‖ = 1) (hv1 : ∀ z, ‖v z‖ = 1) :
    Continuous fun z => mk (u z) (v z) (hu1 z) (hv1 z) :=
  (SigmaPiece.continuous_mk hu hv hu1 fun z => (hv1 z).le).subtype_mk
    (p := fun q => q ∈ sigmaTorus n) _

end SigmaTorus

/-! ### The homeomorphism `φ` and its powers -/

variable (n) in
/-- **The homeomorphism `φ(x, y) = (θ_x(y), x)`** of `S^{n-1} × S^{n-1}` (Bredon, p. 50), with
inverse `(x, y) ↦ (y, θ_y(x))`. -/
def sigmaPhi : SigmaTorus n ≃ₜ SigmaTorus n where
  toFun a := SigmaTorus.mk (sigmaTheta a.fst a.snd) a.fst
    ((norm_sigmaTheta a.norm_fst _).trans a.norm_snd) a.norm_fst
  invFun a := SigmaTorus.mk a.snd (sigmaTheta a.snd a.fst) a.norm_snd
    ((norm_sigmaTheta a.norm_snd _).trans a.norm_fst)
  left_inv a := SigmaTorus.ext rfl (sigmaTheta_sigmaTheta a.norm_fst _)
  right_inv a := SigmaTorus.ext (sigmaTheta_sigmaTheta a.norm_snd _) rfl
  continuous_toFun := SigmaTorus.continuous_mk
    (continuous_sigmaTheta.comp (SigmaTorus.continuous_fst.prodMk SigmaTorus.continuous_snd))
    SigmaTorus.continuous_fst _ _
  continuous_invFun := SigmaTorus.continuous_mk SigmaTorus.continuous_snd
    (continuous_sigmaTheta.comp (SigmaTorus.continuous_snd.prodMk SigmaTorus.continuous_fst))
    _ _

@[simp] theorem sigmaPhi_fst (a : SigmaTorus n) : (sigmaPhi n a).fst = sigmaTheta a.fst a.snd :=
  rfl

@[simp] theorem sigmaPhi_snd (a : SigmaTorus n) : (sigmaPhi n a).snd = a.fst :=
  rfl

@[simp] theorem sigmaPhi_symm_fst (a : SigmaTorus n) : ((sigmaPhi n).symm a).fst = a.snd :=
  rfl

@[simp] theorem sigmaPhi_symm_snd (a : SigmaTorus n) :
    ((sigmaPhi n).symm a).snd = sigmaTheta a.snd a.fst :=
  rfl

/-- `φ` is `O(n)`-equivariant. -/
theorem sigmaPhi_mem_equivariant :
    sigmaPhi n ∈ equivariantHomeomorphSubgroup (orthogonalGroup (Fin n) ℝ) (SigmaTorus n) :=
  fun A a => SigmaTorus.ext
    (by rw [SigmaTorus.smul_fst, sigmaPhi_fst, sigmaPhi_fst, SigmaTorus.smul_fst,
      SigmaTorus.smul_snd, smul_sigmaTheta])
    (by rw [SigmaTorus.smul_snd, sigmaPhi_snd, sigmaPhi_snd, SigmaTorus.smul_fst])

/-- **The powers `φ^k` are `O(n)`-equivariant** (Bredon, p. 50). -/
theorem sigmaPhi_zpow_smul (k : ℤ) (A : orthogonalGroup (Fin n) ℝ) (a : SigmaTorus n) :
    (sigmaPhi n ^ k) (A • a) = A • (sigmaPhi n ^ k) a :=
  Subgroup.zpow_mem _ sigmaPhi_mem_equivariant k A a

/-- `φ` preserves `x · y`. -/
theorem sigmaPhi_mem_inner :
    sigmaPhi n ∈ homeomorphOverSubgroup fun a : SigmaTorus n => ⟪a.fst, a.snd⟫ := fun a => by
  change ⟪sigmaTheta a.fst a.snd, a.fst⟫ = _
  rw [real_inner_comm, inner_sigmaTheta a.norm_fst]

/-- **The powers `φ^k` preserve `x · y`.** -/
theorem inner_sigmaPhi_zpow (k : ℤ) (a : SigmaTorus n) :
    ⟪((sigmaPhi n ^ k) a).fst, ((sigmaPhi n ^ k) a).snd⟫ = ⟪a.fst, a.snd⟫ :=
  Subgroup.zpow_mem _ sigmaPhi_mem_inner k a

/-! ### The spaces `Σ_k^{2n-1}` -/

variable (n) in
/-- The gluing map `φ^k : S^{n-1} × S^{n-1} → S^{n-1} × Dⁿ`. -/
def sigmaGlue (k : ℤ) (a : sigmaTorus n) : SigmaPiece n :=
  ((sigmaPhi n ^ k) (SigmaTorus.ofMem a.1 a.2)).val

theorem continuous_sigmaGlue (k : ℤ) : Continuous (sigmaGlue n k) :=
  SigmaTorus.continuous_val.comp (sigmaPhi n ^ k).continuous

variable (n) in
/-- **The `O(n)`-space `Σ_k^{2n-1}`** (Bredon, p. 50): `S^{n-1} × Dⁿ ∪_{φ^k} S^{n-1} × Dⁿ`, the
adjunction space in which a point `a ∈ S^{n-1} × S^{n-1}` of the first copy is glued to `φ^k(a)`
in the second copy. -/
def SigmaSpace (k : ℤ) : Type :=
  AdjunctionSpace (sigmaTorus n) (sigmaGlue n k)

namespace SigmaSpace

variable {k : ℤ}

instance : TopologicalSpace (SigmaSpace n k) :=
  inferInstanceAs (TopologicalSpace (AdjunctionSpace (sigmaTorus n) (sigmaGlue n k)))

/-- The first copy of `S^{n-1} × Dⁿ` in `Σ_k^{2n-1}`. -/
def inl (p : SigmaPiece n) : SigmaSpace n k := AdjunctionSpace.inl p

/-- The second copy of `S^{n-1} × Dⁿ` in `Σ_k^{2n-1}`. -/
def inr (p : SigmaPiece n) : SigmaSpace n k := AdjunctionSpace.inr p

/-- **The gluing**: `a ∈ S^{n-1} × S^{n-1}` in the first copy is `φ^k(a)` in the second copy. -/
theorem inl_torus (a : SigmaTorus n) :
    (inl a.val : SigmaSpace n k) = inr ((sigmaPhi n ^ k) a).val :=
  AdjunctionSpace.inl_coe a

theorem continuous_inl : Continuous (inl : SigmaPiece n → SigmaSpace n k) :=
  AdjunctionSpace.continuous_inl

theorem continuous_inr : Continuous (inr : SigmaPiece n → SigmaSpace n k) :=
  AdjunctionSpace.continuous_inr

theorem inl_or_inr (z : SigmaSpace n k) : (∃ p, inl p = z) ∨ ∃ p, inr p = z :=
  AdjunctionSpace.inl_or_inr z

theorem inr_injective : Function.Injective (inr : SigmaPiece n → SigmaSpace n k) :=
  AdjunctionSpace.inr_injective

/-- `inl p = inl q` for `p` off the torus only if `p = q`. -/
theorem inl_eq_inl_iff {p q : SigmaPiece n} (hp : p ∉ sigmaTorus n) :
    (inl p : SigmaSpace n k) = inl q ↔ p = q :=
  AdjunctionSpace.inl_eq_inl_iff hp

theorem inl_ne_inr {p : SigmaPiece n} (hp : p ∉ sigmaTorus n) (q : SigmaPiece n) :
    (inl p : SigmaSpace n k) ≠ inr q :=
  AdjunctionSpace.inl_ne_inr hp q

/-- Every point is `inr q` or `inl p` with `p` off the torus. -/
theorem inl_or_inr_compl (z : SigmaSpace n k) :
    (∃ p, p ∉ sigmaTorus n ∧ inl p = z) ∨ ∃ q, inr q = z :=
  AdjunctionSpace.inl_or_inr_compl z

/-- The gluing data are equivariant. -/
theorem isEquivariantGluing :
    AdjunctionSpace.IsEquivariantGluing (orthogonalGroup (Fin n) ℝ) (sigmaTorus n)
      (sigmaGlue n k) where
  smul_mem A _ hp := smul_mem_sigmaTorus A hp
  map_smul A a := congrArg SigmaTorus.val (sigmaPhi_zpow_smul k A a)

/-- **The action of `O(n)` on `Σ_k^{2n-1}`**, diagonal on each copy of `S^{n-1} × Dⁿ`. -/
instance : MulAction (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) :=
  AdjunctionSpace.mulAction isEquivariantGluing

theorem smul_inl (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    A • (inl p : SigmaSpace n k) = inl (A • p) :=
  rfl

theorem smul_inr (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    A • (inr p : SigmaSpace n k) = inr (A • p) :=
  rfl

instance : ContinuousSMul (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) :=
  AdjunctionSpace.continuousSMul (A := sigmaTorus n) (f := sigmaGlue n k) isEquivariantGluing

instance : CompactSpace (SigmaSpace n k) :=
  inferInstanceAs (CompactSpace (AdjunctionSpace (sigmaTorus n) (sigmaGlue n k)))

instance : T2Space (SigmaSpace n k) :=
  AdjunctionSpace.t2Space isClosed_sigmaTorus (continuous_sigmaGlue k)

/-- A continuous map out of `Σ_k^{2n-1}` given by maps on the two copies agreeing on the
gluing. -/
def desc {Z : Type*} [TopologicalSpace Z] (p q : C(SigmaPiece n, Z))
    (h : ∀ a : SigmaTorus n, p a.val = q ((sigmaPhi n ^ k) a).val) : C(SigmaSpace n k, Z) :=
  AdjunctionSpace.desc p q h

@[simp] theorem desc_inl {Z : Type*} [TopologicalSpace Z] (p q : C(SigmaPiece n, Z))
    (h : ∀ a : SigmaTorus n, p a.val = q ((sigmaPhi n ^ k) a).val) (x : SigmaPiece n) :
    desc p q h (inl x) = p x :=
  rfl

@[simp] theorem desc_inr {Z : Type*} [TopologicalSpace Z] (p q : C(SigmaPiece n, Z))
    (h : ∀ a : SigmaTorus n, p a.val = q ((sigmaPhi n ^ k) a).val) (x : SigmaPiece n) :
    desc p q h (inr x) = q x :=
  rfl

end SigmaSpace

end TopComb
