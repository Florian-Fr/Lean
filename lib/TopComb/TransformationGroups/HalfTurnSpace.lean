module

public import TopComb.TransformationGroups.SigmaSpaceDisk

/-!
# The `O(n)`-spaces `W(φ)` over `D²`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.4
(p. 263). Let `n ≥ 2`. A self-equivalence `φ` of the `O(n)`-space `S^{n-1} × S^{n-1}` over its
orbit space is an `O(n)`-equivariant self-homeomorphism preserving `x · y`
(`TopComb.halfTurnGroup n`). Attaching `S^{n-1} × Dⁿ` to itself along `φ` gives the `O(n)`-space

  `W(φ) = S^{n-1} × Dⁿ ∪_φ S^{n-1} × Dⁿ`

(`TopComb.HalfTurnSpace φ`), in which a point `a` of the torus `S^{n-1} × S^{n-1}` in the first
copy is identified with `φ(a)` in the second copy. Since `φ` preserves `x · y`, the orbit space is
the union of two copies of the half disk `D²₊` along their arcs, identified with the disk `D²`
exactly as for `Σ_k^{2n-1}` (`TopComb.halfDiskLower`, `TopComb.halfDiskUpper`): `W(φ)` is an
`O(n)`-space over `D²` with orbit type `O(n - 1)` over the boundary circle and `O(n - 2)` over the
interior (`TopComb.halfTurnSpaceOver`). For `φ = φ^k`, the `k`-th power of the map
`φ(x, y) = (θ_x(y), x)` of Section I.7, `W(φ^k)` is `Σ_k^{2n-1}` over `D²`
(`TopComb.sigmaSpaceOver_equivalent_halfTurnSpaceOver`).
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix Complex

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ}

/-! ### The torus as a compact Hausdorff space -/

instance halfTurn_compactSpace_sigmaTorus : CompactSpace (SigmaTorus n) :=
  have : CompactSpace (sigmaTorus n) := isCompact_iff_compactSpace.1 isClosed_sigmaTorus.isCompact
  inferInstanceAs (CompactSpace (sigmaTorus n))

instance halfTurn_t2Space_sigmaTorus : T2Space (SigmaTorus n) :=
  inferInstanceAs (T2Space (sigmaTorus n))

theorem continuous_smul_sigmaTorus :
    Continuous fun p : orthogonalGroup (Fin n) ℝ × SigmaTorus n => p.1 • p.2 :=
  have h : Continuous fun p : orthogonalGroup (Fin n) ℝ × SigmaTorus n => p.1 • p.2.val :=
    continuous_fst.smul (SigmaTorus.continuous_val.comp continuous_snd)
  h.subtype_mk (p := fun q => q ∈ sigmaTorus n) _

instance halfTurn_continuousSMul_sigmaTorus :
    ContinuousSMul (orthogonalGroup (Fin n) ℝ) (SigmaTorus n) :=
  ⟨continuous_smul_sigmaTorus⟩

/-- The inner product `x · y` of a point of the torus. -/
def SigmaTorus.inner (a : SigmaTorus n) : ℝ := ⟪a.fst, a.snd⟫

theorem SigmaTorus.continuous_inner : Continuous (SigmaTorus.inner : SigmaTorus n → ℝ) :=
  SigmaTorus.continuous_fst.inner SigmaTorus.continuous_snd

/-- On the torus the cross-section coordinate is determined by `x · y`. -/
theorem SigmaTorus.halfDiskCoord_eq (a : SigmaTorus n) :
    a.val.halfDiskCoord = ⟨a.inner, √(1 - a.inner ^ 2)⟩ := by
  have h := a.norm_snd
  simp only [SigmaTorus.snd] at h
  apply Complex.ext
  · rfl
  · change √(‖a.val.snd‖ ^ 2 - ⟪a.val.fst, a.val.snd⟫ ^ 2) = _
    rw [h, one_pow]
    rfl

/-! ### The group `Homeo^{O(n)}_I(S^{n-1} × S^{n-1})` -/

variable (n) in
/-- **The self-equivalences of `S^{n-1} × S^{n-1}` over its orbit space** (Bredon, p. 263): the
`O(n)`-equivariant self-homeomorphisms preserving `x · y`, a subgroup of the homeomorphism group
with the compact-open topology. -/
def halfTurnGroup : Subgroup (SigmaTorus n ≃ₜ SigmaTorus n) :=
  equivariantHomeomorphOver (orthogonalGroup (Fin n) ℝ) (SigmaTorus.inner (n := n))

theorem mem_halfTurnGroup {φ : SigmaTorus n ≃ₜ SigmaTorus n} :
    φ ∈ halfTurnGroup n ↔
      (∀ (A : orthogonalGroup (Fin n) ℝ) a, φ (A • a) = A • φ a) ∧ ∀ a, (φ a).inner = a.inner :=
  mem_equivariantHomeomorphOver

namespace halfTurnGroup

variable (φ : halfTurnGroup n)

theorem map_smul (A : orthogonalGroup (Fin n) ℝ) (a : SigmaTorus n) :
    (φ : SigmaTorus n ≃ₜ SigmaTorus n) (A • a) = A • (φ : SigmaTorus n ≃ₜ SigmaTorus n) a :=
  (mem_halfTurnGroup.1 φ.2).1 A a

theorem inner_apply (a : SigmaTorus n) : ((φ : SigmaTorus n ≃ₜ SigmaTorus n) a).inner = a.inner :=
  (mem_halfTurnGroup.1 φ.2).2 a

theorem halfDiskCoord_apply (a : SigmaTorus n) :
    ((φ : SigmaTorus n ≃ₜ SigmaTorus n) a).val.halfDiskCoord = a.val.halfDiskCoord := by
  rw [SigmaTorus.halfDiskCoord_eq, SigmaTorus.halfDiskCoord_eq, inner_apply]

end halfTurnGroup

/-- **`φ^k` is a self-equivalence over the orbit space.** -/
theorem sigmaPhi_zpow_mem_halfTurnGroup (k : ℤ) : sigmaPhi n ^ k ∈ halfTurnGroup n :=
  Subgroup.zpow_mem _ (Subgroup.mem_inf.2 ⟨sigmaPhi_mem_equivariant, sigmaPhi_mem_inner⟩) k

variable (n) in
/-- The power `φ^k` as an element of `TopComb.halfTurnGroup n`. -/
def sigmaPhiPow (k : ℤ) : halfTurnGroup n :=
  ⟨sigmaPhi n ^ k, sigmaPhi_zpow_mem_halfTurnGroup k⟩

@[simp] theorem coe_sigmaPhiPow (k : ℤ) :
    ((sigmaPhiPow n k : halfTurnGroup n) : SigmaTorus n ≃ₜ SigmaTorus n) = sigmaPhi n ^ k :=
  rfl

/-! ### The spaces `W(φ)` -/

/-- The gluing map `φ : S^{n-1} × S^{n-1} → S^{n-1} × Dⁿ`. -/
def halfTurnGlue (φ : halfTurnGroup n) (a : sigmaTorus n) : SigmaPiece n :=
  ((φ : SigmaTorus n ≃ₜ SigmaTorus n) (SigmaTorus.ofMem a.1 a.2)).val

theorem continuous_halfTurnGlue (φ : halfTurnGroup n) : Continuous (halfTurnGlue φ) :=
  SigmaTorus.continuous_val.comp (φ : SigmaTorus n ≃ₜ SigmaTorus n).continuous

/-- **The `O(n)`-space `W(φ) = S^{n-1} × Dⁿ ∪_φ S^{n-1} × Dⁿ`** (Bredon, p. 263): the adjunction
space in which a point `a ∈ S^{n-1} × S^{n-1}` of the first copy is glued to `φ(a)` in the second
copy. -/
def HalfTurnSpace (φ : halfTurnGroup n) : Type :=
  AdjunctionSpace (sigmaTorus n) (halfTurnGlue φ)

namespace HalfTurnSpace

variable {φ : halfTurnGroup n}

instance : TopologicalSpace (HalfTurnSpace φ) :=
  inferInstanceAs (TopologicalSpace (AdjunctionSpace (sigmaTorus n) (halfTurnGlue φ)))

/-- The first copy of `S^{n-1} × Dⁿ` in `W(φ)`. -/
def inl (p : SigmaPiece n) : HalfTurnSpace φ := AdjunctionSpace.inl p

/-- The second copy of `S^{n-1} × Dⁿ` in `W(φ)`. -/
def inr (p : SigmaPiece n) : HalfTurnSpace φ := AdjunctionSpace.inr p

/-- **The gluing**: `a ∈ S^{n-1} × S^{n-1}` in the first copy is `φ(a)` in the second copy. -/
theorem inl_torus (a : SigmaTorus n) :
    (inl a.val : HalfTurnSpace φ) = inr ((φ : SigmaTorus n ≃ₜ SigmaTorus n) a).val :=
  AdjunctionSpace.inl_coe (f := halfTurnGlue φ) (a : sigmaTorus n)

theorem continuous_inl : Continuous (inl : SigmaPiece n → HalfTurnSpace φ) :=
  AdjunctionSpace.continuous_inl

theorem continuous_inr : Continuous (inr : SigmaPiece n → HalfTurnSpace φ) :=
  AdjunctionSpace.continuous_inr

theorem inl_or_inr (z : HalfTurnSpace φ) : (∃ p, inl p = z) ∨ ∃ p, inr p = z :=
  AdjunctionSpace.inl_or_inr z

theorem inr_injective : Function.Injective (inr : SigmaPiece n → HalfTurnSpace φ) :=
  AdjunctionSpace.inr_injective

theorem inl_eq_inl_iff {p q : SigmaPiece n} (hp : p ∉ sigmaTorus n) :
    (inl p : HalfTurnSpace φ) = inl q ↔ p = q :=
  AdjunctionSpace.inl_eq_inl_iff hp

theorem inl_ne_inr {p : SigmaPiece n} (hp : p ∉ sigmaTorus n) (q : SigmaPiece n) :
    (inl p : HalfTurnSpace φ) ≠ inr q :=
  AdjunctionSpace.inl_ne_inr hp q

/-- Every point is `inr q` or `inl p` with `p` off the torus. -/
theorem inl_or_inr_compl (z : HalfTurnSpace φ) :
    (∃ p, p ∉ sigmaTorus n ∧ inl p = z) ∨ ∃ q, inr q = z :=
  AdjunctionSpace.inl_or_inr_compl z

theorem isEquivariantGluing :
    AdjunctionSpace.IsEquivariantGluing (orthogonalGroup (Fin n) ℝ) (sigmaTorus n)
      (halfTurnGlue φ) where
  smul_mem A _ hp := smul_mem_sigmaTorus A hp
  map_smul A a := congrArg SigmaTorus.val (halfTurnGroup.map_smul φ A (SigmaTorus.ofMem a.1 a.2))

/-- The action of `O(n)` on `W(φ)`, diagonal on each copy of `S^{n-1} × Dⁿ`. -/
instance instMulAction : MulAction (orthogonalGroup (Fin n) ℝ) (HalfTurnSpace φ) :=
  AdjunctionSpace.mulAction isEquivariantGluing

theorem smul_inl (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    A • (inl p : HalfTurnSpace φ) = inl (A • p) :=
  rfl

theorem smul_inr (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    A • (inr p : HalfTurnSpace φ) = inr (A • p) :=
  rfl

instance instContinuousSMul : ContinuousSMul (orthogonalGroup (Fin n) ℝ) (HalfTurnSpace φ) :=
  AdjunctionSpace.continuousSMul (A := sigmaTorus n) (f := halfTurnGlue φ) isEquivariantGluing

instance instCompactSpace : CompactSpace (HalfTurnSpace φ) :=
  inferInstanceAs (CompactSpace (AdjunctionSpace (sigmaTorus n) (halfTurnGlue φ)))

instance instT2Space : T2Space (HalfTurnSpace φ) :=
  AdjunctionSpace.t2Space isClosed_sigmaTorus (continuous_halfTurnGlue φ)

/-- A continuous map out of `W(φ)` given by maps on the two copies agreeing on the gluing. -/
def desc {Z : Type*} [TopologicalSpace Z] (p q : C(SigmaPiece n, Z))
    (h : ∀ a : SigmaTorus n, p a.val = q ((φ : SigmaTorus n ≃ₜ SigmaTorus n) a).val) :
    C(HalfTurnSpace φ, Z) :=
  AdjunctionSpace.desc p q fun a => h (SigmaTorus.ofMem a.1 a.2)

@[simp] theorem desc_inl {Z : Type*} [TopologicalSpace Z] (p q : C(SigmaPiece n, Z))
    (h : ∀ a : SigmaTorus n, p a.val = q ((φ : SigmaTorus n ≃ₜ SigmaTorus n) a).val)
    (x : SigmaPiece n) : desc p q h (inl x) = p x :=
  rfl

@[simp] theorem desc_inr {Z : Type*} [TopologicalSpace Z] (p q : C(SigmaPiece n, Z))
    (h : ∀ a : SigmaTorus n, p a.val = q ((φ : SigmaTorus n ≃ₜ SigmaTorus n) a).val)
    (x : SigmaPiece n) : desc p q h (inr x) = q x :=
  rfl

/-! ### The projection `W(φ) → D²` -/

variable (φ) in
/-- **The projection `W(φ) → D² ⊆ ℂ`**: a point with cross-section coordinate `w` goes to
`Re w - √(1 - |w|²) i` in the first copy and to `Re w + √(1 - |w|²) i` in the second copy. -/
def diskCoord : C(HalfTurnSpace φ, ℂ) :=
  desc SigmaSpace.lowerMap SigmaSpace.upperMap fun a => by
    change halfDiskLower a.val.halfDiskCoord =
      halfDiskUpper ((φ : SigmaTorus n ≃ₜ SigmaTorus n) a).val.halfDiskCoord
    rw [halfTurnGroup.halfDiskCoord_apply]
    exact halfDiskLower_eq_halfDiskUpper ((SigmaPiece.norm_halfDiskCoord _).trans a.norm_snd)

@[simp] theorem diskCoord_inl (p : SigmaPiece n) :
    diskCoord φ (inl p) = halfDiskLower p.halfDiskCoord :=
  rfl

@[simp] theorem diskCoord_inr (p : SigmaPiece n) :
    diskCoord φ (inr p) = halfDiskUpper p.halfDiskCoord :=
  rfl

theorem norm_diskCoord_le (z : HalfTurnSpace φ) : ‖diskCoord φ z‖ ≤ 1 := by
  rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact norm_halfDiskLower_le p.halfDiskCoord_mem.1
  · exact norm_halfDiskUpper_le p.halfDiskCoord_mem.1

variable (φ) in
/-- The projection `W(φ) → D²`. -/
def diskMap : C(HalfTurnSpace φ, closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨diskCoord φ z, mem_closedBall_zero_iff.2 (norm_diskCoord_le z)⟩,
    (diskCoord φ).continuous.subtype_mk _⟩

theorem diskCoord_smul (A : orthogonalGroup (Fin n) ℝ) (z : HalfTurnSpace φ) :
    diskCoord φ (A • z) = diskCoord φ z := by
  rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [smul_inl, diskCoord_inl, diskCoord_inl, SigmaPiece.halfDiskCoord_smul]
  · rw [smul_inr, diskCoord_inr, diskCoord_inr, SigmaPiece.halfDiskCoord_smul]

/-- **The fibers of the projection are the orbits.** -/
theorem exists_smul_eq_of_diskCoord_eq {z z' : HalfTurnSpace φ}
    (h : diskCoord φ z = diskCoord φ z') :
    ∃ A : orthogonalGroup (Fin n) ℝ, A • z = z' := by
  have lower_neg : ∀ {p : SigmaPiece n}, p ∉ sigmaTorus n →
      (halfDiskLower p.halfDiskCoord).im < 0 := fun hp => by
    rw [halfDiskLower_im, neg_lt_zero, Real.sqrt_pos, sub_pos]
    exact pow_lt_one₀ (norm_nonneg _) (SigmaSpace.halfDiskCoord_lt_of_not_mem hp) two_ne_zero
  have upper_nonneg : ∀ p : SigmaPiece n, 0 ≤ (halfDiskUpper p.halfDiskCoord).im := fun _ =>
    Real.sqrt_nonneg _
  rcases inl_or_inr_compl z with ⟨p, hp, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases inl_or_inr_compl z' with ⟨q, hq, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨A, hA⟩ := SigmaPiece.exists_smul_eq
      (injOn_halfDiskLower p.halfDiskCoord_mem q.halfDiskCoord_mem h)
    exact ⟨A, by rw [smul_inl, hA]⟩
  · exact absurd (congrArg Complex.im h) ((lower_neg hp).trans_le (upper_nonneg q)).ne
  · exact absurd (congrArg Complex.im h).symm ((lower_neg hq).trans_le (upper_nonneg p)).ne
  · obtain ⟨A, hA⟩ := SigmaPiece.exists_smul_eq
      (injOn_halfDiskUpper p.halfDiskCoord_mem q.halfDiskCoord_mem h)
    exact ⟨A, by rw [smul_inr, hA]⟩

/-- **The projection is onto `D²`.** -/
theorem exists_diskCoord_eq (hn : 2 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ w : HalfTurnSpace φ, diskCoord φ w = z := by
  have hm := halfDiskOfDisk_mem hz
  have hc := halfDiskCoord_sigmaCrossSection hn hm
  rcases le_total z.im 0 with h | h
  · refine ⟨inl (sigmaCrossSection hn _ hm.1), ?_⟩
    rw [diskCoord_inl, hc, halfDiskLower_halfDiskOfDisk hz h]
  · refine ⟨inr (sigmaCrossSection hn _ hm.1), ?_⟩
    rw [diskCoord_inr, hc, halfDiskUpper_halfDiskOfDisk hz h]

theorem stabilizer_inr (q : SigmaPiece n) :
    stabilizer (orthogonalGroup (Fin n) ℝ) (inr q : HalfTurnSpace φ) =
      stabilizer (orthogonalGroup (Fin n) ℝ) q := by
  ext A
  rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_inr, inr_injective.eq_iff]

theorem stabilizer_inl {p : SigmaPiece n} (hp : p ∉ sigmaTorus n) :
    stabilizer (orthogonalGroup (Fin n) ℝ) (inl p : HalfTurnSpace φ) =
      stabilizer (orthogonalGroup (Fin n) ℝ) p := by
  ext A
  have hAp : A • p ∉ sigmaTorus n := fun h => hp (by
    have := smul_mem_sigmaTorus A⁻¹ h
    rwa [inv_smul_smul] at this)
  rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_inl, inl_eq_inl_iff hAp]

/-- **The isotropy groups of `W(φ)`**: conjugate to `O(n - 1)` over the boundary circle of `D²`
and to `O(n - 2)` over its interior. -/
theorem orbitTypeOf_eq (hn : 2 ≤ n) (z : HalfTurnSpace φ) :
    orbitTypeOf (orthogonalGroup (Fin n) ℝ) z = diskOrbitStructure n (diskMap φ z) := by
  rcases inl_or_inr_compl z with ⟨p, hp, rfl⟩ | ⟨p, rfl⟩
  · rw [orbitTypeOf, stabilizer_inl hp, ← orbitTypeOf, SigmaPiece.orbitTypeOf_eq hn]
    simp only [diskOrbitStructure, diskMap, ContinuousMap.coe_mk, diskCoord_inl,
      norm_halfDiskLower_eq_one_iff p.halfDiskCoord_mem.1]
  · rw [orbitTypeOf, stabilizer_inr, ← orbitTypeOf, SigmaPiece.orbitTypeOf_eq hn]
    simp only [diskOrbitStructure, diskMap, ContinuousMap.coe_mk, diskCoord_inr,
      norm_halfDiskUpper_eq_one_iff p.halfDiskCoord_mem.1]

end HalfTurnSpace

open HalfTurnSpace in
/-- **`W(φ)` is an `O(n)`-space over `D²`** (Bredon, p. 263): `W(φ)/O(n) ≈ D²`, with orbit type
`O(n - 1)` over the boundary circle and `O(n - 2)` over the interior; the projection is
`TopComb.HalfTurnSpace.diskMap`. -/
def halfTurnSpaceOver (hn : 2 ≤ n) (φ : halfTurnGroup n) :
    SpaceOver (diskOrbitStructure n) (HalfTurnSpace φ) where
  homeo := orbitHomeomorphOfFibers (diskMap φ)
    (fun A z => Subtype.ext (diskCoord_smul A z))
    (fun z z' h => exists_smul_eq_of_diskCoord_eq (congrArg Subtype.val h))
    fun z => by
      obtain ⟨w, hw⟩ := exists_diskCoord_eq (φ := φ) hn (mem_closedBall_zero_iff.1 z.2)
      exact ⟨w, Subtype.ext hw⟩
  orbitStructure_homeo q := by
    induction q using Quotient.inductionOn with | h z => ?_
    rw [orbitStructure_mk, orbitTypeOf_eq hn]
    rfl

theorem halfTurnSpaceOver_proj (hn : 2 ≤ n) (φ : halfTurnGroup n) (z : HalfTurnSpace φ) :
    (halfTurnSpaceOver hn φ).proj z = HalfTurnSpace.diskMap φ z :=
  rfl

/-- **`Σ_k^{2n-1}` is `W(φ^k)` over `D²`** (Bredon, p. 265): the identity of the underlying
adjunction space is an equivalence over `D²`. -/
theorem sigmaSpaceOver_equivalent_halfTurnSpaceOver (hn : 2 ≤ n) (k : ℤ) :
    (sigmaSpaceOver hn k).Equivalent (halfTurnSpaceOver hn (sigmaPhiPow n k)) :=
  ⟨⟨Homeomorph.refl (SigmaSpace n k), fun _ _ => rfl⟩, fun z => by
    rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> rfl⟩

end TopComb
