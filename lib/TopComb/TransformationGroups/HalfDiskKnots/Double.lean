module

public import TopComb.TransformationGroups.HalfDiskKnots.HalfDisk
public import TopComb.TransformationGroups.HalfDiskKnots.Orientation
public import TopComb.TransformationGroups.KnotSpaceBoundary
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Doubles of the submanifolds of a half sphere

Let `B` be the spherical part of the boundary of the half disk `D₊^{k+4}`, a disk with boundary
`∂B = S^{k+2}`. A *properly flat* `(k + 1)`-manifold `W ⊆ B` (`TopComb.IsProperlyFlat`) is a closed
subset which is a locally flat submanifold at its points off `∂B`, and at the points of `∂B` looks
like `(ℝᵏ × [0, ∞)) × 0 ⊆ (ℝᵏ × [0, ∞)) × ℂ`, where `∂B` is `(ℝᵏ × 0) × ℂ`: it is transverse to
`∂B`. Its *double* `W ∪ r(W) ⊆ S^{k+3}` (`TopComb.IsProperlyFlat.double`), `r` the reflection, is a
closed locally flat `(k + 1)`-manifold (`TopComb.IsProperlyFlat.isLocallyFlatAt_double`), and it is
orientable if `W - ∂B` is (`TopComb.IsProperlyFlat.exists_orientation_double`).

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
  Section VI.7, pp. 336–337.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Module Metric TauCeti

namespace TopComb

open UpperBall

/-- The unit sphere `S^m` of `ℝ^{m+1}`. -/
abbrev DoubleSphere (m : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1

namespace UpperBall

variable {m : ℕ}

/-- The folding map `D^{m+1} → D₊^{m+1}`. -/
def foldBall (m : ℕ) :
    C(closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, UpperBall m) :=
  ⟨fun x => ⟨foldPt x, by
    rw [norm_foldPt]
    exact mem_closedBall_zero_iff.1 x.2, by
    rw [foldPt_last]
    exact abs_nonneg _⟩, by fun_prop⟩

/-- The inclusion `D₊^{m+1} → D^{m+1}`. -/
def inclBall (m : ℕ) :
    C(UpperBall m, closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
  ⟨fun x => ⟨x, mem_closedBall_zero_iff.2 x.2.1⟩, by fun_prop⟩

theorem coe_foldBall (x : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (foldBall m x : EuclideanSpace ℝ (Fin (m + 1))) = foldPt x :=
  rfl

theorem coe_inclBall (x : UpperBall m) :
    (inclBall m x : EuclideanSpace ℝ (Fin (m + 1))) = x :=
  rfl

theorem foldBall_inclBall (x : UpperBall m) : foldBall m (inclBall m x) = x :=
  Subtype.ext (foldPt_of_nonneg x.2.2)

/-- The folding map `S^m → B`. -/
def foldSphere (m : ℕ) : C(DoubleSphere m, cap m) :=
  ⟨fun x => ⟨⟨foldPt x, by
    rw [norm_foldPt]
    exact (mem_sphere_zero_iff_norm.1 x.2).le, by
    rw [foldPt_last]
    exact abs_nonneg _⟩, (norm_foldPt _).trans (mem_sphere_zero_iff_norm.1 x.2)⟩, by fun_prop⟩

/-- The inclusion `B → S^m`. -/
def inclSphere (m : ℕ) : C(cap m, DoubleSphere m) :=
  ⟨fun x => ⟨x, mem_sphere_zero_iff_norm.2 x.2⟩, by fun_prop⟩

theorem foldSphere_inclSphere (b : cap m) : foldSphere m (inclSphere m b) = b :=
  Subtype.ext (Subtype.ext (foldPt_of_nonneg b.1.2.2))

/-- The reflection of the sphere. -/
def mirrorSphere (m : ℕ) : DoubleSphere m ≃ₜ DoubleSphere m where
  toFun x := ⟨mirrorPt x, by simp⟩
  invFun x := ⟨mirrorPt x, by simp⟩
  left_inv x := Subtype.ext (mirrorPt_mirrorPt _)
  right_inv x := Subtype.ext (mirrorPt_mirrorPt _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem foldSphere_mirrorSphere (x : DoubleSphere m) :
    foldSphere m (mirrorSphere m x) = foldSphere m x :=
  Subtype.ext (Subtype.ext (foldPt_mirrorPt _))

theorem coe_mirrorSphere (x : DoubleSphere m) :
    (mirrorSphere m x : EuclideanSpace ℝ (Fin (m + 1))) = mirrorPt x :=
  rfl

theorem coe_foldSphere (x : DoubleSphere m) :
    ((foldSphere m x : UpperBall m) : EuclideanSpace ℝ (Fin (m + 1))) = foldPt x :=
  rfl

end UpperBall

/-! ### The reflection as a linear map -/

/-- The signs `(1, …, 1, -1)` of the coordinates of the reflection. -/
def mirrorSign (m : ℕ) : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ => 1) (-1)

theorem mirrorPt_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) (i) :
    mirrorPt x i = mirrorSign m i * x i := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [mirrorPt_last, show mirrorSign m (Fin.last m) = -1 from Fin.snoc_last _ _, neg_one_mul]
  · rw [show mirrorSign m i.castSucc = 1 from Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i, one_mul]
    exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i

/-- The reflection `(y, t) ↦ (y, -t)` as a linear map. -/
def mirrorLinear (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun := mirrorPt
  map_add' x y := by
    ext i
    rw [PiLp.add_apply, mirrorPt_apply, mirrorPt_apply, mirrorPt_apply, PiLp.add_apply, mul_add]
  map_smul' a x := by
    ext i
    rw [PiLp.smul_apply, mirrorPt_apply, mirrorPt_apply, PiLp.smul_apply, RingHom.id_apply,
      mul_smul_comm]
  cont := continuous_mirrorPt

/-- The reflection `(y, t) ↦ (y, -t)` as a linear automorphism of `ℝ^{m+1}`. -/
def mirrorEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  ContinuousLinearEquiv.equivOfInverse (mirrorLinear m) (mirrorLinear m)
    mirrorPt_mirrorPt mirrorPt_mirrorPt

theorem mirrorEquiv_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    mirrorEquiv m x = mirrorPt x :=
  rfl

/-- The reflection has determinant `-1`. -/
theorem det_mirrorEquiv (m : ℕ) : (mirrorEquiv m : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (m + 1))).det = -1 := by
  let b := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
  have h : LinearMap.toMatrix b b (mirrorEquiv m).toLinearMap =
      Matrix.diagonal (mirrorSign m) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    refine (mirrorPt_apply _ i).trans ?_
    rw [Matrix.diagonal_apply]
    simp [b, PiLp.single_apply]
  change LinearMap.det (mirrorEquiv m).toLinearMap = -1
  rw [← LinearMap.det_toMatrix b, h, Matrix.det_diagonal, Fin.prod_univ_castSucc]
  simp [mirrorSign]

/-! ### Properly flat submanifolds -/

/-- **Properly flat submanifolds of the half sphere**: `W` is a closed subset of the spherical part
`B` of the half disk `D₊^{k+4}`. At a point of `W` off `∂B` there is an open embedding of
`ℝ^{k+1} × ℂ` in `B - ∂B` in which `W` is `ℝ^{k+1} × 0`. At a point of `W ∩ ∂B` there is an open
embedding of `(ℝᵏ × [0, ∞)) × ℂ` in `B` in which `W` is `(ℝᵏ × [0, ∞)) × 0` and `∂B` is
`(ℝᵏ × 0) × ℂ`. -/
structure IsProperlyFlat (k : ℕ) (W : Set (UpperBall (k + 1 + 2))) : Prop where
  isClosed : IsClosed W
  subset_cap : W ⊆ cap (k + 1 + 2)
  interior : ∀ a ∈ W, a ∉ flat (k + 1 + 2) →
    ∃ φ : C(EuclideanSpace ℝ (Fin (k + 1)) × ℂ, cap (k + 1 + 2)), IsOpenEmbedding φ ∧
      (∀ p, (φ p : UpperBall _) ∈ W ↔ p.2 = 0) ∧ (∀ p, (φ p : UpperBall _) ∉ flat (k + 1 + 2)) ∧
        (φ (0, 0) : UpperBall _) = a
  boundary : ∀ a ∈ W, a ∈ flat (k + 1 + 2) →
    ∃ φ : C((EuclideanSpace ℝ (Fin k) × Ici (0 : ℝ)) × ℂ, cap (k + 1 + 2)), IsOpenEmbedding φ ∧
      (∀ p, (φ p : UpperBall _) ∈ W ↔ p.2 = 0) ∧
        (∀ p, (φ p : UpperBall _) ∈ flat (k + 1 + 2) ↔ (p.1.2 : ℝ) = 0) ∧
          (φ ((0, ⟨0, le_rfl⟩), 0) : UpperBall _) = a

namespace IsProperlyFlat

variable {k : ℕ}

/-- **The double** `W ∪ r(W)` in the sphere of a subset `W` of the half sphere. -/
def double (W : Set (UpperBall (k + 1 + 2))) : Set (DoubleSphere (k + 1 + 2)) :=
  {x | (foldSphere _ x : UpperBall _) ∈ W}

theorem mem_double {W : Set (UpperBall (k + 1 + 2))} {x : DoubleSphere (k + 1 + 2)} :
    x ∈ double W ↔ (foldSphere _ x).1 ∈ W :=
  Iff.rfl

theorem mirrorSphere_mem_double {W : Set (UpperBall (k + 1 + 2))} (x : DoubleSphere (k + 1 + 2)) :
    mirrorSphere _ x ∈ double W ↔ x ∈ double W := by
  rw [mem_double, foldSphere_mirrorSphere, mem_double]

/-! ### The doubled charts -/

section DoubledChart

variable (φ : C((EuclideanSpace ℝ (Fin k) × Ici (0 : ℝ)) × ℂ, cap (k + 1 + 2)))

/-- The point `(y, |t|)` of `ℝᵏ × [0, ∞)` for a point `(y, t)` of `ℝ^{k+1}`. -/
def halfPt (u : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin k) × Ici (0 : ℝ) :=
  (initPt u, ⟨|u (Fin.last k)|, abs_nonneg _⟩)

theorem coe_halfPt_snd (u : EuclideanSpace ℝ (Fin (k + 1))) :
    ((halfPt u).2 : ℝ) = |u (Fin.last k)| :=
  rfl

variable (hφ : ∀ p, (φ p : UpperBall _) ∈ flat (k + 1 + 2) ↔ (p.1.2 : ℝ) = 0)

/-- **The doubled chart** of a chart `φ` at a boundary point: `((y, t), z) ↦ φ((y, |t|), z)`,
followed by the reflection if `t < 0`. -/
def doubledChart : C(EuclideanSpace ℝ (Fin (k + 1)) × ℂ, DoubleSphere (k + 1 + 2)) where
  toFun p := if 0 ≤ p.1 (Fin.last k) then inclSphere _ (φ (halfPt p.1, p.2))
    else mirrorSphere _ (inclSphere _ (φ (halfPt p.1, p.2)))
  continuous_toFun := by
    have h : Continuous fun p : EuclideanSpace ℝ (Fin (k + 1)) × ℂ => φ (halfPt p.1, p.2) := by
      unfold halfPt
      fun_prop
    refine Continuous.if_le ((inclSphere _).continuous.comp h)
      ((mirrorSphere _).continuous.comp ((inclSphere _).continuous.comp h)) continuous_const
      (by fun_prop) ?_
    intro p hp
    refine Subtype.ext (mirrorPt_eq_self ?_).symm
    exact (hφ _).2 (by rw [coe_halfPt_snd, ← hp, abs_zero])

variable {φ}

theorem foldSphere_doubledChart (p : EuclideanSpace ℝ (Fin (k + 1)) × ℂ) :
    foldSphere _ (doubledChart φ hφ p) = φ (halfPt p.1, p.2) := by
  change foldSphere _ (ite _ _ _) = _
  split_ifs
  · exact foldSphere_inclSphere _
  · rw [foldSphere_mirrorSphere, foldSphere_inclSphere]

theorem doubledChart_mirrorPt (p : EuclideanSpace ℝ (Fin (k + 1)) × ℂ) :
    mirrorSphere _ (doubledChart φ hφ p) = doubledChart φ hφ (mirrorPt p.1, p.2) := by
  have h₁ : halfPt (mirrorPt p.1) = halfPt p.1 := by
    refine Prod.ext (initPt_snocPt _ _) (Subtype.ext ?_)
    change |mirrorPt p.1 _| = |p.1 _|
    rw [mirrorPt_last, abs_neg]
  have h₂ (x) : mirrorSphere (k + 1 + 2) (mirrorSphere _ x) = x :=
    Subtype.ext (mirrorPt_mirrorPt _)
  change mirrorSphere _ (ite _ _ _) = ite (0 ≤ mirrorPt p.1 _) _ _
  dsimp only
  rw [h₁, mirrorPt_last]
  rcases lt_trichotomy (p.1 (Fin.last k)) 0 with h | h | h
  · rw [ite_eq_right h.not_ge, ite_eq_left (by linarith), h₂]
  · have h₃ : (φ (halfPt p.1, p.2) : UpperBall _) ∈ flat (k + 1 + 2) :=
      (hφ _).2 (by rw [coe_halfPt_snd, h, abs_zero])
    rw [ite_eq_left h.ge, ite_eq_left (by rw [h, neg_zero])]
    exact Subtype.ext (mirrorPt_eq_self h₃)
  · rw [ite_eq_left h.le, ite_eq_right (by linarith)]

/-- The height of a point of the doubled chart has the sign of `t`. -/
theorem doubledChart_pos_iff (p : EuclideanSpace ℝ (Fin (k + 1)) × ℂ) :
    0 < (doubledChart φ hφ p).1 (Fin.last _) ↔ 0 < p.1 (Fin.last k) := by
  have h₁ := (φ (halfPt p.1, p.2)).1.2.2
  have h₂ := hφ (halfPt p.1, p.2)
  change 0 < (ite _ _ _ : DoubleSphere _).1 _ ↔ _
  split_ifs with h
  · change 0 < (φ (halfPt p.1, p.2)).1.1 _ ↔ _
    rw [h₁.lt_iff_ne', h.lt_iff_ne']
    exact h₂.not.trans abs_ne_zero
  · change 0 < mirrorPt (φ (halfPt p.1, p.2)).1.1 _ ↔ _
    rw [mirrorPt_last]
    exact iff_of_false (by linarith) (by linarith)

theorem injective_doubledChart (hφi : Injective φ) : Injective (doubledChart φ hφ) := by
  intro p q h
  have h₁ : (halfPt p.1, p.2) = (halfPt q.1, q.2) :=
    hφi ((foldSphere_doubledChart hφ p).symm.trans
    ((congrArg _ h).trans (foldSphere_doubledChart hφ q)))
  have h₂ : p.2 = q.2 := (Prod.ext_iff.1 h₁).2
  have h₃ : initPt p.1 = initPt q.1 := congrArg (fun r => r.1.1) h₁
  have h₄ : |p.1 (Fin.last k)| = |q.1 (Fin.last k)| := congrArg (fun r => (r.1.2 : ℝ)) h₁
  have h₅ : 0 < p.1 (Fin.last k) ↔ 0 < q.1 (Fin.last k) := by
    rw [← doubledChart_pos_iff hφ p, h, doubledChart_pos_iff]
  refine Prod.ext (ext_snocPt h₃ ?_) h₂
  rcases abs_eq_abs.1 h₄ with h | h
  · exact h
  · rcases lt_trichotomy (q.1 (Fin.last k)) 0 with h' | h' | h'
    · exact absurd (h₅.1 (by linarith)) (by linarith)
    · rw [h, h', neg_zero]
    · exact absurd (h₅.2 h') (by linarith)

theorem doubledChart_mem_double {W : Set (UpperBall (k + 1 + 2))}
    (hW : ∀ p, (φ p : UpperBall _) ∈ W ↔ p.2 = 0) (p) :
    doubledChart φ hφ p ∈ double W ↔ p.2 = 0 := by
  rw [mem_double, foldSphere_doubledChart]
  exact hW _

theorem doubledChart_zero {a : DoubleSphere (k + 1 + 2)} (ha : a.1 (Fin.last _) = 0)
    (hφa : (φ ((0, ⟨0, le_rfl⟩), 0)).1 = (foldSphere _ a).1) :
    doubledChart φ hφ (0, 0) = a := by
  refine Subtype.ext ?_
  change (ite _ _ _ : DoubleSphere _).1 = _
  rw [ite_eq_left (by simp)]
  have h₃ : halfPt (0 : EuclideanSpace ℝ (Fin (k + 1))) = (0, ⟨0, le_rfl⟩) :=
    Prod.ext rfl (Subtype.ext (abs_zero (α := ℝ)))
  change (φ (halfPt 0, 0)).1.1 = _
  rw [h₃, hφa]
  exact foldPt_of_nonneg ha.ge

end DoubledChart

/-- **The zero section of a flat chart** is a chart of the submanifold. -/
theorem isOpenEmbedding_zeroSection {P M : Type*} [TopologicalSpace P] [TopologicalSpace M]
    {A : Set M} {e : C(P × ℂ, M)} (he : IsOpenEmbedding e) (heA : ∀ p, e p ∈ A ↔ p.2 = 0) :
    IsOpenEmbedding fun u : P => (⟨e (u, 0), (heA _).2 rfl⟩ : A) := by
  refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
    (he.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℂ))), ?_⟩
  convert he.isOpen_range.preimage (continuous_subtype_val (p := (· ∈ A))) using 1
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨⟨u, z⟩, h⟩
    obtain rfl : z = 0 := (heA (u, z)).1 (h ▸ x.2)
    exact ⟨u, Subtype.ext h⟩

/-- A continuous injection of `ℝ^{k+1} × ℂ` in the sphere `S^{k+3}` is open. -/
theorem isOpenEmbedding_of_injective
    {f : C(EuclideanSpace ℝ (Fin (k + 1)) × ℂ, DoubleSphere (k + 1 + 2))} (hf : Injective f) :
    IsOpenEmbedding f :=
  Continuous.isOpenEmbedding_of_injective (E := EuclideanSpace ℝ (Fin (k + 1)) × ℂ)
    (F := EuclideanSpace ℝ (Fin (k + 1 + 2))) f.continuous hf (by simp)

variable {W : Set (UpperBall (k + 1 + 2))} (hW : IsProperlyFlat k W)

include hW

theorem isClosed_double : IsClosed (double W) :=
  hW.isClosed.preimage (continuous_subtype_val.comp (foldSphere _).continuous)

/-- **The double of a properly flat submanifold is locally flat.** -/
theorem isLocallyFlatAt_double {a : DoubleSphere (k + 1 + 2)} (ha : a ∈ double W) :
    IsLocallyFlatAt (k + 1) (double W) a := by
  by_cases h₀ : (foldSphere _ a : UpperBall _) ∈ flat (k + 1 + 2)
  · obtain ⟨φ, hφ, hφW, hφf, hφa⟩ := hW.boundary _ ha h₀
    refine ⟨doubledChart φ hφf, isOpenEmbedding_of_injective
      (injective_doubledChart hφf hφ.injective), doubledChart_mem_double hφf hφW,
      doubledChart_zero hφf ?_ hφa⟩
    exact abs_eq_zero.1 ((foldPt_last a.1).symm.trans h₀)
  · obtain ⟨φ, hφ, hφW, -, hφa⟩ := hW.interior _ ha h₀
    have hi : Injective ((inclSphere _).comp φ) :=
      (LeftInverse.injective foldSphere_inclSphere).comp hφ.injective
    have hW' (p) : inclSphere _ (φ p) ∈ double W ↔ p.2 = 0 := by
      rw [mem_double, foldSphere_inclSphere, hφW]
    have hφa' : (φ (0, 0)).1.1 = foldPt a.1 := congrArg Subtype.val hφa
    rcases le_total 0 (a.1 (Fin.last _)) with h | h
    · refine ⟨_, isOpenEmbedding_of_injective hi, hW', Subtype.ext ?_⟩
      exact hφa'.trans (foldPt_of_nonneg h)
    · let ψ : C(EuclideanSpace ℝ (Fin (k + 1)) × ℂ, DoubleSphere (k + 1 + 2)) :=
        ⟨_, (mirrorSphere _).continuous.comp ((inclSphere _).comp φ).continuous⟩
      refine ⟨ψ, isOpenEmbedding_of_injective ((mirrorSphere _).injective.comp hi),
        fun p => (mirrorSphere_mem_double _).trans (hW' p), Subtype.ext ?_⟩
      change mirrorPt (φ (0, 0)).1.1 = _
      rw [hφa', foldPt_of_nonpos h, mirrorPt_mirrorPt]

/-- **The double of a properly flat submanifold is orientable** if `W - ∂B` is. -/
theorem exists_orientation_double
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) ↥(W \ flat (k + 1 + 2))]
    (o : HomologicalOrientation ↥(W \ flat (k + 1 + 2)) (EuclideanSpace ℝ (Fin (k + 1))) (k + 1)) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) (double W),
      Nonempty (HomologicalOrientation (double W) (EuclideanSpace ℝ (Fin (k + 1))) (k + 1)) := by
  obtain ⟨c⟩ : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) (double W)) := by
    refine nonempty_chartedSpace_of_isLocallyEuclidean (Cech.isLocallyEuclidean_iff.2 fun a => ?_)
    obtain ⟨e, he, heA, hea⟩ := hW.isLocallyFlatAt_double a.2
    exact ⟨_, isOpenEmbedding_zeroSection he heA, 0, Subtype.ext hea⟩
  refine ⟨c, ?_⟩
  let σ : double W ≃ₜ double W := (mirrorSphere _).subtype fun x => (mirrorSphere_mem_double x).symm
  let j (x : ↥(W \ flat (k + 1 + 2))) : double W :=
    ⟨inclSphere _ ⟨x, hW.subset_cap x.2.1⟩, by
      rw [mem_double, foldSphere_inclSphere]
      exact x.2.1⟩
  have hjr (x : double W) : x ∈ range j ↔ 0 < x.1.1 (Fin.last _) := by
    constructor
    · rintro ⟨x, rfl⟩
      exact lt_of_le_of_ne x.1.2.2 (Ne.symm x.2.2)
    · intro hx
      have h₁ : foldPt x.1.1 = x.1.1 := foldPt_of_nonneg hx.le
      refine ⟨⟨(foldSphere _ x.1).1, x.2, fun h => hx.ne' ?_⟩, Subtype.ext (Subtype.ext h₁)⟩
      exact (congrArg (fun y : EuclideanSpace ℝ _ => y (Fin.last _)) h₁).symm.trans h
  have hj : IsOpenEmbedding j := by
    refine ⟨?_, ?_⟩
    · have hjc : Continuous j := by
        exact ((inclSphere _).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
      refine IsEmbedding.of_comp hjc (g := fun x : double W => (foldSphere _ x.1).1)
        (by fun_prop) ?_
      convert IsEmbedding.subtypeVal (p := (· ∈ W \ flat (k + 1 + 2))) using 1
      exact funext fun x => congrArg Subtype.val (foldSphere_inclSphere _)
    · rw [show range j = {x : double W | 0 < x.1.1 (Fin.last _)} from ext hjr]
      exact isOpen_lt continuous_const (by fun_prop)
  have hσ (x : double W) : (σ x).1.1 (Fin.last _) = -x.1.1 (Fin.last _) := mirrorPt_last _
  -- the doubled charts at the points of `∂B`
  have hcov (x : double W) (hx : x.1.1 (Fin.last _) = 0) :
      ∃ f : EuclideanSpace ℝ (Fin (k + 1)) → double W, IsOpenEmbedding f ∧
        (∀ p, σ (f p) = f (mirrorPt p)) ∧ (∀ p, f p ∈ range j ↔ 0 < p (Fin.last k)) ∧
          x ∈ range f := by
    have h₀ : (foldSphere _ x.1).1 ∈ flat (k + 1 + 2) :=
      (foldPt_last _).trans (by rw [hx, abs_zero])
    obtain ⟨φ, hφ, hφW, hφf, hφa⟩ := hW.boundary _ x.2 h₀
    have he := isOpenEmbedding_of_injective (injective_doubledChart hφf hφ.injective)
    refine ⟨_, isOpenEmbedding_zeroSection he (doubledChart_mem_double hφf hφW),
      fun p => Subtype.ext (doubledChart_mirrorPt hφf (p, 0)),
      fun p => (hjr _).trans (doubledChart_pos_iff hφf (p, 0)), 0, Subtype.ext ?_⟩
    exact doubledChart_zero hφf hx hφa
  refine OrientationCover.nonempty_homologicalOrientation_of_reflection
    finrank_euclideanSpace_fin σ (fun x => Subtype.ext (Subtype.ext (mirrorPt_mirrorPt _))) o hj
    (fun u u' h => ?_) (fun x => ?_) fun x h₁ h₂ => ?_
  · have h₁ := (hjr _).1 ⟨u, rfl⟩
    have h₂ := (hjr _).1 ⟨u', rfl⟩
    rw [← h, hσ] at h₂
    linarith
  · by_cases hx : x.1.1 (Fin.last _) = 0
    · obtain ⟨f, hf, hfσ, hfj, p, rfl⟩ := hcov x hx
      have h₁ : Dense {q : EuclideanSpace ℝ (Fin (k + 1)) | q (Fin.last k) ≠ 0} :=
        (dense_compl_singleton (0 : ℝ)).preimage
          ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k)).isOpenMap fun t => ⟨snocPt 0 t, by simp⟩)
      refine closure_mono ?_ (image_closure_subset_closure_image hf.continuous ⟨p, h₁ p, rfl⟩)
      rintro _ ⟨q, hq, rfl⟩
      change _ ∨ _
      rw [hfσ, hfj, hfj, mirrorPt_last]
      rcases lt_or_gt_of_ne hq with h | h
      · exact .inr (neg_pos.2 h)
      · exact .inl h
    · refine subset_closure ?_
      change _ ∨ _
      rw [hjr, hjr, hσ]
      rcases lt_or_gt_of_ne hx with h | h
      · exact .inr (neg_pos.2 h)
      · exact .inl h
  · rw [hjr] at h₁ h₂
    rw [hσ] at h₂
    obtain ⟨f, hf, hfσ, hfj, hx⟩ := hcov x (by linarith)
    refine ⟨f, mirrorEquiv k, hf, by rw [det_mirrorEquiv]; norm_num, hfσ, ?_, hx⟩
    rw [show {p | f p ∈ range j} = {p | 0 < p (Fin.last k)} from ext hfj]
    exact (convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k)).toLinearMap.isLinear
      0).isPreconnected

end IsProperlyFlat

end TopComb
