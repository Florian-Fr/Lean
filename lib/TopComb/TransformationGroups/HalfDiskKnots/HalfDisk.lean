module

public import TopComb.TransformationGroups.KnotSpaceFundamental

/-!
# The half disk

Let `D₊^{m+1} = {x ∈ ℝ^{m+1} | |x| ≤ 1, x_{m+1} ≥ 0}` (`TopComb.UpperBall`), with the spherical part
`B = D₊^{m+1} ∩ S^m` (`TopComb.UpperBall.cap`) and the flat part `{x_{m+1} = 0}`
(`TopComb.UpperBall.flat`), the disk `D^m` (`TopComb.UpperBall.flatIncl`). The ball `D^{m+1}` is the
double of `D₊^{m+1}` along the flat part: it carries the reflection `(y, t) ↦ (y, -t)` and the
folding map `(y, t) ↦ (y, |t|)` onto `D₊^{m+1}` (`TopComb.UpperBall.fold`). Both `D₊^{m+1}` and `B`
are contractible, and `B` has the collar `(b, t) ↦ (1 - t/4) b` in `D₊^{m+1}`.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
  Section VI.7, p. 336.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Module Metric

open scoped unitInterval

namespace TopComb

/-! ### Coordinates -/

section Coordinates

variable {m : ℕ}

/-- The point `(y, t)` of `ℝ^{m+1}`, for `y ∈ ℝ^m`. -/
def snocPt (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp y) t)

/-- The first `m` coordinates of a point of `ℝ^{m+1}`. -/
def initPt (x : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => x i.castSucc

@[simp]
theorem snocPt_last (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) : snocPt y t (Fin.last m) = t :=
  Fin.snoc_last (α := fun _ => ℝ) _ _

@[simp]
theorem initPt_snocPt (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) : initPt (snocPt y t) = y := by
  ext i
  exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i

@[simp]
theorem snocPt_initPt (x : EuclideanSpace ℝ (Fin (m + 1))) :
    snocPt (initPt x) (x (Fin.last m)) = x := by
  ext i
  exact congrFun (Fin.snoc_init_self (α := fun _ => ℝ) (WithLp.ofLp x)) i

theorem ext_snocPt {x x' : EuclideanSpace ℝ (Fin (m + 1))} (h : initPt x = initPt x')
    (h' : x (Fin.last m) = x' (Fin.last m)) : x = x' := by
  rw [← snocPt_initPt x, h, h', snocPt_initPt]

theorem norm_snocPt_sq (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ‖snocPt y t‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, snocPt_last,
    Real.norm_eq_abs, sq_abs]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show snocPt y t i.castSucc = y i from Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i]

theorem norm_eq_iff_snocPt (y y' : EuclideanSpace ℝ (Fin m)) (t t' : ℝ) :
    ‖snocPt y t‖ = ‖snocPt y' t'‖ ↔ ‖y‖ ^ 2 + t ^ 2 = ‖y'‖ ^ 2 + t' ^ 2 := by
  rw [← norm_snocPt_sq, ← norm_snocPt_sq, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]

@[fun_prop]
theorem continuous_snocPt {T : Type*} [TopologicalSpace T] {f : T → EuclideanSpace ℝ (Fin m)}
    {g : T → ℝ} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => snocPt (f x) (g x) :=
  (PiLp.continuous_toLp 2 _).comp (Continuous.finSnoc (by fun_prop) hg)

@[fun_prop]
theorem continuous_initPt :
    Continuous (initPt : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m)) :=
  (PiLp.continuous_toLp 2 _).comp (by fun_prop)

theorem smul_snocPt (a : ℝ) (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    a • snocPt y t = snocPt (a • y) (a * t) := by
  refine ext_snocPt ?_ ?_
  · rw [initPt_snocPt]
    exact congrArg (a • ·) (initPt_snocPt y t)
  · rw [snocPt_last]
    exact congrArg (a * ·) (snocPt_last y t)

/-- **The reflection** `(y, t) ↦ (y, -t)` of `ℝ^{m+1}`. -/
def mirrorPt (x : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  snocPt (initPt x) (-x (Fin.last m))

@[simp]
theorem mirrorPt_last (x : EuclideanSpace ℝ (Fin (m + 1))) :
    mirrorPt x (Fin.last m) = -x (Fin.last m) :=
  snocPt_last _ _

@[simp]
theorem mirrorPt_mirrorPt (x : EuclideanSpace ℝ (Fin (m + 1))) : mirrorPt (mirrorPt x) = x := by
  rw [mirrorPt, mirrorPt_last, neg_neg, mirrorPt, initPt_snocPt, snocPt_initPt]

theorem mirrorPt_eq_self {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x (Fin.last m) = 0) :
    mirrorPt x = x := by
  rw [mirrorPt, hx, neg_zero, ← hx, snocPt_initPt]

@[simp]
theorem norm_mirrorPt (x : EuclideanSpace ℝ (Fin (m + 1))) : ‖mirrorPt x‖ = ‖x‖ := by
  conv_rhs => rw [← snocPt_initPt x]
  rw [mirrorPt, norm_eq_iff_snocPt, neg_sq]

@[fun_prop]
theorem continuous_mirrorPt :
    Continuous (mirrorPt : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) := by
  unfold mirrorPt
  fun_prop

/-- **The folding map** `(y, t) ↦ (y, |t|)` of `ℝ^{m+1}`. -/
def foldPt (x : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  snocPt (initPt x) |x (Fin.last m)|

@[simp]
theorem foldPt_last (x : EuclideanSpace ℝ (Fin (m + 1))) :
    foldPt x (Fin.last m) = |x (Fin.last m)| :=
  snocPt_last _ _

theorem foldPt_of_nonneg {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : 0 ≤ x (Fin.last m)) :
    foldPt x = x := by
  rw [foldPt, abs_of_nonneg hx, snocPt_initPt]

theorem foldPt_of_nonpos {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x (Fin.last m) ≤ 0) :
    foldPt x = mirrorPt x := by
  rw [foldPt, abs_of_nonpos hx, mirrorPt]

@[simp]
theorem foldPt_mirrorPt (x : EuclideanSpace ℝ (Fin (m + 1))) : foldPt (mirrorPt x) = foldPt x := by
  rw [foldPt, mirrorPt_last, abs_neg, mirrorPt, initPt_snocPt, foldPt]

@[simp]
theorem norm_foldPt (x : EuclideanSpace ℝ (Fin (m + 1))) : ‖foldPt x‖ = ‖x‖ := by
  conv_rhs => rw [← snocPt_initPt x]
  rw [foldPt, norm_eq_iff_snocPt, sq_abs]

@[fun_prop]
theorem continuous_foldPt :
    Continuous (foldPt : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) := by
  unfold foldPt
  fun_prop

end Coordinates

theorem mem_range_closedBallCollar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {x : closedBall (0 : E) 1} :
    x ∈ range (closedBallCollar E).bottom ↔ ‖(x : E)‖ = 1 := by
  constructor
  · rintro ⟨b, rfl⟩
    rw [closedBallCollar_bottom]
    exact mem_sphere_zero_iff_norm.1 b.2
  · intro h
    exact ⟨⟨x, mem_sphere_zero_iff_norm.2 h⟩, Subtype.ext (closedBallCollar_bottom _ _)⟩

/-! ### The half disk -/

/-- **The half disk** `D₊^{m+1} = {x ∈ ℝ^{m+1} | |x| ≤ 1, x_{m+1} ≥ 0}`. -/
def UpperBall (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {x | ‖x‖ ≤ 1 ∧ 0 ≤ x (Fin.last m)}

namespace UpperBall

/-- **The spherical part** `B = D₊^{m+1} ∩ S^m` of the boundary of the half disk. -/
def cap (m : ℕ) : Set (UpperBall m) := {x | ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1}

/-- **The flat part** `{x_{m+1} = 0}` of the boundary of the half disk, the disk `D^m`. -/
def flat (m : ℕ) : Set (UpperBall m) := {x | (x : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) = 0}

variable {m : ℕ}

theorem mem_cap {x : UpperBall m} : x ∈ cap m ↔ ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 :=
  Iff.rfl

theorem isClosed_cap : IsClosed (cap m) := isClosed_eq (by fun_prop) continuous_const

theorem isClosed_flat : IsClosed (flat m) := isClosed_eq (by fun_prop) continuous_const

theorem convex_upperBall : Convex ℝ (UpperBall m) := by
  have h₁ := (convexOn_univ_norm (E := EuclideanSpace ℝ (Fin (m + 1)))).convex_le 1
  simp only [mem_univ, true_and] at h₁
  exact h₁.inter (convex_halfSpace_ge
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)).toLinearMap.isLinear 0)

instance : CompactSpace (UpperBall m) := by
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · exact (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)).continuous)
  · exact isBounded_closedBall.subset fun x hx => mem_closedBall_zero_iff.2 hx.1

instance : CompactSpace (cap m) := isCompact_iff_compactSpace.1 isClosed_cap.isCompact

instance : ContractibleSpace (UpperBall m) :=
  convex_upperBall.contractibleSpace ⟨0, by simp [UpperBall]⟩

/-- The north pole `(0, 1)` of the spherical part. -/
def north : cap m :=
  ⟨⟨snocPt 0 1, by
    have h := norm_snocPt_sq (m := m) 0 1
    rw [norm_zero, zero_pow two_ne_zero, zero_add, one_pow,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h
    exact ⟨h.le, by rw [snocPt_last]; exact zero_le_one⟩⟩, by
    have h := norm_snocPt_sq (m := m) 0 1
    rwa [norm_zero, zero_pow two_ne_zero, zero_add, one_pow,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h⟩

theorem segment_ne_zero (t : I) (b : cap m) :
    (1 - (t : ℝ)) • (b : EuclideanSpace ℝ (Fin (m + 1))) + (t : ℝ) • (north (m := m)).1.1 ≠ 0 := by
  intro h
  have h₁ := congrArg (fun x : EuclideanSpace ℝ (Fin (m + 1)) => x (Fin.last m)) h
  have h₂ : (1 - (t : ℝ)) * b.1.1 (Fin.last m) + t * 1 = 0 := by
    refine Eq.trans ?_ h₁
    exact congrArg (fun s : ℝ => (1 - (t : ℝ)) * b.1.1 (Fin.last m) + t * s) (snocPt_last _ _).symm
  have h₃ := mul_nonneg (sub_nonneg.2 t.2.2) b.1.2.2
  have h₄ : (t : ℝ) = 0 := le_antisymm (by linarith) t.2.1
  rw [h₄, sub_zero, one_smul, zero_smul, add_zero] at h
  have h₅ : ‖(b : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := b.2
  rw [h, norm_zero] at h₅
  exact zero_ne_one h₅

/-- **The spherical part `B` is contractible**, along the great circles to the north pole. -/
instance : ContractibleSpace (cap m) := by
  let f (p : I × cap m) : EuclideanSpace ℝ (Fin (m + 1)) :=
    (1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • (north (m := m)).1.1
  have hf : Continuous f := by fun_prop
  have hf₀ (p) : ‖f p‖ ≠ 0 := norm_ne_zero_iff.2 (segment_ne_zero p.1 p.2)
  have hn (p) : ‖‖f p‖⁻¹ • f p‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hf₀ p)]
  have hl (p) : 0 ≤ (‖f p‖⁻¹ • f p) (Fin.last m) := by
    refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
    · exact mul_nonneg (sub_nonneg.2 p.1.2.2) p.2.1.2.2
    · exact mul_nonneg p.1.2.1 (north (m := m)).1.2.2
  have h1 (b : cap m) : ‖(b : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ • b.1.1 = b.1.1 := by
    rw [show ‖(b : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 from b.2, inv_one, one_smul]
  refine contractible_iff_id_nullhomotopic _ |>.2 ⟨north, ⟨{
    toFun := fun p => ⟨⟨‖f p‖⁻¹ • f p, (hn p).le, hl p⟩, hn p⟩
    continuous_toFun := ((((hf.norm.inv₀ hf₀)).smul hf).subtype_mk _).subtype_mk _
    map_zero_left := fun b => ?_
    map_one_left := fun b => ?_ }⟩⟩
  · refine Subtype.ext (Subtype.ext ?_)
    have h : f (0, b) = b.1.1 := by
      change (1 - (0 : ℝ)) • _ + (0 : ℝ) • _ = _
      rw [sub_zero, one_smul, zero_smul, add_zero]
    change ‖f (0, b)‖⁻¹ • f (0, b) = _
    rw [h, h1]
    rfl
  · refine Subtype.ext (Subtype.ext ?_)
    have h : f (1, b) = (north (m := m)).1.1 := by
      change (1 - (1 : ℝ)) • _ + (1 : ℝ) • _ = _
      rw [sub_self, one_smul, zero_smul, zero_add]
    change ‖f (1, b)‖⁻¹ • f (1, b) = _
    rw [h, h1]
    rfl

/-- **The collar** `(b, t) ↦ (1 - t/4) b` of the spherical part `B` in the half disk. -/
def capCollar (m : ℕ) : BoundaryCollar (cap m) (UpperBall m) :=
  have hn (p : cap m × Icc (0 : ℝ) 2) : ‖(1 - (p.2 : ℝ) / 4) • p.1.1.1‖ = 1 - (p.2 : ℝ) / 4 := by
    rw [norm_smul, show ‖p.1.1.1‖ = 1 from p.1.2, mul_one, Real.norm_of_nonneg]
    linarith [p.2.2.2]
  { toFun := ⟨fun p => ⟨(1 - (p.2 : ℝ) / 4) • p.1.1.1, by
        rw [hn]
        linarith [p.2.2.1], mul_nonneg (by linarith [p.2.2.2]) p.1.1.2.2⟩, by fun_prop⟩
    isClosedEmbedding := by
      refine Continuous.isClosedEmbedding (by fun_prop) fun p q hpq => ?_
      have h₁ : (1 - (p.2 : ℝ) / 4) • p.1.1.1 = (1 - (q.2 : ℝ) / 4) • q.1.1.1 :=
        congrArg Subtype.val hpq
      have h₂ : (p.2 : ℝ) = q.2 := by
        have h := congrArg norm h₁
        rw [hn, hn] at h
        linarith
      have h₃ : (1 - (q.2 : ℝ) / 4) ≠ 0 := by linarith [q.2.2.2]
      rw [h₂] at h₁
      exact Prod.ext (Subtype.ext (Subtype.ext (smul_right_injective _ h₃ h₁))) (Subtype.ext h₂)
    isOpen_image_lt := by
      convert isOpen_lt (continuous_const (y := (1 / 2 : ℝ)))
        (continuous_norm.comp (continuous_subtype_val (p := (· ∈ UpperBall m)))) using 1
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        change (1 / 2 : ℝ) < ‖(1 - (p.2 : ℝ) / 4) • p.1.1.1‖
        rw [hn]
        have : (p.2 : ℝ) < 2 := hp
        linarith
      · intro hx
        have hx' : (1 / 2 : ℝ) < ‖x.1‖ := hx
        have h₀ : ‖x.1‖ ≠ 0 := by linarith
        have h₁ : ‖‖x.1‖⁻¹ • x.1‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h₀]
        refine ⟨(⟨⟨‖x.1‖⁻¹ • x.1, h₁.le, mul_nonneg (by positivity) x.2.2⟩, h₁⟩,
          ⟨4 * (1 - ‖x.1‖), by linarith [x.2.1], by linarith⟩), ?_, Subtype.ext ?_⟩
        · change 4 * (1 - ‖x.1‖) < 2
          linarith
        · change (1 - 4 * (1 - ‖x.1‖) / 4) • ‖x.1‖⁻¹ • x.1 = x.1
          rw [show 1 - 4 * (1 - ‖x.1‖) / 4 = ‖x.1‖ by ring, smul_inv_smul₀ h₀] }

@[simp]
theorem capCollar_bottom (b : cap m) : (capCollar m).bottom b = b := by
  refine Subtype.ext ?_
  change (1 - (0 : ℝ) / 4) • b.1.1 = b.1.1
  rw [zero_div, sub_zero, one_smul]

theorem range_capCollar_bottom : range (capCollar m).bottom = cap m := by
  rw [funext capCollar_bottom]
  exact Subtype.range_val

/-- The inclusion `D^m → D₊^{m+1}`, `y ↦ (y, 0)`, of the flat part. -/
def flatIncl (m : ℕ) : C(closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, UpperBall m) :=
  ⟨fun y => ⟨snocPt y 0, by
    have h := norm_snocPt_sq y.1 0
    rw [zero_pow two_ne_zero, add_zero, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _)
      two_ne_zero] at h
    rw [h]
    exact mem_closedBall_zero_iff.1 y.2, (snocPt_last _ _).ge⟩, by fun_prop⟩

theorem coe_flatIncl (y : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :
    (flatIncl m y : EuclideanSpace ℝ (Fin (m + 1))) = snocPt y 0 :=
  rfl

theorem flatIncl_mem_flat (y : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :
    flatIncl m y ∈ flat m :=
  snocPt_last _ _

theorem isEmbedding_flatIncl : IsEmbedding (flatIncl m) := by
  refine IsEmbedding.of_comp (flatIncl m).continuous
    (g := fun x : UpperBall m => initPt x.1) (by fun_prop) ?_
  convert IsEmbedding.subtypeVal (p := (· ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)) using 1
  exact funext fun y => initPt_snocPt _ _

theorem range_flatIncl : range (flatIncl m) = flat m := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact flatIncl_mem_flat y
  · intro hx
    have h : snocPt (initPt x.1) 0 = x.1 := by
      conv_rhs => rw [← snocPt_initPt x.1, show x.1 (Fin.last m) = 0 from hx]
    refine ⟨⟨initPt x.1, mem_closedBall_zero_iff.2 ?_⟩, Subtype.ext h⟩
    have h₁ := norm_snocPt_sq (initPt x.1) 0
    rw [h, zero_pow two_ne_zero, add_zero, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _)
      two_ne_zero] at h₁
    exact h₁ ▸ x.2.1

/-- The flat part as the disk `D^m`. -/
def flatHomeomorph (m : ℕ) :
    ↥(flat m) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 :=
  (Homeomorph.setCongr range_flatIncl).symm.trans isEmbedding_flatIncl.toHomeomorph.symm

theorem flatIncl_flatHomeomorph (x : flat m) :
    flatIncl m (flatHomeomorph m x) = x :=
  congrArg Subtype.val (isEmbedding_flatIncl.toHomeomorph.apply_symm_apply
    ((Homeomorph.setCongr range_flatIncl).symm x))

theorem flatIncl_mem_cap {y : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1} :
    flatIncl m y ∈ cap m ↔ ‖(y : EuclideanSpace ℝ (Fin m))‖ = 1 := by
  have h := norm_snocPt_sq y.1 0
  rw [zero_pow two_ne_zero, add_zero, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _)
    two_ne_zero] at h
  rw [mem_cap, coe_flatIncl, h]

end UpperBall

end TopComb
