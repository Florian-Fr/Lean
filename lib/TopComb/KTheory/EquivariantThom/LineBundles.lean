module

public import TopComb.KTheory.EquivariantPeriodicity.HopfIndex
public import TopComb.KTheory.EquivariantThom.IndexMap
public import TopComb.KTheory.EquivariantThom.KernelComparison

/-!
# The line bundles over the space of the lines in a representation

Let `W` be a unitary representation of `G`. The `i`-th line bundle over the space of the lines in
`W` is the image of the idempotent operators `v ↦ ⟨dᵢ(s), v⟩ mᵢ(s)`, where `mᵢ(s)` is the vector of
the antiholomorphic monomials of degree `i` at the unit vector `s`, and `dᵢ(s)` is the vector of the
normalized dual functions (`TopComb.EquivariantThom.lineBundle`). It is the `i`-th power of the
conjugate of the tautological line bundle.

The representations of `G` on the homogeneous polynomials of degree `n - i` form an index sequence
of the pullback of the `i`-th line bundle to `X × S` (`TopComb.EquivariantThom.isIndex_line`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MeasureTheory Filter
open scoped Classical MonoidalCategory ComplexConjugate InnerProductSpace

namespace TopComb.EquivariantThom

open BurnsideRing ContinuousBundle Quantization UnitSphere

universe u v w

theorem square_of_invariant {C : Type*} [Category* C] {A B D E : C} {a₁ : A ⟶ A} {a₂ : E ⟶ E}
    {d : D ⟶ D} {e e' : A ⟶ B} {l l' : B ⟶ D} {p p' : D ⟶ E} (h1 : a₁ ≫ e' = e) (h2 : l ≫ d = l')
    (h3 : d ≫ p' = p ≫ a₂) : a₁ ≫ (e' ≫ l') ≫ p' = ((e ≫ l) ≫ p) ≫ a₂ := by
  subst h1 h2
  simp only [Category.assoc, h3]

theorem square_of_coinvariant {C : Type*} [Category* C] {A B D E : C} {a₁ : A ⟶ A} {a₂ : E ⟶ E}
    {d : D ⟶ D} {i i' : A ⟶ D} {l l' : D ⟶ B} {c c' : B ⟶ E} (h1 : a₁ ≫ i' = i ≫ d)
    (h2 : d ≫ l' = l) (h3 : c' = c ≫ a₂) : a₁ ≫ i' ≫ l' ≫ c' = (i ≫ l ≫ c) ≫ a₂ := by
  subst h2 h3
  simp only [Category.assoc, reassoc_of% h1]

/-! ### The representations on the functions of degree `n` -/

section Scalars

variable {G : Type u} [Group G] {P S : Type} [TopologicalSpace P] [MeasureSpace P]
  [TopologicalSpace S] [Quantization P S] [CompactProbabilitySpace P] [MulAction G P]
  [MulAction G S] [Invariant G P]

theorem repMat_mul_matrix (n : ℕ) (g h : G) : Matrix.of (repMat P n (g * h)) =
    Matrix.of (repMat P n g) * Matrix.of (repMat P n h) := by
  ext j k
  exact repMat_mul n g h j k

omit [CompactProbabilitySpace P] [MulAction G S] [Invariant G P] in
theorem repMat_one_matrix (n : ℕ) : Matrix.of (repMat P n (1 : G)) = 1 := by
  ext j k
  exact (repMat_one n j k).trans Matrix.one_apply.symm

variable (G P) in
/-- The representation on the functions of degree `n`. -/
def scalarRep (n : ℕ) : FDRep ℂ G := FDRep.of (V := Idx P n → ℂ)
  { toFun g := (Matrix.of (repMat P n g)).mulVecLin
    map_one' := by rw [repMat_one_matrix, Matrix.mulVecLin_one]; rfl
    map_mul' g h := by rw [repMat_mul_matrix, Matrix.mulVecLin_mul]; rfl }

variable (G P) in
/-- The dual of the representation on the functions of degree `n`. -/
def dualRep (n : ℕ) : FDRep ℂ G := FDRep.of (V := Idx P n → ℂ)
  { toFun g := (Matrix.of (repMat P n g⁻¹)).transpose.mulVecLin
    map_one' := by rw [inv_one, repMat_one_matrix, Matrix.transpose_one, Matrix.mulVecLin_one]; rfl
    map_mul' g h := by
      rw [mul_inv_rev, repMat_mul_matrix, Matrix.transpose_mul, Matrix.mulVecLin_mul]; rfl }

theorem actionHom_scalarRep_evalAt (n : ℕ) (g : G) (s : P) :
    actionHom (scalarRep G P n) g ≫ ofOp (evalAt P ℂ n (g • s)) = ofOp (evalAt P ℂ n s) := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun (v : Idx P n → ℂ) ↦ ?_)
  change evalAt P ℂ n (g • s) ((Matrix.of (repMat P n g)).mulVec v) = evalAt P ℂ n s v
  rw [evalAt_apply, evalAt_apply, evalPoly_apply, evalPoly_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul, sum_mon_smul_repMat]

theorem coeffAt_actionHom_scalarRep (n : ℕ) (g : G) (s : P) :
    ofOp (coeffAt P ℂ n (g • s)) = ofOp (coeffAt P ℂ n s) ≫ actionHom (scalarRep G P n) g := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
  funext j
  change dual n j (g • s) * v = (Matrix.of (repMat P n g)).mulVec (coeffAt P ℂ n s v) j
  rw [dual_smul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _

end Scalars

/-! ### The lines -/

section Lines

variable {G : Type u} [Group G] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [Nontrivial W]

/-- The vector of the antiholomorphic monomials of degree `i`. -/
def lineVec (i : ℕ) (s : UnitSphere W) : Exponents W i → ℂ := fun k ↦ antiMonomial i k s

/-- The linear form given by the normalized dual functions. -/
def lineForm (i : ℕ) (s : UnitSphere W) : (Exponents W i → ℂ) →L[ℂ] ℂ :=
  (polyDim W i : ℂ)⁻¹ • ∑ k, dualMonomial i k s • .proj k

/-- The multiplication with the vector `lineVec i s`. -/
def lineMap (i : ℕ) (s : UnitSphere W) : ℂ →L[ℂ] (Exponents W i → ℂ) :=
  ContinuousLinearMap.toSpanSingleton ℂ (lineVec i s)

omit [Nontrivial W] in
theorem lineMap_apply (i : ℕ) (s : UnitSphere W) (c : ℂ) : lineMap i s c = c • lineVec i s := rfl

omit [Nontrivial W] in
theorem lineForm_apply (i : ℕ) (s : UnitSphere W) (v : Exponents W i → ℂ) :
    lineForm i s v = (polyDim W i : ℂ)⁻¹ * ∑ k, dualMonomial i k s * v k := by
  rw [lineForm, _root_.smul_apply, _root_.sum_apply]
  rfl

theorem continuous_lineVec (i : ℕ) : Continuous (lineVec (W := W) i) :=
  continuous_pi fun k ↦ continuous_mon (P := UnitSphere W) i k

theorem continuous_lineMap (i : ℕ) : Continuous (lineMap (W := W) i) :=
  (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := Exponents W i → ℂ)).continuous.comp
    (continuous_lineVec i)

theorem continuous_lineForm (i : ℕ) : Continuous (lineForm (W := W) i) :=
  Continuous.const_smul (g := fun s : UnitSphere W ↦ ∑ k, dualMonomial i k s •
      (.proj k : (Exponents W i → ℂ) →L[ℂ] ℂ))
    (continuous_finsetSum _ fun k _ ↦
      (continuous_dual (P := UnitSphere W) i k).smul continuous_const) (polyDim W i : ℂ)⁻¹

omit [Nontrivial W] in
theorem lineForm_lineVec (i : ℕ) (s t : UnitSphere W) :
    lineForm i s (lineVec i t) = ⟪(t : W), (s : W)⟫_ℂ ^ i := by
  have hD : (polyDim W i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (polyDim_pos i).ne'
  rw [lineForm_apply]
  have h := sum_antiMonomial i t s
  rw [show ∑ k, dualMonomial i k s * lineVec i t k = _ from
    (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _).trans h, inv_mul_cancel_left₀ hD]

omit [Nontrivial W] in
theorem lineForm_comp_lineMap (i : ℕ) (s t : UnitSphere W) :
    lineForm i s ∘L lineMap i t = ⟪(t : W), (s : W)⟫_ℂ ^ i • .id ℂ ℂ := by
  ext1
  change lineForm i s ((1 : ℂ) • lineVec i t) = ⟪(t : W), (s : W)⟫_ℂ ^ i * 1
  rw [one_smul, mul_one, lineForm_lineVec]

/-- The operator `v ↦ ⟨dᵢ(t), v⟩ mⱼ(s)`. -/
def lineOp (i j : ℕ) (s t : UnitSphere W) : (Exponents W i → ℂ) →L[ℂ] (Exponents W j → ℂ) :=
  lineMap j s ∘L lineForm i t

omit [Nontrivial W] in
theorem lineOp_comp (i j k : ℕ) (s t s' t' : UnitSphere W) :
    lineOp j k s t ∘L lineOp i j s' t' = ⟪(s' : W), (t : W)⟫_ℂ ^ j • lineOp i k s t' := by
  calc _ = lineMap k s ∘L (lineForm j t ∘L lineMap j s') ∘L lineForm i t' := rfl
    _ = _ := by
      rw [lineForm_comp_lineMap]
      ext1 v
      exact (lineMap k s).map_smul _ _

omit [Nontrivial W] in
theorem lineOp_comp_self (i j k : ℕ) (s : UnitSphere W) :
    lineOp j k s s ∘L lineOp i j s s = lineOp i k s s := by
  rw [lineOp_comp, inner_coe_self, one_pow, one_smul]

theorem continuous_lineOp (i j : ℕ) :
    Continuous fun p : UnitSphere W × UnitSphere W ↦ lineOp i j p.1 p.2 :=
  ((continuous_lineMap j).comp continuous_fst).clm_comp
    ((continuous_lineForm i).comp continuous_snd)

omit [Nontrivial W] in
theorem coordMonomial_of_eq_smul {s t : UnitSphere W} {c : ℂ} (h : (s : W) = c • (t : W)) {i : ℕ}
    (k : Exponents W i) : coordMonomial (stdOrthonormalBasis ℂ W) k.1 s =
      c ^ i * coordMonomial (stdOrthonormalBasis ℂ W) k.1 t := by
  simp only [coordMonomial, h, map_smul, PiLp.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.1 k.2).1]

omit [Nontrivial W] in
theorem lineVec_of_eq_smul {s t : UnitSphere W} {c : ℂ} (h : (s : W) = c • (t : W)) (i : ℕ) :
    lineVec i s = conj c ^ i • lineVec i t := by
  funext k
  change conj _ = conj c ^ i * conj _
  rw [coordMonomial_of_eq_smul h, map_mul, map_pow]

omit [Nontrivial W] in
theorem lineForm_of_eq_smul {s t : UnitSphere W} {c : ℂ} (h : (s : W) = c • (t : W)) (i : ℕ) :
    lineForm i s = c ^ i • lineForm i t := by
  ext1 v
  rw [_root_.smul_apply, lineForm_apply, lineForm_apply, smul_eq_mul, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dualMonomial, dualMonomial, coordMonomial_of_eq_smul h]
  ring

omit [Nontrivial W] in
theorem lineOp_of_eq_smul {s t : UnitSphere W} {c : ℂ} (h : (s : W) = c • (t : W)) (i j : ℕ) :
    lineOp i j s s = (conj c ^ j * c ^ i) • lineOp i j t t := by
  ext1 v
  change lineForm i s v • lineVec j s = (conj c ^ j * c ^ i) • lineForm i t v • lineVec j t
  rw [lineVec_of_eq_smul h, lineForm_of_eq_smul h, _root_.smul_apply, smul_smul, smul_smul,
    smul_eq_mul]
  congr 1
  ring

/-- The idempotent operators of the `i`-th line bundle. -/
def lineIdem (i : ℕ) : ProjSpace W → (Exponents W i → ℂ) →L[ℂ] (Exponents W i → ℂ) :=
  Quotient.lift (fun s ↦ lineOp i i s s) fun s t h ↦ by
    obtain ⟨c, hc, h1⟩ := lineProjection_eq_iff_smul.1 h
    have h2 : conj c * c = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
      simp
    change lineOp i i s s = lineOp i i t t
    rw [lineOp_of_eq_smul h1, ← mul_pow, h2, one_pow, one_smul]

omit [Nontrivial W] in
theorem lineIdem_mk (i : ℕ) (s : UnitSphere W) : lineIdem i (ProjSpace.mk s) = lineOp i i s s := rfl

theorem continuous_lineIdem (i : ℕ) : Continuous (lineIdem (W := W) i) :=
  ((continuous_lineOp i i).comp (continuous_id.prodMk continuous_id)).quotient_lift _

omit [Nontrivial W] in
theorem lineIdem_comp_self (i : ℕ) (y : ProjSpace W) :
    lineIdem i y ∘L lineIdem i y = lineIdem i y := by
  obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
  exact lineOp_comp_self i i i s

variable [DistribMulAction G W] [SMulCommClass G ℂ W] [IsIsometricSMul G W]

theorem lineMap_actionHom (i : ℕ) (g : G) (s : UnitSphere W) :
    ofOp (lineMap i s) ≫ actionHom (dualRep G (UnitSphere W) i) g = ofOp (lineMap i (g • s)) := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  funext k
  change (Matrix.of (repMat (UnitSphere W) i g⁻¹)).transpose.mulVec (c • lineVec i s) k =
    c * antiMonomial i k (g • s)
  have h := mon_inv_smul (P := UnitSphere W) i g⁻¹ k s
  rw [inv_inv] at h
  rw [show antiMonomial i k (g • s) = _ from h, Matrix.mulVec_smul]
  rfl

theorem actionHom_lineForm (i : ℕ) (g : G) (s : UnitSphere W) :
    actionHom (dualRep G (UnitSphere W) i) g ≫ ofOp (lineForm i (g • s)) = ofOp (lineForm i s) := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun (v : Exponents W i → ℂ) ↦ ?_)
  change lineForm i (g • s) ((Matrix.of (repMat (UnitSphere W) i g⁻¹)).transpose.mulVec v) =
    lineForm i s v
  rw [lineForm_apply, lineForm_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := dual_smul (P := UnitSphere W) i g⁻¹ j (g • s)
  rw [inv_smul_smul] at h
  rw [show dualMonomial i j s = _ from h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by
    change dualMonomial i k (g • s) * _ = _ * dualMonomial i k (g • s) * _
    ring

theorem actionHom_lineOp (i j : ℕ) (g : G) (s t : UnitSphere W) :
    actionHom (dualRep G (UnitSphere W) i) g ≫ ofOp (lineOp i j (g • s) (g • t)) =
      ofOp (lineOp i j s t) ≫ actionHom (dualRep G (UnitSphere W) j) g := by
  have h1 (s t : UnitSphere W) : ofOp (lineOp i j s t) = ofOp (lineForm i t) ≫ ofOp (lineMap j s) :=
    rfl
  rw [h1, h1]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (actionHom_lineForm i g t)).trans ?_)
  exact (congrArg (_ ≫ ·) (lineMap_actionHom j g s).symm).trans (Category.assoc _ _ _).symm

theorem actionHom_lineIdem (i : ℕ) (g : G) (y : ProjSpace W) :
    actionHom (dualRep G (UnitSphere W) i) g ≫ ofOp (lineIdem i (g • y)) =
      ofOp (lineIdem i y) ≫ actionHom (dualRep G (UnitSphere W) i) g := by
  obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
  exact actionHom_lineOp i i g s s

variable (G W) in
/-- A bundle with a presentation as the image of the idempotent operators `lineIdem i`. -/
structure LinePresentation (i : ℕ) where
  /-- The bundle. -/
  bundle : ContinuousBundle G (ProjSpace W)
  /-- The inclusion into the product bundle. -/
  incl : bundle ⟶ (trivial G (ProjSpace W)).obj (dualRep G (UnitSphere W) i)
  /-- The projection of the product bundle. -/
  proj : (trivial G (ProjSpace W)).obj (dualRep G (UnitSphere W) i) ⟶ bundle
  incl_proj : incl ≫ proj = 𝟙 _
  proj_incl : ∀ y, ambientFun (proj ≫ incl) y = ofOp (lineIdem i y)

instance (i : ℕ) : Nonempty (LinePresentation G W i) := by
  let T := (trivial G (ProjSpace W)).obj (dualRep G (UnitSphere W) i)
  let e : T ⟶ T := homOfAmbientFun (E := T) (F := T) (fun y ↦ ofOp (lineIdem i y))
    (actionHom_lineIdem i) (matrixContinuous_ofOp (continuous_lineIdem i))
  have he (y) : ambientFun e y = ofOp (lineIdem i y) :=
    ambientFun_homOfAmbientFun _ _ _ (fun x ↦ by rw [idemFun_trivial]; exact Category.id_comp _)
      (fun x ↦ by rw [idemFun_trivial]; exact Category.comp_id _) y
  have hee : e ≫ e = e := ambientFun_injective fun y ↦ by
    rw [ambientFun_comp_apply, he]
    exact congrArg ofOp (lineIdem_comp_self i y)
  obtain ⟨F, ι, π, h1, h2⟩ := IsIdempotentComplete.idempotents_split T e hee
  exact ⟨F, ι, π, h1, fun y ↦ (congrArg (ambientFun · y) h2).trans (he y)⟩

variable (G W) in
/-- The presentation of the `i`-th line bundle. -/
def linePresentation (i : ℕ) : LinePresentation G W i := Classical.arbitrary _

variable (G W) in
/-- **The `i`-th line bundle** over the space of the lines in `W`, the `i`-th power of the
conjugate of the tautological bundle. -/
def lineBundle (i : ℕ) : ContinuousBundle G (ProjSpace W) := (linePresentation G W i).bundle

variable (G) in
/-- The inclusion of the `i`-th line bundle into the product bundle. -/
def lineIncl (i : ℕ) (s : UnitSphere W) :
    (lineBundle G W i).ambient.V ⟶ FGModuleCat.of ℂ (Exponents W i → ℂ) :=
  ambientFun (linePresentation G W i).incl (ProjSpace.mk s)

variable (G) in
/-- The projection of the product bundle onto the `i`-th line bundle. -/
def lineProj (i : ℕ) (s : UnitSphere W) :
    FGModuleCat.of ℂ (Exponents W i → ℂ) ⟶ (lineBundle G W i).ambient.V :=
  ambientFun (linePresentation G W i).proj (ProjSpace.mk s)

theorem continuous_lineIncl (i : ℕ) : MatrixContinuous (lineIncl G (W := W) i) :=
  (matrixContinuous_ambientFun _).pull ProjSpace.continuous_mk

theorem continuous_lineProj (i : ℕ) : MatrixContinuous (lineProj G (W := W) i) :=
  (matrixContinuous_ambientFun _).pull ProjSpace.continuous_mk

theorem lineIncl_comp_lineProj (i : ℕ) (s : UnitSphere W) :
    lineIncl G i s ≫ lineProj G i s = idemFun (lineBundle G W i) (ProjSpace.mk s) :=
  (ambientFun_comp_apply _ _ _).symm.trans
    (congrArg (ambientFun · _) (linePresentation G W i).incl_proj)

theorem lineProj_comp_lineIncl (i : ℕ) (s : UnitSphere W) :
    lineProj G i s ≫ lineIncl G i s = ofOp (lineOp i i s s) :=
  (ambientFun_comp_apply _ _ _).symm.trans ((linePresentation G W i).proj_incl _)

theorem idem_comp_lineIncl (i : ℕ) (s : UnitSphere W) :
    idemFun (lineBundle G W i) (ProjSpace.mk s) ≫ lineIncl G i s = lineIncl G i s :=
  idemFun_comp_ambientFun _ _

theorem lineProj_comp_idem (i : ℕ) (s : UnitSphere W) :
    lineProj G i s ≫ idemFun (lineBundle G W i) (ProjSpace.mk s) = lineProj G i s :=
  ambientFun_comp_idemFun _ _

theorem lineIncl_comp_lineOp (i : ℕ) (s : UnitSphere W) :
    lineIncl G i s ≫ ofOp (lineOp i i s s) = lineIncl G i s := by
  rw [← lineProj_comp_lineIncl (G := G), ← Category.assoc, lineIncl_comp_lineProj,
    idem_comp_lineIncl]

theorem lineOp_comp_lineProj (i : ℕ) (s : UnitSphere W) :
    ofOp (lineOp i i s s) ≫ lineProj G i s = lineProj G i s := by
  rw [← lineProj_comp_lineIncl (G := G), Category.assoc, lineIncl_comp_lineProj,
    lineProj_comp_idem]

theorem actionHom_lineIncl (i : ℕ) (g : G) (s : UnitSphere W) :
    actionHom (lineBundle G W i).ambient g ≫ lineIncl G i (g • s) =
      lineIncl G i s ≫ actionHom (dualRep G (UnitSphere W) i) g :=
  ambientFun_naturality (linePresentation G W i).incl g (ProjSpace.mk s)

theorem actionHom_lineProj (i : ℕ) (g : G) (s : UnitSphere W) :
    actionHom (dualRep G (UnitSphere W) i) g ≫ lineProj G i (g • s) =
      lineProj G i s ≫ actionHom (lineBundle G W i).ambient g :=
  ambientFun_naturality (linePresentation G W i).proj g (ProjSpace.mk s)

end Lines

/-! ### The index sequences of the line bundles -/

section Index

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]

variable (G X) in
/-- The projection `X × S → S`. -/
def baseSnd (S : Type) [MulAction G S] : X × S →[G] S := ⟨Prod.snd, fun _ _ ↦ rfl⟩

theorem continuous_baseSnd {S : Type} [TopologicalSpace S] [MulAction G S] :
    Continuous (baseSnd G X S) := continuous_snd

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [Nontrivial W] [DistribMulAction G W] [SMulCommClass G ℂ W] [IsIsometricSMul G W]

theorem line_integrand (i m : ℕ) (s : UnitSphere W) :
    (ofOp (lineMap i s ∘L evalAt (UnitSphere W) ℂ m s) ≫ lineProj G i s) ≫
      lineIncl G i s ≫ ofOp (coeffAt (UnitSphere W) ℂ m s ∘L lineForm i s) =
        ofOp (coeffAt (UnitSphere W) ℂ m s ∘L evalAt (UnitSphere W) ℂ m s) := by
  rw [Category.assoc, ← Category.assoc (lineProj G i s), lineProj_comp_lineIncl, ofOp_comp,
    ofOp_comp]
  congr 1
  calc _ = coeffAt (UnitSphere W) ℂ m s ∘L (lineForm i s ∘L lineMap i s) ∘L
        (lineForm i s ∘L lineMap i s) ∘L evalAt (UnitSphere W) ℂ m s := rfl
    _ = _ := by
      rw [lineForm_comp_lineMap, inner_coe_self, one_pow, one_smul]
      rfl

theorem line_integral (i m : ℕ) : fibreIntegral (fun s : UnitSphere W ↦
    (ofOp (lineMap i s ∘L evalAt (UnitSphere W) ℂ m s) ≫ lineProj G i s) ≫
      lineIncl G i s ≫ ofOp (coeffAt (UnitSphere W) ℂ m s ∘L lineForm i s)) =
        𝟙 (FGModuleCat.of ℂ (Exponents W m → ℂ)) := by
  simp only [line_integrand]
  refine (fibreIntegral_linear (continuous_coeffAt_comp_evalAt (U := ℂ) m) ofOp).trans ?_
  rw [integral_coeffAt_comp_evalAt]
  rfl

variable (X) in
/-- The index presentation of the `i`-th line bundle by the functions of degree `m`. -/
def lineDatum (i m : ℕ) : IndexDatum (UnitSphere W)
    ((pull (baseSnd G X (ProjSpace W)) continuous_baseSnd).obj (lineBundle G W i))
    ((trivial G X).obj (scalarRep G (UnitSphere W) m)) where
  incl _ s := ofOp (lineMap i s ∘L evalAt (UnitSphere W) ℂ m s) ≫ lineProj G i s
  retr _ s := lineIncl G i s ≫ ofOp (coeffAt (UnitSphere W) ℂ m s ∘L lineForm i s)
  continuous_incl := MatrixContinuous.comp ((matrixContinuous_ofOp ((continuous_lineMap i).clm_comp
    (continuous_evalAt m))).pull continuous_snd) ((continuous_lineProj i).pull continuous_snd)
  continuous_retr := MatrixContinuous.comp ((continuous_lineIncl i).pull continuous_snd)
    ((matrixContinuous_ofOp ((continuous_coeffAt m).clm_comp (continuous_lineForm i))).pull
      continuous_snd)
  smul_incl g _ s := by
    have h := square_of_invariant (actionHom_scalarRep_evalAt m g s)
      (lineMap_actionHom i g s) (actionHom_lineProj i g s)
    exact h
  smul_retr g _ s := by
    have h := square_of_coinvariant (actionHom_lineIncl i g s)
      (actionHom_lineForm i g s) (coeffAt_actionHom_scalarRep m g s)
    exact h
  idem_incl _ _ := (congrArg (· ≫ _) (idemFun_trivial _ _)).trans (Category.id_comp _)
  incl_idem _ s := (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lineProj_comp_idem i s))
  idem_retr _ s := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (idem_comp_lineIncl i s))
  retr_idem _ _ := (congrArg (_ ≫ ·) (idemFun_trivial _ _)).trans (Category.comp_id _)
  integral_eq x := (line_integral i m).trans
    (idemFun_trivial (scalarRep G (UnitSphere W) m) x).symm

theorem line_kernel (i m : ℕ) (s t : UnitSphere W) :
    (lineIncl G i t ≫ ofOp (coeffAt (UnitSphere W) ℂ m t ∘L lineForm i t)) ≫
      ofOp (lineMap i s ∘L evalAt (UnitSphere W) ℂ m s) ≫ lineProj G i s =
        kernel m s t • (lineIncl G i t ≫ ofOp (lineOp i i s t) ≫ lineProj G i s) := by
  rw [← Linear.comp_smul, ← Linear.smul_comp, ← map_smul, Category.assoc,
    ← Category.assoc (ofOp _), ofOp_comp]
  congr 3
  calc _ = lineMap i s ∘L (evalAt (UnitSphere W) ℂ m s ∘L coeffAt (UnitSphere W) ℂ m t) ∘L
        lineForm i t := rfl
    _ = _ := by
      rw [evalAt_comp_coeffAt]
      ext1 v
      exact (lineMap i s).map_smul _ _

theorem line_diagonal (i : ℕ) {s t : UnitSphere W} (h : ProjSpace.mk s = ProjSpace.mk t) :
    ⟪(t : W), (s : W)⟫_ℂ ^ i • (lineIncl G i t ≫ ofOp (lineOp i i s t) ≫ lineProj G i s) =
      idemFun (lineBundle G W i) (ProjSpace.mk s) := by
  have h1 : lineOp i i s s = lineOp i i t t := by rw [← lineIdem_mk, ← lineIdem_mk, h]
  have h2 : lineIncl G i s = lineIncl G i t := by rw [lineIncl, lineIncl, h]
  rw [← Linear.comp_smul, ← Linear.smul_comp, ← map_smul, ← lineOp_comp i i i s s t t, ← h1,
    lineOp_comp_self, lineOp_comp_lineProj, ← h2, lineIncl_comp_lineProj]

/-- **The index of the line bundles.** The representations on the homogeneous polynomials of degree
`n - i` form an index sequence of the `i`-th line bundle. -/
theorem isIndex_line [CompactSpace X] (i : ℕ) : IsIndex (UnitSphere W)
    ((pull (baseSnd G X (ProjSpace W)) continuous_baseSnd).obj (lineBundle G W i))
    fun n ↦ (trivial G X).obj (scalarRep G (UnitSphere W) (n - i)) := by
  refine ⟨fun n ↦ lineDatum X i (n - i), ?_⟩
  let E := (pull (baseSnd G X (ProjSpace W)) continuous_baseSnd).obj (lineBundle G W i)
  let B (_ : X) (s t : UnitSphere W) : E.ambient.V ⟶ E.ambient.V :=
    lineIncl G i t ≫ ofOp (lineOp i i s t) ≫ lineProj G i s
  have hB : MatrixContinuous fun p : X × UnitSphere W × UnitSphere W ↦ B p.1 p.2.1 p.2.2 :=
    ((continuous_lineIncl i).pull (continuous_snd.comp continuous_snd)).comp
      (((matrixContinuous_ofOp (continuous_lineOp i i)).pull continuous_snd).comp
        ((continuous_lineProj i).pull (continuous_fst.comp continuous_snd)))
  have h1 := (kernelNull_line X (W := W) i).family
    (fun x s t ↦ LinearMap.toSpanSingleton ℂ _ (B x s t)) fun c ↦ hB.linear (c • LinearMap.id)
  have hc : Continuous fun p : X × UnitSphere W × UnitSphere W ↦
      ⟪(p.2.2 : W), (p.2.1 : W)⟫_ℂ ^ i :=
    ((continuous_coe.comp (continuous_snd.comp continuous_snd)).inner
      (continuous_coe.comp (continuous_fst.comp continuous_snd))).pow i
  have hA : MatrixContinuous fun p : X × UnitSphere W × UnitSphere W ↦
      ⟪(p.2.2 : W), (p.2.1 : W)⟫_ℂ ^ i • B p.1 p.2.1 p.2.2 := fun l ↦ by
    simp only [map_smul]
    exact hc.smul (hB l)
  have h2 := kernelNull_model (P := UnitSphere W) (E := E)
    (A := fun x (s t : UnitSphere W) ↦ ⟪(t : W), (s : W)⟫_ℂ ^ i • B x s t) hA
    fun x s t hst ↦ line_diagonal i (congrArg Prod.snd hst)
  refine (h1.add h2).congr fun n x s t ↦ ?_
  have h3 : (lineDatum (G := G) (W := W) X i (n - i)).kernelFun x s t =
      kernel (n - i) s t • B x s t := line_kernel i (n - i) s t
  rw [indexDefect, h3, LinearMap.toSpanSingleton_apply, smul_sub, smul_smul, ← add_sub_assoc,
    ← add_smul, sub_add_cancel]

end Index

end TopComb.EquivariantThom
