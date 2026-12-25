module

public import TopComb.ChernClasses.ThomClass
public import TopComb.StageLocalization.Formula

/-!
# Complex vector bundles over the stages of the Borel construction

Let `ν` be a complex vector bundle over `F`, and let the circle act trivially on `F`. Over
`S(ℂ^{N+1}) ×_{S¹} F` there is the bundle `ν ⊗ Lᵐ`, the orbit space of `S(ℂ^{N+1}) × ν` for the
action `g (z, v) = (g z, gᵐ v)`. Its embedding in a trivial bundle is `[z, v] ↦ (z̄_lᵐ v)_l`.

If the normal bundle of a tube of `F` in `Y` is the sum of complex vector bundles `ν_j` of the
weights `k_j`, then `⨁_j ν_j ⊗ L^{k_j}` is the bundle `S(ℂ^{N+1}) ×_{S¹} T` over
`S(ℂ^{N+1}) ×_{S¹} F`, where `T` is the total space of the tube. Its Thom class gives a class of the
tube, and the Euler class of this class is the top Chern class.

* `TopComb.StageLocalization.lineTwist`: the tensor product with a line bundle that is spanned by a
  nowhere zero function `X → ℂˡ`;
* `TopComb.StageLocalization.piSum`: direct sums of finite families of bundles;
* `TopComb.StageLocalization.stageTwist`: the bundle `ν ⊗ Lᵐ`;
* `TopComb.StageLocalization.WeightModel`: the splitting of the normal bundle of a tube by weights;
* `TopComb.StageLocalization.WeightModel.thom`,
  `TopComb.StageLocalization.WeightModel.euler_thom`: the class of the tube and its Euler class.
-/

@[expose] public section

noncomputable section

open Set Function MulAction CategoryTheory

open scoped InnerProductSpace ComplexConjugate

namespace TopComb.StageLocalization

open ComplexProjectionBundle

/-! ### Tensor products with line bundles -/

section LineTwist

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ι : Type} [Fintype ι]

/-- The vector `(a_l v)_l`, which corresponds to `v ⊗ a`. -/
def tensorVec (a : ι → ℂ) (v : V) : PiLp 2 fun _ : ι ↦ V := WithLp.toLp 2 fun l ↦ a l • v

/-- The sum `∑_l ā_l w_l`, the value of the adjoint of `v ↦ (a_l v)_l`. -/
def tensorAdj (a : ι → ℂ) (w : PiLp 2 fun _ : ι ↦ V) : V := ∑ l, conj (a l) • w l

/-- The square of the norm of `a`. -/
def sqNorm (a : ι → ℂ) : ℂ := ∑ l, conj (a l) * a l

theorem tensorAdj_smul (a : ι → ℂ) (c : ℂ) (w : PiLp 2 fun _ : ι ↦ V) :
    tensorAdj a (c • w) = c • tensorAdj a w := by
  rw [tensorAdj, tensorAdj, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ smul_comm _ _ _

theorem tensorAdj_tensorVec (a : ι → ℂ) (v : V) : tensorAdj a (tensorVec a v) = sqNorm a • v := by
  rw [sqNorm, Finset.sum_smul]
  exact Finset.sum_congr rfl fun l _ ↦ smul_smul _ _ _

theorem sqNorm_ne_zero {a : ι → ℂ} (ha : a ≠ 0) : sqNorm a ≠ 0 := by
  have h : sqNorm a = ((∑ l, ‖a l‖ ^ 2 : ℝ) : ℂ) := by
    rw [sqNorm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [h]
  refine Complex.ofReal_ne_zero.2 fun h₀ ↦ ha (funext fun l ↦ ?_)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).1 h₀ l (Finset.mem_univ l)))

theorem conj_sqNorm (a : ι → ℂ) : conj (sqNorm a) = sqNorm a := by
  rw [sqNorm, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

theorem inner_tensorVec (a : ι → ℂ) (v : V) (w : PiLp 2 fun _ : ι ↦ V) :
    ⟪tensorVec a v, w⟫_ℂ = ⟪v, tensorAdj a w⟫_ℂ := by
  rw [PiLp.inner_apply, tensorAdj, inner_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change ⟪a l • v, w l⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right]

/-- **The tensor product with a line bundle.** For a nowhere zero function `a : X → ℂˡ` the bundle
with the fibres `{(a_l(x) v)_l | v ∈ E_x}`, that is, `E ⊗ L` for the line bundle `L` spanned
by `a`. -/
def lineTwist [FiniteDimensional ℂ V] (E : ComplexProjectionBundle X V) (a : C(X, ι → ℂ))
    (ha : ∀ x, a x ≠ 0) : ComplexProjectionBundle X (PiLp 2 fun _ : ι ↦ V) where
  pr := ⟨fun x ↦ LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ (sqNorm (a x))⁻¹ • tensorVec (a x) (E.pr x (tensorAdj (a x) w))
      map_add' := fun w w' ↦ by
        have h : tensorAdj (a x) (w + w') = tensorAdj (a x) w + tensorAdj (a x) w' := by
          rw [tensorAdj, tensorAdj, tensorAdj, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ ↦ smul_add _ _ _
        rw [h, map_add, ← smul_add]
        congr 1
        ext l
        exact smul_add _ _ _
      map_smul' := fun c w ↦ by
        rw [tensorAdj_smul, map_smul, RingHom.id_apply, smul_comm c]
        congr 1
        ext l
        exact smul_comm _ _ _ }, by
    refine continuous_clm_apply.2 fun w ↦ ?_
    have hl (l : ι) : Continuous fun x ↦ a x l := (continuous_apply l).comp a.continuous
    have h₁ : Continuous fun x ↦ tensorAdj (a x) w := continuous_finsetSum _ fun l _ ↦
      (Complex.continuous_conj.comp (hl l)).smul continuous_const
    have h₂ : Continuous fun x ↦ sqNorm (a x) := continuous_finsetSum _ fun l _ ↦
      (Complex.continuous_conj.comp (hl l)).mul (hl l)
    exact (h₂.inv₀ fun x ↦ sqNorm_ne_zero (ha x)).smul ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun l ↦ (hl l).smul (E.pr.continuous.clm_apply h₁)))⟩
  idem x w := by
    change (sqNorm (a x))⁻¹ • tensorVec (a x) (E.pr x (tensorAdj (a x) ((sqNorm (a x))⁻¹ •
      tensorVec (a x) (E.pr x (tensorAdj (a x) w))))) = _
    have h : tensorAdj (a x) ((sqNorm (a x))⁻¹ • tensorVec (a x) (E.pr x (tensorAdj (a x) w))) =
        E.pr x (tensorAdj (a x) w) := by
      rw [tensorAdj_smul, tensorAdj_tensorVec, inv_smul_smul₀ (sqNorm_ne_zero (ha x))]
    rw [h, E.idem]
    rfl
  symm x w w' := by
    change ⟪(sqNorm (a x))⁻¹ • tensorVec (a x) (E.pr x (tensorAdj (a x) w)), w'⟫_ℂ =
      ⟪w, (sqNorm (a x))⁻¹ • tensorVec (a x) (E.pr x (tensorAdj (a x) w'))⟫_ℂ
    rw [inner_smul_left, inner_smul_right, inner_tensorVec, E.symm, ← inner_conj_symm w,
      inner_tensorVec, inner_conj_symm, map_inv₀, conj_sqNorm]

/-- The fibres of `E ⊗ L`. -/
theorem mem_fiber_lineTwist [FiniteDimensional ℂ V] {E : ComplexProjectionBundle X V}
    {a : C(X, ι → ℂ)} {ha : ∀ x, a x ≠ 0} {x : X} {w : PiLp 2 fun _ : ι ↦ V} :
    w ∈ (lineTwist E a ha).fiber x ↔ ∃ v ∈ E.fiber x, tensorVec (a x) v = w := by
  have hs (c : ℂ) (v : V) : c • tensorVec (a x) v = tensorVec (a x) (c • v) := by
    ext l
    exact smul_comm _ _ _
  constructor
  · rintro ⟨w', rfl⟩
    exact ⟨_, (E.fiber x).smul_mem (sqNorm (a x))⁻¹ (E.pr_mem x (tensorAdj (a x) w')),
      (hs _ _).symm⟩
  · rintro ⟨v, hv, rfl⟩
    refine (mem_fiber _).2 ?_
    change (sqNorm (a x))⁻¹ • tensorVec (a x) (E.pr x (tensorAdj (a x) (tensorVec (a x) v))) = _
    rw [tensorAdj_tensorVec, map_smul, E.mem_fiber.1 hv, hs, inv_smul_smul₀ (sqNorm_ne_zero (ha x))]

end LineTwist

/-! ### Sums of finite families -/

section PiSum

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {ι : Type} [Fintype ι]

/-- **The direct sum of a finite family** of bundles in `V`, as a bundle in `V^ι`. -/
def piSum (E : ι → ComplexProjectionBundle X V) :
    ComplexProjectionBundle X (PiLp 2 fun _ : ι ↦ V) where
  pr := ⟨fun x ↦ LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun j ↦ (E j).pr x (w j)
      map_add' := fun w w' ↦ by ext j; exact map_add _ _ _
      map_smul' := fun c w ↦ by ext j; exact map_smul _ _ _ },
    continuous_clm_apply.2 fun w ↦ (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ (E j).pr.continuous.clm_apply continuous_const)⟩
  idem x w := by
    ext j
    exact (E j).idem x (w j)
  symm x w w' := by
    refine (PiLp.inner_apply _ _).trans (Eq.trans ?_ (PiLp.inner_apply _ _).symm)
    exact Finset.sum_congr rfl fun j _ ↦ (E j).symm x (w j) (w' j)

/-- The fibres of the direct sum. -/
theorem mem_fiber_piSum {E : ι → ComplexProjectionBundle X V} {x : X}
    {w : PiLp 2 fun _ : ι ↦ V} : w ∈ (piSum E).fiber x ↔ ∀ j, w j ∈ (E j).fiber x := by
  rw [mem_fiber]
  exact ⟨fun h j ↦ (E j).mem_fiber.2 (congrFun (congrArg WithLp.ofLp h) j),
    fun h ↦ WithLp.ofLp_injective 2 (funext fun j ↦ (E j).mem_fiber.1 (h j))⟩

/-- The rank of a direct sum is the sum of the ranks. -/
theorem hasRank_piSum {E : ι → ComplexProjectionBundle X V} {r : ι → ℕ}
    (hr : ∀ j, (E j).HasRank (r j)) : (piSum E).HasRank (∑ j, r j) := fun x ↦ by
  let e : (piSum E).fiber x ≃ₗ[ℂ] ∀ j, (E j).fiber x :=
    { toFun := fun w j ↦ ⟨w.1 j, mem_fiber_piSum.1 w.2 j⟩
      invFun := fun w ↦ ⟨WithLp.toLp 2 fun j ↦ (w j).1, mem_fiber_piSum.2 fun j ↦ (w j).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun j _ ↦ hr j x

end PiSum

/-! ### The bundle `ν ⊗ Lᵐ` over a stage -/

section Stage

variable {F V : Type} [TopologicalSpace F] [MulAction Circle F]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The function `(z, x) ↦ (z̄_lᵐ)_l` on `S(ℂ^{N+1}) × F`, which spans the line bundle `Lᵐ`. -/
def powerCoord (N m : ℕ) (F : Type) [TopologicalSpace F] :
    C(ScalarSphere N × F, Fin (N + 1) → ℂ) :=
  ⟨fun z l ↦ conj (z.1.vec l) ^ m, continuous_pi fun l ↦ (Complex.continuous_conj.comp
    ((EuclideanSpace.proj (𝕜 := ℂ) l).continuous.comp
      (ScalarSphere.continuous_vec.comp continuous_fst))).pow m⟩

omit [MulAction Circle F] in
theorem powerCoord_ne_zero (N m : ℕ) (z : ScalarSphere N × F) : powerCoord N m F z ≠ 0 := by
  have h : z.1.vec ≠ 0 := fun h ↦ by
    have := z.1.norm_vec
    rw [h, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨l, hl⟩ : ∃ l, z.1.vec l ≠ 0 := by
    by_contra! H
    exact h (WithLp.ofLp_injective 2 (funext H))
  exact fun h ↦ pow_ne_zero m ((map_ne_zero (starRingEnd ℂ)).2 hl) (congrFun h l)

omit [MulAction Circle F] [FiniteDimensional ℂ V] in
/-- Along the orbits the function `(z̄_lᵐ)_l` is multiplied by `g⁻ᵐ`. -/
theorem tensorVec_powerCoord_smul (N m : ℕ) (g : Circle) (z : ScalarSphere N) (x x' : F) (v : V) :
    tensorVec (powerCoord N m F (g • z, x)) (((g ^ m : Circle) : ℂ) • v) =
      tensorVec (powerCoord N m F (z, x')) v := by
  ext l
  change conj ((g : ℂ) * z.vec l) ^ m • ((g ^ m : Circle) : ℂ) • v = conj (z.vec l) ^ m • v
  rw [smul_smul, map_mul, mul_pow, Circle.coe_pow, mul_right_comm, ← mul_pow, Complex.conj_mul',
    Circle.norm_coe, Complex.ofReal_one, one_pow, one_pow, one_mul]

variable (hF : ∀ (g : Circle) (x : F), g • x = x)

include hF in
theorem fiber_lineTwist_powerCoord (ν : ComplexProjectionBundle F V) (N m : ℕ)
    (z z' : ScalarSphere N × F) (h : (stageMk z : Stage (ScalarSphere N) F) = stageMk z') :
    (lineTwist (ν.pullback (.snd : C(ScalarSphere N × F, F))) (powerCoord N m F)
      (powerCoord_ne_zero N m)).fiber z =
    (lineTwist (ν.pullback (.snd : C(ScalarSphere N × F, F))) (powerCoord N m F)
      (powerCoord_ne_zero N m)).fiber z' := by
  obtain ⟨g, rfl⟩ := Quotient.exact h
  obtain ⟨z, x⟩ := z'
  have hx : (g • ((z, x) : ScalarSphere N × F)) = (g • z, x) := Prod.ext rfl (hF g x)
  change (lineTwist _ _ _).fiber (g • (z, x)) = _
  rw [hx]
  have hg : ((g ^ m : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  ext w
  rw [mem_fiber_lineTwist, mem_fiber_lineTwist]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨((g ^ m : Circle) : ℂ)⁻¹ • v, (ν.fiber x).smul_mem _ hv, ?_⟩
    rw [← tensorVec_powerCoord_smul N m g z x x, smul_inv_smul₀ hg]
  · rintro ⟨v, hv, rfl⟩
    exact ⟨((g ^ m : Circle) : ℂ) • v, (ν.fiber x).smul_mem _ hv,
      tensorVec_powerCoord_smul N m g z x x v⟩

/-- The orbit map `S × X → S ×_{S¹} X`. -/
def stageQuot (S X : Type) [TopologicalSpace S] [MulAction Circle S] [TopologicalSpace X]
    [MulAction Circle X] : C(S × X, Stage S X) := ⟨stageMk, continuous_quotient_mk'⟩

/-- **The bundle** `ν ⊗ Lᵐ` over `S(ℂ^{N+1}) ×_{S¹} F`, for a complex vector bundle `ν` over `F` and
the trivial action on `F`. Its fibre over `[z, x]` is `{(z̄_lᵐ v)_l | v ∈ ν_x}`. -/
def stageTwist (ν : ComplexProjectionBundle F V) (m N : ℕ) :
    ComplexProjectionBundle (Stage (ScalarSphere N) F) (PiLp 2 fun _ : Fin (N + 1) ↦ V) :=
  (lineTwist (ν.pullback (.snd : C(ScalarSphere N × F, F))) (powerCoord N m F)
    (powerCoord_ne_zero N m)).descend (q := stageQuot (ScalarSphere N) F)
      isQuotientMap_quotient_mk' (fiber_lineTwist_powerCoord hF ν N m)

/-- The fibres of `ν ⊗ Lᵐ`. -/
theorem mem_fiber_stageTwist {ν : ComplexProjectionBundle F V} {m N : ℕ}
    {z : ScalarSphere N × F} {w : PiLp 2 fun _ : Fin (N + 1) ↦ V} :
    w ∈ (stageTwist hF ν m N).fiber (stageMk z) ↔
      ∃ v ∈ ν.fiber z.2, tensorVec (powerCoord N m F z) v = w := by
  have h := fiber_descend (lineTwist (ν.pullback (.snd : C(ScalarSphere N × F, F)))
    (powerCoord N m F) (powerCoord_ne_zero N m)) (q := stageQuot (ScalarSphere N) F)
      isQuotientMap_quotient_mk' (fiber_lineTwist_powerCoord hF ν N m) z
  exact (iff_of_eq (congrArg (w ∈ ·) h)).trans mem_fiber_lineTwist

omit [FiniteDimensional ℂ V] in
/-- The vector `v` is determined by `(a_l v)_l` if `a ≠ 0`. -/
theorem tensorVec_injective {ι : Type} [Fintype ι] {a : ι → ℂ} (ha : a ≠ 0) :
    Injective (tensorVec (V := V) a) := fun v v' h ↦ by
  have h' := congrArg (tensorAdj a) h
  rw [tensorAdj_tensorVec, tensorAdj_tensorVec] at h'
  exact smul_right_injective V (sqNorm_ne_zero ha) h'

/-- The rank of `ν ⊗ Lᵐ` is the rank of `ν`. -/
theorem hasRank_stageTwist {ν : ComplexProjectionBundle F V} {r : ℕ} (hr : ν.HasRank r)
    (m N : ℕ) : (stageTwist hF ν m N).HasRank r := by
  intro w
  induction w using Quotient.inductionOn with | _ z
  let a := powerCoord N m F z
  let f : ν.fiber z.2 →ₗ[ℂ] (stageTwist hF ν m N).fiber (stageMk z) :=
    { toFun := fun v ↦ ⟨tensorVec a v, (mem_fiber_stageTwist hF).2 ⟨v, v.2, rfl⟩⟩
      map_add' := fun v v' ↦ Subtype.ext (by ext l; exact smul_add _ _ _)
      map_smul' := fun c v ↦ Subtype.ext (by ext l; exact smul_comm _ _ _) }
  have hf : Bijective f := by
    refine ⟨fun v v' h ↦ Subtype.ext (tensorVec_injective (powerCoord_ne_zero N m z)
      (congrArg Subtype.val h)), fun w ↦ ?_⟩
    obtain ⟨v, hv, h⟩ := (mem_fiber_stageTwist hF).1 w.2
    exact ⟨⟨v, hv⟩, Subtype.ext h⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.symm.trans (hr z.2)

/-- **The bundle** `⨁_j ν_j ⊗ L^{k_j}` over `S(ℂ^{N+1}) ×_{S¹} F`. -/
abbrev stageBundle {ι : Type} [Fintype ι] (ν : ι → ComplexProjectionBundle F V) (k : ι → ℕ)
    (N : ℕ) : ComplexProjectionBundle (Stage (ScalarSphere N) F)
      (PiLp 2 fun _ : ι ↦ PiLp 2 fun _ : Fin (N + 1) ↦ V) :=
  piSum fun j ↦ stageTwist hF (ν j) (k j) N

end Stage

/-! ### Tubes whose normal bundle splits by weights -/

/-- **The splitting of a tube by weights.** Let `τ` be an equivariant tube of `F` in `Y`, where the
circle acts trivially on `F`. The structure consists of maps `T_j` of the total space to complex
vector bundles `ν_j` over `F` with `T_j(g p) = g^{k_j} T_j(p)`, such that `(T_j)_j` is a bijection
of the total space onto the direct sum of the `ν_j`. -/
structure WeightModel {Y F V ι : Type} [TopologicalSpace Y] [MulAction Circle Y]
    [TopologicalSpace F] [MulAction Circle F] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (τ : EquivariantTube Y F) (k : ι → ℕ) (ν : ι → ComplexProjectionBundle F V) where
  /-- The map to the part of the weight `k_j`. -/
  map : ι → C(τ.Total, V)
  map_mem : ∀ j p, map j p ∈ (ν j).fiber (τ.proj p)
  map_smul : ∀ j (g : Circle) p, map j (g • p) = ((g ^ k j : Circle) : ℂ) • map j p
  map_zero : ∀ j x, map j (τ.zero x) = 0
  existsUnique : ∀ x (w : ι → V), (∀ j, w j ∈ (ν j).fiber x) →
    ∃! p, τ.proj p = x ∧ ∀ j, map j p = w j

namespace WeightModel

variable {Y F V ι : Type} [TopologicalSpace Y] [MulAction Circle Y] [TopologicalSpace F]
  [MulAction Circle F] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [Fintype ι] {τ : EquivariantTube Y F} {k : ι → ℕ} {ν : ι → ComplexProjectionBundle F V}
  (T : WeightModel τ k ν) (hF : ∀ (g : Circle) (x : F), g • x = x) (N : ℕ)

omit [FiniteDimensional ℂ V] [Fintype ι] in
/-- The common zeros of the maps `T_j` are the points of `F`. -/
theorem mem_support_of_map_eq_zero {p : τ.Total} (h : ∀ j, T.map j p = 0) : p ∈ τ.support :=
  ⟨τ.proj p, (T.existsUnique (τ.proj p) (fun _ ↦ 0) fun j ↦ ((ν j).fiber _).zero_mem).unique
    ⟨τ.proj_zero _, fun j ↦ T.map_zero j _⟩ ⟨rfl, h⟩⟩

/-- **The total space of the tube over a stage is the bundle** `⨁_j ν_j ⊗ L^{k_j}`: the map
`[z, p] ↦ ((z̄_l^{k_j} T_j(p))_l)_j`. -/
def toBundle : C(Stage (ScalarSphere N) τ.Total, (stageBundle hF ν k N).Tot) where
  toFun := Quotient.lift (fun z : ScalarSphere N × τ.Total ↦ Tot.of (stageMk (z.1, τ.proj z.2))
      (WithLp.toLp 2 fun j ↦ tensorVec (powerCoord N (k j) F (z.1, τ.proj z.2)) (T.map j z.2))
      (mem_fiber_piSum.2 fun j ↦ (mem_fiber_stageTwist hF).2 ⟨_, T.map_mem j z.2, rfl⟩)) (by
    rintro _ ⟨z, p⟩ ⟨g, rfl⟩
    refine Tot.ext (Quotient.sound ⟨g, Prod.ext rfl (τ.proj_smul g p).symm⟩) ?_
    ext j : 1
    exact (congrArg (tensorVec _) (T.map_smul j g p)).trans
      (tensorVec_powerCoord_smul N (k j) g z _ _ _))
  continuous_toFun := by
    refine Continuous.quotient_lift (Tot.continuous_iff.2 ⟨?_, ?_⟩) _
    · exact continuous_quotient_mk'.comp
        (continuous_fst.prodMk (τ.proj.continuous.comp continuous_snd))
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦ ?_))
      exact ((continuous_apply l).comp ((powerCoord N (k j) F).continuous.comp
        (continuous_fst.prodMk (τ.proj.continuous.comp continuous_snd)))).smul
          ((T.map j).continuous.comp continuous_snd)

/-- **The map to the bundle is bijective.** -/
theorem bijective_toBundle : Bijective (T.toBundle hF N) := by
  constructor
  · intro w w' h
    induction w using Quotient.inductionOn with | _ z
    induction w' using Quotient.inductionOn with | _ z'
    obtain ⟨g, hg⟩ := Quotient.exact (congrArg Tot.pt h)
    have h₁ : g • z'.1 = z.1 := congrArg Prod.fst hg
    have h₂ : g • τ.proj z'.2 = τ.proj z.2 := congrArg Prod.snd hg
    refine Quotient.sound ⟨g, Prod.ext h₁ ?_⟩
    refine (T.existsUnique (τ.proj z.2) (fun j ↦ T.map j z.2) fun j ↦ T.map_mem j _).unique
      ⟨(τ.proj_smul g _).trans h₂, fun j ↦ ?_⟩ ⟨rfl, fun _ ↦ rfl⟩
    refine tensorVec_injective (powerCoord_ne_zero N (k j) (z.1, τ.proj z.2)) ?_
    have h₃ := congrFun (congrArg WithLp.ofLp (congrArg Tot.vec h)) j
    refine Eq.trans ?_ h₃.symm
    refine (congrArg (tensorVec _) (T.map_smul j g z'.2)).trans ?_
    rw [← h₁]
    exact tensorVec_powerCoord_smul N (k j) g z'.1 _ _ _
  · intro w
    obtain ⟨z, hz⟩ := Quotient.exists_rep w.pt
    have hw (j : ι) : ∃ v ∈ (ν j).fiber z.2, tensorVec (powerCoord N (k j) F z) v = w.vec j := by
      refine (mem_fiber_stageTwist hF).1 ?_
      have h := mem_fiber_piSum.1 w.vec_mem j
      rwa [← hz] at h
    choose v hv hvw using hw
    obtain ⟨p, ⟨hp, hpv⟩, -⟩ := T.existsUnique z.2 v hv
    refine ⟨stageMk (z.1, p), Tot.ext (Eq.trans ?_ hz) ?_⟩
    · exact congrArg (fun x ↦ stageMk (z.1, x)) hp
    · ext j : 1
      refine Eq.trans ?_ (hvw j)
      exact congrArg₂ (fun x v ↦ tensorVec (powerCoord N (k j) F (z.1, x)) v) hp (hpv j)

variable [ContinuousConstSMul Circle Y]

/-- The base point of the image of a vector. -/
theorem pt_toBundle (w : Stage (ScalarSphere N) τ.Total) :
    (T.toBundle hF N w).pt = (τ.stage (ScalarSphere N)).proj w :=
  Quotient.inductionOn w fun _ ↦ rfl

/-- The map to the bundle preserves the zero sections. -/
theorem toBundle_zero (w : Stage (ScalarSphere N) F) :
    T.toBundle hF N ((τ.stage (ScalarSphere N)).zero w) = (stageBundle hF ν k N).zeroSection w := by
  induction w using Quotient.inductionOn with | _ z
  refine Tot.ext (congrArg (fun x ↦ stageMk (z.1, x)) (τ.proj_zero z.2)) ?_
  ext j l
  exact (congrArg (_ • ·) (T.map_zero j z.2)).trans (smul_zero _)

/-- Only the zero section is mapped to the zero section. -/
theorem mem_support_of_toBundle (w : Stage (ScalarSphere N) τ.Total)
    (h : T.toBundle hF N w ∈ {z : (stageBundle hF ν k N).Tot | z.vec = 0}) :
    w ∈ (τ.stage (ScalarSphere N)).support := by
  induction w using Quotient.inductionOn with | _ z
  refine τ.stageMk_mem_support.2 (T.mem_support_of_map_eq_zero fun j ↦ ?_)
  refine tensorVec_injective (powerCoord_ne_zero N (k j) (z.1, τ.proj z.2)) ?_
  refine (congrFun (congrArg WithLp.ofLp h) j).trans ?_
  ext l
  exact (smul_zero _).symm

variable {r : ℕ} (hr : (stageBundle hF ν k N).HasRank r) (K : Type) [CommRing K]

/-- **The class of the tube** over the stage `S(ℂ^{N+1}) ×_{S¹} F` given by the splitting by
weights: the pullback of the Thom class of the complex vector bundle `⨁_j ν_j ⊗ L^{k_j}`. -/
def thom : (τ.stage (ScalarSphere N)).ThomGroup K (2 * r) :=
  supportPull (B := {z : (stageBundle hF ν k N).Tot | z.vec = 0}) (T.toBundle hF N)
    (T.mem_support_of_toBundle hF N) (2 * r) (hr.thomClass K)

/-- **The Euler class of the class of the tube** is the top Chern class of the bundle
`⨁_j ν_j ⊗ L^{k_j}`. -/
theorem euler_thom : Tube.euler (T.thom hF N hr K) = hr.chernClass K r := by
  let t : CohomologyGroup K (TopCat.of (stageBundle hF ν k N).Tot) (2 * r) :=
    forget {z : (stageBundle hF ν k N).Tot | z.vec = 0} (2 * r) (hr.thomClass K)
  let s : C(Stage (ScalarSphere N) F, Stage (ScalarSphere N) τ.Total) :=
    (τ.stage (ScalarSphere N)).zero
  have e₁ : forget _ (2 * r) (T.thom hF N hr K) = pull (T.toBundle hF N) (2 * r) t :=
    forget_supportPull _ _ _ _
  have e₂ : (T.toBundle hF N).comp s = (stageBundle hF ν k N).zeroSection :=
    ContinuousMap.ext (T.toBundle_zero hF N)
  refine (congrArg (pull s (2 * r)) e₁).trans ((pull_comp _ _ _ _).symm.trans ?_)
  rw [e₂]
  exact hr.zeroSection_thomClass K

end WeightModel

end TopComb.StageLocalization
