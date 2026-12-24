module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Real.Sqrt
public import TopComb.EquivariantHomotopy.HomotopyRep.GHomotopyEquivalence
public import TopComb.EquivariantHomotopy.LinearDimensions

/-!
# Joins of unit spheres

For orthogonal representations `V` and `W` there is an equivariant homeomorphism
`S(V) * S(W) ≃ S(V ⊕ W)` (tom Dieck, *Transformation Groups*, II §10, p. 169), including the zero
representations with empty unit spheres. Consequently the join of a homotopy `(m - 1)`-sphere and
a homotopy `(n - 1)`-sphere is a homotopy `(m + n - 1)`-sphere, and dimension functions add.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Metric
open scoped unitInterval

namespace TopComb

section Pairs

variable (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Pairs of vectors with `‖v‖² + ‖w‖² = 1`. -/
abbrev UnitPair := {z : V × W // ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1}

namespace UnitPair

variable {V W}

theorem norm_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} (hv : ‖v‖ ≠ 0) :
    ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv]

/-- The weight `‖v‖²` of the first vector. -/
def weight (z : UnitPair V W) : I :=
  ⟨‖z.1.1‖ ^ 2, sq_nonneg _, by have := z.2; nlinarith [sq_nonneg ‖z.1.2‖]⟩

omit [NormedSpace ℝ V] [NormedSpace ℝ W] in
theorem norm_fst {z : UnitPair V W} (h : 0 < z.weight) : ‖z.1.1‖ ≠ 0 := fun h0 => by
  have h1 : (0 : ℝ) < ‖z.1.1‖ ^ 2 := h
  simp [h0] at h1

omit [NormedSpace ℝ V] [NormedSpace ℝ W] in
theorem norm_snd {z : UnitPair V W} (h : z.weight < 1) : ‖z.1.2‖ ≠ 0 := fun h0 => by
  have h1 : ‖z.1.1‖ ^ 2 < (1 : ℝ) := h
  have h2 := z.2
  rw [h0] at h2
  simp at h1 h2
  rcases h2 with h2 | h2 <;> simp [h2] at h1
  linarith [norm_nonneg z.1.1]

/-- The join coordinates of a pair of vectors. -/
def toJoin : C(UnitPair V W, PairJoin (sphere (0 : V) 1) (sphere (0 : W) 1)) where
  toFun z := ⟨z.weight, fun h => ⟨_, norm_unit (norm_fst h)⟩, fun h => ⟨_, norm_unit (norm_snd h)⟩⟩
  continuous_toFun := by
    have h1 : Continuous fun z : UnitPair V W => z.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have h2 : Continuous fun z : UnitPair V W => z.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hw : Continuous fun z : UnitPair V W => z.weight :=
      (h1.norm.pow 2).subtype_mk _
    refine PairJoin.continuous_of hw ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact ((h1.comp continuous_subtype_val).norm.inv₀ fun z => norm_fst z.2).smul
        (h1.comp continuous_subtype_val)
    · refine Continuous.subtype_mk ?_ _
      exact ((h2.comp continuous_subtype_val).norm.inv₀ fun z => norm_snd z.2).smul
        (h2.comp continuous_subtype_val)

theorem toJoin_injective : Function.Injective (toJoin : UnitPair V W → _) := by
  intro z z' h
  have key : ∀ q q' : PairJoin (sphere (0 : V) 1) (sphere (0 : W) 1), q = q' → q.wt = q'.wt ∧
      (∀ h h', q.fst h = q'.fst h') ∧ ∀ h h', q.snd h = q'.snd h' := by
    rintro q _ rfl
    exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨h1, h2, h3⟩ := key _ _ h
  replace h1 : ‖z.1.1‖ ^ 2 = ‖z'.1.1‖ ^ 2 := congrArg Subtype.val h1
  have n1 : ‖z.1.1‖ = ‖z'.1.1‖ := by
    rwa [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h1
  have n2 : ‖z.1.2‖ = ‖z'.1.2‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    linarith [z.2, z'.2]
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · by_cases h0 : ‖z.1.1‖ = 0
    · rw [norm_eq_zero.mp h0, norm_eq_zero.mp (n1.symm.trans h0)]
    · have hz : 0 < z.weight := show (0 : ℝ) < ‖z.1.1‖ ^ 2 by positivity
      have hz' : 0 < z'.weight := show (0 : ℝ) < ‖z'.1.1‖ ^ 2 by rw [← n1]; positivity
      have he : ‖z.1.1‖⁻¹ • z.1.1 = ‖z'.1.1‖⁻¹ • z'.1.1 := congrArg Subtype.val (h2 hz hz')
      rw [← n1] at he
      exact smul_right_injective V (inv_ne_zero h0) he
  · by_cases h0 : ‖z.1.2‖ = 0
    · rw [norm_eq_zero.mp h0, norm_eq_zero.mp (n2.symm.trans h0)]
    · have hp : 0 < ‖z.1.2‖ ^ 2 := by positivity
      have hz : z.weight < 1 := show ‖z.1.1‖ ^ 2 < (1 : ℝ) by linarith [z.2]
      have hz' : z'.weight < 1 := show ‖z'.1.1‖ ^ 2 < (1 : ℝ) by rw [← n1]; linarith [z.2]
      have he : ‖z.1.2‖⁻¹ • z.1.2 = ‖z'.1.2‖⁻¹ • z'.1.2 := congrArg Subtype.val (h3 hz hz')
      rw [← n2] at he
      exact smul_right_injective W (inv_ne_zero h0) he

theorem exists_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Prop} {r : ℝ}
    (hr : 0 ≤ r) (h : 0 < r → P) (x : P → sphere (0 : E) 1) :
    ∃ v : E, ‖v‖ ^ 2 = r ∧ ∀ p : P, 0 < r → ‖v‖⁻¹ • v = x p := by
  by_cases h0 : 0 < r
  · have hx : ‖(x (h h0) : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (x (h h0)).2
    have hn : ‖√r • (x (h h0) : E)‖ = √r := by
      rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine ⟨√r • (x (h h0) : E), by rw [hn, Real.sq_sqrt hr], fun p _ => ?_⟩
    rw [hn, smul_smul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr h0), one_smul]
  · exact ⟨0, by simpa using le_antisymm hr (not_lt.mp h0), fun _ h => (h0 h).elim⟩

theorem toJoin_surjective : Function.Surjective (toJoin : UnitPair V W → _) := by
  intro p
  obtain ⟨v, hv, hv'⟩ := exists_vector p.wt.2.1 (fun h => h) p.fst
  obtain ⟨w, hw, hw'⟩ := exists_vector (sub_nonneg.mpr p.wt.2.2)
    (fun h => show (p.wt : ℝ) < 1 from sub_pos.mp h) p.snd
  refine ⟨⟨(v, w), by simp only [hv, hw]; ring⟩, PairJoin.ext (Subtype.ext hv)
    (fun _ h => Subtype.ext (hv' h h)) fun _ h => Subtype.ext (hw' h (sub_pos.mpr h))⟩

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

instance : CompactSpace (UnitPair V W) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have : ProperSpace W := FiniteDimensional.proper ℝ W
  refine isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (by fun_prop) continuous_const) ?_)
  refine (Metric.isBounded_closedBall (x := (0 : V × W)) (r := 1)).subset fun z hz => ?_
  have hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1 := hz
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  constructor
  · nlinarith [norm_nonneg z.1, sq_nonneg ‖z.2‖]
  · nlinarith [norm_nonneg z.2, sq_nonneg ‖z.1‖]

variable (V W) in
/-- The join of the unit spheres of two finite-dimensional spaces. -/
def homeomorph : UnitPair V W ≃ₜ PairJoin (sphere (0 : V) 1) (sphere (0 : W) 1) :=
  toJoin.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨toJoin_injective, toJoin_surjective⟩)

end UnitPair

end Pairs

/-! ### Spheres of orthogonal representations -/

/-- The unit sphere of an orthogonal representation. -/
def RepSphere {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (_ : G →* (V ≃ₗᵢ[ℝ] V)) : Type _ := sphere (0 : V) 1

namespace RepSphere

variable {G V W : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (τ : G →* (W ≃ₗᵢ[ℝ] W))

instance : TopologicalSpace (RepSphere ρ) := inferInstanceAs (TopologicalSpace (sphere (0 : V) 1))

instance : MulAction G (RepSphere ρ) where
  smul g x := ⟨ρ g x.1, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.2⟩
  one_smul x := Subtype.ext (by change ρ 1 x.1 = x.1; rw [map_one]; rfl)
  mul_smul g g' x := Subtype.ext (by change ρ (g * g') x.1 = ρ g (ρ g' x.1); rw [map_mul]; rfl)

theorem coe_smul (g : G) (x : RepSphere ρ) : (g • x).1 = ρ g x.1 := rfl

instance continuousSMul [TopologicalSpace G] [hc : Fact (Continuous fun p : G × V => ρ p.1 p.2)] :
    ContinuousSMul G (RepSphere ρ) :=
  ⟨(hc.out.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

theorem mem_of_isometry (e : V ≃ₗᵢ[ℝ] W) (x : sphere (0 : V) 1) :
    e x.1 ∈ sphere (0 : W) 1 := by
  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  exact mem_sphere_zero_iff_norm.mp x.2

/-- An equivariant linear isometry identifies the unit spheres. -/
def congr (e : V ≃ₗᵢ[ℝ] W) : RepSphere ρ ≃ₜ RepSphere τ where
  toFun x := ⟨e x.1, mem_of_isometry e x⟩
  invFun x := ⟨e.symm x.1, mem_of_isometry e.symm x⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv x := Subtype.ext (e.apply_symm_apply x.1)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem congr_smul (e : V ≃ₗᵢ[ℝ] W) (he : ∀ g v, e (ρ g v) = τ g (e v)) (g : G)
    (x : RepSphere ρ) : congr ρ τ e (g • x) = g • congr ρ τ e x := Subtype.ext (he g x.1)

/-- The direct sum of two orthogonal maps. -/
def sumMap (a : V ≃ₗᵢ[ℝ] V) (b : W ≃ₗᵢ[ℝ] W) : WithLp 2 (V × W) ≃ₗᵢ[ℝ] WithLp 2 (V × W) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (V × W)).trans
    ((a.toLinearEquiv.prodCongr b.toLinearEquiv).trans (WithLp.linearEquiv 2 ℝ (V × W)).symm)
  norm_map' z := by
    rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    exact congrArg₂ (fun r s : ℝ => √(r ^ 2 + s ^ 2)) (a.norm_map _) (b.norm_map _)

theorem sumMap_apply (a : V ≃ₗᵢ[ℝ] V) (b : W ≃ₗᵢ[ℝ] W) (z : WithLp 2 (V × W)) :
    sumMap a b z = WithLp.toLp 2 (a z.fst, b z.snd) := rfl

/-- The direct sum of two orthogonal representations. -/
def sum : G →* (WithLp 2 (V × W) ≃ₗᵢ[ℝ] WithLp 2 (V × W)) where
  toFun g := sumMap (ρ g) (τ g)
  map_one' := by
    ext z
    rw [sumMap_apply, map_one, map_one]
    rfl
  map_mul' g g' := by
    ext z
    rw [sumMap_apply, map_mul, map_mul]
    rfl

omit [InnerProductSpace ℝ V] [InnerProductSpace ℝ W] in
theorem toLp_mem (z : UnitPair V W) : WithLp.toLp 2 z.1 ∈ sphere (0 : WithLp 2 (V × W)) 1 := by
  rw [mem_sphere_zero_iff_norm, WithLp.prod_norm_eq_of_L2]
  exact (congrArg _ z.2).trans Real.sqrt_one

omit [InnerProductSpace ℝ V] [InnerProductSpace ℝ W] in
theorem ofLp_norm (z : sphere (0 : WithLp 2 (V × W)) 1) :
    ‖(WithLp.ofLp z.1).1‖ ^ 2 + ‖(WithLp.ofLp z.1).2‖ ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.mp z.2
  rwa [WithLp.prod_norm_eq_of_L2, Real.sqrt_eq_one] at h

variable (V W) in
/-- The unit sphere of a direct sum as a space of pairs. -/
def pairHomeomorph : UnitPair V W ≃ₜ sphere (0 : WithLp 2 (V × W)) 1 where
  toFun z := ⟨WithLp.toLp 2 z.1, toLp_mem z⟩
  invFun z := ⟨WithLp.ofLp z.1, ofLp_norm z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((WithLp.prod_continuous_toLp 2 V W).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((WithLp.prod_continuous_ofLp 2 V W).comp continuous_subtype_val).subtype_mk _

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- **The join of two linear spheres** (p. 169): `S(V) * S(W) ≃ S(V ⊕ W)`. -/
def joinHomeomorph : PairJoin (RepSphere ρ) (RepSphere τ) ≃ₜ RepSphere (sum ρ τ) :=
  (UnitPair.homeomorph V W).symm.trans (pairHomeomorph V W)

theorem joinHomeomorph_smul (g : G) (p : PairJoin (RepSphere ρ) (RepSphere τ)) :
    joinHomeomorph ρ τ (g • p) = g • joinHomeomorph ρ τ p := by
  obtain ⟨z, rfl⟩ := (UnitPair.homeomorph V W).surjective p
  let z' : UnitPair V W := ⟨(ρ g z.1.1, τ g z.1.2), by simpa using z.2⟩
  let q : PairJoin (RepSphere ρ) (RepSphere τ) := UnitPair.homeomorph V W z
  let q' : PairJoin (RepSphere ρ) (RepSphere τ) := UnitPair.homeomorph V W z'
  have hz : g • q = q' := by
    refine PairJoin.ext (Subtype.ext ?_) (fun _ _ => Subtype.ext ?_) fun _ _ => Subtype.ext ?_
    · exact (congrArg (· ^ 2) ((ρ g).norm_map z.1.1)).symm
    · change ρ g (‖z.1.1‖⁻¹ • z.1.1) = ‖ρ g z.1.1‖⁻¹ • ρ g z.1.1
      rw [(ρ g).norm_map, map_smul]
    · change τ g (‖z.1.2‖⁻¹ • z.1.2) = ‖τ g z.1.2‖⁻¹ • τ g z.1.2
      rw [(τ g).norm_map, map_smul]
  change joinHomeomorph ρ τ (g • q) = _
  rw [hz]
  have e₁ : joinHomeomorph ρ τ q' = (pairHomeomorph V W z' : RepSphere (sum ρ τ)) :=
    congrArg (pairHomeomorph V W) ((UnitPair.homeomorph V W).symm_apply_apply z')
  have e₂ : joinHomeomorph ρ τ q = (pairHomeomorph V W z : RepSphere (sum ρ τ)) :=
    congrArg (pairHomeomorph V W) ((UnitPair.homeomorph V W).symm_apply_apply z)
  exact e₁.trans (congrArg (fun x : RepSphere (sum ρ τ) => g • x) e₂.symm)

end RepSphere

/-! ### Homotopy spheres -/

namespace HomotopySphere

/-- The join of standard spheres. -/
theorem nonempty_modelJoin (m n : ℕ) :
    Nonempty (PairJoin (Model m) (Model n) ≃ₜ Model (m + n)) := by
  have hf : Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) =
      m + n := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  exact ⟨((UnitPair.homeomorph _ _).symm.trans (RepSphere.pairHomeomorph _ _)).trans
    (RepSphere.congr (1 : Unit →* _) (1 : Unit →* _)
      ((stdOrthonormalBasis ℝ _).reindex (finCongr hf)).repr)⟩

/-- The join of a homotopy `(m - 1)`-sphere and a homotopy `(n - 1)`-sphere is a homotopy
`(m + n - 1)`-sphere. -/
theorem HasIndex.join {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}
    (hX : HasIndex X m) (hY : HasIndex Y n) : HasIndex (PairJoin X Y) (m + n) :=
  ⟨(PairJoin.homotopyEquiv hX.some hY.some).trans (nonempty_modelJoin m n).some.toHomotopyEquiv⟩

end HomotopySphere

/-- Dimension functions add under the join (display (10.5)). -/
theorem HomotopyRep.HasDimensions.join {G X Y : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
    {d d' : Subgroup G → ℕ} (hX : HasDimensions X d) (hY : HasDimensions Y d') :
    HasDimensions (PairJoin X Y) (d + d') := fun H hc =>
  ⟨(PairJoin.fixed H).toHomotopyEquiv.trans ((hX H hc).join (hY H hc)).some⟩

end TopComb
