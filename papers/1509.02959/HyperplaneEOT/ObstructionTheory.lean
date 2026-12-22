module

public import HyperplaneEOT.Obstruction
public import HyperplaneEOT.Scheme
public import TopComb.GCW.RelSubcomplex
public import TopComb.GCW.FreeExtension
public import TopComb.GCW.ObstructionExtension
public import TopComb.GCW.ObstructionDifference
public import TopComb.Homotopy.Sphere
public import TopComb.Index.Hyperoctahedral.Homotopy

@[expose] public section

/-!
# arXiv:1509.02959, Section 2.6: relative equivariant obstruction theory

The `W_k`-CW model `joinCW d k` of `X_{d,k}` (Theorem 3.11) with its subcomplex `X^{>1}_{d,k}`
is a relative `W_k`-complex `X = (X_{d,k}, X^{>1}_{d,k})` in the sense of tom Dieck,
*Transformation Groups*, II.1 (`joinRelGCW d k`), with free action off `X^{>1}_{d,k}`. The
target `S(V)`, `V = W_k ⊕ U_k^{⊕j}`, is the unit sphere `SV j k` with the action
`y ↦ g·y/|g·y|`. On this complex the library's equivariant obstruction theory (tom Dieck II.3,
`TopComb.RelGCWComplex.obstructionCochain`, with values in `H_{N₂}(S(V); ℤ)`) gives the statements
of Section 2.6:

* `section_2_6_relative_complex`: the relative `W_k`-complex, free off `X^{>1}_{d,k}`, of
  dimension `N₁`;
* `section_2_6_connected`, `section_2_6_simple`: `S(V)` is an `N₂`-sphere, `(N₂ − 1)`-connected,
  path connected and simply connected for `N₂ ≥ 2`;
* `section_2_6_exists_of_le`: for `N₁ ≤ N₂` every `W_k`-map `X^{>1}_{d,k} → S(V)` extends to
  `X_{d,k}`;
* `section_2_6_extends_skeleton`: every `W_k`-map `X^{>1}_{d,k} → S(V)` extends to the
  `N₂`-skeleton;
* `section_2_6_cocycle`: the obstruction cochain `𝔬(g)` is a cocycle;
* `section_2_6_extends_iff`: `g` extends over the `(N₂ + 1)`-skeleton iff `𝔬(g) = 0` (`N₂ ≥ 2`);
* `section_2_6_obstruction_cell`: `𝔬(g)(e)` is the class of `g ∘ f|∂θ` for the attaching map `f`
  of the cell.
-/

noncomputable section

open Set Metric Topology Module TopComb TopComb.MassPartition TopComb.CW
open scoped Pointwise
open TopComb.Hyperoctahedral (Amb joinSphere jnK joinNonFree joinTgtSub)

namespace HyperplaneEOT.Strata

variable {d j k : ℕ}

/-! ### The dimensions -/

/-- `N₁ = (d + 1) k − 1`, the dimension of `X_{d,k}`. -/
abbrev dimX (d k : ℕ) : ℕ := (d + 1) * k - 1

/-- `N₂ = (2^k − 1) j + k − 2`, the dimension of `S(W_k ⊕ U_k^{⊕j})`. -/
abbrev dimSV (j k : ℕ) : ℕ := (2 ^ k - 1) * j + k - 2

/-! ### `W_k` as a discrete group acting on `X_{d,k}` -/

/-- `W_k` is a discrete group. -/
instance instTopologicalSpaceWk : TopologicalSpace (Wk k) := ⊥

instance : DiscreteTopology (Wk k) := ⟨rfl⟩

/-- `W_k` acting on `X_{d,k}` by renumbering and reorienting. -/
instance instMulActionJoinSphere : MulAction (Wk k) (joinSphere d k) where
  smul g z := ⟨wkAct g z, wkAct_mem_joinSphere g z.2⟩
  one_smul _ := Subtype.ext (isGroupAct_wkAct.one _)
  mul_smul g h z := Subtype.ext (isGroupAct_wkAct.mul g h z.1)

theorem coe_smul_joinSphere (g : Wk k) (z : joinSphere d k) :
    ((g • z : joinSphere d k) : Amb d k) = wkAct g z := rfl

instance : ContinuousSMul (Wk k) (joinSphere d k) where
  continuous_smul := continuous_prod_of_discrete_left.2 fun g ↦
    ((continuous_wkAct g).comp continuous_subtype_val).subtype_mk _

theorem val_image_smul_set (g : Wk k) (S : Set (joinSphere d k)) :
    Subtype.val '' (g • S) = wkAct g '' (Subtype.val '' S) := by
  rw [← image_smul, image_image, image_image]
  rfl

section CW

attribute [local instance] joinCW

/-- `W_k` acts cellularly on `joinCW d k` (tom Dieck, p. 101). -/
theorem isCellularAction_joinCW :
    IsCellularAction (Wk k) (univ : Set (joinSphere d k)) where
  smul_openCell g n i := by
    obtain ⟨i', hi'⟩ := exists_wkAct_image_openCell (d := d) g n i
    exact ⟨i', Subtype.val_injective.image_injective (by rw [val_image_smul_set, hi'])⟩
  eq_of_smul_openCell g n i hg x hx := by
    have hg' := congrArg (Subtype.val '' ·) hg
    simp only [val_image_smul_set] at hg'
    exact Subtype.ext (wkAct_eq_self_of_image_openCell_eq g n i hg' x
      (mem_image_of_mem _ (RelCWComplex.openCell_subset_closedCell _ _ hx)))

/-- `X^{>1}_{d,k}` is invariant. -/
theorem smul_mem_joinSubcomplex (g : Wk k) (z : joinSphere d k)
    (hz : z ∈ (joinSubcomplex d k : Set (joinSphere d k))) :
    g • z ∈ (joinSubcomplex d k : Set (joinSphere d k)) := by
  change wkAct g z.1 ∈ joinNonFree d k
  change z.1 ∈ joinNonFree d k at hz
  obtain ⟨h, hh, hhz⟩ := mem_joinNonFree_iff.1 hz
  refine mem_joinNonFree_iff.2 ⟨g * h * g⁻¹, fun h1 ↦ hh ?_, ?_⟩
  · exact mul_eq_left.1 (mul_inv_eq_one.1 h1)
  · rw [← isGroupAct_wkAct.mul, show g * h * g⁻¹ * g = g * h by group, isGroupAct_wkAct.mul, hhz]

/-- **The relative `W_k`-CW complex** `X = (X_{d,k}, X^{>1}_{d,k})` of Section 2.6: the
`W_k`-complex of `joinCW d k` (tom Dieck II(1.15)) relative to its subcomplex `X^{>1}_{d,k}`. Its
skeleta are `X^{>1}_{d,k} ∪ X^{(n)}`. -/
def joinRelGCW (d k : ℕ) :
    RelGCWComplex (Wk k) (univ : Set (joinSphere d k)) (joinSubcomplex d k : Set _) :=
  isCellularAction_joinCW.toRelGCWComplex (joinSubcomplex d k) smul_mem_joinSubcomplex

theorem joinRelGCW_skeletonLT (n : ℕ) :
    (joinRelGCW d k).skeletonLT n = (joinSubcomplex d k : Set (joinSphere d k)) ∪
      (RelCWComplex.skeletonLT (univ : Set (joinSphere d k)) n : Set (joinSphere d k)) := rfl

/-- `W_k` acts freely off `X^{>1}_{d,k}`. -/
theorem stabilizer_eq_bot_of_notMem {z : joinSphere d k}
    (hz : z ∉ (joinSubcomplex d k : Set (joinSphere d k))) :
    MulAction.stabilizer (Wk k) z = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
  by_contra h1
  exact hz (mem_joinNonFree_iff.2 ⟨g, h1, congrArg Subtype.val (MulAction.mem_stabilizer_iff.1 hg)⟩)

/-- The relative complex has dimension `N₁`: its `N₁`-skeleton is `X_{d,k}`. -/
theorem joinRelGCW_skeletonLT_dimX :
    (joinRelGCW d k).skeletonLT (dimX d k + 1) = univ := by
  refine eq_univ_of_forall fun z ↦ .inr ?_
  obtain ⟨n, -, i, hi⟩ := (CWComplex.mem_skeletonLT_iff (C := (univ : Set (joinSphere d k)))).1
    (show z ∈ (RelCWComplex.skeletonLT (univ : Set (joinSphere d k)) ⊤ : Set _) by
      rw [RelCWComplex.skeletonLT_top]; exact mem_univ z)
  have hn : n ≤ dimX d k := by
    by_contra h
    exact (isEmpty_cell_of_lt (d := d) (k := k) (not_le.1 h)).false i
  exact RelCWComplex.skeletonLT_mono (C := (univ : Set (joinSphere d k)))
    (by exact_mod_cast Nat.lt_succ_of_le hn) (RelCWComplex.openCell_subset_skeletonLT n i hi)

end CW

/-! ### The target sphere `S(V)` -/

/-- `S(V)`, the unit sphere of `V = W_k ⊕ U_k^{⊕j}`. -/
abbrev SV (j k : ℕ) := sphere (0 : JV j k) 1

theorem norm_smul_inv_smul_pos {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : ℝ}
    (hc : 0 < c) (w : W) : ‖c • w‖⁻¹ • (c • w) = ‖w‖⁻¹ • w := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc,
    inv_mul_cancel₀ hc.ne', mul_one]

/-- `W_k` acting on `S(V)` by `y ↦ g·y/|g·y|`. -/
instance instMulActionSV : MulAction (Wk k) (SV j k) where
  smul g y := ⟨‖τJ j k g y‖⁻¹ • τJ j k g y, norm_inv_smul_map_mem_sphere (τJ j k g) y⟩
  one_smul y := Subtype.ext (by
    change ‖τJ j k 1 y‖⁻¹ • τJ j k 1 y = y
    rw [map_one]
    change ‖(y : JV j k)‖⁻¹ • (y : JV j k) = y
    rw [mem_sphere_zero_iff_norm.1 y.2, inv_one, one_smul])
  mul_smul g h y := Subtype.ext (by
    change ‖τJ j k (g * h) y‖⁻¹ • τJ j k (g * h) y =
      ‖τJ j k g (‖τJ j k h y‖⁻¹ • τJ j k h y)‖⁻¹ • τJ j k g (‖τJ j k h y‖⁻¹ • τJ j k h y)
    have hne : (τJ j k h (y : JV j k)) ≠ 0 := by
      simpa using ne_zero_of_mem_unit_sphere y
    rw [map_smul, norm_smul_inv_smul_pos (inv_pos.2 (norm_pos_iff.2 hne)), map_mul]
    rfl)

theorem coe_smul_SV (g : Wk k) (y : SV j k) :
    ((g • y : SV j k) : JV j k) = ‖τJ j k g y‖⁻¹ • τJ j k g y := rfl

instance : ContinuousSMul (Wk k) (SV j k) where
  continuous_smul := continuous_prod_of_discrete_left.2 fun g ↦ by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun y : SV j k ↦ τJ j k g y :=
      (τJ j k g).continuous.comp continuous_subtype_val
    refine (hc.norm.inv₀ fun y ↦ ?_).smul hc
    simpa using ne_zero_of_mem_unit_sphere y

/-- The coordinate sum `ℝ^k → ℝ`, whose kernel is `W_k`. -/
def coordSum (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∑ i, a i
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum]

theorem finrank_wkSub (hk : 1 ≤ k) : finrank ℝ (TopComb.Hyperoctahedral.wkSub k) = k - 1 := by
  have hker : LinearMap.ker (coordSum k) = TopComb.Hyperoctahedral.wkSub k := by
    ext a
    simp only [LinearMap.mem_ker, coordSum, LinearMap.coe_mk, AddHom.coe_mk]
    rfl
  have hs : Function.Surjective (coordSum k) := fun c =>
    ⟨fun _ => c / k, by
      simp only [coordSum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp⟩
  have h := LinearMap.finrank_range_add_finrank_ker (coordSum k)
  rw [LinearMap.range_eq_top.2 hs, finrank_top, hker, finrank_fin_fun, finrank_self] at h
  omega

/-- `W_k ⊕ U_k^{⊕j}` as a submodule is the product of the two summands. -/
def jvEquivProd (j k : ℕ) :
    JV j k ≃ₗ[ℝ] (TopComb.Hyperoctahedral.wkSub k) × (TopComb.Hyperoctahedral.ukSub j k) where
  toFun v := (⟨v.1.1, (Submodule.mem_prod.1 v.2).1⟩, ⟨v.1.2, (Submodule.mem_prod.1 v.2).2⟩)
  invFun p := ⟨(p.1.1, p.2.1), Submodule.mem_prod.2 ⟨p.1.2, p.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `dim V = N₂ + 1` for `j, k ≥ 1`. -/
theorem finrank_JV (hj : 1 ≤ j) (hk : 1 ≤ k) : finrank ℝ (JV j k) = dimSV j k + 1 := by
  rw [(jvEquivProd j k).finrank_eq, Module.finrank_prod, finrank_wkSub hk,
    TopComb.Hyperoctahedral.finrank_ukSub]
  have h2 : 1 ≤ 2 ^ k - 1 := by
    have := Nat.one_lt_two_pow (show k ≠ 0 by omega)
    omega
  have h3 : 1 ≤ (2 ^ k - 1) * j := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  rw [mul_comm j, dimSV]
  omega

/-- `S(V)` is `(N₂ − 1)`-connected. -/
theorem subsingleton_homotopyGroup_SV (hj : 1 ≤ j) (hk : 1 ≤ k) {i : ℕ} (hi : i < dimSV j k)
    (y : SV j k) : Subsingleton (HomotopyGroup (Fin i) (SV j k) y) :=
  TauCeti.subsingleton_homotopyGroup_sphere_of_lt (finrank_JV hj hk) (by simpa using hi) y

theorem nonempty_SV (hj : 1 ≤ j) (hk : 1 ≤ k) : Nonempty (SV j k) := by
  have : Nontrivial (JV j k) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_JV hj hk]; omega)
  exact (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

end HyperplaneEOT.Strata

/-! ### Statements under the paper's numbering -/

namespace HyperplaneEOT

open Strata CategoryTheory

variable {d j k : ℕ}

/-- `W_k` acts freely on `X_{d,k} ∖ X^{>1}_{d,k}`, in the form used by the library. -/
theorem joinRelGCW_free :
    ∀ z ∈ (univ : Set (joinSphere d k)), z ∉ (joinSubcomplex d k : Set (joinSphere d k)) →
      MulAction.stabilizer (Wk k) z = ⊥ :=
  fun _ _ hz ↦ stabilizer_eq_bot_of_notMem hz

/-- **Section 2.6, the relative `W_k`-CW complex.** The `N₁`-sphere `X_{d,k}` is a relative
`W_k`-CW complex `X = (X_{d,k}, X^{>1}_{d,k})` (`joinRelGCW d k`, in the sense of tom Dieck,
II.1): its skeleta are `X^{>1}_{d,k}` together with the skeleta of the regular `W_k`-CW model
`joinCW d k` of Theorem 3.11, `W_k` acts freely on `X_{d,k} ∖ X^{>1}_{d,k}`, and the complex has
dimension `N₁`. -/
theorem section_2_6_relative_complex :
    letI := joinCW d k
    (∀ n, (joinRelGCW d k).skeletonLT n = (joinSubcomplex d k : Set (joinSphere d k)) ∪
      (RelCWComplex.skeletonLT (univ : Set (joinSphere d k)) n : Set (joinSphere d k))) ∧
    Subtype.val '' (joinSubcomplex d k : Set (joinSphere d k)) =
      joinNonFree d k ∩ joinSphere d k ∧
    (∀ z : joinSphere d k, z ∉ (joinSubcomplex d k : Set (joinSphere d k)) →
      MulAction.stabilizer (Wk k) z = ⊥) ∧
    (joinRelGCW d k).skeletonLT (dimX d k + 1) = univ :=
  ⟨fun _ ↦ rfl, val_image_joinSubcomplex, fun _ hz ↦ stabilizer_eq_bot_of_notMem hz,
    joinRelGCW_skeletonLT_dimX⟩

/-- **Section 2.6, the target.** For `j, k ≥ 1`, `S(W_k ⊕ U_k^{⊕j})` is a sphere of dimension
`N₂` that is `(N₂ − 1)`-connected: `π_i(S(V)) = 0` for `i < N₂` at every base point. -/
theorem section_2_6_connected (hj : 1 ≤ j) (hk : 1 ≤ k) :
    finrank ℝ (JV j k) = dimSV j k + 1 ∧ Nonempty (SV j k) ∧
      ∀ i < dimSV j k, ∀ y : SV j k, Subsingleton (HomotopyGroup (Fin i) (SV j k) y) :=
  ⟨finrank_JV hj hk, nonempty_SV hj hk, fun _ hi y ↦ subsingleton_homotopyGroup_SV hj hk hi y⟩

/-- **Section 2.6, `N₂`-simplicity.** For `j, k ≥ 1` the sphere `S(W_k ⊕ U_k^{⊕j})` is path
connected if `N₂ ≥ 1`, and its fundamental group is trivial if `N₂ ≥ 2`, so that it acts
trivially on `π_{N₂}`. -/
theorem section_2_6_simple (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (1 ≤ dimSV j k → PathConnectedSpace (SV j k)) ∧
      (2 ≤ dimSV j k → ∀ y : SV j k, Subsingleton (HomotopyGroup (Fin 1) (SV j k) y)) := by
  refine ⟨fun h1 ↦ ?_, fun h2 y ↦ subsingleton_homotopyGroup_SV hj hk (by omega) y⟩
  have hrank : 1 < Module.rank ℝ (JV j k) := by
    rw [← Module.finrank_eq_rank, finrank_JV hj hk]
    exact_mod_cast (show 1 < dimSV j k + 1 by omega)
  exact isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere hrank 0 zero_le_one)

/-- **Section 2.6, the case `N₁ ≤ N₂`.** If `N₁ ≤ N₂` (and `j, k ≥ 1`), every `W_k`-map
`h : X^{>1}_{d,k} → S(W_k ⊕ U_k^{⊕j})` extends to a `W_k`-map `X_{d,k} → S(W_k ⊕ U_k^{⊕j})`: all
obstructions vanish, since `X_{d,k}` has dimension `N₁ ≤ N₂` and the sphere is
`(N₂ − 1)`-connected. -/
theorem section_2_6_exists_of_le (hj : 1 ≤ j) (hk : 1 ≤ k) (hle : dimX d k ≤ dimSV j k)
    (h : joinSphere d k → SV j k) (hc : ContinuousOn h (joinSubcomplex d k))
    (hG : ∀ (g : Wk k), ∀ z ∈ (joinSubcomplex d k : Set (joinSphere d k)), h (g • z) = g • h z) :
    ∃ L : C(joinSphere d k, SV j k), (∀ (g : Wk k) z, L (g • z) = g • L z) ∧
      ∀ z ∈ (joinSubcomplex d k : Set (joinSphere d k)), L z = h z := by
  have := nonempty_SV hj hk
  have hdim : (joinRelGCW d k).skeletonLT (dimSV j k + 1) = univ := by
    have h1 := (joinRelGCW d k).skeletonLT_mono (show dimX d k + 1 ≤ dimSV j k + 1 by omega)
    rw [joinRelGCW_skeletonLT_dimX] at h1
    exact eq_univ_of_univ_subset h1
  obtain ⟨L, hLc, hLG, hLD⟩ := (joinRelGCW d k).exists_extend_of_free joinRelGCW_free hdim
    (fun _ hi y ↦ subsingleton_homotopyGroup_SV hj hk hi y) h hc hG
  exact ⟨⟨L, continuousOn_univ.1 hLc⟩, fun g z ↦ hLG g z (mem_univ z), hLD⟩

/-- **Section 2.6, the case `N₁ ≤ N₂`, for the join map of a `W_k`-map.** Let `F` be a
`W_k`-map whose join map `ψ` has no zeros on `X^{>1}_{d,k}`, for instance the test map `φ_M` of
masses (Proposition 2.2(i)). If `N₁ ≤ N₂` (and `j, k ≥ 1`), there is a `W_k`-map
`X_{d,k} → S(W_k ⊕ U_k^{⊕j})` whose restriction to `X^{>1}_{d,k}` is `ν ∘ ψ`,
`ν(v) = v/|v|`. -/
theorem section_2_6_exists_of_le_joinMap (hj : 1 ≤ j) (hk : 1 ≤ k) (hle : dimX d k ≤ dimSV j k)
    {F : (Fin k → TopComb.Examples.Sphere d) → WkTarget j k} (hF : IsWkMapOn univ F)
    (hne : ∀ z ∈ joinSphere d k ∩ joinNonFree d k, TopComb.Hyperoctahedral.joinMapK F z ≠ 0) :
    ∃ L : C(joinSphere d k, SV j k), (∀ (g : Wk k) z, L (g • z) = g • L z) ∧
      ∀ z : joinSphere d k, (z : Amb d k) ∈ joinNonFree d k →
        (L z : JV j k) = ‖ψV F z‖⁻¹ • ψV F z := by
  obtain ⟨y₀⟩ := nonempty_SV hj hk
  have hk0 : k ≠ 0 := by omega
  have hsum : ∀ x l, ∑ β, F x l β = 0 := fun x l ↦ hF.sum_eq_zero x (mem_univ x) l
  have hψ : ∀ z : joinSphere d k, (z : Amb d k) ∈ joinNonFree d k → ψV F z ≠ 0 := by
    intro z hz h0
    have h1 := ψV_val hsum hk0 ((mem_joinSphere_iff z.1).1 z.2)
    rw [h0] at h1
    exact hne z ⟨z.2, hz⟩ (by rw [← h1]; rfl)
  let h : joinSphere d k → SV j k := fun z ↦
    if hz : ψV F z = 0 then y₀ else ⟨‖ψV F z‖⁻¹ • ψV F z, by
      rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hz⟩
  have hval : ∀ z : joinSphere d k, (z : Amb d k) ∈ joinNonFree d k →
      (h z : JV j k) = ‖ψV F z‖⁻¹ • ψV F z := fun z hz ↦ by
    simp [h, hψ z hz]
  have hcψ : ContinuousOn (fun z : joinSphere d k ↦ ψV F z)
      (joinSubcomplex d k : Set (joinSphere d k)) :=
    (continuousOn_ψV (continuousOn_univ.1 hF.continuousOn) hsum hk0).comp
      continuous_subtype_val.continuousOn fun z _ ↦ (mem_joinSphere_iff z.1).1 z.2
  have hc : ContinuousOn h (joinSubcomplex d k : Set (joinSphere d k)) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := fun z : joinSphere d k ↦ ‖ψV F z‖⁻¹ • ψV F z) ?_
      fun z hz ↦ hval z hz
    exact (hcψ.norm.inv₀ fun z hz ↦ norm_ne_zero_iff.2 (hψ z hz)).smul hcψ
  have hG : ∀ (g : Wk k), ∀ z ∈ (joinSubcomplex d k : Set (joinSphere d k)),
      h (g • z) = g • h z := by
    intro g z hz
    have hgz := smul_mem_joinSubcomplex g z hz
    have he : ψV F (wkAct g z) = τJ j k g (ψV F z) :=
      ψV_wkAct (fun g x ↦ hF.equivariant g x (mem_univ x)) g z
    refine Subtype.ext ?_
    rw [hval _ hgz, coe_smul_SV, hval z hz, map_smul, coe_smul_joinSphere, he,
      norm_smul_inv_smul_pos (inv_pos.2 (norm_pos_iff.2 (hψ z hz)))]
  obtain ⟨L, hLG, hLh⟩ := section_2_6_exists_of_le hj hk hle h hc hG
  exact ⟨L, hLG, fun z hz ↦ by rw [hLh z hz, hval z hz]⟩

/-- **Section 2.6, the case `N₁ ≤ N₂`, for masses.** If `N₁ ≤ N₂` (and `j, k ≥ 1`), then for
every collection `M` of `j` masses, not all zero, there is a `W_k`-map
`X_{d,k} → S(W_k ⊕ U_k^{⊕j})` whose restriction to `X^{>1}_{d,k}` is `ν ∘ ψ_M`. -/
theorem section_2_6_exists_of_le_masses (hj : 1 ≤ j) (hk : 1 ≤ k) (hle : dimX d k ≤ dimSV j k)
    {μ : Fin j → MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (hμ : ∀ l, IsMass (μ l))
    (hne : ∃ l, μ l univ ≠ 0) :
    ∃ L : C(joinSphere d k, SV j k), (∀ (g : Wk k) z, L (g • z) = g • L z) ∧
      ∀ z : joinSphere d k, (z : Amb d k) ∈ joinNonFree d k →
        (L z : JV j k) = ‖ψV (testMap (k := k) μ) z‖⁻¹ • ψV (testMap (k := k) μ) z :=
  section_2_6_exists_of_le_joinMap hj hk hle (isWkMapOn_testMap hμ)
    (proposition_2_2_i (by omega) hμ hne).2

/-- **Section 2.6, extension to the `N₂`-skeleton.** Since `S(W_k ⊕ U_k^{⊕j})` is
`(N₂ − 1)`-connected, every `W_k`-map `h : X^{>1}_{d,k} → S(W_k ⊕ U_k^{⊕j})` extends to a
`W_k`-map `g : X^{(N₂)} → S(W_k ⊕ U_k^{⊕j})` on the `N₂`-skeleton of `X`. -/
theorem section_2_6_extends_skeleton (hj : 1 ≤ j) (hk : 1 ≤ k)
    (h : joinSphere d k → SV j k) (hc : ContinuousOn h (joinSubcomplex d k))
    (hG : ∀ (g : Wk k), ∀ z ∈ (joinSubcomplex d k : Set (joinSphere d k)), h (g • z) = g • h z) :
    ∃ g : RelGCWComplex.SkeletonGMap (joinRelGCW d k) (Y := SV j k) (dimSV j k),
      ∀ z : (joinRelGCW d k).skeletonLT (dimSV j k + 1),
        (z : joinSphere d k) ∈ (joinSubcomplex d k : Set (joinSphere d k)) → g.toFun z = h z := by
  have := nonempty_SV hj hk
  obtain ⟨L, hLc, hLG, hLD⟩ := (joinRelGCW d k).exists_extend_skeletonLT_of_free joinRelGCW_free
    (fun _ hi y ↦ subsingleton_homotopyGroup_SV hj hk hi y) h hc hG
  refine ⟨⟨⟨fun z ↦ L z, hLc.domRestrict⟩, fun g z ↦ hLG g z z.2⟩, fun z hz ↦ hLD z hz⟩

/-- **Section 2.6, the obstruction cocycle.** For a `W_k`-map `g` on the `N₂`-skeleton of
`X = (X_{d,k}, X^{>1}_{d,k})`, the obstruction cochain `𝔬(g)`, an equivariant cochain on
`C_{N₂+1}(X)` with values in `H_{N₂}(S(W_k ⊕ U_k^{⊕j}); ℤ)`, is a cocycle (tom Dieck II(3.12)). -/
theorem section_2_6_cocycle (g : RelGCWComplex.SkeletonGMap (joinRelGCW d k) (Y := SV j k)
    (dimSV j k)) :
    ((joinRelGCW d k).cellularChains ℤ).d (dimSV j k + 2) (dimSV j k + 1) ≫
      (joinRelGCW d k).obstructionCochain ℤ g = 0 :=
  (joinRelGCW d k).obstructionCochain_isCocycle ℤ g

/-- **Section 2.6, the value of `𝔬(g)` on a cell.** On the basis element `e` of an
`(N₂ + 1)`-cell `θ` with attaching map `f`, `𝔬(g)(e) = [g ∘ f|_{∂θ}]`: the image of the
fundamental class of `∂θ ≅ S^{N₂}` under `g ∘ f|_{∂θ}` (tom Dieck II(3.11)). -/
theorem section_2_6_obstruction_cell (g : RelGCWComplex.SkeletonGMap (joinRelGCW d k)
    (Y := SV j k) (dimSV j k)) (θ : (joinRelGCW d k).OrdCell (dimSV j k + 1)) :
    letI := (joinRelGCW d k).toRelCWComplex
    ((joinRelGCW d k).obstructionCochain ℤ g).hom ((joinRelGCW d k).cellularBasis ℤ _ θ) =
      SSet.homologyMap (TopCat.toSSet.map
        (TauCeti.cellAttachingMap (C := (univ : Set (joinSphere d k))) θ ≫ g.top))
        (ModuleCat.of ℤ ℤ) (dimSV j k)
        ((TauCeti.reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (dimSV j k)).app
          (TopCat.diskBoundary.{0} (dimSV j k + 1))
          ((TauCeti.reducedSingularHomologyTopCatSphereIso
            (ModuleCat.of ℤ ℤ) (dimSV j k)).inv 1)) :=
  (joinRelGCW d k).obstructionCochain_basis ℤ g θ

private theorem extends_iff_aux {n : ℕ} (hn : n = dimSV j k) (h2 : 2 ≤ n) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (g : RelGCWComplex.SkeletonGMap (joinRelGCW d k) (Y := SV j k) n) :
    (joinRelGCW d k).obstructionCochain ℤ g = 0 ↔
      ∃ g' : RelGCWComplex.SkeletonGMap (joinRelGCW d k) (Y := SV j k) (n + 1),
        ∀ x : (joinRelGCW d k).skeletonLT (n + 1),
          g'.toFun ⟨x.1, (joinRelGCW d k).skeletonLT_subset_succ (n + 1) x.2⟩ = g.toFun x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨y₀⟩ := nonempty_SV hj hk
  exact (joinRelGCW d k).obstructionCochain_eq_zero_iff_exists_extend (y₀ := y₀)
    (fun i hi ↦ subsingleton_homotopyGroup_SV hj hk (by omega) y₀)
    (fun c ↦ (joinRelGCW d k).isotropy_eq_bot_of_free joinRelGCW_free _ c) g

/-- **Section 2.6, the extension criterion.** For `N₂ ≥ 2` (and `j, k ≥ 1`), a `W_k`-map
`g : X^{(N₂)} → S(W_k ⊕ U_k^{⊕j})` on the `N₂`-skeleton extends to a `W_k`-map on the
`(N₂ + 1)`-skeleton `X^{(N₂+1)}` if and only if `𝔬(g) = 0` (tom Dieck II(3.11)). -/
theorem section_2_6_extends_iff (hj : 1 ≤ j) (hk : 1 ≤ k) (h2 : 2 ≤ dimSV j k)
    (g : RelGCWComplex.SkeletonGMap (joinRelGCW d k) (Y := SV j k) (dimSV j k)) :
    (joinRelGCW d k).obstructionCochain ℤ g = 0 ↔
      ∃ g' : RelGCWComplex.SkeletonGMap (joinRelGCW d k) (Y := SV j k) (dimSV j k + 1),
        ∀ x : (joinRelGCW d k).skeletonLT (dimSV j k + 1),
          g'.toFun ⟨x.1, (joinRelGCW d k).skeletonLT_subset_succ (dimSV j k + 1) x.2⟩ =
            g.toFun x :=
  extends_iff_aux rfl h2 hj hk g

/-- **Section 2.6, two extensions are homotopic on the `(N₂ − 1)`-skeleton.** Two `W_k`-maps
`g, g' : X^{(N₂)} → S(W_k ⊕ U_k^{⊕j})` that agree on `X^{>1}_{d,k}` (for instance two extensions
of the same `h`) are `W_k`-homotopic on the `(N₂ − 1)`-skeleton, relative to `X^{>1}_{d,k}`
(for `j, k ≥ 1`). -/
theorem section_2_6_homotopic_skeleton (hj : 1 ≤ j) (hk : 1 ≤ k)
    (g g' : RelGCWComplex.SkeletonGMap (joinRelGCW d k) (Y := SV j k) (dimSV j k))
    (hA : ∀ z (hz : z ∈ (joinSubcomplex d k : Set (joinSphere d k))),
      g.toFun ⟨z, (joinRelGCW d k).base_subset_skeletonLT _ hz⟩ =
        g'.toFun ⟨z, (joinRelGCW d k).base_subset_skeletonLT _ hz⟩) :
    ∃ H : unitInterval × joinSphere d k → SV j k,
      ContinuousOn H (univ ×ˢ (joinRelGCW d k).skeletonLT (dimSV j k)) ∧
      (∀ (γ : Wk k) t, ∀ z ∈ (joinRelGCW d k).skeletonLT (dimSV j k),
        H (t, γ • z) = γ • H (t, z)) ∧
      (∀ z (hz : z ∈ (joinRelGCW d k).skeletonLT (dimSV j k)),
        H (0, z) = g.toFun ⟨z, (joinRelGCW d k).skeletonLT_subset_succ _ hz⟩ ∧
        H (1, z) = g'.toFun ⟨z, (joinRelGCW d k).skeletonLT_subset_succ _ hz⟩) ∧
      ∀ t, ∀ z (hz : z ∈ (joinSubcomplex d k : Set (joinSphere d k))),
        H (t, z) = g.toFun ⟨z, (joinRelGCW d k).base_subset_skeletonLT _ hz⟩ := by
  classical
  obtain ⟨y₀⟩ := nonempty_SV hj hk
  have := nonempty_SV hj hk
  let K := joinRelGCW d k
  let ext : RelGCWComplex.SkeletonGMap K (Y := SV j k) (dimSV j k) → joinSphere d k → SV j k :=
    fun f z ↦ if hz : z ∈ K.skeletonLT (dimSV j k + 1) then f.toFun ⟨z, hz⟩ else y₀
  have hext : ∀ f z (hz : z ∈ K.skeletonLT (dimSV j k + 1)), ext f z = f.toFun ⟨z, hz⟩ :=
    fun f z hz ↦ dite_eq_left hz
  have hsub := K.skeletonLT_subset_succ (dimSV j k)
  have hextc : ∀ f, ContinuousOn (ext f) (K.skeletonLT (dimSV j k)) := fun f ↦
    ((continuousOn_iff_continuous_domRestrict (f := ext f)).2 ((f.toFun.continuous).congr fun z ↦
      (hext f z z.2).symm)).mono hsub
  have hextG : ∀ f (γ : Wk k), ∀ z ∈ K.skeletonLT (dimSV j k), ext f (γ • z) = γ • ext f z :=
    fun f γ z hz ↦ by
      rw [hext f _ (K.smul_mem_skeletonLT γ (hsub hz)), hext f z (hsub hz)]
      exact f.map_smul γ ⟨z, hsub hz⟩
  obtain ⟨H, hHc, hHG, hH01, hHA⟩ := K.exists_gHomotopy_skeletonLT_of_free joinRelGCW_free
    (fun _ hi y ↦ subsingleton_homotopyGroup_SV hj hk hi y) (ext g) (ext g') (hextc g)
    (hextc g') (hextG g) (hextG g') (fun z hz ↦ by
      rw [hext g z (K.base_subset_skeletonLT _ hz), hext g' z (K.base_subset_skeletonLT _ hz)]
      exact hA z hz)
  refine ⟨H, hHc, hHG, fun z hz ↦ ?_, fun t z hz ↦ ?_⟩
  · rw [(hH01 z hz).1, (hH01 z hz).2, hext g z (hsub hz), hext g' z (hsub hz)]
    exact ⟨rfl, rfl⟩
  · rw [hHA t z hz, hext g z (K.base_subset_skeletonLT _ hz)]

/-- **Section 2.6, the class `[𝔬(g)]` is independent of the extension.** For two `W_k`-maps
`g, g' : X^{(N₂)} → S(W_k ⊕ U_k^{⊕j})` that agree on `X^{>1}_{d,k}` (two extensions of the same
`h`), the obstruction cocycles are cohomologous: `𝔬(g) − 𝔬(g') = δ c` for an equivariant cochain
`c`, so that `[𝔬(g)] = [𝔬(g')]` (for `j, k ≥ 1`). -/
theorem section_2_6_class_independent (hj : 1 ≤ j) (hk : 1 ≤ k)
    (g g' : RelGCWComplex.SkeletonGMap (joinRelGCW d k) (Y := SV j k) (dimSV j k))
    (hA : ∀ z (hz : z ∈ (joinSubcomplex d k : Set (joinSphere d k))),
      g.toFun ⟨z, (joinRelGCW d k).base_subset_skeletonLT _ hz⟩ =
        g'.toFun ⟨z, (joinRelGCW d k).base_subset_skeletonLT _ hz⟩) :
    ∃ c : ((joinRelGCW d k).cellularChains ℤ).X (dimSV j k) ⟶
        TopComb.homologyRep (Wk k) ℤ (SV j k) (dimSV j k),
      (joinRelGCW d k).obstructionCochain ℤ g - (joinRelGCW d k).obstructionCochain ℤ g' =
        ((joinRelGCW d k).cellularChains ℤ).d (dimSV j k + 1) (dimSV j k) ≫ c := by
  have := nonempty_SV hj hk
  exact (joinRelGCW d k).obstructionCochain_sub_isCoboundary_of_free ℤ joinRelGCW_free
    (fun _ hi y ↦ subsingleton_homotopyGroup_SV hj hk hi y) g g' hA

/-- **Section 2.6, the class `[𝔬(g)]` vanishes if `g|X^{(N₂−1)}` extends.** If the restriction
of a `W_k`-map `g : X^{(N₂)} → S(W_k ⊕ U_k^{⊕j})` to the `(N₂ − 1)`-skeleton extends to a
`W_k`-map on the `(N₂ + 1)`-skeleton, then `𝔬(g)` is a coboundary: `[𝔬(g)] = 0`. -/
theorem section_2_6_class_zero_of_extends
    (g : RelGCWComplex.SkeletonGMap (joinRelGCW d k) (Y := SV j k) (dimSV j k))
    (g₂ : RelGCWComplex.SkeletonGMap (joinRelGCW d k) (Y := SV j k) (dimSV j k + 1))
    (hg : ∀ z (hz : z ∈ (joinRelGCW d k).skeletonLT (dimSV j k)),
      g₂.toFun ⟨z, (joinRelGCW d k).skeletonLT_mono (by omega) hz⟩ =
        g.toFun ⟨z, (joinRelGCW d k).skeletonLT_subset_succ _ hz⟩) :
    ∃ c : ((joinRelGCW d k).cellularChains ℤ).X (dimSV j k) ⟶
        TopComb.homologyRep (Wk k) ℤ (SV j k) (dimSV j k),
      (joinRelGCW d k).obstructionCochain ℤ g =
        ((joinRelGCW d k).cellularChains ℤ).d (dimSV j k + 1) (dimSV j k) ≫ c :=
  (joinRelGCW d k).obstructionCochain_isCoboundary_of_extends ℤ g g₂ hg

/-- **Section 2.6, a nonzero class excludes the map.** Let `g : X^{(N₂)} → S(W_k ⊕ U_k^{⊕j})` be a
`W_k`-map whose obstruction cocycle `𝔬(g)` is not a coboundary (`[𝔬(g)] ≠ 0`). Then there is no
`W_k`-map `X_{d,k} → S(W_k ⊕ U_k^{⊕j})` whose restriction to `X^{>1}_{d,k}` is `W_k`-homotopic to
the restriction of `g` (for `j, k ≥ 1`). -/
theorem section_2_6_no_map (hj : 1 ≤ j) (hk : 1 ≤ k)
    (g : RelGCWComplex.SkeletonGMap (joinRelGCW d k) (Y := SV j k) (dimSV j k))
    (hnot : ¬ ∃ c : ((joinRelGCW d k).cellularChains ℤ).X (dimSV j k) ⟶
        TopComb.homologyRep (Wk k) ℤ (SV j k) (dimSV j k),
      (joinRelGCW d k).obstructionCochain ℤ g =
        ((joinRelGCW d k).cellularChains ℤ).d (dimSV j k + 1) (dimSV j k) ≫ c) :
    ¬ ∃ L : C(joinSphere d k, SV j k), (∀ (γ : Wk k) z, L (γ • z) = γ • L z) ∧
      ∃ H : unitInterval × joinSphere d k → SV j k,
        ContinuousOn H (univ ×ˢ (joinSubcomplex d k : Set (joinSphere d k))) ∧
        (∀ (γ : Wk k) t, ∀ z ∈ (joinSubcomplex d k : Set (joinSphere d k)),
          H (t, γ • z) = γ • H (t, z)) ∧
        ∀ z (hz : z ∈ (joinSubcomplex d k : Set (joinSphere d k))),
          H (0, z) = L z ∧
            H (1, z) = g.toFun ⟨z, (joinRelGCW d k).base_subset_skeletonLT _ hz⟩ := by
  classical
  rintro ⟨L, hLG, H, hHc, hHG, hH01⟩
  have := nonempty_SV hj hk
  obtain ⟨y₀⟩ := nonempty_SV hj hk
  let K := joinRelGCW d k
  let κ : joinSphere d k → SV j k := fun z ↦
    if hz : z ∈ K.skeletonLT (dimSV j k + 1) then g.toFun ⟨z, hz⟩ else y₀
  have hκ : ∀ z (hz : z ∈ K.skeletonLT (dimSV j k + 1)), κ z = g.toFun ⟨z, hz⟩ :=
    fun z hz ↦ dite_eq_left hz
  have hE := K.base_subset_skeletonLT (dimSV j k + 1)
  have hκc : ContinuousOn κ (joinSubcomplex d k : Set (joinSphere d k)) :=
    ((continuousOn_iff_continuous_domRestrict (f := κ)).2 ((g.toFun.continuous).congr fun z ↦
      (hκ z z.2).symm)).mono hE
  have hκG : ∀ (γ : Wk k), ∀ z ∈ (joinSubcomplex d k : Set (joinSphere d k)),
      κ (γ • z) = γ • κ z := fun γ z hz ↦ by
    rw [hκ _ (K.smul_mem_skeletonLT γ (hE hz)), hκ z (hE hz)]
    exact g.map_smul γ ⟨z, hE hz⟩
  obtain ⟨L', hL'c, hL'G, hL'D⟩ := K.exists_eq_on_base_of_gHomotopy L L.continuous.continuousOn
    (fun γ z _ ↦ hLG γ z) κ hκc hκG H hHc hHG (fun z hz ↦ (hH01 z hz).1)
    (fun z hz ↦ by rw [(hH01 z hz).2, hκ z (hE hz)])
  exact K.not_exists_extend_of_not_isCoboundary ℤ joinRelGCW_free
    (fun _ hi y ↦ subsingleton_homotopyGroup_SV hj hk hi y) g hnot L'
    (hL'c.mono (subset_univ _)) (fun γ z _ ↦ hL'G γ z (mem_univ z))
    (fun z hz ↦ by rw [hL'D z hz, hκ z (hE hz)])

end HyperplaneEOT
