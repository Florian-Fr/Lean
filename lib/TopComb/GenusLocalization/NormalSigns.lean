module

public import TopComb.GenusLocalization.NormalClasses
public import TopComb.StageLocalization.NormalTubes

/-!
# The signs of the fixed point components in a component of a finite fixed set

Let `z` be an element of finite order of the circle, let `N` be a component of the fixed set of
`w = z²` in a closed manifold `M`, such that the tangent bundle of the complement of a point is
stably trivial, and let `ξ` be the normal bundle of `N`. For a component `B ⊆ N` of the fixed set of
the circle let `r_i` be the rank of the part of the weight `i` of `TM ⊗ ℂ`, and let `z^i = ε_i ν_i`
with the signs `ε_i = signOf z i`.

* `TopComb.GenusLocalization.NormalPart`: the data of such a component `B`;
* `TopComb.GenusLocalization.normalSign`: the sign `δ_B = ∏_i (± ε_i)^{r_i}`, with the negative sign
  for `Im wⁱ < 0`;
* `TopComb.GenusLocalization.exists_normalClass`: there is a class `s` of `ξ` over a stage and there
  are signs `c_B` such that the Euler class of `s|_B` is `c_B` times the product of the Euler
  classes of the parts of the weights `i` with `wⁱ ≠ 1`, and the product `c_B δ_B` is the same for
  all `B`.
-/

@[expose] public section

noncomputable section

open Set Function Manifold MulAction TauCeti Module Bundle Topology unitInterval TopologicalSpace

open scoped ContDiff Manifold ComplexConjugate Finset

namespace TopComb.GenusLocalization

open StageLocalization StageTangent CircleSigns ComplexProjectionBundle

/-! ### The sign of a component -/

section Sign

/-- The sign of the weight `0`. -/
theorem signOf_zero (z : Circle) : signOf z 0 = 1 := by
  rw [signOf, pow_zero, pow_zero, rootOf_one, inv_one, Units.val_one, Circle.coe_one, one_mul]

theorem zpow_signWeight_eq_one {G : Type*} [Group G] {w : G} {P : Set ℕ} {i : ℕ} :
    w ^ signWeight P i = 1 ↔ w ^ i = 1 := by
  rw [signWeight]
  split_ifs
  · rw [zpow_neg, inv_eq_one, zpow_natCast]
  · rw [zpow_natCast]

/-- **The sign** `∏_i (± ε_i)^{r_i}`, with the negative sign if `Im wⁱ < 0` for `w = z²`. -/
def normalSign (z : Circle) {m : ℕ} (r : Fin m → ℕ) : ℂ := open Classical in
  ∏ i : Fin m, ((if (((z ^ 2) ^ ((i : ℕ) + 1) : Circle) : ℂ).im < 0 then -1 else 1) *
    signOf z (i + 1)) ^ r i

theorem normalSign_mul_self (z : Circle) {m : ℕ} (r : Fin m → ℕ) :
    normalSign z r * normalSign z r = 1 := by
  classical
  rw [normalSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [← mul_pow, mul_mul_mul_comm, signOf_mul_self]
  split_ifs <;> norm_num

variable {z : Circle} {P : Set ℕ} (hP : ∀ i, i ∈ P ↔ (((z ^ 2) ^ i : Circle) : ℂ).im < 0) {q m : ℕ}
  {k : Fin q → ℕ} {r : Fin m → ℕ} (hk : ∀ j, k j ≤ m) (hr : ∀ i : Fin m, #{j | k j = i + 1} = r i)
  {η : Fin q → ℂ} (hη : ∀ j, η j = (((z ^ 2) ^ signWeight P (k j) : Circle) : ℂ))

include hP hk hr hη

/-- The sign of a component as a product over the coordinates of a weight frame. -/
theorem conjSign_mul_prod_signOf :
    (conjSign P (fun j : {j // η j ≠ 1} ↦ k j) : ℂ) * ∏ j, signOf z (k j) = normalSign z r := by
  classical
  have h₀ : 0 ∉ P := fun h ↦ by simpa using (hP 0).1 h
  have h₁ (j : Fin q) (h : ¬ η j ≠ 1) : k j ∉ P := fun hj ↦ by
    have h₂ := (hP _).1 hj
    have h₃ : (z ^ 2) ^ signWeight P (k j) = 1 :=
      Circle.coe_injective ((hη j).symm.trans ((not_not.1 h).trans Circle.coe_one.symm))
    rw [signWeight, ite_eq_left hj, zpow_neg, inv_eq_one, zpow_natCast] at h₃
    rw [h₃, Circle.coe_one, Complex.one_im] at h₂
    exact lt_irrefl _ h₂
  have h₂ : ((conjSign P (fun j : {j // η j ≠ 1} ↦ k j) : ℤ) : ℂ) =
      ∏ j, if k j ∈ P then (-1 : ℂ) else 1 := by
    rw [conjSign, Int.cast_prod, ← Fintype.prod_subtype_mul_prod_subtype (fun j ↦ η j ≠ 1),
      Finset.prod_eq_one (s := (Finset.univ : Finset {j // ¬ η j ≠ 1}))
        fun j _ ↦ ite_eq_right (h₁ j.1 j.2), mul_one]
    exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp
  have h₃ := prod_coordinates hk hr (fun i ↦ (if i ∈ P then (-1 : ℂ) else 1) * signOf z i) (by
    rw [ite_eq_right h₀, one_mul, signOf_zero])
  rw [h₂, ← Finset.prod_mul_distrib, h₃, normalSign]
  exact Finset.prod_congr rfl fun i _ ↦ by simp only [hP]

omit hP in
/-- The real dimension of the space of the coordinates with `η_j ≠ 1`. -/
theorem finrank_normalCoord [DecidablePred fun i : Fin m ↦ (z ^ 2) ^ ((i : ℕ) + 1) ≠ 1] :
    finrank ℝ (NormalCoord η) = 2 * ∑ i : {i : Fin m // (z ^ 2) ^ ((i : ℕ) + 1) ≠ 1}, r i := by
  classical
  have h₁ (j : Fin q) : η j ≠ 1 ↔ (z ^ 2) ^ k j ≠ 1 := by
    rw [hη]
    refine not_congr (Iff.trans ?_ (zpow_signWeight_eq_one (P := P)))
    exact ⟨fun h ↦ Circle.coe_injective (h.trans Circle.coe_one.symm),
      fun h ↦ by rw [h, Circle.coe_one]⟩
  let g (i : ℕ) : ℕ := if (z ^ 2) ^ i ≠ 1 then 1 else 0
  have h₂ := sum_coordinates hk hr g (by simp [g])
  have h₃ : finrank ℝ (NormalCoord η) = 2 * Fintype.card {j // η j ≠ 1} := by
    rw [finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  have h₄ : Fintype.card {j // η j ≠ 1} = ∑ j, g (k j) := by
    rw [Fintype.card_subtype, Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ ↦ if_congr (h₁ j) rfl rfl
  rw [h₃, h₄, h₂]
  congr 1
  let f (i : Fin m) : ℕ := r i • g ((i : ℕ) + 1)
  have h₅ : ∑ i : {i : Fin m // ¬ (z ^ 2) ^ ((i : ℕ) + 1) ≠ 1}, f i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp only [f, g, ite_eq_right i.2, smul_zero]
  have h₆ : ∑ i : {i : Fin m // (z ^ 2) ^ ((i : ℕ) + 1) ≠ 1}, f i =
      ∑ i : {i : Fin m // (z ^ 2) ^ ((i : ℕ) + 1) ≠ 1}, r i :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [f, g, ite_eq_left i.2, smul_eq_mul, mul_one]
  exact (Fintype.sum_subtype_add_sum_subtype _ f).symm.trans
    ((congrArg₂ (· + ·) h₆ h₅).trans (add_zero _))

end Sign

/-! ### The components -/

variable {n : ℕ} {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] [MulAction Circle M] {E : CircleBundle M n} {EA : Type}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type} [TopologicalSpace A] [ChartedSpace HA A]
  [MulAction Circle A] {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type}
  [TopologicalSpace HC] {I₁ : ModelWithCorners ℝ EC HC} [ChartedSpace HC Circle]

/-- **A set of fixed points of the circle in a submanifold** `f : A → M` with the invariant tube
`φ : ξ → M`, on which `w` acts trivially: an invariant set `B` with trivial action, its inclusion in
`A`, and the splitting of the restriction of `ξ` into the parts of the weights `i ≤ m`, `wⁱ ≠ 1`, of
the bundle `E ≅ TM ⊗ ℂ`, which is given by the vertical derivative of `φ`. -/
structure NormalPart [IsManifold IM 1 M] (T : TangentModel IM E)
    (ξ : SmoothGVectorBundle.{0, 0, 0} I₁ IA Circle A) (φ : ξ.Total → M) (f : A → M) (w : Circle)
    (m : ℕ) [DecidablePred fun i : Fin m ↦ w ^ ((i : ℕ) + 1) ≠ 1] where
  /-- The set of fixed points. -/
  carrier : SubMulAction Circle M
  trivial : ∀ (g : Circle) (x : carrier), g • x = x
  [continuousSMul : ContinuousSMul Circle carrier]
  /-- The inclusion in the submanifold. -/
  incl : C(carrier, A)
  incl_smul : ∀ (g : Circle) x, incl (g • x) = g • incl x
  apply_incl : ∀ x, f (incl x) = x
  /-- The splitting of the normal bundle. -/
  model : WeightModel (restrictedTube ξ incl_smul)
    (fun i : {i : Fin m // w ^ ((i : ℕ) + 1) ≠ 1} ↦ ((i : Fin m) : ℕ) + 1) (fun i ↦
      ((E.restrict carrier).weightPart trivial (((i : Fin m) : ℕ) + 1 : ℕ)).bundle)
  model_map : ∀ i (q : RestrictedTotal ξ incl_smul), model.map i q =
    coordProj E.weight {((((i : Fin m) : ℕ) + 1 : ℕ) : ℤ)}
      (T.map (verticalDerivative IM φ (RestrictedTotal.toTotal ξ incl_smul q)))
  /-- The ranks of the parts of all weights. -/
  rank : Fin m → ℕ
  hasRank : ∀ i : Fin m,
    ((E.restrict carrier).weightPart trivial ((i : ℕ) + 1 : ℕ)).bundle.HasRank (rank i)
  finrank_eq : ∀ x, finrank ℝ (ξ.Fiber (incl x)) =
    2 * ∑ i : {i : Fin m // w ^ ((i : ℕ) + 1) ≠ 1}, rank i

attribute [instance] NormalPart.continuousSMul

namespace NormalPart

variable [IsManifold IM 1 M] {T : TangentModel IM E}
  {ξ : SmoothGVectorBundle.{0, 0, 0} I₁ IA Circle A} {φ : ξ.Total → M} {f : A → M} {w : Circle}
  {m : ℕ} [DecidablePred fun i : Fin m ↦ w ^ ((i : ℕ) + 1) ≠ 1] (D : NormalPart T ξ φ f w m)

/-- The sum of the ranks of the parts on which `w` acts non-trivially. -/
def normalRank : ℕ := ∑ i : {i : Fin m // w ^ ((i : ℕ) + 1) ≠ 1}, D.rank i

/-- The bundle over a stage has the rank `normalRank`. -/
theorem hasRank_normalStageBundle (N : ℕ) :
    (normalStageBundle E D.trivial w m N).HasRank D.normalRank :=
  hasRank_stageBundle D.trivial (fun i : {i : Fin m // w ^ ((i : ℕ) + 1) ≠ 1} ↦ D.hasRank i)
    (fun i ↦ ((i : Fin m) : ℕ) + 1) N

/-- The rank of the part of the weight `i + 1` is the dimension of the space of the vectors of this
weight. -/
theorem finrank_weightFiber (x : D.carrier) (i : Fin m) :
    finrank ℂ (weightFiber E (x : M) ((i + 1 : ℕ) : ℤ)) = D.rank i := by
  rw [← D.hasRank i x]
  refine congrArg (fun S : Submodule ℂ (EuclideanSpace ℂ (Fin n)) ↦ finrank ℂ S)
    (Submodule.ext fun v ↦ ?_)
  exact (CircleBundle.mem_fiber_weightPart (E := E.restrict D.carrier) (x := x) D.trivial).symm

/-- The Euler class of the class of the splitting. -/
theorem evenClass_euler_thom (N : ℕ) (K : Type) [CommRing K] :
    evenClass (even_two_mul D.normalRank)
      (Tube.euler (D.model.thom D.trivial N (D.hasRank_normalStageBundle N) K)) =
        ∏ i : {i : Fin m // w ^ ((i : ℕ) + 1) ≠ 1},
          WeightModel.eulerFactor D.trivial D.hasRank N K (fun i ↦ (i : ℕ) + 1) i :=
  D.model.evenClass_euler_thom D.trivial (fun i ↦ D.hasRank i) N K

end NormalPart

/-! ### The comparison of two components -/

section Comparison

variable [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [ConnectedSpace M] [ContinuousSMul Circle M]
  [ContMDiffConstSMul IM ∞ Circle M] [ContMDiffSMul (𝓡 1) IM ∞ Circle M] {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] {y₀ : M} {U : Opens M} (hU : (U : Set M) = {y₀}ᶜ)
  (hfr : HasFraming IM U V W) (hd : 3 ≤ finrank ℝ EM) {f : A → M} (hf : IsEmbedding f)
  {T : TangentModel IM E} [IsManifold IA ∞ A]
  {ξ : SmoothGVectorBundle.{0, 0, 0} I₁ IA Circle A} {φ : ξ.Total → M}
  (hφ : IsInvariantTube Circle IA IM f φ) (hcl : IsClosed (range f)) {z : Circle}
  (hw : ∀ x, z ^ 2 • f x = f x) (hwA : ∀ x : A, z ^ 2 • x = x)
  (hξ : ∀ x (v : ξ.Fiber x), z ^ 2 • (⟨x, v⟩ : ξ.Total) = ⟨x, v⟩ → v = 0)
  [PathConnectedSpace A] (hA : (∀ y : M, z ^ 2 • y = y) → Surjective f) (hz : IsOfFinOrder z)
  {q m : ℕ} (hq : finrank ℝ EM = 2 * q) (hm : ∀ l, |E.weight l| ≤ m)
  [DecidablePred fun i : Fin m ↦ (z ^ 2) ^ ((i : ℕ) + 1) ≠ 1]
  (D D' : NormalPart T ξ φ f (z ^ 2) m) {R N : ℕ}
  (hG : (normalStageBundle E D.trivial (z ^ 2) m N).HasRank R)
  (hG' : (normalStageBundle E D'.trivial (z ^ 2) m N).HasRank R)

include hq hm in
omit [IM.Boundaryless] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
  [ContinuousSMul Circle M] [ContMDiffConstSMul IM ∞ Circle M]
  [ContMDiffSMul (𝓡 1) IM ∞ Circle M] [IsManifold IA ∞ A] [PathConnectedSpace A] in
/-- A weight frame at a point of a component. -/
theorem NormalPart.exists_frame (P : Set ℕ) (x : D.carrier) :
    ∃ (k : Fin q → ℕ) (b : Fin q → EuclideanSpace ℂ (Fin n))
      (e : ((Fin q → ℂ) × PUnit.{1}) ≃L[ℝ] EM), IsTangentFrame T (x : M) P k b e ∧
        (∀ j, k j ≤ m) ∧ ∀ i : Fin m, #{j | k j = i + 1} = D.rank i := by
  obtain ⟨k, b, e, he, hk, hr⟩ := exists_isTangentFrame T (p := (x : M))
    (fun c ↦ congrArg Subtype.val (D.trivial c x)) P hq hm PUnit.{1}
  exact ⟨k, b, e, he, hk, fun i ↦ (hr i).trans (D.finrank_weightFiber x i)⟩

include hU hfr hd hf hφ hw hwA hξ hA hz hq hm in
/-- **The constants of a class at two components.** If a class of `ξ` over a stage restricts to `c`
times the class of the splitting over `B` and to `c'` times the one over `B'`, then
`c δ_B = c' δ_{B'}` for the signs `δ`. -/
theorem NormalPart.mul_normalSign_eq (x : D.carrier) (x' : D'.carrier)
    (s : ((smoothTube ξ hφ hcl).stage (ScalarSphere N)).ThomGroup ℂ (2 * R)) {c c' : ℂ}
    (h : restrictClass ξ hφ hcl D.incl_smul s = c • D.model.thom D.trivial N hG ℂ)
    (h' : restrictClass ξ hφ hcl D'.incl_smul s = c' • D'.model.thom D'.trivial N hG' ℂ) :
    c * normalSign z D.rank = c' * normalSign z D'.rank := by
  let P : Set ℕ := {i | (((z ^ 2) ^ i : Circle) : ℂ).im < 0}
  have hP (i) : i ∈ P ↔ (((z ^ 2) ^ i : Circle) : ℂ).im < 0 := Iff.rfl
  let z₀ : ScalarSphere N := Classical.arbitrary _
  obtain ⟨k, b, e, he, hk, hr⟩ := D.exists_frame hq hm P x
  obtain ⟨k', b', e', he', hk', hr'⟩ := D'.exists_frame hq hm P x'
  let η (j : Fin q) : ℂ := (((z ^ 2) ^ signWeight P (k j) : Circle) : ℂ)
  have hη (j) : η j = (((z ^ 2) ^ signWeight P (k j) : Circle) : ℂ) := rfl
  have hrank : finrank ℝ ξ.Model = finrank ℝ (NormalCoord η) := by
    rw [finrank_normalCoord hk hr hη, ← D.finrank_eq x]
    exact (VectorBundle.continuousLinearEquivAt ℝ ξ.Model ξ.Fiber _).toLinearEquiv.finrank_eq.symm
  obtain ⟨ρ, e₂, β, β', L, hβ, hβ', he₂, hη', hβ₁, hβ₂, hL, hcomp, hsign⟩ :=
    exists_fibre_comparison hU hfr hd hf hw ξ hφ hwA hξ hA hz rfl hP (x := D.incl x)
      (x' := D'.incl x') (by rw [D.apply_incl]; exact he) (by rw [D'.apply_incl]; exact he') hη
        hrank
  have hLs : Surjective L := (LinearMap.equivOfDetNeZero L hL).surjective
  obtain ⟨Γ, Λ, hΛ, hΓ⟩ := exists_supportPull_thom ξ hφ D.trivial D.incl_smul D.apply_incl
    D.model D.model_map N z₀ he hη β hβ .id surjective_id hβ₁ hG ℂ
  obtain ⟨Γ', Λ', hΛ', hΓ'⟩ := exists_supportPull_thom ξ hφ D'.trivial D'.incl_smul D'.apply_incl
    D'.model D'.model_map N z₀ (by rw [← D'.apply_incl]; exact he₂) hη' β' hβ' L hLs hβ₂ hG' ℂ
  -- the class in the two fibres
  have hS (y : A) (v : ξ.Fiber y) (h : (⟨y, v⟩ : ξ.Total) ∈
      (fiberIncl (smoothTube ξ hφ hcl).Total z₀) ⁻¹'
        ((smoothTube ξ hφ hcl).stage (ScalarSphere N)).support) : v = 0 :=
    fiberIncl_mem_support ξ hφ hcl h
  let a := supportPull (A := (fiberIncl (smoothTube ξ hφ hcl).Total z₀) ⁻¹'
    ((smoothTube ξ hφ hcl).stage (ScalarSphere N)).support)
      (fiberIncl (smoothTube ξ hφ hcl).Total z₀) (fun _ h ↦ h) (2 * R) s
  have h₁ : supportPull (A := {0}) ⟨_, hβ⟩ (fun _ h ↦ β.map_eq_zero_iff.1 (hS _ _ h)) (2 * R) a =
      c • fibreClass hG ℂ Γ := by
    refine (supportPull_comp _ _ _ _ _ _ (fun _ ↦ rfl) _ _).trans
      ((supportPull_restrictClass ξ hφ hcl D.incl_smul z₀ β hβ s).symm.trans ?_)
    exact (congrArg _ h).trans ((map_smul _ _ _).trans (congrArg (c • ·) hΓ))
  have h₂ : supportPull (A := {0}) ⟨_, hβ'⟩ (fun _ h ↦ β'.map_eq_zero_iff.1 (hS _ _ h)) (2 * R) a =
      c' • fibreClass hG' ℂ Γ' := by
    refine (supportPull_comp _ _ _ _ _ _ (fun _ ↦ rfl) _ _).trans
      ((supportPull_restrictClass ξ hφ hcl D'.incl_smul z₀ β' hβ' s).symm.trans ?_)
    exact (congrArg _ h').trans ((map_smul _ _ _).trans (congrArg (c' • ·) hΓ'))
  have h₃ := fibreClass_eq hG hG' (K := ℂ) Γ Γ' L Λ Λ' hΛ hΛ'
  have h₄ : c = c' * ((conjSign P (fun j : {j // η j ≠ 1} ↦ k j) *
      conjSign P (fun j : {j // η j ≠ 1} ↦ (k' ∘ ρ) j) *
        (SignType.sign (LinearMap.det L) : ℤ) : ℤ) : ℂ) := by
    refine (bijective_smul_fibreClass hG ℂ Γ).1 ?_
    change c • _ = (c' * _) • _
    refine h₁.symm.trans ((hcomp ℂ _ hS (2 * R) a).trans
      (h₂.trans ((congrArg (c' • ·) h₃).trans ?_)))
    exact ((mul_smul c' _ _).trans (congrArg (c' • ·) (Int.cast_smul_eq_zsmul ℂ _ _))).symm
  -- the signs
  have h₅ := conjSign_mul_prod_signOf hP hk hr hη
  have h₆ := conjSign_mul_prod_signOf (k := k' ∘ ρ) (r := D'.rank) hP (fun j ↦ hk' _) (fun i ↦ by
    rw [← hr' i, Finset.card_filter, Finset.card_filter]
    exact Equiv.sum_comp ρ fun j ↦ if k' j = i + 1 then 1 else 0) hη'
  have h₇ : ∏ j, signOf z ((k' ∘ ρ) j) = ∏ j, signOf z (k' j) :=
    Equiv.prod_comp ρ fun j ↦ signOf z (k' j)
  rw [← h₅, ← h₆, h₇, hsign, h₄]
  have h₈ : ((conjSign P (fun j : {j // η j ≠ 1} ↦ k j) : ℤ) : ℂ) *
      (conjSign P (fun j : {j // η j ≠ 1} ↦ k j) : ℤ) = 1 := by
    exact_mod_cast conjSign_mul_self P (fun j : {j // η j ≠ 1} ↦ k j)
  rw [Int.cast_mul, Int.cast_mul]
  generalize ((conjSign P (fun j : {j // η j ≠ 1} ↦ k j) : ℤ) : ℂ) = a₁ at h₈ ⊢
  generalize ((conjSign P (fun j : {j // η j ≠ 1} ↦ (k' ∘ ρ) j) : ℤ) : ℂ) = a₂
  generalize ((SignType.sign (LinearMap.det L) : ℤ) : ℂ) = a₃
  linear_combination (c' * a₂ * a₃ * ∏ j, signOf z (k j)) * h₈

end Comparison

end TopComb.GenusLocalization
