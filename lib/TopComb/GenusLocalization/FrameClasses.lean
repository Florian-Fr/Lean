module

public import TopComb.GenusLocalization.FibreSigns
public import TopComb.GenusLocalization.NormalBlocks
public import TopComb.GenusLocalization.RestrictedModels

/-!
# The class of a weight model in the coordinates of a weight frame

Let `B` be a set of fixed points of the circle in the fixed set `A` of `w`, let `ξ` be the normal
bundle of `A`, and let `W` be the splitting of `ξ` over `B` by weights. The splitting gives a class
of the tube of `B` in the total space of `ξ` over a stage. At a point `p` of `B` a weight frame of
`T_p M` gives coordinates `z ∈ ℂ^κ` of the fibre `ξ_p`. In these coordinates the map to the complex
vector bundle over the stage is complex linear up to the conjugation of the coordinates of the
weights `i` with `Im wⁱ < 0` (`TopComb.GenusLocalization.exists_frame_coordinates`).
-/

@[expose] public section

noncomputable section

open Set Function Manifold MulAction TauCeti Module Bundle Topology CategoryTheory

open scoped ContDiff Manifold ComplexConjugate Finset

namespace TopComb.GenusLocalization

open ComplexProjectionBundle StageLocalization StageTangent CircleSigns

variable {n : ℕ} {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] [MulAction Circle M]

/-- The restriction to a fibre as a pullback of classes with support. -/
theorem fibreThom_eq_supportPull {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {G : ComplexProjectionBundle X V} {r : ℕ}
    (hr : G.HasRank r) (K : Type) [CommRing K] (x : X) :
    hr.fibreThom K x = supportPull (A := {0}) (B := {z : G.Tot | z.vec = 0}) (G.fibreIncl x)
      (fun _ h ↦ Subtype.ext h) (2 * r) (hr.thomClass K) := by
  have h : G.fibrePairMap x = supportMap (A := {0}) (B := {z : G.Tot | z.vec = 0}) (G.fibreIncl x)
      fun _ h ↦ Subtype.ext h := pair_hom_ext fun _ ↦ (TopPair.ofSubsetMap_fst_apply _ _ _).symm
  rw [HasRank.fibreThom, h]
  rfl

section Part

variable [IsManifold IM 1 M] {E : CircleBundle M n} {T : TangentModel IM E} {p : M} {P : Set ℕ}
  {q : ℕ} {k : Fin q → ℕ} {b : Fin q → EuclideanSpace ℂ (Fin n)} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : ((Fin q → ℂ) × F) ≃L[ℝ] EM}

/-- The parts of the weights `i` with `wⁱ ≠ 1` depend only on the coordinates `j` with
`w^{k_j} ≠ 1`. -/
theorem IsTangentFrame.coordProj_eq_sum (he : IsTangentFrame T p P k b e) {w : Circle}
    {η : Fin q → ℂ} (hη : ∀ j, η j = ((w ^ signWeight P (k j) : Circle) : ℂ)) {i : ℕ} (hi : 0 < i)
    (hw : w ^ i ≠ 1) (a : EM) : coordProj E.weight {(i : ℤ)} (T.map (tangentAt IM p a)) =
      ∑ j : {j // η j ≠ 1}, if k j = i then
        conjCoord P (fun j : {j // η j ≠ 1} ↦ k j) (normalProj F η (e.symm a)) j • b j else 0 := by
  classical
  have h₁ := he.coordProj_map i hi (e.symm a)
  rw [e.apply_symm_apply] at h₁
  have h₂ (j : {j // ¬ η j ≠ 1}) : k j ≠ i := fun h ↦ j.2 (by
    rw [hη, h, signWeight]
    split_ifs
    · rw [zpow_neg, zpow_natCast]
      exact fun h' ↦ hw (inv_eq_one.1 (Circle.coe_injective (h'.trans Circle.coe_one.symm)))
    · rw [zpow_natCast]
      exact fun h' ↦ hw (Circle.coe_injective (h'.trans Circle.coe_one.symm)))
  rw [h₁, Finset.sum_filter, ← Fintype.sum_subtype_add_sum_subtype (fun j ↦ η j ≠ 1),
    add_eq_left.2 (Finset.sum_eq_zero fun j _ ↦ ite_eq_right (h₂ j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rw [conjCoord_apply, h]
    rfl
  · rfl

end Part

variable [IsManifold IM ∞ M] {E : CircleBundle M n} {T : TangentModel IM E}
  {EA : Type} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type} [TopologicalSpace A] [ChartedSpace HA A]
  [MulAction Circle A] [IsManifold IA ∞ A] {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  {HC : Type} [TopologicalSpace HC] {I₁ : ModelWithCorners ℝ EC HC} [ChartedSpace HC Circle]
  (ξ : SmoothGVectorBundle.{0, 0, 0} I₁ IA Circle A) {φ : ξ.Total → M}

/-- The vectors `β(z)` of the fibre of `ι^* ξ` over `x`, as points of the associated space, for a
continuous family `β(z)`. -/
def stageVector {B Z : Type} [TopologicalSpace B] [MulAction Circle B] [ContinuousSMul Circle B]
    [TopologicalSpace Z] {ι : C(B, A)} (hι : ∀ (g : Circle) x, ι (g • x) = g • ι x) {S : Type}
    [TopologicalSpace S] [MulAction Circle S] (s : S) (x : B) (β : Z → ξ.Fiber (ι x))
    (hβ : Continuous fun z ↦ (⟨ι x, β z⟩ : ξ.Total)) :
    C(Z, Stage S (restrictedTube ξ hι).Total) :=
  (fiberIncl (restrictedTube ξ hι).Total s).comp
    ⟨fun z ↦ RestrictedTotal.mk ξ hι x (β z),
      RestrictedTotal.continuous_iff.2 ⟨continuous_const, hβ⟩⟩

/-- The vertical derivative of a tube as a linear map from the fibre over `x` to `T_{f(x)} M`. -/
def tubeMap (IM : ModelWithCorners ℝ EM HM) (φ : ξ.Total → M) (x : A) : ξ.Fiber x →ₗ[ℝ] EM :=
  verticalMap (IA := IA) (IM := IM) φ x

omit [IsManifold IM ∞ M] [IsManifold IA ∞ A] in
variable {ξ} in
theorem tangentAt_tubeMap {f : A → M} (hφ : IsInvariantTube Circle IA IM f φ) (x : A)
    (v : ξ.Fiber x) :
    tangentAt IM (f x) (tubeMap ξ IM φ x v) = verticalDerivative IM φ ⟨x, v⟩ := by
  refine Eq.trans ?_ (verticalDerivative_eq (IA := IA) hφ.isLocalDiffeomorph.contMDiff x v).symm
  exact congrArg (fun p ↦ tangentAt IM p (tubeMap ξ IM φ x v)) (hφ.map_zero x).symm

omit [IsManifold IA ∞ A] in
/-- Only the zero vector gives a point of the zero section. -/
theorem stageVector_mem_support {B Z : Type} [TopologicalSpace B] [MulAction Circle B]
    [ContinuousSMul Circle B] [TopologicalSpace Z] {ι : C(B, A)}
    (hι : ∀ (g : Circle) x, ι (g • x) = g • ι x) {S : Type} [TopologicalSpace S]
    [MulAction Circle S] [ContinuousConstSMul Circle S] {s : S} {x : B} {β : Z → ξ.Fiber (ι x)}
    {hβ : Continuous fun z ↦ (⟨ι x, β z⟩ : ξ.Total)} {z : Z} :
    stageVector ξ hι s x β hβ z ∈ ((restrictedTube ξ hι).stage S).support ↔ β z = 0 :=
  ((restrictedTube ξ hι).stageMk_mem_support).trans (RestrictedTotal.mem_range_zero ξ hι _)

section Coordinates

/-- **The complex normal bundle over a stage**: the sum of the bundles `ν_i ⊗ Lⁱ` for the parts
`ν_i` of the weights `i = 1, …, m` with `wⁱ ≠ 1` of the restriction of `E` to `B`. -/
abbrev normalStageBundle (E : CircleBundle M n) {B : SubMulAction Circle M}
    (hB : ∀ (g : Circle) (x : B), g • x = x) (w : Circle) (m N : ℕ)
    [DecidablePred fun i : Fin m ↦ w ^ ((i : ℕ) + 1) ≠ 1] :=
  stageBundle hB (fun i : {i : Fin m // w ^ ((i : ℕ) + 1) ≠ 1} ↦
    ((E.restrict B).weightPart hB (((i : Fin m) : ℕ) + 1 : ℕ)).bundle)
      (fun i ↦ ((i : Fin m) : ℕ) + 1) N

variable {f : A → M} (hφ : IsInvariantTube Circle IA IM f φ) {w : Circle}
  {B : SubMulAction Circle M} [ContinuousSMul Circle B] (hB : ∀ (g : Circle) (x : B), g • x = x)
  {ι : C(B, A)}
  (hι : ∀ (g : Circle) x, ι (g • x) = g • ι x) (hfι : ∀ x, f (ι x) = x) {m : ℕ}
  [DecidablePred fun i : Fin m ↦ w ^ ((i : ℕ) + 1) ≠ 1]
  (W : WeightModel (restrictedTube ξ hι)
    (fun i : {i : Fin m // w ^ ((i : ℕ) + 1) ≠ 1} ↦ ((i : Fin m) : ℕ) + 1) (fun i ↦
      ((E.restrict B).weightPart hB (((i : Fin m) : ℕ) + 1 : ℕ)).bundle))
  (hW : ∀ i (q : RestrictedTotal ξ hι), W.map i q =
    coordProj E.weight {((((i : Fin m) : ℕ) + 1 : ℕ) : ℤ)}
      (T.map (verticalDerivative IM φ (RestrictedTotal.toTotal ξ hι q))))

include hφ hfι hW

omit [IsManifold IA ∞ A] in
/-- **The splitting in the coordinates of a frame.** Let `β : ℂ^κ → ξ_p` be an isomorphism such that
`β(z)` has the coordinates `R(z)` with respect to a weight frame at `p`. Then the map from `ξ_p`
to the complex vector bundle over a stage is complex linear in `C(R(z))`, where `C` is the
conjugation of the coordinates of the weights in `P`. -/
theorem exists_frame_coordinates (N : ℕ) (z₀ : ScalarSphere N) {x : B} {P : Set ℕ} {q : ℕ}
    {k : Fin q → ℕ} {b : Fin q → EuclideanSpace ℂ (Fin n)} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e : ((Fin q → ℂ) × F) ≃L[ℝ] EM} (he : IsTangentFrame T (x : M) P k b e)
    {η : Fin q → ℂ} (hη : ∀ j, η j = ((w ^ signWeight P (k j) : Circle) : ℂ))
    (β : NormalCoord η ≃ₗ[ℝ] ξ.Fiber (ι x))
    (hβ : Continuous fun z ↦ (⟨ι x, β z⟩ : ξ.Total)) (R : NormalCoord η →ₗ[ℝ] NormalCoord η)
    (hR : Surjective R)
    (hβR : ∀ z, normalProj F η (e.symm (tubeMap ξ IM φ (ι x) (β z))) = R z) :
    ∃ (Γ : NormalCoord η ≃ₗ[ℝ] (normalStageBundle E hB w m N).fiber (stageMk (z₀, x)))
      (Λ : NormalCoord η →ₗ[ℂ] (normalStageBundle E hB w m N).fiber (stageMk (z₀, x))),
      (∀ z, Λ (conjCoord P (fun j : {j // η j ≠ 1} ↦ k j) (R z)) = Γ z) ∧
        ∀ z, W.toBundle hB N (stageVector ξ hι z₀ x β hβ z) =
          (normalStageBundle E hB w m N).fibreIncl (stageMk (z₀, x)) (Γ z) := by
  classical
  let G := normalStageBundle E hB w m N
  let κ := {i : Fin m // w ^ ((i : ℕ) + 1) ≠ 1}
  let a (i : κ) := powerCoord N (((i : Fin m) : ℕ) + 1) B (z₀, x)
  let C := conjCoord P (fun j : {j // η j ≠ 1} ↦ k j)
  -- the complex linear map
  let l (i : κ) : NormalCoord η →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    ∑ j : {j // η j ≠ 1}, if k j = ((i : Fin m) : ℕ) + 1 then
      (LinearMap.proj j : NormalCoord η →ₗ[ℂ] ℂ).smulRight (b j) else 0
  have hl (i : κ) (c) : l i c = ∑ j : {j // η j ≠ 1},
      if k j = ((i : Fin m) : ℕ) + 1 then c j • b j else 0 := by
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> rfl
  let Λ₀ : NormalCoord η →ₗ[ℂ] PiLp 2 fun _ : κ ↦ PiLp 2 fun _ : Fin (N + 1) ↦
      EuclideanSpace ℂ (Fin n) :=
    { toFun := fun c ↦ WithLp.toLp 2 fun i ↦ tensorVec (a i) (l i c)
      map_add' := fun c c' ↦ by
        ext i : 2
        refine (congrArg (a i _ • ·) (map_add (l i) c c')).trans (smul_add _ _ _)
      map_smul' := fun c c' ↦ by
        ext i : 2
        refine (congrArg (a i _ • ·) (map_smul (l i) c c')).trans (smul_comm _ _ _) }
  have key (z) : (W.toBundle hB N (stageVector ξ hι z₀ x β hβ z)).vec = Λ₀ (C (R z)) := by
    ext i : 1
    change tensorVec (a i) (W.map i (RestrictedTotal.mk ξ hι x (β z))) = tensorVec (a i) _
    refine congrArg (tensorVec (a i)) ((hW i _).trans ?_)
    have h₁ := he.coordProj_eq_sum hη (Nat.succ_pos (i : Fin m)) i.2 (tubeMap ξ IM φ (ι x) (β z))
    rw [hβR] at h₁
    rw [hl, ← h₁]
    refine congrArg (fun p ↦ coordProj E.weight _ (T.map p)) ?_
    refine (tangentAt_tubeMap hφ (ι x) (β z)).symm.trans ?_
    rw [hfι]
  have hpt (z) : (W.toBundle hB N (stageVector ξ hι z₀ x β hβ z)).pt = stageMk (z₀, x) := rfl
  have hmem (c) : Λ₀ c ∈ G.fiber (stageMk (z₀, x)) := by
    obtain ⟨c, rfl⟩ := C.surjective c
    obtain ⟨z, rfl⟩ := hR c
    rw [← key, ← hpt z]
    exact Tot.vec_mem _
  let Λ : NormalCoord η →ₗ[ℂ] G.fiber (stageMk (z₀, x)) := Λ₀.codRestrict _ hmem
  let γ : NormalCoord η →ₗ[ℝ] G.fiber (stageMk (z₀, x)) :=
    Λ.restrictScalars ℝ ∘ₗ C.toLinearMap ∘ₗ R
  have hγ (z) : W.toBundle hB N (stageVector ξ hι z₀ x β hβ z) = G.fibreIncl _ (γ z) :=
    Tot.ext (hpt z) (key z)
  have hb : Bijective γ := by
    constructor
    · intro z z' h
      have h₁ := (W.bijective_toBundle hB N).1 ((hγ z).trans ((congrArg _ h).trans (hγ z').symm))
      obtain ⟨g, hg⟩ := Quotient.exact h₁
      have hg₁ : g • z₀ = z₀ := congrArg Prod.fst hg
      have hg₂ : g = 1 := by
        obtain ⟨l, hl⟩ : ∃ l, z₀.vec l ≠ 0 := by
          by_contra! H
          have h₂ := z₀.norm_vec
          rw [show z₀.vec = 0 from PiLp.ext H, norm_zero] at h₂
          exact zero_ne_one h₂
        have h₃ : (g : ℂ) * z₀.vec l = z₀.vec l :=
          congrArg (fun z : ScalarSphere N ↦ z.vec l) hg₁
        exact Circle.coe_injective ((mul_eq_right₀ hl).1 h₃)
      have hg₃ : g • RestrictedTotal.mk ξ hι x (β z') = RestrictedTotal.mk ξ hι x (β z) :=
        congrArg Prod.snd hg
      rw [hg₂, one_smul] at hg₃
      have h₂ : (⟨ι x, β z'⟩ : ξ.Total) = ⟨ι x, β z⟩ :=
        congrArg (RestrictedTotal.toTotal ξ hι) hg₃
      exact β.injective (TotalSpace.mk_injective _ h₂).symm
    · intro v
      obtain ⟨y, hy⟩ := (W.bijective_toBundle hB N).2 (G.fibreIncl _ v)
      induction y using Quotient.inductionOn with | _ y
      obtain ⟨g, hg⟩ := Quotient.exact (congrArg Tot.pt hy)
      obtain ⟨y₁, ⟨⟨x', ⟨y', v'⟩⟩, h'⟩⟩ := y
      obtain rfl : y' = ι x' := h'
      obtain rfl : g • z₀ = y₁ := congrArg Prod.fst hg
      obtain rfl : x = x' := (hB g x).symm.trans (congrArg Prod.snd hg)
      let q : RestrictedTotal ξ hι := g⁻¹ • RestrictedTotal.mk ξ hι x v'
      obtain ⟨u, hu⟩ : ∃ u, RestrictedTotal.mk ξ hι x u = q := by
        have hq : RestrictedTotal.base ξ hι q = g⁻¹ • x := rfl
        generalize q = q at hq ⊢
        obtain ⟨⟨x', ⟨y', u⟩⟩, h'⟩ := q
        obtain rfl : y' = ι x' := h'
        obtain rfl : x' = x := hq.trans (hB g⁻¹ x)
        exact ⟨u, rfl⟩
      obtain ⟨z, rfl⟩ := β.surjective u
      refine ⟨z, ?_⟩
      have h₁ : W.toBundle hB N (stageVector ξ hι z₀ x β hβ z) = G.fibreIncl _ v := by
        rw [← hy]
        refine congrArg (W.toBundle hB N) (Quotient.sound ⟨g⁻¹, Prod.ext ?_ hu.symm⟩)
        exact inv_smul_smul g z₀
      exact Subtype.ext (congrArg Tot.vec ((hγ z).symm.trans h₁))
  exact ⟨LinearEquiv.ofBijective γ hb, Λ, fun _ ↦ rfl, hγ⟩

omit [IsManifold IA ∞ A] in
/-- **The class of the splitting in the coordinates of a frame.** In the situation of
`exists_frame_coordinates` the pullback of the class of the tube along `β` is the class of an
isomorphism `Γ` such that `Γ(z)` is complex linear in `C(R(z))`. -/
theorem exists_supportPull_thom (N : ℕ) (z₀ : ScalarSphere N) {x : B} {P : Set ℕ} {q : ℕ}
    {k : Fin q → ℕ} {b : Fin q → EuclideanSpace ℂ (Fin n)} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e : ((Fin q → ℂ) × F) ≃L[ℝ] EM} (he : IsTangentFrame T (x : M) P k b e)
    {η : Fin q → ℂ} (hη : ∀ j, η j = ((w ^ signWeight P (k j) : Circle) : ℂ))
    (β : NormalCoord η ≃ₗ[ℝ] ξ.Fiber (ι x))
    (hβ : Continuous fun z ↦ (⟨ι x, β z⟩ : ξ.Total)) (R : NormalCoord η →ₗ[ℝ] NormalCoord η)
    (hR : Surjective R)
    (hβR : ∀ z, normalProj F η (e.symm (tubeMap ξ IM φ (ι x) (β z))) = R z) {r : ℕ}
    (hr : (normalStageBundle E hB w m N).HasRank r) (K : Type) [CommRing K] :
    ∃ (Γ : NormalCoord η ≃ₗ[ℝ] (normalStageBundle E hB w m N).fiber (stageMk (z₀, x)))
      (Λ : NormalCoord η →ₗ[ℂ] (normalStageBundle E hB w m N).fiber (stageMk (z₀, x))),
      (∀ z, Λ (conjCoord P (fun j : {j // η j ≠ 1} ↦ k j) (R z)) = Γ z) ∧
        supportPull (A := {0}) (stageVector ξ hι z₀ x β hβ)
          (fun _ h ↦ β.map_eq_zero_iff.1 ((stageVector_mem_support ξ hι).1 h)) (2 * r)
            (W.thom hB N hr K) = fibreClass hr K Γ := by
  obtain ⟨Γ, Λ, h, hΓ⟩ := exists_frame_coordinates ξ hφ hB hι hfι W hW N z₀ he hη β hβ R hR hβR
  refine ⟨Γ, Λ, h, ?_⟩
  let g : C(NormalCoord η, (normalStageBundle E hB w m N).fiber (stageMk (z₀, x))) :=
    ⟨Γ, Γ.toLinearMap.continuous_of_finiteDimensional⟩
  let l := ((normalStageBundle E hB w m N).fibreIncl (stageMk (z₀, x))).comp g
  have hl (z) (hz : l z ∈ {z : (normalStageBundle E hB w m N).Tot | z.vec = 0}) :
      z ∈ ({0} : Set (NormalCoord η)) := Γ.map_eq_zero_iff.1 (Subtype.ext hz)
  rw [fibreClass, fibreThom_eq_supportPull]
  exact (supportPull_comp (W.toBundle hB N) (W.mem_support_of_toBundle hB N) _ _ l hl hΓ _ _).trans
    (supportPull_comp ((normalStageBundle E hB w m N).fibreIncl (stageMk (z₀, x)))
      (fun _ h ↦ Subtype.ext h) g _ l hl (fun _ ↦ rfl) _ _).symm

end Coordinates

end TopComb.GenusLocalization
