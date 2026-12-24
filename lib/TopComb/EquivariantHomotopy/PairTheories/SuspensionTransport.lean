module

public import TopComb.EquivariantHomotopy.StableSplitting.WeylSplitting

/-!
# Suspension and change of groups

The suspension maps `σ_A : ω₀ᴳ(X; Y) → ω₀ᴳ(S^A ∧ X; S^A ∧ Y)` are compatible with the maps between
stable homotopy groups of different groups (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
Section II.6):

* `TopComb.StableClasses.res_suspend`: with the restriction to a subgroup;
* `TopComb.StableClasses.infl_suspend`: with the inflation along a homomorphism;
* `TopComb.StableClasses.wirthmuller_suspend`: with the map `w : ω₀ᴴ(X; Y) → ω₀ᴳ(X; G₊ ∧_H Y)` of
  (6.13), for a finite group `G`;
* `TopComb.StableClasses.splitting_suspend`: with the maps `ω₀ᵂ(T'; Q) → ω₀ᴳ(T; Y)` from which the
  splitting maps `ζ_H` of p. 153 are formed.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti

namespace TopComb

/-! ### Restriction -/

section Restriction

variable {G : Type*} [Group G] (H : Subgroup G) {X Y : Type*} [TopologicalSpace X] [MulAction G X]
  {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [DistribMulAction G A]

section Points

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V]

variable (hx₀) in
theorem toRes_insertPoint (a : A) (z : RepSuspension G V hx₀) :
    (repSmashMap (resFix H (suspBase A hx₀)) (suspBase A (resFix H hx₀)) V (toRes H hx₀ A)).1
      ((toRes H (suspBase A hx₀) V).1 (insertPoint hx₀ a z)) =
        insertPoint (resFix H hx₀) a ((toRes H hx₀ V).1 z) := by
  induction z using RepSuspension.induction with
  | hbase =>
    rw [insertPoint_base, (toRes H (suspBase A hx₀) V).2, (toRes H hx₀ V).2]
    exact (insertPoint_base (resFix H hx₀) a).symm
  | hmk v x =>
    rw [insertPoint_mk]
    exact (insertPoint_mk (resFix H hx₀) a v x).symm

variable (hx₀) in
theorem ofRes_insertPoint (a : A) (z : RepSuspension G V hx₀) :
    (repSmashMap (suspBase A (resFix H hx₀)) (resFix H (suspBase A hx₀)) V (ofRes H hx₀ A)).1
      (insertPoint (resFix H hx₀) a ((toRes H hx₀ V).1 z)) =
        (toRes H (suspBase A hx₀) V).1 (insertPoint hx₀ a z) := by
  induction z using RepSuspension.induction with
  | hbase =>
    rw [insertPoint_base, (toRes H (suspBase A hx₀) V).2, (toRes H hx₀ V).2]
    exact congrArg (repSmashMap (suspBase A (resFix H hx₀)) (resFix H (suspBase A hx₀)) V
      (ofRes H hx₀ A)).1 (insertPoint_base (resFix H hx₀) a)
  | hmk v x =>
    rw [insertPoint_mk]
    exact congrArg (repSmashMap (suspBase A (resFix H hx₀)) (resFix H (suspBase A hx₀)) V
      (ofRes H hx₀ A)).1 (insertPoint_mk (resFix H hx₀) a v x)

end Points

/-- **Restriction commutes with suspension**: `res_H σ_A = σ_A res_H`. -/
theorem StableClasses.res_suspend (z : StableClasses hx₀ hy₀) :
    res H (StableClasses.suspend A z) = StableClasses.map (toRes H hx₀ A) (ofRes H hy₀ A)
      (StableClasses.suspend A (res H z)) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [suspend_stableClass, res_stableClass, res_stableClass, suspend_stableClass]
  refine Eq.trans (congrArg stableClass ?_) (map_stableClass_of _ _ _).symm
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext
      fun y ↦ ?_))
    obtain ⟨y, rfl⟩ : ∃ y', (toRes H (suspBase A hx₀) M.Space).1 y' = y := ⟨_, toRes_ofRes H _ y⟩
    obtain ⟨a, u, rfl⟩ := exists_insertPoint_eq hx₀ y
    refine (resMap_toRes H _ _).trans ?_
    refine (congrArg (toRes H (suspBase A hy₀) M.Space).1 (suspendMap_insertPoint f a u)).trans ?_
    refine (ofRes_insertPoint H (hx₀ := hy₀) A a (f.1 u)).symm.trans ?_
    have h1 := (congrArg (insertPoint (resFix H hy₀) a) (resMap_toRes H f u).symm).trans
      ((suspendMap_insertPoint (resMap H f) a _).symm.trans
        (congrArg (suspendMap A (resMap H f)).1 (toRes_insertPoint H hx₀ A a u).symm))
    exact congrArg (repSmashMap (suspBase A (resFix H hy₀)) (resFix H (suspBase A hy₀)) M.Space
      (ofRes H hy₀ A)).1 h1

end Restriction

/-! ### Inflation -/

section Inflation

variable {K W : Type*} [Group K] [Group W] {φ : K →* W} {X Y : Type*} [TopologicalSpace X]
  [MulAction W X] {x₀ : X} {hx₀ : ∀ w : W, w • x₀ = x₀} [TopologicalSpace Y] [MulAction W Y]
  {y₀ : Y} {hy₀ : ∀ w : W, w • y₀ = y₀} {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [DistribMulAction W A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] [DistribMulAction K B] (k : B ≃ₗ[ℝ] A)
  (hk : ∀ (g : K) b, k (g • b) = φ g • k b)

/-- The homeomorphism `S^B ≅ S^A` of a linear isomorphism. -/
def onePointIso : OnePoint B ≃ₜ OnePoint A :=
  k.toContinuousLinearEquiv.toHomeomorph.onePointCongr

omit [FiniteDimensional ℝ A] in
theorem onePointIso_infty : onePointIso k ∞ = ∞ := rfl

omit [FiniteDimensional ℝ A] in
theorem onePointIso_coe (b : B) : onePointIso k (b : OnePoint B) = (k b : OnePoint A) := rfl

omit [FiniteDimensional ℝ A] in
include hk in
theorem onePointIso_smul (g : K) (b : OnePoint B) :
    onePointIso k (g • b) = φ g • onePointIso k b := by
  cases b with
  | infty => rfl
  | coe b => exact congrArg OnePoint.some (hk g b)

variable (hx₀) in
/-- The `K`-map `S^B ∧ X → S^A ∧ X` of an isomorphism `B ≅ A` of `K`-representations, where the
target is the inflation of a `W`-space. -/
def inflSphere : PointedEquivariantMap K (RepSuspension K B (Inflated.fix (φ := φ) hx₀))
    (Inflated φ (RepSuspension W A hx₀)) Smash.base (Inflated.of φ Smash.base) :=
  ⟨⟨(smashFun (hs₀ := onePoint_smul_infty) (hs₀' := onePoint_smul_infty) (Inflated.fix (φ := φ) hx₀)
      hx₀ (onePointIso k : C(OnePoint B, OnePoint A)) (ContinuousMap.id X) rfl rfl :
        C(RepSuspension K B (Inflated.fix (φ := φ) hx₀), RepSuspension W A hx₀)), fun g z ↦ by
    induction z using Smash.mk_induction with
    | h b x =>
      exact congrArg (fun a ↦ (Smash.mk a (φ g • (show X from x)) : RepSuspension W A hx₀))
        (onePointIso_smul k hk g b)⟩, rfl⟩

variable (hx₀) in
/-- The inverse of `inflSphere`. -/
def inflSphereInv : PointedEquivariantMap K (Inflated φ (RepSuspension W A hx₀))
    (RepSuspension K B (Inflated.fix (φ := φ) hx₀)) (Inflated.of φ Smash.base) Smash.base :=
  ⟨⟨(smashFun (hs₀ := onePoint_smul_infty) (hs₀' := onePoint_smul_infty) hx₀
      (Inflated.fix (φ := φ) hx₀) ((onePointIso k).symm : C(OnePoint A, OnePoint B))
        (ContinuousMap.id X) rfl rfl :
        C(RepSuspension W A hx₀, RepSuspension K B (Inflated.fix (φ := φ) hx₀))), fun g z ↦ by
    obtain ⟨z, rfl⟩ : ∃ z', Inflated.of φ z' = z := ⟨z, rfl⟩
    induction z using Smash.mk_induction with
    | h a x =>
      obtain ⟨b, rfl⟩ := (onePointIso k).surjective a
      have h1 : (onePointIso k).symm (φ g • onePointIso k b) = g • b := by
        rw [← onePointIso_smul k hk, Homeomorph.symm_apply_apply]
      have h2 : (onePointIso k).symm (onePointIso k b) = b := Homeomorph.symm_apply_apply _ b
      exact (congrArg (fun b ↦ (Smash.mk b (Inflated.of φ (φ g • x)) :
        RepSuspension K B (Inflated.fix (φ := φ) hx₀))) h1).trans
          (congrArg (fun b ↦ g • (Smash.mk b (Inflated.of φ x) :
            RepSuspension K B (Inflated.fix (φ := φ) hx₀))) h2.symm)⟩, rfl⟩

omit [FiniteDimensional ℝ A] in
theorem inflSphere_mk (b : OnePoint B) (x : X) :
    (inflSphere hx₀ k hk).1 (Smash.mk b (Inflated.of φ x)) =
      Inflated.of φ (Smash.mk (onePointIso k b) x) := rfl

omit [FiniteDimensional ℝ A] in
theorem inflSphereInv_mk (b : OnePoint B) (x : X) :
    (inflSphereInv hx₀ k hk).1 (Inflated.of φ (Smash.mk (onePointIso k b) x)) =
      Smash.mk b (Inflated.of φ x) :=
  congrArg (fun b ↦ (Smash.mk b (Inflated.of φ x) :
    RepSuspension K B (Inflated.fix (φ := φ) hx₀))) (Homeomorph.symm_apply_apply (onePointIso k) b)

section Points

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction W V]

variable (hx₀) in
theorem inflSphereInv_insertPoint (b : B) (z : RepSuspension W V hx₀) :
    (repSmashMap (Inflated.fix (φ := φ) (suspBase A hx₀)) (suspBase B (Inflated.fix (φ := φ) hx₀))
      (Inflated φ V) (inflSphereInv hx₀ k hk)).1 ((toInfl φ (suspBase A hx₀) V).1
        (Inflated.of φ (insertPoint hx₀ (k b) z))) =
          insertPoint (Inflated.fix (φ := φ) hx₀) b ((toInfl φ hx₀ V).1 (Inflated.of φ z)) := by
  induction z using RepSuspension.induction with
  | hbase =>
    rw [insertPoint_base]
    exact (insertPoint_base (Inflated.fix (φ := φ) hx₀) b).symm
  | hmk v x =>
    rw [insertPoint_mk]
    refine Eq.trans ?_ (insertPoint_mk (Inflated.fix (φ := φ) hx₀) b (Inflated.of φ v)
      (Inflated.of φ x)).symm
    exact congrArg (Smash.mk ((Inflated.of φ v : Inflated φ V) : OnePoint (Inflated φ V)))
      (inflSphereInv_mk k hk (b : OnePoint B) x)

variable (hx₀) in
theorem inflSphere_insertPoint (b : B) (z : RepSuspension W V hx₀) :
    (repSmashMap (suspBase B (Inflated.fix (φ := φ) hx₀)) (Inflated.fix (φ := φ) (suspBase A hx₀))
      (Inflated φ V) (inflSphere hx₀ k hk)).1 (insertPoint (Inflated.fix (φ := φ) hx₀) b
        ((toInfl φ hx₀ V).1 (Inflated.of φ z))) = (toInfl φ (suspBase A hx₀) V).1
          (Inflated.of φ (insertPoint hx₀ (k b) z)) := by
  induction z using RepSuspension.induction with
  | hbase =>
    rw [insertPoint_base]
    exact congrArg (repSmashMap (suspBase B (Inflated.fix (φ := φ) hx₀))
      (Inflated.fix (φ := φ) (suspBase A hx₀)) (Inflated φ V) (inflSphere hx₀ k hk)).1
        (insertPoint_base (Inflated.fix (φ := φ) hx₀) b)
  | hmk v x =>
    rw [insertPoint_mk]
    exact congrArg (repSmashMap (suspBase B (Inflated.fix (φ := φ) hx₀))
      (Inflated.fix (φ := φ) (suspBase A hx₀)) (Inflated φ V) (inflSphere hx₀ k hk)).1
        (insertPoint_mk (Inflated.fix (φ := φ) hx₀) b (Inflated.of φ v) (Inflated.of φ x))

end Points

/-- **Inflation commutes with suspension.** -/
theorem StableClasses.infl_suspend (z : StableClasses hx₀ hy₀) :
    infl φ (StableClasses.suspend A z) = StableClasses.map (inflSphereInv hx₀ k hk)
      (inflSphere hy₀ k hk) (StableClasses.suspend B (infl φ z)) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [suspend_stableClass, infl_stableClass, infl_stableClass,
    suspend_stableClass B (V := Inflated φ M.Space)]
  refine Eq.trans (congrArg stableClass ?_)
    (map_stableClass_of (V := Inflated φ M.Space) _ _ _).symm
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext
      fun y ↦ ?_))
    obtain ⟨y, rfl⟩ : ∃ y' : RepSuspension W M.Space (suspBase A hx₀),
      (toInfl φ (suspBase A hx₀) M.Space).1 (Inflated.of φ y') = y := ⟨_, toInfl_ofInfl φ _ y⟩
    obtain ⟨a, u, rfl⟩ := exists_insertPoint_eq hx₀ y
    obtain ⟨b, rfl⟩ := k.surjective a
    refine (inflMap_toInfl φ _ _).trans ?_
    refine (congrArg (fun z ↦ (toInfl φ (suspBase A hy₀) M.Space).1 (Inflated.of φ z))
      (suspendMap_insertPoint f (k b) u)).trans ?_
    refine (inflSphere_insertPoint hy₀ k hk b (f.1 u)).symm.trans ?_
    have h1 := (congrArg (insertPoint (Inflated.fix (φ := φ) hy₀) b)
      (inflMap_toInfl φ f u).symm).trans ((suspendMap_insertPoint (inflMap φ f) b _).symm.trans
        (congrArg (suspendMap B (inflMap φ f)).1 (inflSphereInv_insertPoint hx₀ k hk b u).symm))
    exact congrArg (repSmashMap (suspBase B (Inflated.fix (φ := φ) hy₀))
      (Inflated.fix (φ := φ) (suspBase A hy₀)) (Inflated φ M.Space) (inflSphere hy₀ k hk)).1 h1

end Inflation

/-! ### The Wirthmüller map -/

section Wirthmuller

variable {G : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {H : Subgroup G} {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀} {Y : Type*} [TopologicalSpace Y] [MulAction H Y]
  [ContinuousConstSMul H Y] {y₀ : Y} {hy₀ : ∀ h : H, h • y₀ = y₀} (A : Type*)
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G A]
  [ContinuousConstSMul G A]

omit [Finite G] in
variable (hy₀) in
/-- The projection of `G₊ ∧_H (S^A ∧ Y) ≅ S^A ∧ (G₊ ∧_H Y)` is `S^A ∧ p`. -/
theorem inducedProjection_comp_smashInduced :
    have := continuousConstSMul_repSuspension (G := G) hy₀ A
    ((inducedProjection (G := G) (suspBase A hy₀)).comp ((smashInduced hy₀ A).res H)).comp
      (ofRes H PointedInduced.smul_base A) =
        repSmashMap (resFix H PointedInduced.smul_base) hy₀ A (inducedProjection hy₀) := by
  intro _
  exact Smash.map_ext fun a z ↦ by
    have h0 (z) (hz : z = PointedInduced.base) :
        (inducedProjection (G := G) (suspBase A hy₀)).1 ((smashInduced (G := G) hy₀ A).1
          (Smash.mk a z)) = Smash.mk a ((inducedProjection (G := G) hy₀).1 z) := by
      rw [hz, (inducedProjection (G := G) hy₀).2]
      refine (congrArg (fun z ↦ (inducedProjection (G := G) (suspBase A hy₀)).1
        ((smashInduced (G := G) hy₀ A).1 z)) (Smash.mk_right a)).trans ?_
      rw [(smashInduced (G := G) hy₀ A).2, (inducedProjection (G := G) (suspBase A hy₀)).2]
      exact (Smash.mk_right a).symm
    induction z using Collapse.induction with
    | hpt => exact h0 _ rfl
    | hmk z =>
      induction z using TwistedProduct.ind with
      | hp g y =>
        refine (congrArg (inducedProjection (G := G) (suspBase A hy₀)).1
          (smashInduced_mk hy₀ A a g y)).trans ?_
        by_cases hg : g ∈ H
        · refine (inducedProjection_mk_of_mem (suspBase A hy₀) ⟨g, hg⟩ _).trans ?_
          refine Eq.trans ?_ (congrArg (Smash.mk a)
            (inducedProjection_mk_of_mem hy₀ ⟨g, hg⟩ y)).symm
          exact congrArg (fun a ↦ (Smash.mk a ((⟨g, hg⟩ : H) • y) : RepSuspension H A hy₀))
            (smul_inv_smul g a)
        · refine (inducedProjection_mk_of_notMem (suspBase A hy₀) hg _).trans ?_
          exact ((congrArg (Smash.mk a) (inducedProjection_mk_of_notMem hy₀ hg y)).trans
            (Smash.mk_right a)).symm

/-- **The map** `w` **commutes with suspension.** -/
theorem StableClasses.wirthmuller_suspend (z : StableClasses (resFix H hx₀) hy₀) :
    have := continuousSMul_repSuspension A hx₀
    have := continuousConstSMul_repSuspension (G := G) hy₀ A
    wirthmuller H (hx₀ := suspBase A hx₀) (hy₀ := suspBase A hy₀) (StableClasses.map
      (toRes H hx₀ A) (.id H (Smash.base : RepSuspension H A hy₀)) (StableClasses.suspend A z)) =
        StableClasses.map (.id G _) (smashInduced hy₀ A)
          (StableClasses.suspend A (wirthmuller H (hx₀ := hx₀) z)) := by
  intro _ _
  refine projectedEquiv.injective ((projectedEquiv_wirthmuller _).trans ?_)
  rw [projectedEquiv_apply, res_map, map_map, res_suspend, map_map,
    inducedProjection_comp_smashInduced]
  have h1 : StableClasses.suspend A z = StableClasses.map
      (repSmashMap (resFix H hx₀) (resFix H hx₀) A (.id H x₀))
        (repSmashMap (resFix H PointedInduced.smul_base) hy₀ A (inducedProjection hy₀))
          (StableClasses.suspend A (res H (wirthmuller H (hx₀ := hx₀) z))) :=
    (congrArg (StableClasses.suspend A) ((projectedEquiv_wirthmuller (hx₀ := hx₀) z).symm.trans
      (projectedEquiv_apply _))).trans (StableClasses.suspend_map A _ _ _)
  rw [h1, map_map, repSmashMap_id]
  rfl

end Wirthmuller

/-! ### The splitting maps -/

namespace StableClasses

variable {G : Type*} [Group G] {H : Subgroup G} [Finite G] [TopologicalSpace G]
  [DiscreteTopology G]
  {T T' S S' Q Y : Type*} [TopologicalSpace T] [MulAction G T] [ContinuousConstSMul G T] {t₀ : T}
  {ht₀ : ∀ g : G, g • t₀ = t₀} [TopologicalSpace T'] [MulAction (NormalizerQuotient H) T']
  {t₀' : T'} {ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀'}
  [TopologicalSpace S] [MulAction G S] [ContinuousConstSMul G S] {s₀ : S}
  {hs₀ : ∀ g : G, g • s₀ = s₀} [TopologicalSpace S'] [MulAction (NormalizerQuotient H) S']
  {s₀' : S'} {hs₀' : ∀ w : NormalizerQuotient H, w • s₀' = s₀'}
  [TopologicalSpace Q] [MulAction (NormalizerQuotient H) Q]
  [ContinuousConstSMul (NormalizerQuotient H) Q] {q₀ : Q}
  {hq₀ : ∀ w : NormalizerQuotient H, w • q₀ = q₀}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}

local notation "𝒩" => Subgroup.normalizer (H : Set G)

/-- Naturality of the maps `ω₀ᵂ(T'; Q) → ω₀ᴳ(T; Y)` in `T` and `T'`. -/
theorem map_left_splitting {p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀
      (Inflated.of (weylProj H) t₀')}
    {p' : PointedEquivariantMap 𝒩 S (Inflated (weylProj H) S') s₀ (Inflated.of (weylProj H) s₀')}
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀)
    (α : PointedEquivariantMap G S T s₀ t₀)
    (α' : PointedEquivariantMap (NormalizerQuotient H) S' T' s₀' t₀')
    (h : p.comp (α.res 𝒩) = (α'.infl (weylProj H)).comp p') (z : StableClasses ht₀' hq₀) :
    StableClasses.map α (.id G y₀) (splitting p c z : StableClasses ht₀ hy₀) =
      (splitting p' c (StableClasses.map α' (.id _ q₀) z : StableClasses hs₀' hq₀) :
        StableClasses hs₀ hy₀) := by
  rw [splitting_apply, splitting_apply, infl_map, map_map]
  have h1 : (StableClasses.map p' (.id 𝒩 _) (StableClasses.map (α'.infl (weylProj H))
      ((PointedEquivariantMap.id (NormalizerQuotient H) q₀).infl (weylProj H))
        (infl (weylProj H) z) : StableClasses (Inflated.fix (φ := weylProj H) hs₀')
          (Inflated.fix (φ := weylProj H) hq₀)) :
      StableClasses (resFix 𝒩 hs₀) (Inflated.fix (φ := weylProj H) hq₀)) =
        StableClasses.map (α.res 𝒩) (.id 𝒩 _) (StableClasses.map p (.id 𝒩 _)
          (infl (weylProj H) z) :
            StableClasses (resFix 𝒩 ht₀) (Inflated.fix (φ := weylProj H) hq₀)) := by
    rw [map_map, map_map, h]
    rfl
  rw [h1, wirthmuller_map, map_map]
  refine congrArg (StableClasses.map _ · _) (Subtype.ext (EquivariantMap.ext fun x ↦ ?_))
  refine congrArg (PointedInduced.extend hy₀ c).1 (Eq.symm ?_)
  induction x using Collapse.induction with
  | hmk x =>
    induction x using TwistedProduct.ind with
    | hp g q => exact inducedMap_mk _ g q
  | hpt => rfl

/-- **The maps** `ω₀ᵂ(T'; Q) → ω₀ᴳ(T; Y)` **commute with the suspension maps** `σ₁`, where the
sphere `Sᵐ` carries the trivial action. -/
theorem splitting_suspend (m : ℕ)
    (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀ (Inflated.of (weylProj H) t₀'))
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀)
    (p' : PointedEquivariantMap 𝒩 (RepSuspension G (TrivialRep G m) ht₀) (Inflated (weylProj H)
      (RepSuspension (NormalizerQuotient H) (TrivialRep (NormalizerQuotient H) m) ht₀'))
        Smash.base (Inflated.of (weylProj H) Smash.base))
    (hp : ∀ (s : OnePoint (Fin m → ℝ)) (t : T), p'.1 (Smash.mk (show OnePoint (TrivialRep G m) from
      s) t) = Inflated.of (weylProj H) (Smash.mk (show OnePoint
        (TrivialRep (NormalizerQuotient H) m) from s) (show T' from p.1 t)))
    (z : StableClasses ht₀' hq₀) :
    have := continuousSMul_repSuspension (TrivialRep G m) ht₀
    have := continuousSMul_repSuspension (TrivialRep G m) hy₀
    have := continuousSMul_repSuspension (TrivialRep (NormalizerQuotient H) m) hq₀
    StableClasses.suspend (TrivialRep G m) (splitting p c z : StableClasses ht₀ hy₀) =
      (splitting p' (sphereInflated hq₀ hy₀ m c)
        (StableClasses.suspend (TrivialRep (NormalizerQuotient H) m) z) :
          StableClasses (trivialBase m ht₀) (trivialBase m hy₀)) := by
  intro _ _ _
  let k : TrivialRep G m ≃ₗ[ℝ] TrivialRep (NormalizerQuotient H) m :=
    LinearEquiv.refl ℝ (Fin m → ℝ)
  have hk : ∀ (g : 𝒩) (b : TrivialRep G m), k (g • b) = weylProj H g • k b := fun _ _ ↦ rfl
  have hks : ∀ s : OnePoint (TrivialRep G m), onePointIso k s =
      (show OnePoint (TrivialRep (NormalizerQuotient H) m) from s) := fun s ↦ by cases s <;> rfl
  have := continuousConstSMul_repSuspension (G := G) (Inflated.fix (φ := weylProj H) hq₀)
    (TrivialRep G m)
  let x : StableClasses (resFix 𝒩 ht₀) (Inflated.fix (φ := weylProj H) hq₀) :=
    StableClasses.map p (.id 𝒩 _) (infl (weylProj H) z)
  let J := inflSphere (φ := weylProj H) hq₀ k hk
  have h1 : (StableClasses.map p' (.id 𝒩 _) (infl (weylProj H) (StableClasses.suspend
      (TrivialRep (NormalizerQuotient H) m) z)) : StableClasses (resFix 𝒩 (trivialBase m ht₀))
        (Inflated.fix (φ := weylProj H) (trivialBase m hq₀))) =
      StableClasses.map ((PointedEquivariantMap.id G _).res 𝒩) J (StableClasses.map
        (toRes 𝒩 ht₀ (TrivialRep G m)) (.id 𝒩 _) (StableClasses.suspend (TrivialRep G m) x) :
          StableClasses (resFix 𝒩 (suspBase (TrivialRep G m) ht₀)) (suspBase (TrivialRep G m)
            (Inflated.fix (φ := weylProj H) hq₀))) := by
    rw [infl_suspend k hk, map_map, map_map, suspend_map, map_map]
    refine congrArg₂ (fun α β ↦ StableClasses.map α β _) (Subtype.ext (EquivariantMap.ext
      fun y ↦ ?_)) (Smash.map_ext fun _ _ ↦ rfl)
    induction y using Smash.mk_induction with
    | h s t =>
      refine (congrArg (inflSphereInv ht₀' k hk).1 (hp s t)).trans ?_
      refine (congrArg (fun s : OnePoint (TrivialRep (NormalizerQuotient H) m) ↦
        (inflSphereInv ht₀' k hk).1 (Inflated.of (weylProj H) (Smash.mk s (show T' from p.1 t))))
          (hks s).symm).trans ?_
      exact inflSphereInv_mk k hk s (show T' from p.1 t)
  rw [splitting_apply, splitting_apply, suspend_map, h1, wirthmuller_map, wirthmuller_suspend,
    map_map, map_map]
  refine congrArg₂ (fun α β ↦ StableClasses.map α β _) repSmashMap_id
    (Smash.map_ext fun s y ↦ ?_)
  let F : PointedEquivariantMap G (PointedInduced (H := 𝒩) (Inflated.of (weylProj H) Smash.base))
      (RepSuspension G (TrivialRep G m) hy₀) PointedInduced.base Smash.base :=
    PointedInduced.extend (trivialBase m hy₀) (sphereInflated hq₀ hy₀ m c)
  let R := smashInduced (G := G) (Inflated.fix (φ := weylProj H) hq₀) (TrivialRep G m)
  induction y using Collapse.induction with
  | hpt =>
    refine (congrArg (Smash.mk s) (PointedInduced.extend hy₀ c).2).trans ((Smash.mk_right s).trans
      (Eq.symm ?_))
    refine (congrArg (fun z ↦ F.1 ((inducedMap (G := G) J).1 (R.1 z))) (Smash.mk_right s)).trans ?_
    rw [R.2, (inducedMap (G := G) J).2]
    exact F.2
  | hmk y =>
    induction y using TwistedProduct.ind with
    | hp g q =>
      refine (congrArg (Smash.mk s) (PointedInduced.extend_apply hy₀ c g q)).trans (Eq.symm ?_)
      refine (congrArg (fun z ↦ F.1 ((inducedMap (G := G) J).1 z))
        (smashInduced_mk _ _ s g q)).trans ?_
      refine (congrArg F.1 (inducedMap_mk J g _)).trans ?_
      refine (PointedInduced.extend_apply (trivialBase m hy₀) (sphereInflated hq₀ hy₀ m c) g
        _).trans ?_
      refine Eq.trans ?_ (congrArg (fun s ↦ (Smash.mk s (g • c.1 q) :
        RepSuspension G (TrivialRep G m) hy₀)) (smul_inv_smul g s))
      exact congrArg (fun s : OnePoint (TrivialRep G m) ↦ (Smash.mk (g • s) (g • c.1 q) :
        RepSuspension G (TrivialRep G m) hy₀)) (hks (g⁻¹ • s))
  exact fun _ ↦ rfl

end StableClasses

end TopComb
