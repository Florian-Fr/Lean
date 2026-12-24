module

public import TopComb.EquivariantHomotopy.PairTheories.WeylSuspension
public import TopComb.EquivariantHomotopy.StableSplittingLie.ThreeMapsLie

/-!
# The splitting maps and the suspension isomorphisms for compact Lie groups

Let `K` be a closed subgroup of a compact Lie group `G` and let `L` be the tangent representation of
`G/K`. The Wirthmüller isomorphism `ω₀ᴷ(X; S^L ∧ Y) ≅ ω₀ᴳ(X; G₊ ∧_K Y)` commutes with the suspension
homomorphisms `ω₀(X; Y) → ω₀(S¹ ∧ X; S¹ ∧ Y)`
(`TopComb.StableClassesOver.wirthmullerCompactLie_suspendHom`). It follows that the splitting maps
`ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)` of T. tom Dieck, *Transformation Groups*, Chapter II, §7, commute
with the suspension isomorphisms (`TopComb.suspendRight_weylSplittingLie`).
-/

@[expose] public section

noncomputable section

open Set Topology

open scoped ContDiff Manifold

namespace TopComb

universe u v

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G]

section Wirthmuller

variable {K : Subgroup G} [CompactSpace K] {hK : IsClosed (K : Set G)} {L : Type*}
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction K L]
  [SMulCommClass K ℝ L] {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I K}
  {Y : Type*} [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y] {y₀ : Y}
  {hy₀ : ∀ h : K, h • y₀ = y₀} {X : Type*} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀}

/-- The projections `G₊ ∧_K Y → S^L ∧ Y` for `Y` and for `Sⁿ ∧ Y`. -/
theorem LocalSection.project_smashInduced (s : LocalSection K L) (n : ℕ)
    [ContinuousSMul G (TrivialRep G n)] (a : OnePoint (TrivialRep G n))
    (z : PointedInduced (H := K) y₀) :
    (s.project (suspBase (TrivialRep G n) hy₀)).1
        ((InducedSpace.smashInduced hy₀ (TrivialRep G n)).1 (Smash.mk a z)) =
      (GradedStableClassesOver.swapSphere L hy₀ n).1 (Smash.mk
        (show OnePoint (TrivialRep K n) from a) ((s.project hy₀).1 z)) := by
  induction z using Collapse.induction with
  | hmk z =>
    induction z using TwistedProduct.ind with
    | hp g y =>
      have h1 : (InducedSpace.smashInduced hy₀ (TrivialRep G n)).1
          (Smash.mk a (PointedInduced.mk g y)) = PointedInduced.mk g (Smash.mk a y) :=
        (InducedSpace.smashInduced_mk hy₀ (TrivialRep G n) a g y).trans
          (congrArg (fun a ↦ PointedInduced.mk g (Smash.mk a y))
            (trivialRep_onePoint_smul n g⁻¹ a))
      refine (congrArg (s.project (suspBase (TrivialRep G n) hy₀)).1 h1).trans ?_
      by_cases h : ∃ (l : L) (k : K), ‖l‖ < 1 ∧ g = s l * k
      · obtain ⟨l, k, hl, rfl⟩ := h
        refine (s.project_mk (suspBase (TrivialRep G n) hy₀) hl.le k _).trans (Eq.symm ?_)
        refine (congrArg (fun z ↦ (GradedStableClassesOver.swapSphere L hy₀ n).1 (Smash.mk
          (show OnePoint (TrivialRep K n) from a) z)) (s.project_mk hy₀ hl.le k y)).trans ?_
        refine (GradedStableClassesOver.swapSphere_mk n _ _ _).trans ?_
        exact congrArg (fun a' : OnePoint (TrivialRep G n) ↦ Smash.mk (ballExpand l)
          (Smash.mk a' (k • y) : RepSuspension K (TrivialRep G n) hy₀))
            (trivialRep_onePoint_smul n (k : G) a).symm
      · have h' : ∀ (l : L) (k : K), ‖l‖ < 1 → g ≠ s l * k := fun l k hl e ↦ h ⟨l, k, hl, e⟩
        refine (s.project_of_forall_ne (suspBase (TrivialRep G n) hy₀) h' _).trans (Eq.symm ?_)
        refine (congrArg (fun z ↦ (GradedStableClassesOver.swapSphere L hy₀ n).1 (Smash.mk
          (show OnePoint (TrivialRep K n) from a) z)) (s.project_of_forall_ne hy₀ h' y)).trans ?_
        exact (congrArg _ (Smash.mk_right _)).trans (GradedStableClassesOver.swapSphere L hy₀ n).2
  | hpt =>
    refine (congrArg (s.project (suspBase (TrivialRep G n) hy₀)).1 ((congrArg _
      (Smash.mk_right a)).trans (InducedSpace.smashInduced hy₀ (TrivialRep G n)).2)).trans ?_
    refine (s.project (suspBase (TrivialRep G n) hy₀)).2.trans (Eq.symm ?_)
    refine (congrArg (fun z ↦ (GradedStableClassesOver.swapSphere L hy₀ n).1 (Smash.mk
      (show OnePoint (TrivialRep K n) from a) z)) (s.project hy₀).2).trans ?_
    exact (congrArg _ (Smash.mk_right _)).trans (GradedStableClassesOver.swapSphere L hy₀ n).2

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [CompactSpace K]
  [SMulCommClass K ℝ L] [ContinuousSMul K Y] in
/-- The exchange of the spheres commutes with the reflection of `S^L`. -/
theorem swapSphere_negSmash (n : ℕ) (z : RepSuspension K (TrivialRep K n) (suspBase L hy₀)) :
    (GradedStableClassesOver.swapSphere (G := G) L hy₀ n).1 ((repSmashMap (suspBase L hy₀)
      (suspBase L hy₀) (TrivialRep K n) (negSmash hy₀ L)).1 z) =
        (negSmash (suspBase (TrivialRep G n) hy₀) L).1
          ((GradedStableClassesOver.swapSphere L hy₀ n).1 z) := by
  induction z using smash₂_induction with
  | h a l y =>
    refine (congrArg (fun w ↦ (GradedStableClassesOver.swapSphere (G := G) L hy₀ n).1
      (Smash.mk a w)) (negSmash_mk hy₀ l y)).trans ?_
    refine (GradedStableClassesOver.swapSphere_mk n _ _ _).trans (Eq.symm ?_)
    exact (congrArg _ (GradedStableClassesOver.swapSphere_mk n a l y)).trans (negSmash_mk _ _ _)

omit [ContinuousSMul G X] in
/-- The projection homomorphisms `ω₀ᴳ(X; G₊ ∧_K Y) → ω₀ᴷ(X; S^L ∧ Y)` commute with suspensions. -/
theorem StableClassesOver.projectHom_suspendHom (s : LocalSection K L) (n : ℕ)
    [ContinuousSMul G (TrivialRep G n)]
    (x : StableClassesOver (AdmissibleReps.continuous G) hx₀
      (PointedInduced.smul_base (H := K) (x₀ := y₀))) :
    (projectHom s (continuous_le_comap_subtype K) (mapHom (.id G _)
        (InducedSpace.smashInduced hy₀ (TrivialRep G n)) (suspendHom (TrivialRep G n) x) :
      StableClassesOver (AdmissibleReps.continuous G) (suspBase (TrivialRep G n) hx₀)
        (PointedInduced.smul_base (H := K)
          (x₀ := (Smash.base : RepSuspension K (TrivialRep G n) hy₀)))) :
      StableClassesOver (AdmissibleReps.continuous K) (resFix K (suspBase (TrivialRep G n) hx₀))
        (suspBase L (suspBase (TrivialRep G n) hy₀))) =
      mapHom (trivialToRes K hx₀ n) (GradedStableClassesOver.swapSphere L hy₀ n)
        (suspendHom (TrivialRep K n) (projectHom s (continuous_le_comap_subtype K) x :
          StableClassesOver (AdmissibleReps.continuous K) (resFix K hx₀) (suspBase L hy₀))) := by
  have h := continuous_le_comap_subtype K
  have h1 : (projectHom s h x : StableClassesOver (AdmissibleReps.continuous K) (resFix K hx₀)
      (suspBase L hy₀)) = changeHom K.subtype h ((toInflated K.subtype x₀ fun _ _ ↦ rfl).comp
        (.id K x₀)) ((s.project hy₀).comp (ofInflated K.subtype _ fun _ _ ↦ rfl)) x :=
    mapHom_changeHom h _ _ _ _ x
  rw [h1, suspendHom_changeHom h _ _ (GradedStableClassesOver.trivialRepEquiv G K n)
    (fun _ _ ↦ rfl), mapHom_changeHom]
  refine (congrArg (mapHom (hx₀ := resFix K (suspBase (TrivialRep G n) hx₀))
    (hx₀' := resFix K (suspBase (TrivialRep G n) hx₀)) (hy₀ := resFix K PointedInduced.smul_base)
    (hy₀' := suspBase L (suspBase (TrivialRep G n) hy₀)) (.id K _)
      (s.project (suspBase (TrivialRep G n) hy₀))) (changeHom_mapHom h (toInflated K.subtype _
        fun _ _ ↦ rfl) (ofInflated K.subtype _ fun _ _ ↦ rfl) (.id G _)
          (InducedSpace.smashInduced hy₀ (TrivialRep G n))
            (suspendHom (TrivialRep G n) x))).trans ?_
  refine (mapHom_changeHom h _ _ _ _ _).trans ?_
  refine congrArg₂ (fun α β ↦ changeHom K.subtype h α β (suspendHom (TrivialRep G n) x))
    (Subtype.ext (EquivariantMap.ext fun q ↦ ?_)) (Subtype.ext (EquivariantMap.ext fun q ↦ ?_))
  · induction q using Smash.mk_induction with
    | h a y => cases a <;> rfl
  · obtain ⟨q, rfl⟩ : ∃ q', Inflated.of K.subtype q' = q := ⟨q, rfl⟩
    induction q using Smash.mk_induction with
    | h a y =>
      refine (s.project_smashInduced (hy₀ := hy₀) n a y).trans ?_
      cases a <;> rfl

/-- **The Wirthmüller isomorphism commutes with suspensions**: under the homeomorphism
`Sⁿ ∧ (G₊ ∧_K Y) ≅ G₊ ∧_K (Sⁿ ∧ Y)` and the exchange `Sⁿ ∧ (S^L ∧ Y) ≅ S^L ∧ (Sⁿ ∧ Y)` the
isomorphisms for `X`, `Y` and for `Sⁿ ∧ X`, `Sⁿ ∧ Y` correspond. -/
theorem StableClassesOver.wirthmullerCompactLie_suspendHom (n : ℕ)
    [ContinuousSMul G (TrivialRep G n)] [ContinuousSMul G (RepSuspension G (TrivialRep G n) hx₀)]
    [ContinuousSMul K (RepSuspension K (TrivialRep G n) hy₀)]
    (hL : ∀ (h : K) (l : L), ‖h • l‖ = ‖l‖)
    (hθ : letI := cosetIsotropyAction I hK; ∀ (h : K) l, θ (h • l) = h • θ l)
    (z : StableClassesOver (AdmissibleReps.continuous K) (resFix K hx₀) (suspBase L hy₀)) :
    (mapHom (.id G _) (InducedSpace.smashInduced hy₀ (TrivialRep G n))
        (suspendHom (TrivialRep G n) (wirthmullerCompactLie hL hθ z : StableClassesOver
          (AdmissibleReps.continuous G) hx₀ (PointedInduced.smul_base (H := K) (x₀ := y₀)))) :
      StableClassesOver (AdmissibleReps.continuous G) (suspBase (TrivialRep G n) hx₀)
        PointedInduced.smul_base) =
      wirthmullerCompactLie hL hθ (mapHom (trivialToRes K hx₀ n)
        (GradedStableClassesOver.swapSphere L hy₀ n) (suspendHom (TrivialRep K n) z) :
          StableClassesOver (AdmissibleReps.continuous K) (resFix K (suspBase (TrivialRep G n) hx₀))
            (suspBase L (suspBase (TrivialRep G n) hy₀))) := by
  obtain ⟨s, hs, -⟩ := exists_isTangentSection hL hθ
  refine (bijective_projectHom_of_isTangentSection (hx₀ := suspBase (TrivialRep G n) hx₀)
    (hy₀ := suspBase (TrivialRep G n) hy₀) hL hθ hs).1 ?_
  rw [projectHom_wirthmullerCompactLie hL hθ hs, projectHom_suspendHom,
    projectHom_wirthmullerCompactLie hL hθ hs, suspendHom_mapHom, mapHom_mapHom, mapHom_mapHom]
  refine congrArg₂ (fun α β ↦ mapHom α β (suspendHom (TrivialRep K n) z))
    (Subtype.ext (EquivariantMap.ext fun q ↦ ?_)) (Subtype.ext (EquivariantMap.ext fun q ↦
      swapSphere_negSmash n q))
  rw [repSmashMap_id]
  rfl

end Wirthmuller

/-! ### The splitting maps -/

section Splitting

variable {H : Subgroup G} (A : NormalizerTangent I H)

set_option hygiene false in
local notation "𝒩" => Subgroup.normalizer (H : Set G)

attribute [local instance] continuousSMul_inflated_weylProj

variable {T T' Q Y : Type*} [TopologicalSpace T] [MulAction G T] [ContinuousSMul G T] {t₀ : T}
  {ht₀ : ∀ g : G, g • t₀ = t₀} [TopologicalSpace T'] [MulAction (NormalizerQuotient H) T']
  {t₀' : T'} {ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀'}
  [TopologicalSpace Q] [MulAction (NormalizerQuotient H) Q]
  [ContinuousSMul (NormalizerQuotient H) Q] {q₀ : Q}
  {hq₀ : ∀ w : NormalizerQuotient H, w • q₀ = q₀}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- **The splitting maps commute with suspensions**: for a pointed `N`-map `c : Q → Y` the maps
`ω₀ᵂ(T'; Q) → ω₀ᴳ(T; Y)` of `c` and `ω₀ᵂ(Sⁿ ∧ T'; Sⁿ ∧ Q) → ω₀ᴳ(Sⁿ ∧ T; Sⁿ ∧ Y)` of `Sⁿ ∧ c`
correspond under the suspension homomorphisms. -/
theorem NormalizerTangent.splitting_suspendHom (n : ℕ)
    {p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀ (Inflated.of (weylProj H) t₀')}
    {c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀}
    [ContinuousSMul (NormalizerQuotient H) (RepSuspension _ (TrivialRep (NormalizerQuotient H) n)
      hq₀)] [ContinuousSMul G (RepSuspension G (TrivialRep G n) hy₀)]
    [ContinuousSMul G (RepSuspension G (TrivialRep G n) ht₀)]
    {p' : PointedEquivariantMap 𝒩 (RepSuspension G (TrivialRep G n) ht₀)
      (Inflated (weylProj H) (RepSuspension _ (TrivialRep (NormalizerQuotient H) n) ht₀'))
        Smash.base (Inflated.of (weylProj H) Smash.base)}
    (hp : ∀ (a : OnePoint (TrivialRep G n)) (t : T), p'.1 (Smash.mk a t) =
      Inflated.of (weylProj H) (Smash.mk
        (show OnePoint (TrivialRep (NormalizerQuotient H) n) from a) (show T' from p.1 t)))
    (z : StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀) :
    StableClassesOver.suspendHom (TrivialRep G n) (A.splitting p c z :
        StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀) =
      (A.splitting p' (sphereInflated hq₀ hy₀ n c)
        (StableClassesOver.suspendHom (TrivialRep (NormalizerQuotient H) n) z) :
          StableClassesOver (AdmissibleReps.continuous G) (suspBase (TrivialRep G n) ht₀)
            (suspBase (TrivialRep G n) hy₀)) := by
  have := A.compactSpace
  have : ContinuousSMul G (TrivialRep G n) := ⟨continuous_snd⟩
  have : ContinuousSMul 𝒩 (TrivialRep G n) := ⟨continuous_snd⟩
  let hq := Inflated.fix (φ := weylProj H) hq₀
  have : ContinuousSMul 𝒩 (RepSuspension 𝒩 (TrivialRep G n) hq) :=
    StableOver.continuousSMul_repSuspension_of_compactGroup (TrivialRep G n) hq
  let F₀ := PointedInduced.extend hy₀ c
  let y : StableClassesOver (AdmissibleReps.continuous 𝒩) (resFix 𝒩 ht₀) (suspBase A.L hq) :=
    StableClassesOver.changeHom (weylProj H) (AdmissibleReps.continuous_le_comap_weylProj H) p
      (originMap A.L hq) z
  let w : StableClassesOver (AdmissibleReps.continuous G) ht₀
      (PointedInduced.smul_base (H := 𝒩) (x₀ := Inflated.of (weylProj H) q₀)) :=
    StableClassesOver.wirthmullerCompactLie (hH := A.isClosed) (hx₀ := ht₀) A.norm_smul
      A.equiv_smul y
  have h1 : (A.splitting p c z : StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀) =
      StableClassesOver.mapHom (.id G t₀) F₀ w := rfl
  let F₁ := (repSmashMap (PointedInduced.smul_base (H := 𝒩)) hy₀ (TrivialRep G n) F₀).comp
    (InducedSpace.inducedSmash hq (TrivialRep G n))
  let β := (trivialSphereRes 𝒩 hq n).comp (GradedStableClassesOver.sphereTarget
    (hy₀ := hq₀) (hy₀' := hq) n (.id 𝒩 (Inflated.of (weylProj H) q₀)))
  let ψ := (GradedStableClassesOver.swapSphere (G := G) A.L hq n).comp
    (GradedStableClassesOver.sphereTarget (hy₀ := hq₀) (hy₀' := suspBase A.L hq) n
      (originMap A.L hq))
  -- the suspension of `F₀ w`
  have h2 : StableClassesOver.suspendHom (TrivialRep G n)
      (StableClassesOver.mapHom (.id G t₀) F₀ w : StableClassesOver
        (AdmissibleReps.continuous G) ht₀ hy₀) =
      StableClassesOver.mapHom (hx₀ := suspBase (TrivialRep G n) ht₀)
        (hx₀' := suspBase (TrivialRep G n) ht₀) (.id G _) F₁
        (StableClassesOver.mapHom (hx₀' := suspBase (TrivialRep G n) ht₀)
          (hy₀' := PointedInduced.smul_base (H := 𝒩)
            (x₀ := (Smash.base : RepSuspension 𝒩 (TrivialRep G n) hq))) (.id G _)
            (InducedSpace.smashInduced hq (TrivialRep G n))
              (StableClassesOver.suspendHom (TrivialRep G n) w)) := by
    rw [StableClassesOver.suspendHom_mapHom, StableClassesOver.mapHom_mapHom]
    refine congrArg₂ (fun α β ↦ StableClassesOver.mapHom α β
      (StableClassesOver.suspendHom (TrivialRep G n) w)) ?_
        (Subtype.ext (EquivariantMap.ext fun q ↦ ?_))
    · rw [repSmashMap_id]
      rfl
    · exact (congrArg (repSmashMap (PointedInduced.smul_base (H := 𝒩)) hy₀ (TrivialRep G n) F₀).1
        (InducedSpace.inducedSmash_smashInduced hq (TrivialRep G n) q)).symm
  have h3 : (StableClassesOver.mapHom (trivialToRes 𝒩 ht₀ n)
      (GradedStableClassesOver.swapSphere A.L hq n)
        (StableClassesOver.suspendHom (TrivialRep 𝒩 n) y) :
      StableClassesOver (AdmissibleReps.continuous 𝒩) (resFix 𝒩 (suspBase (TrivialRep G n) ht₀))
        (suspBase A.L (suspBase (TrivialRep G n) hq))) =
      StableClassesOver.changeHom (weylProj H) (AdmissibleReps.continuous_le_comap_weylProj H) p' ψ
        (StableClassesOver.suspendHom (TrivialRep (NormalizerQuotient H) n) z) := by
    refine (congrArg _ (StableClassesOver.suspendHom_changeHom _ _ _
      (GradedStableClassesOver.trivialRepEquiv (NormalizerQuotient H) 𝒩 n) (fun _ _ ↦ rfl)
        z)).trans ((StableClassesOver.mapHom_changeHom _ _ _ _ _ _).trans ?_)
    refine congrArg (fun α ↦ StableClassesOver.changeHom (weylProj H) _ α ψ _)
      (Subtype.ext (EquivariantMap.ext fun q ↦ ?_))
    induction q using Smash.mk_induction with
    | h a t => exact Eq.trans (by cases a <;> rfl) (hp a t).symm
  refine (congrArg _ h1).trans (h2.trans ?_)
  refine (congrArg _ (StableClassesOver.wirthmullerCompactLie_suspendHom (hK := A.isClosed)
    (hx₀ := ht₀) n A.norm_smul A.equiv_smul y)).trans ?_
  refine (congrArg (fun y ↦ StableClassesOver.mapHom (hx₀' := suspBase (TrivialRep G n) ht₀)
    (hy₀' := suspBase (TrivialRep G n) hy₀) (.id G _) F₁ (StableClassesOver.wirthmullerCompactLie
    (hH := A.isClosed) (hx₀ := suspBase (TrivialRep G n) ht₀) A.norm_smul A.equiv_smul y))
      h3).trans ?_
  refine A.mapHom_wirthmuller_changeHom (hq₀ := suspBase _ hq₀) (p := p') (ψ := ψ) β F₁
    (fun q ↦ ?_) (fun q ↦ ?_) _
  · induction q using Smash.mk_induction with
    | h a q => exact (GradedStableClassesOver.swapSphere_mk n _ _ _).trans (by cases a <;> rfl)
  · induction q using Smash.mk_induction with
    | h a q =>
      have h4 : β.1 (Inflated.of (weylProj H) (Smash.mk a q)) = Smash.mk
          (show OnePoint (TrivialRep G n) from a) (Inflated.of (weylProj H) q) := by
        cases a <;> rfl
      rw [h4, repSmashMap_inducedSmash_mk]
      refine congrArg (Smash.mk (show OnePoint (TrivialRep G n) from a)) ?_
      exact (PointedInduced.extend_apply hy₀ c 1 _).trans (one_smul G _)

variable {S S' : Type*} [TopologicalSpace S] [MulAction G S] [ContinuousSMul G S] {s₀ : S}
  {hs₀ : ∀ g : G, g • s₀ = s₀} [TopologicalSpace S'] [MulAction (NormalizerQuotient H) S']
  {s₀' : S'} {hs₀' : ∀ w : NormalizerQuotient H, w • s₀' = s₀'}

/-- **The splitting maps are natural in the sources** `T` and `T'`. -/
theorem NormalizerTangent.mapHom_left_splitting
    {p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀ (Inflated.of (weylProj H) t₀')}
    {p' : PointedEquivariantMap 𝒩 S (Inflated (weylProj H) S') s₀ (Inflated.of (weylProj H) s₀')}
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀)
    (α : PointedEquivariantMap G S T s₀ t₀)
    (α' : PointedEquivariantMap (NormalizerQuotient H) S' T' s₀' t₀')
    (h : p.comp (α.res 𝒩) = (α'.infl (weylProj H)).comp p')
    (z : StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀) :
    (StableClassesOver.mapHom α (.id G y₀) (A.splitting p c z :
        StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀) :
      StableClassesOver (AdmissibleReps.continuous G) hs₀ hy₀) =
      A.splitting p' c (StableClassesOver.mapHom α' (.id _ q₀) z :
        StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) hs₀' hq₀) := by
  have := A.compactSpace
  let hq := Inflated.fix (φ := weylProj H) hq₀
  let y : StableClassesOver (AdmissibleReps.continuous 𝒩) (resFix 𝒩 ht₀) (suspBase A.L hq) :=
    StableClassesOver.inflOrigin (ht₀ := ht₀) A.L p z
  have h1 : (StableClassesOver.inflOrigin (ht₀ := hs₀) A.L p'
      (StableClassesOver.mapHom α' (.id _ q₀) z : StableClassesOver
        (AdmissibleReps.continuous (NormalizerQuotient H)) hs₀' hq₀) :
        StableClassesOver (AdmissibleReps.continuous 𝒩) (resFix 𝒩 hs₀) (suspBase A.L hq)) =
      StableClassesOver.mapHom (α.res 𝒩) (repSmashMap hq hq A.L (.id 𝒩 _)) y := by
    refine (StableClassesOver.changeHom_mapHom (AdmissibleReps.continuous_le_comap_weylProj H) p'
      (originMap A.L hq) α' (.id _ q₀) z).trans (Eq.trans ?_
        (StableClassesOver.mapHom_mapHom _ _ _ _ _).symm)
    rw [h, repSmashMap_id]
    rfl
  refine Eq.trans ?_ (congrArg (fun y ↦ StableClassesOver.mapHom (hx₀' := hs₀) (hy₀' := hy₀)
    (.id G s₀) (PointedInduced.extend hy₀ c) (StableClassesOver.wirthmullerCompactLie
      (hH := A.isClosed) (hx₀ := hs₀) (hy₀ := hq) A.norm_smul A.equiv_smul y)) h1).symm
  rw [StableClassesOver.wirthmullerCompactLie_mapHom, StableClassesOver.mapHom_mapHom]
  refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans ?_
  refine congrArg (fun β ↦ StableClassesOver.mapHom α β (StableClassesOver.wirthmullerCompactLie
    (hH := A.isClosed) (hx₀ := ht₀) (hy₀ := hq) A.norm_smul A.equiv_smul y))
      (Subtype.ext (EquivariantMap.ext fun x ↦ ?_))
  induction x using Collapse.induction with
  | hmk x =>
    induction x using TwistedProduct.ind with
    | hp g q =>
      exact congrArg (PointedInduced.extend hy₀ c).1 (InducedSpace.inducedMap_mk (.id 𝒩 _) g q).symm
  | hpt => rfl

/-- Naturality of the splitting maps in `Q`, in terms of the composition of `N`-maps. -/
theorem NormalizerTangent.splitting_mapHom_comp {Q' : Type*} [TopologicalSpace Q']
    [MulAction (NormalizerQuotient H) Q'] [ContinuousSMul (NormalizerQuotient H) Q'] {q₀' : Q'}
    {hq₀' : ∀ w : NormalizerQuotient H, w • q₀' = q₀'}
    (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀ (Inflated.of (weylProj H) t₀'))
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q') Y (Inflated.of (weylProj H) q₀') y₀)
    (β : PointedEquivariantMap (NormalizerQuotient H) Q Q' q₀ q₀')
    (z : StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀) :
    (A.splitting p c (StableClassesOver.mapHom (.id _ t₀') β z :
      StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀') :
        StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀) =
      A.splitting p (c.comp (β.infl (weylProj H))) z := by
  have := A.compactSpace
  exact StableClassesOver.splittingLie_mapHom A.norm_smul A.equiv_smul p c β z

/-- Naturality of the splitting maps in `Y`, in terms of the composition of `N`-maps. -/
theorem NormalizerTangent.mapHom_splitting {Y' : Type*} [TopologicalSpace Y'] [MulAction G Y']
    [ContinuousSMul G Y'] {y₀' : Y'} {hy₀' : ∀ g : G, g • y₀' = y₀'}
    (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀ (Inflated.of (weylProj H) t₀'))
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀)
    (γ : PointedEquivariantMap G Y Y' y₀ y₀')
    (z : StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀) :
    (StableClassesOver.mapHom (.id G t₀) γ (A.splitting p c z :
        StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀) :
      StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀') =
      A.splitting p ((γ.res 𝒩).comp c) z := by
  have := A.compactSpace
  exact StableClassesOver.mapHom_splittingLie A.norm_smul A.equiv_smul p c γ z

end Splitting

/-! ### The suspension isomorphisms -/

section Suspension

variable {H : Subgroup G} (A : NormalizerTangent I H) (EW : Type u) [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW]
  {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- **The splitting maps `ζ_H` commute with the suspension isomorphisms** (T. tom Dieck,
*Transformation Groups*, p. 153), where the group `ω_{n+1}ᵂ(S¹ ∧ (EW⁺ ∧ X^H))` is mapped to
`ω_{n+1}ᵂ(EW⁺ ∧ (S¹ ∧ X)^H)` by `s ∧ (w ∧ x) ↦ w ∧ (s ∧ x)`. -/
theorem suspendRight_weylSplittingLie (n : ℤ)
    (z : GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H))
      (ZeroSphere.fix.{u} (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H hx₀)) n) :
    have := continuousSMul_trivialSuspension_of_compactGroup hx₀ 1
    GradedStableClassesOver.suspendRight _ (ZeroSphere.fix.{u} G) hx₀ n
        (weylSplittingLie A EW hx₀ n z) =
      weylSplittingLie A EW (trivialBase 1 hx₀) (n + 1) (GradedStableClassesOver.mapHom (.id _ _)
        (weylSphere H EW hx₀ 1) (n + 1) (GradedStableClassesOver.suspendRight _ (ZeroSphere.fix.{u}
          (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H hx₀)) n z)) := by
  have h0 : ContinuousSMul G ZeroSphere.{u} :=
    ⟨continuous_snd.congr fun p ↦ (ZeroSphere.smul_eq p.1 p.2).symm⟩
  intro hX
  have h1 := A.continuousSMul_halfSmash EW hx₀
  have h2 := A.continuousSMul_halfSmash EW (trivialBase 1 hx₀)
  have h3 := A.continuousSMul_sphereHalfSmash EW hx₀ 1
  match n with
  | .negSucc 0 =>
    exact (congrArg (fun c ↦ A.splitting _ c z)
      (freeWeylMap_weylSphere H EW hx₀ 1).symm).trans (A.splitting_mapHom_comp _ _ _ z).symm
  | .negSucc (n + 1) =>
    have := continuousSMul_trivialSuspension_of_compactGroup hx₀ (n + 1 + 1)
    have := continuousSMul_trivialSuspension_of_compactGroup (trivialBase 1 hx₀) (n + 1)
    have := A.continuousSMul_sphereHalfSmash EW hx₀ (n + 1 + 1)
    have := A.continuousSMul_sphereHalfSmash EW (trivialBase 1 hx₀) (n + 1)
    have : ContinuousSMul (NormalizerQuotient H) (RepSuspension _ (TrivialRep (NormalizerQuotient H)
        (n + 1)) (trivialBase 1 (HalfSmash.fix EW (fixedBase_fix H hx₀)))) :=
      have := A.compactSpace_quotient
      continuousSMul_trivialSuspension_of_compactGroup _ (n + 1)
    let p := (SourceModel.zeroSphere.{u} H).proj
    let c := sphereInflated (HalfSmash.fix EW (fixedBase_fix H (trivialBase 1 hx₀)))
      (trivialBase 1 hx₀) (n + 1) (freeWeylMap H EW (trivialBase 1 hx₀))
    let γ := repSmashMap (trivialBase 1 (HalfSmash.fix EW (fixedBase_fix H hx₀)))
      (HalfSmash.fix EW (fixedBase_fix H (trivialBase 1 hx₀)))
        (TrivialRep (NormalizerQuotient H) (n + 1)) (weylSphere H EW hx₀ 1)
    let δ := sphereSumInv (HalfSmash.fix EW (fixedBase_fix H hx₀))
      (trivialSum (NormalizerQuotient H) (n + 1) 1) fun _ _ ↦ rfl
    have h1 : c.comp (γ.infl (weylProj H)) = sphereInflated (trivialBase 1 (HalfSmash.fix EW
        (fixedBase_fix H hx₀))) (trivialBase 1 hx₀) (n + 1) (sphereInflated (HalfSmash.fix EW
          (fixedBase_fix H hx₀)) hx₀ 1 (freeWeylMap H EW hx₀)) := by
      rw [← freeWeylMap_weylSphere H EW hx₀ 1]
      refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
      obtain ⟨z, rfl⟩ : ∃ z', Inflated.of (weylProj H) z' = z := ⟨z, rfl⟩
      induction z using Smash.mk_induction with
      | h s q => rfl
    refine (A.mapHom_splitting p _ (sphereSumInv hx₀ (trivialSum G (n + 1) 1)
      fun _ _ ↦ rfl) z).trans ?_
    refine Eq.trans ?_ (A.splitting_mapHom_comp p c γ (StableClassesOver.mapHom (.id _ _) δ z :
      StableClassesOver _ _ (trivialBase (n + 1) (trivialBase 1 (HalfSmash.fix EW
        (fixedBase_fix H hx₀)))))).symm
    refine Eq.trans ?_ (A.splitting_mapHom_comp p _ δ z).symm
    refine congrArg (fun c ↦ A.splitting p c z) ?_
    exact (sphereSumInv_sphereInflated hx₀ _ (n + 1) (freeWeylMap H EW hx₀)).trans
      (congrArg (fun c ↦ PointedEquivariantMap.comp c (δ.infl (weylProj H))) h1.symm)
  | .ofNat 0 =>
    have := continuousSMul_trivialSuspension_of_compactGroup (ZeroSphere.fix.{u} G) 1
    have h2 := congrArg (fun α ↦ weylSplittingLie A EW (trivialBase 1 hx₀) (.ofNat 1)
      (StableClassesOver.mapHom (hx₀' := trivialBase 1 (ZeroSphere.fix (NormalizerQuotient H)))
        (hy₀' := HalfSmash.fix EW (fixedBase_fix H (trivialBase 1 hx₀))) α (weylSphere H EW hx₀ 1)
          (GradedStableClassesOver.suspendRight _ (ZeroSphere.fix.{u} (NormalizerQuotient H))
            (HalfSmash.fix EW (fixedBase_fix H hx₀)) (.ofNat 0) z)))
      (repSmashMap_id (V := TrivialRep (NormalizerQuotient H) 1)
        (hx₀ := ZeroSphere.fix.{u} (NormalizerQuotient H)))
    refine Eq.trans ?_ h2.symm
    refine (A.splitting_suspendHom 1 (p := (SourceModel.zeroSphere.{u} H).proj)
      (c := freeWeylMap H EW hx₀) (p' := ((SourceModel.zeroSphere.{u} H).sphere 1 (ZeroSphere.fix _)
        (ZeroSphere.fix G)).proj) (fun _ _ ↦ rfl) z).trans ?_
    exact (congrArg (fun c ↦ A.splitting _ c _)
      (freeWeylMap_weylSphere H EW hx₀ 1).symm).trans (A.splitting_mapHom_comp _ _ _ _).symm
  | .ofNat (n + 1) =>
    have := continuousSMul_trivialSuspension_of_compactGroup (ZeroSphere.fix.{u} G) (n + 1)
    have := continuousSMul_trivialSuspension_of_compactGroup (ZeroSphere.fix.{u} G) (n + 1 + 1)
    have := continuousSMul_trivialSuspension_of_compactGroup
      (trivialBase (n + 1) (ZeroSphere.fix.{u} G)) 1
    let α := sphereSumInv (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (trivialSum' (NormalizerQuotient H) (n + 1)) fun _ _ ↦ rfl
    let y := StableClassesOver.suspendHom (TrivialRep (NormalizerQuotient H) 1) z
    have h2 := congrArg (fun α' ↦ weylSplittingLie A EW (trivialBase 1 hx₀) (.ofNat (n + 1 + 1))
      (StableClassesOver.mapHom
        (hx₀' := trivialBase (n + 1 + 1) (ZeroSphere.fix (NormalizerQuotient H)))
        (hy₀' := HalfSmash.fix EW (fixedBase_fix H (trivialBase 1 hx₀))) α' (weylSphere H EW hx₀ 1)
          (GradedStableClassesOver.suspendRight _ (ZeroSphere.fix.{u} (NormalizerQuotient H))
            (HalfSmash.fix EW (fixedBase_fix H hx₀)) (.ofNat (n + 1)) z)))
      (repSmashMap_id (V := TrivialRep (NormalizerQuotient H) (n + 1 + 1))
        (hx₀ := ZeroSphere.fix.{u} (NormalizerQuotient H)))
    refine Eq.trans ?_ h2.symm
    let s := (SourceModel.zeroSphere.{u} H).sphere (n + 1) (ZeroSphere.fix _) (ZeroSphere.fix G)
    refine (congrArg (StableClassesOver.congrLeft (trivialSum' G (n + 1)) fun _ _ ↦ rfl)
      (A.splitting_suspendHom 1 (p := s.proj) (c := freeWeylMap H EW hx₀)
        (p' := (s.sphere 1 (trivialBase (n + 1) (ZeroSphere.fix _)) (trivialBase (n + 1)
          (ZeroSphere.fix G))).proj) (fun _ _ ↦ rfl) z)).trans ?_
    refine (A.mapHom_left_splitting (hs₀ := trivialBase (n + 1 + 1) (ZeroSphere.fix G))
      (hs₀' := trivialBase (n + 1 + 1) (ZeroSphere.fix _)) _ _ α
      (sphere_proj_sphereSumInv (ZeroSphere.fix G)
      (ZeroSphere.fix _) (SourceModel.zeroSphere.{u} H) (n + 1)) y).trans ?_
    exact (congrArg (fun c ↦ A.splitting _ c _)
      (freeWeylMap_weylSphere H EW hx₀ 1).symm).trans (A.splitting_mapHom_comp _ _ _ _).symm

end Suspension

end TopComb
