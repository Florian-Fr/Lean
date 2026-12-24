module

public import TopComb.EquivariantHomotopy.StableStemSplittingLie.RestrictedSections
public import TopComb.EquivariantHomotopy.WirthmullerLie.OriginInclusion

/-!
# The composition of the transfers of `G/K` and `K/H`

Let `H ≤ K` be closed subgroups of a compact Lie group `G` such that `H` is open in `K`. For a
pointed `G`-space `X` and a pointed `H`-space `Y` the transfer of the orbit `G/H` is the composite

`t_H : ω₀ᴴ(X; Y) → ω₀ᴴ(X; S^L ∧ Y) ≅ ω₀ᴳ(X; G₊ ∧_H Y)`

of the homomorphism of `Y → S^L ∧ Y`, `y ↦ 0 ∧ y`, and of the Wirthmüller isomorphism; here `L` is
the tangent representation of `G/H`. The tangent representation of `G/K` is the same vector space.
Let `Z` be a pointed `K`-space with a pointed `K`-map `c : Z → G₊ ∧_H Y` with values in
`K₊ ∧_H Y`, and let `q : Z → Y` be the projection to the part `Y` of `K₊ ∧_H Y`. The main result
`TopComb.StableClassesOver.mapHom_extend_wirthmullerCompactLie` is the formula

`c_* t_K(z) = t_H(q_* res_H z)` for `z ∈ ω₀ᴷ(X; Z)`.

For `Z = K₊ ∧_H Y` this says that the transfer of `G/H` is the composite of the transfers of `G/K`
and `K/H`. T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 158, uses this composition in
the proof of II.(8.5), for the normalizer `K = NH`.
-/

@[expose] public section

noncomputable section

open Set Topology Manifold Module TauCeti

open scoped ContDiff Manifold

universe v

namespace TopComb

namespace StableClassesOver

/-- Changes of the group along equal homomorphisms with equal maps of spaces are equal. -/
theorem changeHom_congr_hom {G H : Type*} [Group G] [Group H] {φ φ' : H →* G} (e : φ = φ')
    {X Y X' Y' : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} [TopologicalSpace Y]
    [MulAction G Y] {y₀ : Y} [TopologicalSpace X'] [MulAction H X'] {x₀' : X'}
    [TopologicalSpace Y'] [MulAction H Y'] {y₀' : Y'} {hx₀ : ∀ g : G, g • x₀ = x₀}
    {hy₀ : ∀ g : G, g • y₀ = y₀} {hx₀' : ∀ h : H, h • x₀' = x₀'} {hy₀' : ∀ h : H, h • y₀' = y₀'}
    {𝒜 : AdmissibleReps G} {ℬ : AdmissibleReps H} (h : 𝒜 ≤ ℬ.comap φ) (h' : 𝒜 ≤ ℬ.comap φ')
    {α : PointedEquivariantMap H X' (Inflated φ X) x₀' (Inflated.of φ x₀)}
    {β : PointedEquivariantMap H (Inflated φ Y) Y' (Inflated.of φ y₀) y₀'}
    {α' : PointedEquivariantMap H X' (Inflated φ' X) x₀' (Inflated.of φ' x₀)}
    {β' : PointedEquivariantMap H (Inflated φ' Y) Y' (Inflated.of φ' y₀) y₀'}
    (hα : ∀ x, (show X from α.1 x) = α'.1 x)
    (hβ : ∀ y : Y, β.1 (Inflated.of φ y) = β'.1 (Inflated.of φ' y))
    (z : StableClassesOver 𝒜 hx₀ hy₀) :
    (changeHom φ h α β z : StableClassesOver ℬ hx₀' hy₀') = changeHom φ' h' α' β' z := by
  subst e
  obtain rfl : α = α' := Subtype.ext (EquivariantMap.ext hα)
  obtain rfl : β = β' := Subtype.ext (EquivariantMap.ext hβ)
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {H K : Subgroup G} [CompactSpace H] [CompactSpace K]
  {hH : IsClosed (H : Set G)} {hK : IsClosed (K : Set G)} {L : Type*} [NormedAddCommGroup L]
  [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction K L] [SMulCommClass K ℝ L]
  [DistribMulAction H L] [SMulCommClass H ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I K} {θ' : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H}
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {Y : Type*} [TopologicalSpace Y] [MulAction H Y]
  [ContinuousSMul H Y] {y₀ : Y} {hy₀ : ∀ h : H, h • y₀ = y₀} {Z : Type*} [TopologicalSpace Z]
  [MulAction K Z] [ContinuousSMul K Z] {z₀ : Z} {hz₀ : ∀ k : K, k • z₀ = z₀}

/-- Continuous representations of `K` restrict to continuous representations of `H ≤ K`. -/
theorem continuous_le_comap_inclusion {G : Type*} [Group G] [TopologicalSpace G]
    {H K : Subgroup G} (hHK : H ≤ K) : AdmissibleReps.continuous K ≤
      (AdmissibleReps.continuous H).comap (Subgroup.inclusion hHK) :=
  AdmissibleReps.continuous_le_comap _ (continuous_subtype_val.subtype_mk _)

/-- The projections `G₊ ∧_K Z → S^L ∧ Z → S^L ∧ Y` and `G₊ ∧_K Z → G₊ ∧_H Y → S^L ∧ Y` agree. -/
theorem _root_.TopComb.LocalSection.project_extend (s : LocalSection K L) (s' : LocalSection H L)
    (e : ∀ l, s' l = s l) (hHK : H ≤ K)
    (hL : ∀ (h : H) (l : L), (Subgroup.inclusion hHK h) • l = h • l)
    (q : PointedEquivariantMap H (Inflated (Subgroup.inclusion hHK) Z) Y (Inflated.of _ z₀) y₀)
    (c : PointedEquivariantMap K Z (PointedInduced (H := H) y₀) z₀ PointedInduced.base)
    (hc : ∀ z : Z, c.1 z = PointedInduced.mk 1 (q.1 (Inflated.of _ z)) ∨
      (q.1 (Inflated.of _ z) = y₀ ∧
        ∃ k : K, (k : G) ∉ H ∧ ∃ y, c.1 z = PointedInduced.mk (k : G) y))
    (x : PointedInduced (H := K) z₀) :
    (s'.project hy₀).1 ((PointedInduced.extend PointedInduced.smul_base c).1 x) =
      (suspTarget (hy₀ := hz₀) (hy₀' := hy₀) (LinearEquiv.refl ℝ L) hL q).1
        (Inflated.of _ ((s.project hz₀).1 x)) := by
  obtain ⟨⟨g, z⟩, rfl⟩ := PointedInduced.exists_mk_eq x
  have hq : ∀ (w : OnePoint L) (z : Z),
      (suspTarget (hy₀ := hz₀) (hy₀' := hy₀) (LinearEquiv.refl ℝ L) hL q).1
        (Inflated.of _ (Smash.mk w z)) = Smash.mk w (q.1 (Inflated.of _ z)) := fun w z ↦ by
    cases w <;> rfl
  refine (congrArg (s'.project hy₀).1 (PointedInduced.extend_apply _ c g z)).trans ?_
  by_cases hg : ∃ (l : L) (k : K), ‖l‖ < 1 ∧ g = s l * k
  · obtain ⟨l, k, hl, rfl⟩ := hg
    rw [s.project_mk hz₀ hl.le, hq, mul_smul, ← Subgroup.smul_def, ← c.1.map_smul]
    rcases hc (k • z) with h | ⟨h0, k', hk', y, h⟩
    · rw [h, PointedInduced.smul_mk, mul_one]
      have h1 := s'.project_mk hy₀ hl.le 1 (q.1 (Inflated.of _ (k • z)))
      rwa [e, Subgroup.coe_one, mul_one, one_smul] at h1
    · rw [h, h0, Smash.mk_right, PointedInduced.smul_mk]
      refine s'.project_of_forall_ne hy₀ (fun l' h' hl' e' ↦ hk' ?_) y
      rw [e] at e'
      have h2 := (s.eq_and_eq hl.le hl'.le (h := k') (h' := ⟨h', hHK h'.2⟩) e').2
      rw [h2]
      exact h'.2
  · have hg' : ∀ (l : L) (k : K), ‖l‖ < 1 → g ≠ s l * k := fun l k hl h ↦ hg ⟨l, k, hl, h⟩
    rw [s.project_of_forall_ne hz₀ hg']
    refine Eq.trans ?_ (suspTarget_base (LinearEquiv.refl ℝ L) hL q).symm
    have h3 : ∀ (k : K) (y : Y),
        (s'.project hy₀).1 (g • PointedInduced.mk (k : G) y) = Smash.base := fun k y ↦ by
      rw [PointedInduced.smul_mk]
      refine s'.project_of_forall_ne hy₀ (fun l h hl e' ↦ hg' l (⟨h, hHK h.2⟩ * k⁻¹) hl ?_) y
      rw [e] at e'
      change g = s l * ((h : G) * (k : G)⁻¹)
      rw [← mul_assoc, ← e', mul_inv_cancel_right]
    rcases hc z with h | ⟨-, k', -, y, h⟩
    · rw [h]
      exact h3 1 _
    · rw [h]
      exact h3 k' y

/-- **The composition of the transfers of** `G/K` **and** `K/H` (T. tom Dieck, *Transformation
Groups*, p. 158), for closed subgroups `H ≤ K` of a compact Lie group `G` such that `H` is open in
`K`. Let `Z` be a pointed `K`-space, `Y` a pointed `H`-space, `c : Z → G₊ ∧_H Y` a pointed `K`-map
and `q : Z → Y` a pointed `H`-map, such that for each `z ∈ Z` either `c(z) = [1, q(z)]`, or
`q(z) = *` and `c(z) = [k, y]` with `k ∈ K`, `k ∉ H`. Then `c_* t_K(z) = t_H(q_* res_H z)` for the
transfers `t_K` and `t_H`, for all `z ∈ ω₀ᴷ(X; Z)`. -/
theorem mapHom_extend_wirthmullerCompactLie (hHK : H ≤ K) (ho : IsOpen (H.subgroupOf K : Set K))
    (hLK : ∀ (h : H) (l : L), (Subgroup.inclusion hHK h) • l = h • l)
    (hL : ∀ (k : K) (l : L), ‖k • l‖ = ‖l‖)
    (hθ : letI := cosetIsotropyAction I hK; ∀ (k : K) l, θ (k • l) = k • θ l)
    (hH : IsClosed (H : Set G)) :
    ∃ (θ' : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H) (hL' : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
      (hθ' : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ' (h • l) = h • θ' l),
      ∀ {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
        {hx₀ : ∀ g : G, g • x₀ = x₀} {Y : Type*} [TopologicalSpace Y] [MulAction H Y]
        [ContinuousSMul H Y] {y₀ : Y} {hy₀ : ∀ h : H, h • y₀ = y₀} {Z : Type*} [TopologicalSpace Z]
        [MulAction K Z] [ContinuousSMul K Z] {z₀ : Z} {hz₀ : ∀ k : K, k • z₀ = z₀}
        (q : PointedEquivariantMap H (Inflated (Subgroup.inclusion hHK) Z) Y (Inflated.of _ z₀) y₀)
        (c : PointedEquivariantMap K Z (PointedInduced (H := H) y₀) z₀ PointedInduced.base)
        (_ : ∀ z : Z, c.1 z = PointedInduced.mk 1 (q.1 (Inflated.of _ z)) ∨
          (q.1 (Inflated.of _ z) = y₀ ∧ ∃ k : K, (k : G) ∉ H ∧
            ∃ y, c.1 z = PointedInduced.mk (k : G) y))
        (z : StableClassesOver (AdmissibleReps.continuous K) (resFix K hx₀) hz₀),
        (mapHom (.id G x₀) (PointedInduced.extend PointedInduced.smul_base c)
          (wirthmullerCompactLie (hx₀ := hx₀) hL hθ (mapHom (.id K x₀) (originMap L hz₀) z)) :
            StableClassesOver (AdmissibleReps.continuous G) hx₀
              (PointedInduced.smul_base (H := H) (x₀ := y₀))) =
          wirthmullerCompactLie hL' hθ' (mapHom (.id H x₀) (originMap L hy₀)
            (changeHom (Subgroup.inclusion hHK) (continuous_le_comap_inclusion hHK)
              (toInflated _ x₀ fun _ _ ↦ rfl) q z :
                StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) hy₀)) := by
  obtain ⟨s, hs, -⟩ := exists_isTangentSection hL hθ
  obtain ⟨θ', hs', hθ'⟩ := hs.ofIsOpen hH hHK ho fun h l ↦ (hLK h l).symm
  have hL' : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖ := fun h l ↦ by rw [← hLK, hL]
  refine ⟨θ', hL', hθ', fun {X} _ _ _ {x₀ hx₀ Y} _ _ _ {y₀ hy₀ Z} _ _ _ {z₀ hz₀} q c hc z ↦ ?_⟩
  set s' := s.ofIsOpen hHK ho fun h l ↦ (hLK h l).symm
  refine (bijective_projectHom_of_isTangentSection (hx₀ := hx₀) (hy₀ := hy₀) hL' hθ' hs').1 ?_
  have h1 := projectHom_wirthmullerCompactLie (hx₀ := hx₀) hL hθ hs
    (mapHom (.id K x₀) (originMap L hz₀) z)
  have h2 := projectHom_wirthmullerCompactLie (hx₀ := hx₀) hL' hθ' hs'
    (mapHom (.id H x₀) (originMap L hy₀)
      (changeHom (Subgroup.inclusion hHK) (continuous_le_comap_inclusion hHK)
        (toInflated _ x₀ fun _ _ ↦ rfl) q z :
          StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) hy₀))
  rw [mapHom_mapHom, negSmash_comp_originMap] at h1 h2
  refine Eq.trans ?_ h2.symm
  generalize (wirthmullerCompactLie (hx₀ := hx₀) hL hθ (mapHom (.id K x₀) (originMap L hz₀) z)) = w
    at h1 ⊢
  have hc₁ := continuous_le_comap_inclusion (G := G) hHK
  let Φ : StableClassesOver (AdmissibleReps.continuous K) (resFix K hx₀) (suspBase L hz₀) →+
      StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀) :=
    changeHom (Subgroup.inclusion hHK) hc₁ (toInflated _ x₀ fun _ _ ↦ rfl)
      (suspTarget (hy₀ := hz₀) (hy₀' := hy₀) (LinearEquiv.refl ℝ L) hLK q)
  have h3 : Φ (projectHom s (continuous_le_comap_subtype K) w) =
      mapHom (.id H x₀) (originMap L hy₀) (changeHom (Subgroup.inclusion hHK) hc₁
        (toInflated _ x₀ fun _ _ ↦ rfl) q z : StableClassesOver (AdmissibleReps.continuous H)
          (resFix H hx₀) hy₀) := by
    rw [h1, mapHom_changeHom]
    refine (changeHom_mapHom _ _ _ _ _ _).trans ?_
    refine congrArg (fun β ↦ changeHom (Subgroup.inclusion hHK) hc₁ _ β z) ?_
    exact Subtype.ext (EquivariantMap.ext fun y ↦ rfl)
  refine Eq.trans ?_ h3
  have h4 : projectHom s (continuous_le_comap_subtype K) w =
      changeHom K.subtype (continuous_le_comap_subtype K) (toInflated _ x₀ fun _ _ ↦ rfl)
        ((s.project hz₀).comp (ofInflated K.subtype PointedInduced.base fun _ _ ↦ rfl)) w := by
    refine (mapHom_changeHom _ _ _ _ _ w).trans ?_
    rfl
  have h5 : projectHom s' (continuous_le_comap_subtype H)
      (mapHom (.id G x₀) (PointedInduced.extend PointedInduced.smul_base c) w :
        StableClassesOver (AdmissibleReps.continuous G) hx₀
          (PointedInduced.smul_base (H := H) (x₀ := y₀))) =
      changeHom H.subtype (continuous_le_comap_subtype H) (toInflated _ x₀ fun _ _ ↦ rfl)
        (((s'.project hy₀).comp (ofInflated H.subtype PointedInduced.base fun _ _ ↦ rfl)).comp
          ((PointedInduced.extend PointedInduced.smul_base c).infl H.subtype)) w := by
    refine (mapHom_changeHom _ _ _ _ _ _).trans ((changeHom_mapHom _ _ _ _ _ w).trans ?_)
    rfl
  rw [h4, h5]
  refine (changeHom_changeHom (φ := K.subtype) (ψ := Subgroup.inclusion hHK) _ _ _ hc₁
    (continuous_le_comap_subtype H) _ _ _ _ (fun _ ↦ rfl) (fun y ↦ ?_) w).symm
  exact s.project_extend s' (fun _ ↦ rfl) hHK hLK q c hc y

end StableClassesOver

end TopComb
