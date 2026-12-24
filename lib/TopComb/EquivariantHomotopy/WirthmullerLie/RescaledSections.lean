module

public import TopComb.EquivariantHomotopy.WirthmullerLie.WirthmullerIsomorphism

/-!
# Independence of the Wirthmüller isomorphism of the local section

Let `s, s' : L → G` be local sections of `G → G/H` (`TopComb.LocalSection`).

* `TopComb.LocalSection.project_homotopic_of_rescaled`: if `s'(l) = s(r l)` with `0 < r ≤ 1`, then
  the projections `G₊ ∧_H Y → S^L ∧ Y` which belong to `s` and `s'` are homotopic; hence the
  projection homomorphisms `ω₀ᴳ(X; G₊ ∧_H Y) → ω₀ᴴ(X; S^L ∧ Y)` are equal
  (`TopComb.StableClassesOver.projectHom_eq_of_rescaled`).
* `TopComb.StableClassesOver.tubeClass_congr`: the construction (6.13) of T. tom Dieck,
  *Transformation Groups*, de Gruyter, 1987, p. 148, depends only on the point and on the linear
  isomorphism `L ⊕ W ≅ V` of a tubular neighbourhood, and not on the local section.
* `TopComb.StableClassesOver.projectHom_eq_of_tube`: the projection homomorphisms for `s` and `s'`
  are equal if there are tubular neighbourhoods for `s` and `s'` with the same point and the same
  isomorphism `L ⊕ W ≅ V`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti unitInterval

universe v

namespace TopComb

namespace LocalSection

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {H : Subgroup G} [CompactSpace H] {L : Type*} [NormedAddCommGroup L] [DistribMulAction H L]
  [NormedSpace ℝ L] [FiniteDimensional ℝ L] [SMulCommClass H ℝ L] {Y : Type*} [TopologicalSpace Y]
  [MulAction H Y] [ContinuousSMul H Y] {y₀ : Y} (hy₀ : ∀ h : H, h • y₀ = y₀)
  (s s' : LocalSection H L)

/-- **Rescaling a local section** does not change the homotopy class of the projection
`G₊ ∧_H Y → S^L ∧ Y`. -/
theorem project_homotopic_of_rescaled {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hs : ∀ l, s' l = s (r • l)) :
    PointedEquivariantHomotopic (s.project hy₀) (s'.project hy₀) := by
  let ρ : I → ℝ := fun t ↦ (1 - (t : ℝ)) + t * r
  have hρ : ∀ t, 0 < ρ t := fun t ↦ by
    have h1 : r ≤ ρ t := by
      change r ≤ 1 - (t : ℝ) + t * r
      nlinarith [t.2.1, t.2.2, mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 hr₁)]
    exact hr.trans_le h1
  have hρ₁ : ∀ t, ρ t ≤ 1 := fun t ↦ by
    change 1 - (t : ℝ) + t * r ≤ 1
    nlinarith [t.2.1, mul_le_of_le_one_right t.2.1 hr₁]
  have hρc : Continuous ρ := by fun_prop
  have hn : ∀ t (l : L), 1 ≤ ‖l‖ → 1 ≤ ‖(ρ t)⁻¹ • l‖ := fun t l hl ↦ by
    rw [_root_.norm_smul, norm_inv, Real.norm_of_nonneg (hρ t).le]
    exact hl.trans (le_mul_of_one_le_left (norm_nonneg l) ((one_le_inv₀ (hρ t)).2 (hρ₁ t)))
  let F : I → L → Y → RepSuspension H L hy₀ := fun t l y ↦ Smash.mk (ballExpand ((ρ t)⁻¹ • l)) y
  have h₀ : ∀ t l y, 1 ≤ ‖l‖ → F t l y = Smash.base := fun t l y hl ↦ by
    change Smash.mk (ballExpand ((ρ t)⁻¹ • l)) y = _
    rw [ballExpand_of_le (hn t l hl), Smash.mk_left]
  have hF₀ : ∀ l y, F 0 l y = Smash.mk (ballExpand l) y := fun l y ↦ by simp [F, ρ]
  have hF₁ : ∀ l y, F 1 l y = Smash.mk (ballExpand (r⁻¹ • l)) y := fun l y ↦ by simp [F, ρ]
  refine s.inducedMap_homotopic hy₀ Smash.smul_base F ?_ h₀ (fun t l ↦ Smash.mk_right _)
    (fun t h l y ↦ ?_) (fun g y ↦ ?_) fun g y ↦ ?_
  · refine Collapse.continuous_mk.comp ((continuous_ballExpand.comp ?_).prodMk
      (continuous_snd.comp continuous_snd))
    exact ((hρc.inv₀ fun t ↦ (hρ t).ne').comp continuous_fst).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  · change Smash.mk (ballExpand ((ρ t)⁻¹ • h • l)) (h • y) = _
    rw [← smul_comm h, ballExpand_smul]
    · rfl
    · exact s.norm_smul h _
  · rcases s.section_cases (Y := Y) (B := RepSuspension H L hy₀) g with
      ⟨l, k, hl, rfl⟩ | ⟨h1, h2⟩
    · rw [s.project_mk hy₀ hl.le, s.sectionExtend_apply (h₀ 0) hl.le, hF₀]
    · rw [s.project_of_forall_ne hy₀ h1, h2]
  · rcases s.section_cases (Y := Y) (B := RepSuspension H L hy₀) g with
      ⟨l, k, hl, rfl⟩ | ⟨h1, h2⟩
    · rw [s.sectionExtend_apply (h₀ 1) hl.le, hF₁]
      by_cases h3 : ‖l‖ < r
      · have h4 : ‖r⁻¹ • l‖ ≤ 1 := by
          rw [_root_.norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]
          exact h3.le
        rw [← s'.project_mk hy₀ h4, hs, smul_inv_smul₀ hr.ne']
      · rw [ballExpand_of_le, Smash.mk_left]
        · refine s'.project_of_forall_ne hy₀ (fun l' k' hl' e ↦ h3 ?_) y
          rw [hs] at e
          have h5 : ‖r • l'‖ < r := by
            rw [_root_.norm_smul, Real.norm_of_nonneg hr.le]
            exact mul_lt_of_lt_one_right hr hl'
          rw [(s.eq_and_eq hl.le (h5.le.trans hr₁) e).1]
          exact h5
        · rw [_root_.norm_smul, norm_inv, Real.norm_of_nonneg hr.le, le_inv_mul_iff₀ hr, mul_one]
          exact not_lt.1 h3
    · rw [h2]
      refine s'.project_of_forall_ne hy₀ (fun l' k' hl' e ↦ h1 (r • l') k' ?_ ?_) y
      · rw [_root_.norm_smul, Real.norm_of_nonneg hr.le]
        exact (mul_lt_of_lt_one_right hr hl').trans_le hr₁
      · rw [e, hs]

end LocalSection

namespace StableClassesOver

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {H : Subgroup G} [CompactSpace H] {L : Type*} [NormedAddCommGroup L]
  [DistribMulAction H L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [SMulCommClass H ℝ L]
  {Y : Type*} [TopologicalSpace Y] [MulAction H Y] [ContinuousSMul H Y] {y₀ : Y}
  {hy₀ : ∀ h : H, h • y₀ = y₀} {X : Type*} [TopologicalSpace X] [MulAction G X]
  {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀} (s s' : LocalSection H L)
  {𝒜 : AdmissibleReps G} {ℬ : AdmissibleReps H} (h : 𝒜 ≤ ℬ.comap H.subtype)

omit [CompactSpace G] in
theorem projectHom_eq_of_rescaled {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hs : ∀ l, s' l = s (r • l)) :
    (projectHom s h : StableClassesOver 𝒜 hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) →+
      StableClassesOver ℬ (resFix H hx₀) (suspBase L hy₀)) = projectHom s' h := by
  refine AddMonoidHom.ext fun z ↦ ?_
  exact DFunLike.congr_fun (mapHom_congr (.refl _)
    (s.project_homotopic_of_rescaled hy₀ s' hr hr₁ hs)) _

section Tube

variable [ContinuousSMul G X] {s s'} {V : ComplexRep G} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction H W] [SMulCommClass H ℝ W]

omit [T2Space G] [SMulCommClass H ℝ L] in
/-- **The construction (6.13) does not depend on the local section**: it depends only on the point
and on the linear isomorphism `L ⊕ W ≅ V` of the tubular neighbourhood. -/
theorem tubeClass_congr (T : OrbitTube s V W) (T' : OrbitTube s' V W) (hp : T'.point = T.point)
    (hT : T'.sum = T.sum) (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G) (hV : V ∈ 𝒜) {U : ComplexRep G}
    (hU : U ∈ 𝒜) (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (suspBase L hy₀)) Smash.base Smash.base) :
    (tubeClass s T h𝒜 hV hU f : StableClassesOver 𝒜 hx₀ PointedInduced.smul_base) =
      tubeClass s' T' h𝒜 hV hU f := by
  obtain ⟨p, a1, e, a2, a3, a4, a5, a6⟩ := T
  obtain ⟨p', b1, e', b2, b3, b4, b5, b6⟩ := T'
  obtain rfl : p' = p := hp
  obtain rfl : e' = e := hT
  rfl

include h in
theorem projectHom_eq_of_tube (T : OrbitTube s V W) (T' : OrbitTube s' V W)
    (hp : T'.point = T.point) (hT : T'.sum = T.sum) (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G)
    (hV : V ∈ 𝒜) (hcof : AdmissibleReps.IsCofinalAlong H.subtype 𝒜 ℬ) :
    (projectHom s h : StableClassesOver 𝒜 hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) →+
      StableClassesOver ℬ (resFix H hx₀) (suspBase L hy₀)) = projectHom s' h := by
  have := V.smulCommClass_real
  refine AddMonoidHom.ext fun c ↦ ?_
  obtain ⟨U, hU, d, hd⟩ := exists_res_eq hcof h (mapHom (.id H x₀) (negSmash hy₀ L)
    (projectHom s h c : StableClassesOver ℬ (resFix H hx₀) (suspBase L hy₀)))
  induction d using Quotient.inductionOn with
  | h f =>
    have h1 := projectHom_tubeClass (hy₀ := hy₀) (hx₀ := hx₀) s h T h𝒜 hV hU f
    have h2 := projectHom_tubeClass (hy₀ := hy₀) (hx₀ := hx₀) s' h T' h𝒜 hV hU f
    have h3 : (projectHom s h (tubeClass s T h𝒜 hV hU f : StableClassesOver 𝒜 hx₀
        PointedInduced.smul_base) : StableClassesOver ℬ (resFix H hx₀) (suspBase L hy₀)) =
          projectHom s h c := by
      refine h1.trans ((congrArg _ hd).trans ((mapHom_mapHom _ _ _ _ _).trans ?_))
      rw [show (negSmash hy₀ L).comp (negSmash hy₀ L) = .id H _ from
        Subtype.ext (EquivariantMap.ext (negSmash_negSmash hy₀)),
        show (PointedEquivariantMap.id H x₀).comp (.id H x₀) = .id H x₀ from rfl]
      exact DFunLike.congr_fun mapHom_id _
    have h4 := (bijective_projectHom (hy₀ := hy₀) s h T h𝒜 hV hcof).1 h3
    rw [← h4, tubeClass_congr T T' hp hT h𝒜 hV hU f, h2, ← h1,
      tubeClass_congr T T' hp hT h𝒜 hV hU f]

end Tube

end StableClassesOver

end TopComb
