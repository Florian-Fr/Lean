module

public import TopComb.TransformationGroups.TwistedNumerableTransport
public import TopComb.TransformationGroups.TwistedTransport

/-!
# Classifying maps of numerable twisted bundles

The two steps in the classification on pp. 59–60 of T. tom Dieck, *Transformation Groups*.
Every numerable bundle is induced from the join. An isomorphism of induced bundles gives a
homotopy between their classifying maps, by the uniqueness assertion of I(8.12).
-/

@[expose] public section

noncomputable section

open Topology SemidirectProduct

namespace TopComb.TwistedBundle

variable {Γ G B X : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [IsTopologicalGroup Γ] [IsTopologicalGroup G] [TopologicalSpace B] [MulAction Γ B]
  {α : Γ →* MulAut G} [TopologicalSpace X] [MulAction Γ X] [MulAction G X] {p : X → B}

local instance joinΓ : MulAction Γ (JoinBase α) := joinBaseAction α
local instance joinG : MulAction G (JoinTotal α) := leftAction α _
local instance joinAct : MulAction Γ (JoinTotal α) := rightAction α _

/-- A numerable twisted bundle is an equivariant pullback of the universal one. -/
theorem exists_iso_join_pullback (h : IsTwistedBundle α p) (hn : h.IsNumerable) :
    ∃ (f : C(B, JoinBase α)) (hf : ∀ (γ : Γ) b, f (γ • b) = γ • f b),
      letI := InducedBundle.mulAction (f := f) (joinPrincipal h.continuous_aut).proj_smul
      letI := (joinTwisted h.continuous_aut).pullAction (f := f) hf
      ∃ e : X ≃ₜ InducedBundle (joinProj α) f, (∀ x, (e x).proj = p x) ∧
        (∀ (g : G) x, e (g • x) = g • e x) ∧ ∀ (γ : Γ) x, e (γ • x) = γ • e x := by
  obtain ⟨F, f, hF, hf, hcov⟩ := exists_join_bundle_map h hn
  refine ⟨f, hf, ?_⟩
  let := InducedBundle.mulAction (f := f) (joinPrincipal h.continuous_aut).proj_smul
  let := (joinTwisted h.continuous_aut).pullAction (f := f) hf
  have hG (g : G) x : F (g • x) = g • F x := by
    have he := hF (inl g) x
    change F (g • ((1 : Γ) • x)) = g • F x at he
    rwa [one_smul] at he
  have hΓ (γ : Γ) x : F (γ • x) = γ • F x := by
    have he := hF (inr γ) x
    change F ((1 : G) • (γ • x)) = γ • F x at he
    rwa [one_smul] at he
  obtain ⟨e, he, hi⟩ := (joinPrincipal h.continuous_aut).isHomeomorph_toInducedBundle
    h.principal f.continuous ⟨F, hG⟩ hcov
  refine ⟨hi.homeomorph, fun x => (he x).1, e.map_smul, fun γ x => ?_⟩
  exact InducedBundle.ext ((he _).1.trans ((h.proj_smul _ _).trans
    (congrArg (γ • ·) (he x).1.symm))) ((he _).2.trans ((hΓ _ _).trans
      (congrArg (γ • ·) (he x).2.symm)))

variable [ContinuousSMul Γ B] (hα : Continuous fun z : Γ × G => α z.1 z.2)
  {f₀ f₁ : C(B, JoinBase α)} (h₀ : ∀ (γ : Γ) b, f₀ (γ • b) = γ • f₀ b)
  (h₁ : ∀ (γ : Γ) b, f₁ (γ • b) = γ • f₁ b)

/-- Isomorphic pullbacks of the universal bundle have equivariantly homotopic
classifying maps. -/
theorem homotopy_of_pullbacksIso
    (hi : (joinTwisted hα).PullbacksIso (f₀ := f₀) (f₁ := f₁) h₀ h₁) :
    ∃ k : f₀.Homotopy f₁, ∀ t (γ : Γ) b, k (t, γ • b) = γ • k (t, b) := by
  let h := joinTwisted hα
  let := InducedBundle.mulAction (f := f₀) h.principal.proj_smul
  let := InducedBundle.mulAction (f := f₁) h.principal.proj_smul
  let := h.pullAction (f := f₀) h₀
  let := h.pullAction (f := f₁) h₁
  obtain ⟨e, he, heG, heΓ⟩ := hi
  have H := h.pullback (f := f₀) h₀ f₀.continuous
  let F₀ : C(InducedBundle (joinProj α) f₀, JoinTotal α) :=
    ⟨InducedBundle.toTotal, InducedBundle.continuous_toTotal⟩
  let F₁ : C(InducedBundle (joinProj α) f₀, JoinTotal α) :=
    ⟨InducedBundle.toTotal ∘ e, InducedBundle.continuous_toTotal.comp e.continuous⟩
  have ht (a : G ⋊[α] Γ) (x : JoinTotal α) :
      a.left • (a.right • x) = a • x := by
    change (inl a.left : G ⋊[α] Γ) • ((inr a.right : G ⋊[α] Γ) • x) = _
    rw [← mul_smul, inl_left_mul_inr_right]
  have HF₀ : IsJoinMap H F₀ f₀ :=
    ⟨fun a z => ht a z.toTotal, h₀, fun z => z.proj_eq.symm⟩
  have HF₁ : IsJoinMap H F₁ f₁ := by
    refine ⟨fun a z => ?_, h₁, fun z => (e z).proj_eq.symm.trans (congrArg f₁ (he z))⟩
    change (e (a.left • (a.right • z))).toTotal = a • (e z).toTotal
    rw [heG, heΓ]
    exact ht a _
  obtain ⟨_, k, hk⟩ := join_homotopy H HF₀ HF₁
  exact ⟨k, fun t => (hk t).2.1⟩

/-- Every pullback of the universal twisted bundle is numerable. -/
theorem numerable_join_pullback :
    letI := InducedBundle.mulAction (f := f₀) (joinPrincipal hα).proj_smul
    letI := (joinTwisted hα).pullAction (f := f₀) h₀
    ((joinTwisted hα).pullback (f := f₀) h₀ f₀.continuous).IsNumerable := by
  let h := joinTwisted hα
  let := InducedBundle.mulAction (f := f₀) h.principal.proj_smul
  let := h.pullAction (f := f₀) h₀
  have k := h.pullback (f := f₀) h₀ f₀.continuous
  let := k.action
  obtain ⟨π, hi, hF⟩ := joinNumerable hα
  let ρ : PartitionOfUnity ℕ B := {
    toFun := fun i => (π i).comp f₀
    locallyFinite' := π.locallyFinite.preimage_continuous f₀.continuous
    nonneg' := fun i x => π.nonneg i (f₀ x)
    sum_eq_one' := fun x _ => π.sum_eq_one' (f₀ x) (Set.mem_univ _)
    sum_le_one' := fun x => π.sum_le_one' (f₀ x) }
  refine ⟨ρ, fun n γ b => ?_, fun n => ?_⟩
  · change π n (f₀ (γ • b)) = π n (f₀ b)
    rw [h₀, hi]
  · obtain ⟨F, he⟩ := hF n
    let S := {z : InducedBundle (joinProj α) f₀ // 0 < ρ n z.proj}
    have hz (z : S) : 0 < π n (joinProj α z.val.toTotal) := by
      rw [← z.val.proj_eq]
      exact z.property
    let L : C(S, {x : JoinTotal α // 0 < π n (joinProj α x)}) :=
      ⟨fun z => ⟨z.val.toTotal, hz z⟩,
        (InducedBundle.continuous_toTotal.comp continuous_subtype_val).subtype_mk _⟩
    exact ⟨F.comp L, fun a z hpos => he a (L z) (hz ⟨a • z.val, hpos⟩)⟩

/-- Two pullbacks of the universal twisted bundle are isomorphic if and only if their
classifying maps are equivariantly homotopic. -/
theorem pullbacksIso_iff [CompactSpace Γ] [CompactSpace G]
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    (joinTwisted hα).PullbacksIso (f₀ := f₀) (f₁ := f₁) h₀ h₁ ↔
      ∃ k : f₀.Homotopy f₁, ∀ t (γ : Γ) b, k (t, γ • b) = γ • k (t, b) := by
  refine ⟨homotopy_of_pullbacksIso hα h₀ h₁, ?_⟩
  rintro ⟨k, hk⟩
  let H : C(B × unitInterval, JoinBase α) :=
    ⟨fun z => k (z.2, z.1), k.continuous.comp continuous_swap⟩
  have h₀' : (fun y => H (y, 0)) = ⇑f₀ := funext k.map_zero_left
  have h₁' : (fun y => H (y, 1)) = ⇑f₁ := funext k.map_one_left
  have he := (joinTwisted hα).pullbacksIso_of_numerable hΓ hG (joinNumerable hα) H
    (fun γ y t => hk t γ y)
  simpa only [h₀', h₁'] using he

end TopComb.TwistedBundle
