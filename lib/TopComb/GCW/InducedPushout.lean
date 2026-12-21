module

public import TopComb.GCW.Induced
public import TopComb.GCW.Adjunction
public import Mathlib.Topology.LocalAtTarget

/-!
# Induction preserves attaching spaces

T. tom Dieck, *Transformation Groups*, Exercise II.1.17.6: for a closed subgroup `H` of a locally
compact group `G`, the functor `Y ↦ G ×_H Y` carries pushouts of `H`-spaces to pushouts of
`G`-spaces. For the pushouts that attach `X` to `Y` along an equivariant map `f : A → Y` on a
closed invariant `A ⊆ X`: `G ×_H (Y ∪_f X)` is `G`-homeomorphic to `(G ×_H Y) ∪_{G ×_H f}
(G ×_H X)`, by `[g, F x] ↦ F [g, x]`, `[g, J y] ↦ J [g, y]`
(`TopComb.TwistedProduct.adjunctionHomeomorph`).
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

namespace TwistedProduct

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} {X Y : Type u} [MulAction H X] [MulAction H Y]
  [TopologicalSpace X] [TopologicalSpace Y] [ContinuousSMul H X] [ContinuousSMul H Y]
  {A : Set X} {f : A → Y} (h : AdjunctionSpace.IsEquivariantGluing H A f)

/-- The map `G ×_H f : G ×_H A → G ×_H Y`, `[g, a] ↦ [g, f a]`. -/
def inducedGluing (z : induced H A) : TwistedProduct H Y :=
  mk z.2.choose (f ⟨z.2.choose_spec.choose, z.2.choose_spec.choose_spec.1⟩)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [TopologicalSpace Y]
  [ContinuousSMul H X] [ContinuousSMul H Y] in
include h in
theorem inducedGluing_mk (g : G) (a : A) :
    inducedGluing (H := H) (f := f) ⟨mk g (a : X), mk_mem_induced g a.2⟩ = mk g (f a) := by
  set z : induced H A := ⟨mk g (a : X), mk_mem_induced g a.2⟩
  have hz := z.2.choose_spec.choose_spec.2
  obtain ⟨k, hk, hka⟩ := mk_eq_mk_iff.1 hz
  change mk z.2.choose (f ⟨z.2.choose_spec.choose, _⟩) = _
  rw [hk, mk_mul_smul]
  congr 1
  rw [← h.map_smul]
  congr 1
  exact Subtype.ext hka

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [TopologicalSpace Y]
  [ContinuousSMul H X] [ContinuousSMul H Y] in
include h in
theorem isEquivariantGluing_induced :
    AdjunctionSpace.IsEquivariantGluing G (induced H A) (inducedGluing (H := H) (f := f)) where
  smul_mem g _ hz := smul_mem_induced g hz
  map_smul g z := by
    obtain ⟨_, g', a, ha, rfl⟩ := z
    have e1 := inducedGluing_mk h (g * g') ⟨a, ha⟩
    have e2 := inducedGluing_mk h g' ⟨a, ha⟩
    simp only [smul_mk] at e1 ⊢
    rw [show (⟨mk (g * g') a, _⟩ : induced H A) = ⟨mk (g * g') a, mk_mem_induced _ ha⟩ from rfl,
      e1, e2, smul_mk]

omit [ContinuousSMul H Y] in
include h in
theorem continuous_inducedGluing (hf : Continuous f) :
    Continuous (inducedGluing (H := H) (f := f)) := by
  have hq := (isOpenQuotientMap_mk' (H := H) (A := X)).restrictPreimage (induced H A)
  refine hq.isQuotientMap.continuous_iff.2 ?_
  have hA : ∀ p : (mk' ⁻¹' induced H A : Set (G × X)), p.1.2 ∈ A := fun p ↦
    (mk_mem_induced_iff h.smul_mem).1 p.2
  have : inducedGluing (H := H) (f := f) ∘ (induced H A).restrictPreimage mk' =
      fun p : (mk' ⁻¹' induced H A : Set (G × X)) ↦ mk p.1.1 (f ⟨p.1.2, hA p⟩) := by
    funext p
    exact inducedGluing_mk h p.1.1 ⟨p.1.2, hA p⟩
  rw [this]
  exact continuous_mk'.comp ((continuous_fst.comp continuous_subtype_val).prodMk
    (hf.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))

variable [LocallyCompactSpace G]

/-- **tom Dieck, Exercise II.1.17.6.** For a closed subgroup `H` of a locally compact group `G`,
`G ×_H (Y ∪_f X) ≅ (G ×_H Y) ∪_{G ×_H f} (G ×_H X)` as `G`-spaces, by `[g, F x] ↦ F [g, x]` and
`[g, J y] ↦ J [g, y]`: induction preserves attaching spaces. -/
theorem exists_adjunctionHomeomorph (hH : IsClosed (H : Set G)) :
    letI := AdjunctionSpace.mulAction h
    letI := AdjunctionSpace.mulAction (isEquivariantGluing_induced h)
    ∃ Φ : TwistedProduct H (AdjunctionSpace A f) ≃ₜ
        AdjunctionSpace (induced H A) (inducedGluing (f := f)),
      (∀ g x, Φ (mk g (AdjunctionSpace.inl x)) = AdjunctionSpace.inl (mk g x)) ∧
      (∀ g y, Φ (mk g (AdjunctionSpace.inr y)) = AdjunctionSpace.inr (mk g y)) ∧
      ∀ (g : G) z, Φ (g • z) = g • Φ z := by
  let := AdjunctionSpace.mulAction h
  let := AdjunctionSpace.mulAction (isEquivariantGluing_induced h)
  have : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : ContinuousSMul H (AdjunctionSpace A f) := AdjunctionSpace.continuousSMul h
  have : ContinuousSMul G (AdjunctionSpace (induced H A) (inducedGluing (f := f))) :=
    AdjunctionSpace.continuousSMul (isEquivariantGluing_induced h)
  -- `Φ₀ : Y ∪_f X → (G ×_H Y) ∪ (G ×_H X)`, on the slice `e ×_H (Y ∪_f X)`.
  let Φ₀ := AdjunctionSpace.desc (A := A) (f := f)
    ((⟨AdjunctionSpace.inl, AdjunctionSpace.continuous_inl⟩ :
      C(TwistedProduct H X, AdjunctionSpace (induced H A) (inducedGluing (f := f)))).comp
        ⟨fun x ↦ mk 1 x, continuous_mk_one⟩)
    ((⟨AdjunctionSpace.inr, AdjunctionSpace.continuous_inr⟩ :
      C(TwistedProduct H Y, AdjunctionSpace (induced H A) (inducedGluing (f := f)))).comp
        ⟨fun y ↦ mk 1 y, continuous_mk_one⟩)
    fun a ↦ by
      change AdjunctionSpace.inl (mk 1 (a : X)) = AdjunctionSpace.inr (mk 1 (f a))
      rw [← inducedGluing_mk h 1 a]
      exact AdjunctionSpace.inl_coe (f := inducedGluing (f := f))
        ⟨mk 1 (a : X), mk_mem_induced 1 a.2⟩
  have hΦ₀ : ∀ (k : H) z, Φ₀ (k • z) = (k : G) • Φ₀ z := by
    intro k z
    rcases AdjunctionSpace.inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · change AdjunctionSpace.inl (mk 1 (k • x)) = AdjunctionSpace.inl ((k : G) • mk 1 x)
      rw [mk_one_smul]
    · change AdjunctionSpace.inr (mk 1 (k • y)) = AdjunctionSpace.inr ((k : G) • mk 1 y)
      rw [mk_one_smul]
  let Φ : TwistedProduct H (AdjunctionSpace A f) →
      AdjunctionSpace (induced H A) (inducedGluing (f := f)) :=
    lift (fun g z ↦ g • Φ₀ z) fun g k z ↦ by rw [hΦ₀, mul_smul]
  -- `Ψ : (G ×_H Y) ∪ (G ×_H X) → G ×_H (Y ∪_f X)`.
  let Ψ := AdjunctionSpace.desc (A := induced H A) (f := inducedGluing (f := f))
    (⟨map AdjunctionSpace.inl fun k x ↦ (AdjunctionSpace.smul_inl h k x).symm,
      continuous_map AdjunctionSpace.continuous_inl⟩ :
      C(TwistedProduct H X, TwistedProduct H (AdjunctionSpace A f)))
    (⟨map AdjunctionSpace.inr fun k y ↦ (AdjunctionSpace.smul_inr h k y).symm,
      continuous_map AdjunctionSpace.continuous_inr⟩ :
      C(TwistedProduct H Y, TwistedProduct H (AdjunctionSpace A f)))
    fun z ↦ by
      obtain ⟨_, g, a, ha, rfl⟩ := z
      have e := inducedGluing_mk h g ⟨a, ha⟩
      simp only [ContinuousMap.coe_mk] at e ⊢
      rw [e, map_mk, map_mk]
      congr 1
      exact AdjunctionSpace.inl_coe (f := f) ⟨a, ha⟩
  have hΦmk : ∀ g z, Φ (mk g z) = g • Φ₀ z := fun g z ↦ lift_mk _ _ g z
  have hΨsmul : ∀ (g : G) w, Ψ (g • w) = g • Ψ w := by
    intro g w
    rcases AdjunctionSpace.inl_or_inr w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · change map _ _ (g • x) = g • map _ _ x
      rw [map_smul]
    · change map _ _ (g • y) = g • map _ _ y
      rw [map_smul]
  have hΨΦ₀ : ∀ z, Ψ (Φ₀ z) = mk 1 z := by
    intro z
    rcases AdjunctionSpace.inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact map_mk _ _ 1 x
    · exact map_mk _ _ 1 y
  have hΦc : Continuous Φ := continuous_lift (by
    have : Continuous Φ₀ := Φ₀.continuous
    fun_prop)
  have linv : Function.LeftInverse Ψ Φ := by
    intro w
    induction w using ind with
    | hp g z =>
      rw [hΦmk, hΨsmul, hΨΦ₀, smul_mk, mul_one]
  have rinv : Function.RightInverse Ψ Φ := by
    intro w
    rcases AdjunctionSpace.inl_or_inr w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · induction x using ind with
      | hp g x =>
        change Φ (map _ _ (mk g x)) = _
        rw [map_mk, hΦmk]
        change g • AdjunctionSpace.inl (mk 1 x) = _
        rw [AdjunctionSpace.smul_inl, smul_mk, mul_one]
    · induction y using ind with
      | hp g y =>
        change Φ (map _ _ (mk g y)) = _
        rw [map_mk, hΦmk]
        change g • AdjunctionSpace.inr (mk 1 y) = _
        rw [AdjunctionSpace.smul_inr, smul_mk, mul_one]
  refine ⟨⟨⟨Φ, Ψ, linv, rinv⟩, hΦc, Ψ.continuous⟩, fun g x ↦ ?_, fun g y ↦ ?_, fun g w ↦ ?_⟩
  · change Φ (mk g (AdjunctionSpace.inl x)) = AdjunctionSpace.inl (mk g x)
    rw [hΦmk]
    change g • AdjunctionSpace.inl (mk 1 x) = _
    rw [AdjunctionSpace.smul_inl, smul_mk, mul_one]
  · change Φ (mk g (AdjunctionSpace.inr y)) = AdjunctionSpace.inr (mk g y)
    rw [hΦmk]
    change g • AdjunctionSpace.inr (mk 1 y) = _
    rw [AdjunctionSpace.smul_inr, smul_mk, mul_one]
  · induction w using ind with
    | hp g' z =>
      change Φ (g • mk g' z) = g • Φ (mk g' z)
      rw [smul_mk, hΦmk, hΦmk, mul_smul]

end TwistedProduct

end TopComb
