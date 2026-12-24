module

public import TopComb.EquivariantHomotopy.Suspension.SmashAdjunction
public import TopComb.GCW.Whitehead
public import TopComb.GCW.Cylinder

/-!
# Pointed homotopy sets of `G`-complexes and `ν`-equivalences

Let `X` be a pointed `G`-complex, that is, a relative `G`-complex `(X, {x₀})`, and let
`f : Y → Z` be a pointed `G`-map which is a `ν`-equivalence. Then
`f_* : [X, Y]⁰_G → [X, Z]⁰_G` is surjective if `Dim X ≤ ν` and bijective if `Dim X < ν`. This is
the pointed form of II.(2.6) of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 106,
which is used on p. 108.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

universe u v

namespace TopComb

namespace RelGCWComplex

variable {G : Type v} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G Y] [MulAction G Z] [ContinuousSMul G Y] [ContinuousSMul G Z] {x₀ : X} {y₀ : Y}
  {z₀ : Z}

/-- **II.(2.6) for pointed `G`-complexes, surjectivity.** For a pointed `G`-complex `X` with
`Dim X ≤ ν` and a pointed `ν`-equivalence `f : Y → Z`, the map `[X, Y]⁰_G → [X, Z]⁰_G` is
surjective. -/
theorem surjective_pointedPostcomp (K : RelGCWComplex G (univ : Set X) {x₀})
    {ν : Subgroup G → ℕ∞} (hdim : K.DimLE ν) (f : PointedEquivariantMap G Y Z y₀ z₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀) (hf : IsNuEquivalence f.1.toContinuousMap f.1.map_smul ν) :
    Function.Surjective (pointedPostcomp (X := X) (x₀ := x₀) f) := by
  intro q
  induction q using Quotient.inductionOn with
  | h φ =>
  obtain ⟨H, L, hHc, hHG, hHh, hLc, hLG, hLκ, hfL⟩ :=
    K.exists_extend_lift_of_isNuEquivalence hdim f.1.toContinuousMap f.1.map_smul hf
      (fun p ↦ φ.1 p.2) (φ.1.continuous.comp continuous_snd).continuousOn
      (fun g _ x _ ↦ φ.1.map_smul g x) (fun _ ↦ y₀) continuousOn_const
      (fun g _ _ ↦ (hy₀ g).symm) (by
        rintro _ rfl
        exact f.2.trans φ.2.symm)
  have hHcont : Continuous H := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact hHc
  have hLcont : Continuous L := by
    rw [← continuousOn_univ]
    exact hLc
  refine ⟨Quotient.mk _ ⟨⟨⟨L, hLcont⟩, fun g x ↦ hLG g x (mem_univ x)⟩, hLκ x₀ rfl⟩,
    Quotient.sound (PointedEquivariantHomotopic.symm ⟨{
      toFun := H
      continuous_toFun := hHcont
      map_zero_left := fun x ↦ hHh (0, x) (.inl ⟨rfl, mem_univ x⟩)
      map_one_left := fun x ↦ (hfL x (mem_univ x)).symm
      prop' := fun t g x ↦ hHG g t x (mem_univ x) }, fun t ↦
        (hHh (t, x₀) (.inr ⟨mem_univ t, rfl⟩)).trans φ.2⟩)⟩

/-- **II.(2.6) for pointed `G`-complexes, bijectivity.** For a pointed `G`-complex `X` with
`Dim X < ν` and a pointed `ν`-equivalence `f : Y → Z`, the map `[X, Y]⁰_G → [X, Z]⁰_G` is
bijective. -/
theorem bijective_pointedPostcomp (K : RelGCWComplex G (univ : Set X) {x₀})
    {ν : Subgroup G → ℕ∞} (hdim : K.DimLT ν) (f : PointedEquivariantMap G Y Z y₀ z₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀) (hf : IsNuEquivalence f.1.toContinuousMap f.1.map_smul ν) :
    Function.Bijective (pointedPostcomp (X := X) (x₀ := x₀) f) := by
  classical
  refine ⟨fun q₀ q₁ hq ↦ ?_, K.surjective_pointedPostcomp hdim.dimLE f hy₀ hf⟩
  induction q₀ using Quotient.inductionOn with
  | h g₀ =>
  induction q₁ using Quotient.inductionOn with
  | h g₁ =>
  obtain ⟨F, hF⟩ := Quotient.exact hq
  -- Lift the homotopy `f g₀ ≃ f g₁` over the cylinder `X × I` relative to `X × ∂I ∪ {x₀} × I`.
  let κ : GCyl X → Y := fun p ↦ if p.2 = x₀ then y₀ else if p.1 = 0 then g₀.1 p.2 else g₁.1 p.2
  have hκx : ∀ p : GCyl X, p.2 = x₀ → κ p = y₀ := fun p hp ↦ ite_eq_left hp
  have hκ0 : ∀ p : GCyl X, p.1 = 0 → κ p = g₀.1 p.2 := fun p hp ↦ by
    by_cases h : p.2 = x₀
    · rw [hκx p h, h]
      exact g₀.2.symm
    · exact (ite_eq_right h).trans (ite_eq_left hp)
  have hκ1 : ∀ p : GCyl X, p.1 = 1 → κ p = g₁.1 p.2 := fun p hp ↦ by
    by_cases h : p.2 = x₀
    · rw [hκx p h, h]
      exact g₁.2.symm
    · refine (ite_eq_right h).trans (ite_eq_right ?_)
      rw [show p.1 = 1 from hp]
      exact one_ne_zero
  have hc0 : IsClosed {p : GCyl X | p.1 = 0} :=
    isClosed_eq (continuous_fst (X := I) (Y := X)) continuous_const
  have hc1 : IsClosed {p : GCyl X | p.1 = 1} :=
    isClosed_eq (continuous_fst (X := I) (Y := X)) continuous_const
  have hcx : IsClosed {p : GCyl X | p.2 = x₀} :=
    K.isClosed_base.preimage (continuous_snd (X := I) (Y := X))
  have hκ : ContinuousOn κ (cylBase (C := (univ : Set X)) (D := {x₀})) := by
    have hsub : cylBase (C := (univ : Set X)) (D := {x₀}) ⊆
        ({p : GCyl X | p.1 = 0} ∪ {p : GCyl X | p.1 = 1}) ∪ {p : GCyl X | p.2 = x₀} := by
      rintro p (⟨h | h, -⟩ | h)
      exacts [.inl (.inl h), .inl (.inr h), .inr h]
    refine ContinuousOn.mono (ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed
      ?_ ?_ hc0 hc1) ?_ (hc0.union hc1) hcx) hsub
    · exact (g₀.1.continuous.comp (continuous_snd (X := I) (Y := X))).continuousOn.congr hκ0
    · exact (g₁.1.continuous.comp (continuous_snd (X := I) (Y := X))).continuousOn.congr hκ1
    · exact continuousOn_const.congr hκx
  obtain ⟨-, L, -, -, -, hLc, hLG, hLκ, -⟩ :=
    K.cylinder.exists_extend_lift_of_isNuEquivalence hdim.cylinder_dimLE f.1.toContinuousMap
      f.1.map_smul hf (fun q ↦ F (q.2.1, q.2.2))
      (F.continuous.comp (continuous_snd (X := I) (Y := GCyl X))).continuousOn
      (fun g _ p _ ↦ F.map_smul p.1 g p.2) κ hκ
      (by
        rintro g p (⟨h | h, -⟩ | h)
        · rw [hκ0 p h, hκ0 (g • p) h]
          exact g₀.1.map_smul g p.2
        · rw [hκ1 p h, hκ1 (g • p) h]
          exact g₁.1.map_smul g p.2
        · rw [hκx p h, hκx (g • p) (K.smul_mem_base g h), hy₀])
      (by
        rintro p (⟨h | h, -⟩ | h)
        · rw [hκ0 p h, h]
          exact (F.apply_zero p.2).symm
        · rw [hκ1 p h, h]
          exact (F.apply_one p.2).symm
        · rw [hκx p h, show p.2 = x₀ from h]
          exact f.2.trans (hF p.1).symm)
  have hLcont : Continuous L := by
    rw [← continuousOn_univ]
    exact hLc.mono fun p _ ↦ mem_univ p.2
  refine Quotient.sound ⟨{
    toFun := fun p ↦ L p
    continuous_toFun := hLcont
    map_zero_left := fun x ↦ (hLκ (0, x) (.inl ⟨.inl rfl, mem_univ x⟩)).trans (hκ0 (0, x) rfl)
    map_one_left := fun x ↦ (hLκ (1, x) (.inl ⟨.inr rfl, mem_univ x⟩)).trans (hκ1 (1, x) rfl)
    prop' := fun t g x ↦ hLG g (t, x) (mem_univ x) }, fun t ↦
      (hLκ (t, x₀) (.inr rfl)).trans (hκx (t, x₀) rfl)⟩

end RelGCWComplex

end TopComb
