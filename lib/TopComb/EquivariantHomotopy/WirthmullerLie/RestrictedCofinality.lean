module

public import TopComb.EquivariantHomotopy.StableTheoryLie.InducedSpaces

/-!
# Restriction of stable maps to a subgroup and cofinal representations

Let `H` be a subgroup of a group `G`, and let `𝒜` and `ℬ` be classes of representations of `G` and
`H` such that the restrictions of the representations in `𝒜` are cofinal in `ℬ`
(`TopComb.AdmissibleReps.IsCofinalAlong`). This holds for the continuous representations of a
compact group and of a closed subgroup (`TopComb.AdmissibleReps.isCofinalAlong_continuous`).

* `TopComb.StableClassesOver.exists_res_eq`: each stable `H`-map is represented over the restriction
  of a representation of `G` in the class `𝒜`.
* `TopComb.StableClassesOver.exists_stab_eq`: let `Φ_V`, `V ∈ 𝒜`, be maps from the homotopy classes
  of `G`-maps over `V` to the homotopy classes of `H`-maps over the restriction of `V` which are
  compatible with stabilization. If `Φ_V(c)` and `Φ_V(d)` represent the same stable `H`-map, then
  `Φ(c')` and `Φ(d')` agree for the stabilizations `c'` and `d'` of `c` and `d` to a representation
  `W ⊕ V`, `W ∈ 𝒜`.
* `TopComb.StableClassesOver.resHom_stableClassOver`: the restriction homomorphism on
  representatives.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

universe v

namespace TopComb.StableClassesOver

variable {G : Type v} [Group G] {H : Subgroup G} {𝒜 : AdmissibleReps G} {ℬ : AdmissibleReps H}

/-- Each stable `H`-map is represented over the restriction of a representation of `G`. -/
theorem exists_res_eq (hcof : AdmissibleReps.IsCofinalAlong H.subtype 𝒜 ℬ)
    (h : 𝒜 ≤ ℬ.comap H.subtype) {X' Y' : Type*} [TopologicalSpace X'] [MulAction H X'] {x₀' : X'}
    [TopologicalSpace Y'] [MulAction H Y'] {y₀' : Y'} {hx₀' : ∀ h : H, h • x₀' = x₀'}
    {hy₀' : ∀ h : H, h • y₀' = y₀'} (z : StableClassesOver ℬ hx₀' hy₀') :
    ∃ (U : ComplexRep G) (hU : U ∈ 𝒜) (c : RepClasses hx₀' hy₀' (U.res H.subtype)),
      stableClassOver (AdmissibleReps.mem_comap.1 (h hU)) c = z := by
  induction z using stableClassOver_induction with | _ V hV c
  obtain ⟨W, hW, U, ⟨e⟩⟩ := hcof V hV
  exact ⟨W, hW, stab e.toEquiv e.map_smul c, stableClassOver_stab _ e c⟩

variable {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} [TopologicalSpace Y]
  [MulAction G Y] {y₀ : Y} {hx₀ : ∀ g : G, g • x₀ = x₀} {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- Classes of `G`-maps whose associated `H`-maps are stably homotopic have stabilizations over
representations of `G` with the same associated `H`-map. -/
theorem exists_stab_eq (hcof : AdmissibleReps.IsCofinalAlong H.subtype 𝒜 ℬ)
    {X' Y' : Type*} [TopologicalSpace X'] [MulAction H X'] {x₀' : X'} [TopologicalSpace Y']
    [MulAction H Y'] {y₀' : Y'} {hx₀' : ∀ h : H, h • x₀' = x₀'} {hy₀' : ∀ h : H, h • y₀' = y₀'}
    (Φ : ∀ V : ComplexRep G, RepClasses hx₀ hy₀ V → RepClasses hx₀' hy₀' (V.res H.subtype))
    (hΦ : ∀ {U V W : ComplexRep G} (e : (U.prod V).Iso W) (c : RepClasses hx₀ hy₀ V),
      Φ W (stab e.toEquiv e.map_smul c) =
        stab (e.resSum H.subtype).toEquiv (e.resSum H.subtype).map_smul (Φ V c))
    {V : ComplexRep G} {hV : V.res H.subtype ∈ ℬ} {c d : RepClasses hx₀ hy₀ V}
    (hcd : stableClassOver hV (Φ V c) = stableClassOver hV (Φ V d)) :
    ∃ W ∈ 𝒜, Φ (W.prod V) (stab (ComplexRep.Iso.refl (W.prod V)).toEquiv
      (ComplexRep.Iso.refl (W.prod V)).map_smul c) =
        Φ (W.prod V) (stab (ComplexRep.Iso.refl (W.prod V)).toEquiv
          (ComplexRep.Iso.refl (W.prod V)).map_smul d) := by
  obtain ⟨U, U', M, hM, e, e', h1⟩ := stableClassOver_eq_iff.1 hcd
  obtain ⟨W, hW, T, ⟨k⟩⟩ := hcof M hM
  refine ⟨W, hW, ?_⟩
  let ι : (W.prod V).Iso (W.prod V) := .refl _
  have key : ∀ {U₁ : ComplexRep H} (e₁ : (U₁.prod (V.res H.subtype)).Iso M)
      (a : RepClasses hx₀ hy₀ V), Φ (W.prod V) (stab ι.toEquiv ι.map_smul a) =
        stab (((ComplexRep.Iso.swap _ _).toEquiv)) ((ComplexRep.Iso.swap (V.res H.subtype)
          (W.res H.subtype)).map_smul) (stab k.toEquiv k.map_smul (stab e₁.toEquiv e₁.map_smul
            (Φ V a))) := by
    intro U₁ e₁ a
    let V' := V.res H.subtype
    let W' := W.res H.subtype
    let e₃ : ((V'.prod (T.prod U₁)).prod V').Iso (W'.prod V') :=
      ⟨compIso (ComplexRep.Iso.swap V' W').toEquiv (compIso k.toEquiv e₁.toEquiv),
        compIso_smul (ComplexRep.Iso.swap V' W').map_smul (compIso_smul k.map_smul e₁.map_smul)⟩
    let k₀ : W'.Iso (V'.prod (T.prod U₁)) :=
      ((k.symm.trans ((ComplexRep.Iso.refl T).prod e₁.symm)).trans
        (ComplexRep.Iso.assoc T U₁ V').symm).trans (ComplexRep.Iso.swap _ _)
    refine (hΦ ι a).trans ((stab_eq_of_iso k₀ (.refl (W'.prod V')) e₃ _).trans ?_)
    refine Eq.trans (stab_stab _ _ _).symm (congrArg (stab _ _) (stab_stab _ _ _).symm)
  exact (key e c).trans ((congrArg (fun x ↦ stab _ _ (stab k.toEquiv k.map_smul x)) h1).trans
    (key e' d).symm)

/-- **The restriction homomorphism on representatives.** -/
theorem resHom_stableClassOver (h : 𝒜 ≤ ℬ.comap H.subtype) {V : ComplexRep G} (hV : V ∈ 𝒜)
    (c : RepClasses hx₀ hy₀ V) :
    (resHom H.subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h (stableClassOver hV c) :
      StableClassesOver ℬ (resFix H hx₀) (resFix H hy₀)) =
        stableClassOver (V := V.res H.subtype) (AdmissibleReps.mem_comap.1 (h hV))
          (resRep H (V := V) c) := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine changeHom_eq_of_forall h _ _ hV (W := V.res H.subtype)
      (AdmissibleReps.mem_comap.1 (h hV)) (.refl ℂ V) (fun _ _ ↦ rfl) f _ fun v x ↦ ?_
    have key : ∀ w : RepSuspension G V hy₀, (toRes H hy₀ V).1 w =
        (suspTarget (hy₀ := hy₀) (hy₀' := resFix H hy₀) (B := V.res H.subtype)
          ((LinearEquiv.refl ℂ V).restrictScalars ℝ) (fun _ _ ↦ rfl)
            (ofInflated H.subtype y₀ fun _ _ ↦ rfl)).1 (Inflated.of H.subtype w) := fun w ↦ by
      induction w using RepSuspension.induction with
      | hbase => rfl
      | hmk v y => rfl
    exact key _

end TopComb.StableClassesOver
