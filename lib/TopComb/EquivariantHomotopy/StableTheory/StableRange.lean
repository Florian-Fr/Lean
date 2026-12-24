module

public import TopComb.EquivariantHomotopy.Suspension.Stability
public import TopComb.EquivariantHomotopy.StableTheory.StableHom

/-!
# The stable range

Let `G` be a finite group, `X` a pointed `G`-complex of dimension at most `N` and `Y` a pointed
`G`-complex. If the representation `V` is large with respect to `N` (`TopComb.IsLargeRep`), then
`[S^V ∧ X, S^V ∧ Y]⁰_G → ω₀ᴳ(X; Y)` is a bijection (`TopComb.bijective_stableClass_of_isLargeRep`).
Large representations exist (`TopComb.exists_isLargeRep`), the sum of a large representation and an
arbitrary one is large (`TopComb.IsLargeRep.prod`), and the restriction to a subgroup of a large
representation is large (`TopComb.IsLargeRep.restrict`). See T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, pp. 110 and 147.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

/-! ### Large representations -/

section Large

variable {G : Type*} [Group G]

/-- The representation `V` is large with respect to `N`: `dim V^H > N + 1` for all subgroups `H`,
and `dim V^K > N + 1 + dim V^H` for all `K < H`. -/
structure IsLargeRep (G : Type*) [Group G] (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] (N : ℕ) : Prop where
  lt_finrank : ∀ H : Subgroup G, N + 1 < finrank ℝ (repFixed V H)
  add_finrank_lt : ∀ K H : Subgroup G, K < H →
    N + 1 + finrank ℝ (repFixed V H) < finrank ℝ (repFixed V K)

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [DistribMulAction G U]
  [SMulCommClass G ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V]
  [SMulCommClass G ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction G W]
  [SMulCommClass G ℝ W]

/-- The fixed space of a sum is the sum of the fixed spaces. -/
def repFixedProd (H : Subgroup G) : repFixed (U × V) H ≃ₗ[ℝ] (repFixed U H × repFixed V H) where
  toFun p := (⟨p.1.1, fun g hg ↦ congrArg Prod.fst (p.2 g hg)⟩,
    ⟨p.1.2, fun g hg ↦ congrArg Prod.snd (p.2 g hg)⟩)
  invFun p := ⟨(p.1.1, p.2.1), fun g hg ↦ Prod.ext (p.1.2 g hg) (p.2.2 g hg)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_repFixed_prod [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] (H : Subgroup G) :
    finrank ℝ (repFixed (U × V) H) = finrank ℝ (repFixed U H) + finrank ℝ (repFixed V H) :=
  (repFixedProd H).finrank_eq.trans finrank_prod

/-- The fixed spaces of isomorphic representations are isomorphic. -/
def repFixedCongr (φ : V ≃ₗ[ℝ] W) (hφ : ∀ (g : G) v, φ (g • v) = g • φ v) (H : Subgroup G) :
    repFixed V H ≃ₗ[ℝ] repFixed W H where
  toFun v := ⟨φ v.1, fun g hg ↦ (hφ g v.1).symm.trans (congrArg φ (v.2 g hg))⟩
  invFun w := ⟨φ.symm w.1, fun g hg ↦ (φ.symm_apply_eq.2 (by
    rw [hφ, φ.apply_symm_apply, w.2 g hg])).symm⟩
  map_add' v w := Subtype.ext (map_add φ v.1 w.1)
  map_smul' c v := Subtype.ext (map_smul φ c v.1)
  left_inv v := Subtype.ext (φ.symm_apply_apply v.1)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.1)

theorem IsLargeRep.congr {N : ℕ} (h : IsLargeRep G V N) (φ : V ≃ₗ[ℝ] W)
    (hφ : ∀ (g : G) v, φ (g • v) = g • φ v) : IsLargeRep G W N where
  lt_finrank H := (h.lt_finrank H).trans_eq (repFixedCongr φ hφ H).finrank_eq
  add_finrank_lt K H hKH := by
    rw [← (repFixedCongr φ hφ H).finrank_eq, ← (repFixedCongr φ hφ K).finrank_eq]
    exact h.add_finrank_lt K H hKH

/-- The sum of an arbitrary representation and a large one is large. -/
theorem IsLargeRep.prod [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] {N : ℕ}
    (h : IsLargeRep G V N) : IsLargeRep G (U × V) N where
  lt_finrank H := by
    rw [finrank_repFixed_prod]
    exact (h.lt_finrank H).trans_le (Nat.le_add_left _ _)
  add_finrank_lt K H hKH := by
    rw [finrank_repFixed_prod, finrank_repFixed_prod]
    have h1 := h.add_finrank_lt K H hKH
    have h2 : finrank ℝ (repFixed U H) ≤ finrank ℝ (repFixed U K) :=
      Submodule.finrank_mono (repFixed_anti hKH.le)
    omega

/-- The restriction of a large representation to a subgroup is large. -/
theorem IsLargeRep.restrict {N : ℕ} (h : IsLargeRep G V N) (H : Subgroup G) :
    IsLargeRep H V N := by
  have h1 : ∀ J : Subgroup H, repFixed V J = repFixed V (J.map H.subtype) := fun J ↦ by
    ext v
    refine ⟨fun hv g hg ↦ ?_, fun hv g hg ↦ hv g ⟨g, hg, rfl⟩⟩
    obtain ⟨k, hk, rfl⟩ := hg
    exact hv k hk
  refine ⟨fun J ↦ ?_, fun K J hKJ ↦ ?_⟩
  · rw [h1]
    exact h.lt_finrank _
  · rw [h1, h1]
    exact h.add_finrank_lt _ _ ((Subgroup.map_lt_map_iff_of_injective H.subtype_injective).2 hKJ)

instance (V : ComplexModule G) : SMulCommClass G ℝ V.Space :=
  ⟨fun g r u ↦ smul_comm g (r : ℂ) u⟩

variable (G) in
/-- Large complex representations exist: twice a multiple of the regular representation. -/
theorem exists_isLargeRep [Finite G] (N : ℕ) :
    ∃ V : ComplexModule G, IsLargeRep G V.Space N := by
  obtain ⟨V, k, hk⟩ := exists_complexModule_prod_self G (MultipleRegular G (N + 1))
  exact ⟨V, IsLargeRep.congr (IsLargeRep.prod
    ⟨fun H ↦ MultipleRegular.lt_finrank H, fun _ _ h ↦ MultipleRegular.add_finrank_lt h⟩) k hk⟩

end Large

/-! ### The stable range -/

section Range

variable {G : Type*} [Group G] {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]

/-- If all stabilization maps starting at `V` are bijective, then `[S^V ∧ X, S^V ∧ Y]⁰_G` is the set
of stable maps. -/
theorem bijective_stableClass (h : ∀ U : ComplexModule G, Function.Bijective
    (stab (LinearEquiv.refl ℂ (U.Space × V)) (fun _ _ ↦ rfl) : RepClasses hx₀ hy₀ V → _)) :
    Function.Bijective (stableClass : RepClasses hx₀ hy₀ V → StableClasses hx₀ hy₀) := by
  refine ⟨fun c d hcd ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨U, hU⟩ := exists_stab_eq hcd
    exact (h U).1 hU
  · obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
    obtain ⟨d, hd⟩ := (h M).2 (stab (LinearEquiv.prodComm ℂ V M.Space) (fun _ _ ↦ rfl) c)
    exact ⟨d, (stableClass_stab _ d).symm.trans
      ((congrArg stableClass hd).trans (stableClass_stab _ c))⟩

/-- The stabilization map is the suspension map up to homeomorphisms. -/
theorem bijective_stabClasses {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction G U] [DistribMulAction G V]
    [DistribMulAction G W] (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (h : Function.Bijective (repSuspensionClasses (G := G) U
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hx₀) = Smash.base)
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base))) :
    Function.Bijective (stabClasses hx₀ hy₀ φ hφ) := by
  let e : PointedEquivariantHomotopyClasses G (RepSuspension₂ G U V hx₀)
      (RepSuspension₂ G U V hy₀) Smash.base Smash.base → RepClasses hx₀ hy₀ W :=
    Quotient.map (fun f ↦ (sphereSumMap hy₀ φ hφ).comp (f.comp (sphereSumInv hx₀ φ hφ)))
      fun _ _ h ↦ (PointedEquivariantHomotopic.refl _).comp
        (h.comp (PointedEquivariantHomotopic.refl _))
  let e' : RepClasses hx₀ hy₀ W → PointedEquivariantHomotopyClasses G (RepSuspension₂ G U V hx₀)
      (RepSuspension₂ G U V hy₀) Smash.base Smash.base :=
    Quotient.map (fun f ↦ (sphereSumInv hy₀ φ hφ).comp (f.comp (sphereSumMap hx₀ φ hφ)))
      fun _ _ h ↦ (PointedEquivariantHomotopic.refl _).comp
        (h.comp (PointedEquivariantHomotopic.refl _))
  have he : Function.Bijective e := by
    refine Function.bijective_iff_has_inverse.2 ⟨e', fun c ↦ ?_, fun c ↦ ?_⟩
    · induction c using Quotient.inductionOn with
      | h f =>
        refine congrArg PointedEquivariantHomotopyClasses.mk
          (Subtype.ext (EquivariantMap.ext fun z ↦ ?_))
        refine (Homeomorph.symm_apply_apply (sphereSumHomeomorph hy₀ φ) _).trans ?_
        exact congrArg f.1 (Homeomorph.symm_apply_apply (sphereSumHomeomorph hx₀ φ) z)
    · induction c using Quotient.inductionOn with
      | h f =>
        refine congrArg PointedEquivariantHomotopyClasses.mk
          (Subtype.ext (EquivariantMap.ext fun z ↦ ?_))
        refine (Homeomorph.apply_symm_apply (sphereSumHomeomorph hy₀ φ) _).trans ?_
        exact congrArg f.1 (Homeomorph.apply_symm_apply (sphereSumHomeomorph hx₀ φ) z)
  have h1 : stabClasses hx₀ hy₀ φ hφ = e ∘ repSuspensionClasses (G := G) U
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hx₀) = Smash.base)
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base) := by
    funext c
    induction c using Quotient.inductionOn with
    | h f => rfl
  rw [h1]
  exact he.comp h

/-- **The stable range**: if `X` is a pointed `G`-complex of dimension at most `N`, `Y` is a pointed
`G`-complex and the representation `V` is large with respect to `N`, then
`[S^V ∧ X, S^V ∧ Y]⁰_G → ω₀ᴳ(X; Y)` is bijective. -/
theorem bijective_stableClass_of_isLargeRep [TopologicalSpace G] [DiscreteTopology G] [Finite G]
    [ContinuousSMul G X] [ContinuousSMul G Y] [SMulCommClass G ℝ V] {N : ℕ}
    (KX : RelGCWComplex G (univ : Set X) {x₀}) (hX : KX.DimLE fun _ ↦ (N : ℕ∞))
    (KY : RelGCWComplex G (univ : Set Y) {y₀}) (hV : IsLargeRep G V N) :
    Function.Bijective (stableClass : RepClasses hx₀ hy₀ V → StableClasses hx₀ hy₀) := by
  have : T2Space (univ : Set Y) := KY.t2Space
  have : T2Space Y := (Homeomorph.Set.univ Y).symm.isEmbedding.t2Space
  refine bijective_stableClass fun U ↦ ?_
  have : ContinuousConstSMul G V :=
    ⟨fun g ↦ (DistribSMul.toLinearMap ℂ V g).continuous_of_finiteDimensional⟩
  have : ContinuousConstSMul G U.Space :=
    ⟨fun g ↦ (DistribSMul.toLinearMap ℂ U.Space g).continuous_of_finiteDimensional⟩
  refine bijective_stabClasses _ _ ?_
  refine (repSuspensionClasses_repSuspension_surjective_and_bijective hy₀ hx₀ KX (N := N + 1)
    (KY.hasHomotopyExtensionProperty_fixedPoints hy₀) (fun H _ ↦ hV.lt_finrank H)
    fun K H hKH hlt ↦ hV.add_finrank_lt K H (hKH.lt_of_ne ?_)).2
      fun m x hx hx' ↦ (hX m x hx hx').trans_lt (Nat.cast_lt.2 (Nat.lt_succ_self N))
  rintro rfl
  exact lt_irrefl _ hlt

end Range

end TopComb
