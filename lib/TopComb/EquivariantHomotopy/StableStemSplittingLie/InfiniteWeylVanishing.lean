module

public import TopComb.CompactClassifyingFiltration.ClassifyingHomology
public import TopComb.EquivariantHomotopy.StableComplexes.FreeSpaces
public import TopComb.EquivariantHomotopy.StableTheoryLie.PairTheory
public import TopComb.EquivariantHomotopy.SuspensionLie.SuspensionTheorem

/-!
# Vanishing of `ω₀ᴳ(S⁰; C)` for a compact Lie group `G`

Let `G` be a compact Lie group. For a point `v` of a representation `V` with isotropy group `K` the
points of type `G/K` in `S^V` form a set of orbits of dimension `dim V^K - dim WK`, `WK = NK/K`. The
homotopy groups of `(S^V ∧ C)^K` vanish below `dim V^K`. Hence there are no obstructions at the
subgroups `K` with infinite `WK`.

* `TopComb.StableClassesOver.eq_zero_of_finite_weyl`: if the fixed point sets `C^K` of a pointed
  Hausdorff `G`-space `C` are well pointed and `C^K` is path connected for each closed subgroup `K`
  with finite `WK`, then `ω₀ᴳ(S⁰; C) = 0`.
* `TopComb.LiePlusClasses.eq_zero_of_forall_infinite`: if `NK/K` is infinite for all isotropy groups
  `K` of a Hausdorff `G`-space `Y`, then `ω₀ᴳ(Y⁺) = 0`.
* `TopComb.LiePlusClasses.eq_zero_of_free`, `TopComb.LiePlusClasses.eq_zero_of_classifying_prod`:
  for an infinite compact Lie group `W` one has `ω₀ᵂ(Y⁺) = 0` for each free Hausdorff `W`-space `Y`,
  and `ω₀ᵂ((EW × X)⁺) = 0` for each Hausdorff `W`-space `X` (T. tom Dieck, *Transformation Groups*,
  de Gruyter, 1987, II.(8.2), p. 156, and Exercise 6 of II.(8.13), p. 160). The proof does not use
  the filtration of `EW`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti unitInterval

namespace TopComb

universe u v

attribute [local instance] realSMulCommClass_of_complex

/-- An open and closed subset has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_of_isClopen {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsClopen A) : HasHomotopyExtensionProperty A := by
  classical
  refine hasHomotopyExtensionProperty_iff.2 fun f H hH ↦ ?_
  let F : I × X → _ := fun p ↦ if h : p.2 ∈ A then H (p.1, ⟨p.2, h⟩) else f p.2
  have hA' : IsClopen {p : I × X | p.2 ∈ A} := hA.preimage continuous_snd
  have h1 : ContinuousOn F {p : I × X | p.2 ∈ A} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h3 : Continuous fun p : {p : I × X | p.2 ∈ A} ↦ H (p.1.1, ⟨p.1.2, p.2⟩) :=
      H.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p ↦ p.2))
    refine h3.congr fun p ↦ ?_
    change _ = F p.1
    simp only [F]
    rw [dite_eq_left (show p.1.2 ∈ A from p.2)]
  have h2 : ContinuousOn F {p : I × X | p.2 ∈ A}ᶜ :=
    (f.continuous.comp continuous_snd).continuousOn.congr fun p hp ↦ dite_eq_right hp
  have hF : Continuous F := continuous_iff_continuousAt.2 fun p ↦ by
    by_cases hp : p.2 ∈ A
    · exact h1.continuousAt (hA'.isOpen.mem_nhds hp)
    · exact h2.continuousAt (hA'.compl.isOpen.mem_nhds hp)
  refine ⟨⟨F, hF⟩, fun x ↦ ?_, fun t a ↦ dite_eq_left a.2⟩
  by_cases hx : x ∈ A
  · exact (dite_eq_left hx).trans (hH ⟨x, hx⟩)
  · exact dite_eq_right hx

section Compact

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]

/-! ### Maps on a representation sphere -/

/-- **Maps on a representation sphere of a compact Lie group.** If the homotopy groups of `Z^K`
vanish in the dimensions `≤ dim V^K - dim WK`, for the isotropy groups `K` of the points of `V`,
then each pointed `G`-map `S^V → Z` is null-homotopic. -/
theorem pointedHomotopic_const_of_weylDim (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V] {Z : Type*}
    [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] {z₀ : Z} (hz₀ : ∀ g : G, g • z₀ = z₀)
    (hZ : ∀ v : V, PiVanishBelow (finrank ℝ (repFixed V (MulAction.stabilizer G v)) -
      weylDim (MulAction.stabilizer G v) + 1)
        (MulAction.fixedPoints (MulAction.stabilizer G v) Z))
    (f : PointedEquivariantMap G (OnePoint V) Z ∞ z₀) :
    PointedEquivariantHomotopic f (.const ∞ hz₀) := by
  obtain ⟨H, h1, h2, h3, h4⟩ := exists_pointed_homotopy_onePoint hG (V := V) (Y := Z)
    (fun v ↦ ⟨(hZ v).1, fun x k hk ↦ (hZ v).2 k hk x⟩) f.1.toContinuousMap (.const _ z₀)
    f.1.map_smul (fun g _ ↦ (hz₀ g).symm) f.2
  exact ⟨{
    toFun := fun p ↦ H (p.2, p.1)
    continuous_toFun := by fun_prop
    map_zero_left := h2
    map_one_left := h3
    prop' := fun t g x ↦ h1 g x t }, fun t ↦ (h4 t).trans f.2⟩

/-! ### Stable maps -/

/-- **Vanishing of** `ω₀ᴳ(S⁰; C)` for a compact Lie group `G`: let `C` be a pointed Hausdorff
`G`-space whose fixed point sets `C^K` are well pointed. If `C^K` is path connected for each closed
subgroup `K` with finite `NK/K`, then `ω₀ᴳ(S⁰; C) = 0`. There is no condition on the components of
`C^K` for the other subgroups. -/
theorem StableClassesOver.eq_zero_of_finite_weyl [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {C : Type*} [TopologicalSpace C] [T2Space C]
    [MulAction G C] [ContinuousSMul G C] {c₀ : C} (hc₀ : ∀ g : G, g • c₀ = c₀)
    (h : ∀ K : Subgroup G, IsClosed (K : Set G) → HasHomotopyExtensionProperty
      ({fixedBase K hc₀} : Set (MulAction.fixedPoints K C)))
    (hC : ∀ K : Subgroup G, IsClosed (K : Set G) → Finite (NormalizerQuotient K) →
      PathConnectedSpace (MulAction.fixedPoints K C))
    (z : StableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G) hc₀) : z = 0 := by
  induction z using stableClassOver_induction with
  | h V hV c =>
  induction c using Quotient.inductionOn with
  | h f =>
  have : ContinuousSMul G V := AdmissibleReps.mem_continuous_iff.1 hV
  have := StableOver.continuousSMul_repSuspension_of_compactGroup V hc₀
  let e := smashZeroSphere.{u} G V
  have he : ∀ (g : G) v, e (g • v) = g • e v := fun _ _ ↦ rfl
  have he0 : e ∞ = Smash.base := Smash.mk_left _
  let f' : PointedEquivariantMap G (OnePoint V) (RepSuspension G V hc₀) ∞ Smash.base :=
    ⟨⟨⟨fun v ↦ f.1 (e v), f.1.continuous.comp e.continuous⟩, fun g v ↦ by
      change f.1 (e (g • v)) = g • f.1 (e v)
      rw [he, f.1.map_smul]⟩, (congrArg f.1 he0).trans f.2⟩
  obtain ⟨K, hK⟩ := pointedHomotopic_const_of_weylDim hG V Smash.smul_base (fun v ↦ by
    have hcl := isClosed_stabilizer_of_continuousSMul (G := G) v
    have hle := weylDim_stabilizer_le_finrank hG v
    by_cases hW : Finite (NormalizerQuotient (MulAction.stabilizer G v))
    · have := hC _ hcl hW
      refine (piVanishBelow_repSuspension (V := V) hc₀ _ (m := 1) (h _ hcl)
        (piVanishBelow_of_basepoint (fixedBase _ hc₀) fun k hk ↦ by omega)).mono (by omega)
    · have hpos := weylDim_pos hG hcl (not_finite_iff_infinite.1 hW)
      have : Nonempty (MulAction.fixedPoints (MulAction.stabilizer G v) C) := ⟨fixedBase _ hc₀⟩
      exact (piVanishBelow_repSuspension (V := V) hc₀ _ (m := 0) (h _ hcl)
        (piVanishBelow_zero _)).mono (by omega)) f'
  have he' : ∀ (g : G) z, e.symm (g • z) = g • e.symm z := fun g z ↦ by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  have hf : PointedEquivariantHomotopic f (.const Smash.base Smash.smul_base) := ⟨{
    toFun := fun p ↦ K (p.1, e.symm p.2)
    continuous_toFun := K.continuous.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
    map_zero_left := fun z ↦ (K.apply_zero _).trans (congrArg f.1 (e.apply_symm_apply z))
    map_one_left := fun z ↦ K.apply_one _
    prop' := fun t g z ↦ by
      change K (t, e.symm (g • z)) = g • K (t, e.symm z)
      rw [he']
      exact K.map_smul t g _ }, fun t ↦ by
    change K (t, e.symm Smash.base) = _
    rw [← he0, e.symm_apply_apply]
    exact hK t⟩
  exact (congrArg (stableClassOver hV) (Quotient.sound hf)).trans (stableClassOver_zeroClass hV)

end Compact

/-! ### The groups `ω₀ᴳ(Y⁺)` -/

section Plus

variable (G : Type*) [Group G] [TopologicalSpace G] (Y : Type*) [TopologicalSpace Y] [MulAction G Y]

/-- **The group** `ω₀ᴳ(Y⁺) = ω₀ᴳ(S⁰; Y⁺)` of a `G`-space `Y` over the continuous representations of
the topological group `G`. -/
abbrev LiePlusClasses : Type _ :=
  StableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{0} G)
    (AddBasepoint.smul_base (G := G) (Z := Y))

variable {G Y} {Y' Y'' : Type*} [TopologicalSpace Y'] [MulAction G Y'] [TopologicalSpace Y'']
  [MulAction G Y'']

/-- The homomorphism `ω₀ᴳ(Y⁺) → ω₀ᴳ(Y'⁺)` of a `G`-map `Y → Y'`. -/
def liePlusHom (φ : EquivariantMap G Y Y') : LiePlusClasses G Y →+ LiePlusClasses G Y' :=
  StableClassesOver.mapHom (.id G _) (AddBasepoint.map φ)

/-- The identity of `Y` induces the identity of `ω₀ᴳ(Y⁺)`. -/
theorem liePlusHom_id (z : LiePlusClasses G Y) : liePlusHom (.id G Y) z = z := by
  rw [liePlusHom, AddBasepoint.map_id, StableClassesOver.mapHom_id]
  rfl

/-- The homomorphism of a composite `ψ φ` is the composite of the homomorphisms. -/
theorem liePlusHom_liePlusHom (ψ : EquivariantMap G Y' Y'') (φ : EquivariantMap G Y Y')
    (z : LiePlusClasses G Y) : liePlusHom ψ (liePlusHom φ z) = liePlusHom (ψ.comp φ) z := by
  rw [liePlusHom, liePlusHom, liePlusHom, ← AddBasepoint.map_comp]
  exact StableClassesOver.mapHom_mapHom _ _ _ _ z

/-- `G`-homotopic maps induce the same homomorphism `ω₀ᴳ(Y⁺) → ω₀ᴳ(Y'⁺)`. -/
theorem liePlusHom_congr {φ ψ : EquivariantMap G Y Y'} (h : EquivariantHomotopic φ ψ) :
    liePlusHom φ = liePlusHom ψ :=
  StableClassesOver.mapHom_congr (.refl _) (AddBasepoint.map_homotopic h)

/-- The isomorphism `ω₀ᴳ(Y⁺) ≅ ω₀ᴳ(Y'⁺)` of a `G`-homotopy equivalence. -/
def liePlusEquiv (φ : EquivariantMap G Y Y') (ψ : EquivariantMap G Y' Y)
    (h : EquivariantHomotopic (ψ.comp φ) (.id G Y))
    (h' : EquivariantHomotopic (φ.comp ψ) (.id G Y')) : LiePlusClasses G Y ≃+ LiePlusClasses G Y' :=
  { liePlusHom φ with
    invFun := liePlusHom ψ
    left_inv := fun z ↦ (liePlusHom_liePlusHom ψ φ z).trans
      ((DFunLike.congr_fun (liePlusHom_congr h) z).trans (liePlusHom_id z))
    right_inv := fun z ↦ (liePlusHom_liePlusHom φ ψ z).trans
      ((DFunLike.congr_fun (liePlusHom_congr h') z).trans (liePlusHom_id z)) }

/-- The isomorphism of a `G`-homotopy equivalence `φ` is the homomorphism of `φ`. -/
theorem liePlusEquiv_apply (φ : EquivariantMap G Y Y') (ψ : EquivariantMap G Y' Y)
    (h : EquivariantHomotopic (ψ.comp φ) (.id G Y))
    (h' : EquivariantHomotopic (φ.comp ψ) (.id G Y')) (z : LiePlusClasses G Y) :
    liePlusEquiv φ ψ h h' z = liePlusHom φ z := rfl

end Plus

namespace LiePlusClasses

section Vanishing

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **Vanishing of** `ω₀ᴳ(Y⁺)` for a compact Lie group `G` and a Hausdorff `G`-space `Y` such that
`NK/K` is infinite for each closed subgroup `K` with `Y^K ≠ ∅`. -/
theorem eq_zero_of_forall_infinite (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hY : ∀ (K : Subgroup G) (y : Y), IsClosed (K : Set G) → (∀ k ∈ K, k • y = y) →
      Infinite (NormalizerQuotient K)) (z : LiePlusClasses G Y) : z = 0 := by
  refine StableClassesOver.eq_zero_of_finite_weyl hG AddBasepoint.smul_base (fun K _ ↦ ?_)
    (fun K hK hW ↦ ?_) z
  · refine hasHomotopyExtensionProperty_of_isClopen ?_
    have h1 : IsClopen (range (Sum.inr : Unit → AddBasepoint Y)) :=
      ⟨isClosed_range_inr, isOpen_range_inr⟩
    convert h1.preimage (continuous_subtype_val (p := (· ∈ MulAction.fixedPoints K _))) using 1
    ext y
    constructor
    · rintro rfl
      exact ⟨(), rfl⟩
    · rintro ⟨⟨⟩, h⟩
      exact Subtype.ext h.symm
  · have h1 : ∀ y : MulAction.fixedPoints K (AddBasepoint Y),
        y = fixedBase K AddBasepoint.smul_base := by
      rintro ⟨y | ⟨⟩, hy⟩
      · exact absurd hW (not_finite_iff_infinite.2
          (hY K y hK fun k hk ↦ Sum.inl_injective (hy ⟨k, hk⟩)))
      · rfl
    have : Subsingleton (MulAction.fixedPoints K (AddBasepoint Y)) :=
      ⟨fun a b ↦ (h1 a).trans (h1 b).symm⟩
    exact ⟨⟨fixedBase K AddBasepoint.smul_base⟩, fun a b ↦ Subsingleton.elim a b ▸ .refl a⟩

/-- **The group** `ω₀ᵂ(Y⁺)` **of a free** `W`-**space vanishes** for an infinite compact Lie group
`W` and a Hausdorff space `Y`. -/
theorem eq_zero_of_free (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [Infinite G]
    (hf : ∀ (g : G) (y : Y), g • y = y → g = 1) (z : LiePlusClasses G Y) : z = 0 := by
  refine eq_zero_of_forall_infinite hG (fun K y _ hy ↦ ?_) z
  obtain rfl : K = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun k hk ↦ hf k y (hy k hk)
  refine Infinite.of_injective (fun g : G ↦ (QuotientGroup.mk (⟨g, ?_⟩ :
    Subgroup.normalizer ((⊥ : Subgroup G) : Set G)) : NormalizerQuotient (⊥ : Subgroup G))) ?_
  · rw [Subgroup.normalizer_eq_top (H := (⊥ : Subgroup G))]
    trivial
  · intro g g' h
    have h1 := QuotientGroup.eq.1 h
    have h2 : g⁻¹ * g' = 1 := Subgroup.mem_bot.1 (Subgroup.mem_subgroupOf.1 h1)
    exact (inv_mul_eq_one.1 h2)

end Vanishing

/-- **The group** `ω₀ᵂ((EW × X)⁺)` **vanishes** for an infinite compact Lie group `W`, a classifying
space `EW` of the family `{1}` of subgroups of `W` and a Hausdorff `W`-space `X`, for example a
`W`-complex (T. tom Dieck, *Transformation Groups*, II.(8.13), Exercise 6, p. 160; for a point `X`
this is II.(8.2), p. 156). -/
theorem eq_zero_of_classifying_prod {W : Type v} [Group W] [TopologicalSpace W] [CompactSpace W]
    [IsTopologicalGroup W] [Infinite W] (hW : TopologicalGroup.IsFiniteDimRealLieGroup W)
    {E : Type v} [TopologicalSpace E] [MulAction W E]
    (hE : IsFamilyClassifying {(⊥ : Subgroup W)} E) {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction W X] [ContinuousSMul W X] (z : LiePlusClasses W (E × X)) : z = 0 := by
  obtain ⟨E', _, _, _, K, hE', hfree, -⟩ := exists_classifying_complex_lie hW
  have := K.t2Space
  have : T2Space E' := (Homeomorph.Set.univ E').symm.isEmbedding.t2Space
  obtain ⟨φ⟩ := hE'.nonempty_map hE.isFamilyNumerable
  obtain ⟨ψ, h1, h2⟩ := hE.exists_inverse hE' φ
  let Φ := liePlusEquiv (EquivariantMap.prodMap φ (EquivariantMap.id W X))
    (EquivariantMap.prodMap ψ (EquivariantMap.id W X)) (equivariantHomotopic_prodMap_id h1)
    (equivariantHomotopic_prodMap_id h2)
  refine Φ.injective ((eq_zero_of_free hW (fun w y h ↦ hfree w y.1 (congrArg Prod.fst h)) _).trans
    (map_zero Φ).symm)

end LiePlusClasses

end TopComb
