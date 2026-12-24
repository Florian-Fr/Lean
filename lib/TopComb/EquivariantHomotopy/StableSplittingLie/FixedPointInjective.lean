module

public import TopComb.EquivariantHomotopy.StableSplittingLie.FixedPoints
public import TopComb.EquivariantHomotopy.StableSplittingLie.FixedPointHomotopy
public import TopComb.EquivariantHomotopy.StableSplittingLie.InducedFixedPoints
public import TopComb.EquivariantHomotopy.WirthmullerLie.CompactLieGroups
public import TopComb.EquivariantHomotopy.WirthmullerLie.RestrictedCofinality
public import TopComb.EquivariantHomotopy.StableTheoryLie.PairTheory
public import TopComb.EquivariantHomotopy.StableSplitting.Sources

/-!
# Stable `G`-maps which are determined by their `H`-fixed points

Let `H` be a closed subgroup of a compact Lie group `G`, `N = NH` and `W = N/H`.

* `TopComb.IsStableSphere`: a pointed `G`-space `T` such that `S^V ∧ T` is a representation sphere
  for each continuous real representation `V`; examples are the spheres `Sⁿ` with trivial action.
* `TopComb.IsConcentratedAt H y₀`: only the base point of `Y` is fixed by closed subgroups larger
  than `H`, and `Y` is `K`-contractible or `Y^K` is a point for the closed subgroups `K` which do
  not contain a conjugate of `H`.
* `TopComb.StableClassesOver.fixedPoints_resHom_injective`: if `T` is a stable sphere and `Y` is
  concentrated at `H`, then the passage to the `H`-fixed points `ω₀ᴳ(T; Y) → ω₀ᵂ(T^H; Y^H)` is
  injective. For finite groups this is `TopComb.StableClasses.fixedPoints_res_injective`.

This is used for the case of adjacent families in the splitting theorem of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, II.(7.7).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval Module TauCeti

open scoped Manifold ContDiff

namespace TopComb

universe u v

attribute [local instance] realSMulCommClass_of_complex

section Conditions

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- The pointed `G`-space `T` is a stable sphere: `S^V ∧ T` is a representation sphere for each
continuous real representation `V` of `G`. -/
def IsStableSphere {T : Type*} [TopologicalSpace T] [MulAction G T] {t₀ : T}
    (ht₀ : ∀ g : G, g • t₀ = t₀) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V],
      IsRepresentationSphere G (Smash.base : RepSuspension G V ht₀)

variable (G) in
/-- The space `S⁰` with trivial action is a stable sphere. -/
theorem isStableSphere_zeroSphere : IsStableSphere (ZeroSphere.fix.{u} G) :=
  fun V _ _ _ _ _ _ ↦ ⟨V, _, _, inferInstance, _, inferInstance, inferInstance,
    (smashZeroSphere.{u} G V).symm, fun g m ↦ by
      obtain ⟨v, rfl⟩ := (smashZeroSphere.{u} G V).surjective m
      have h1 : g • smashZeroSphere.{u} G V v = smashZeroSphere.{u} G V (g • v) := rfl
      rw [h1, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply],
    (smashZeroSphere.{u} G V).symm_apply_eq.2 (Smash.mk_left _).symm⟩

/-- Suspension with a continuous representation preserves stable spheres. -/
theorem IsStableSphere.repSuspension {T : Type*} [TopologicalSpace T] [MulAction G T] {t₀ : T}
    {ht₀ : ∀ g : G, g • t₀ = t₀} (h : IsStableSphere ht₀) (A : Type) [NormedAddCommGroup A]
    [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G A] [SMulCommClass G ℝ A]
    [ContinuousSMul G A] : IsStableSphere (suspBase A ht₀) := fun V _ _ _ _ _ _ ↦ by
  have : ContinuousSMul G (V × A) := ⟨by
    have h1 : Continuous fun p : G × V × A ↦ p.1 • p.2.1 := by fun_prop
    have h2 : Continuous fun p : G × V × A ↦ p.1 • p.2.2 := by fun_prop
    exact h1.prodMk h2⟩
  obtain ⟨V', i₁, i₂, i₃, i₄, i₅, i₆, e, he, heb⟩ := h (V × A)
  refine ⟨V', i₁, i₂, i₃, i₄, i₅, i₆,
    (sphereSumHomeomorph ht₀ (LinearEquiv.refl ℝ (V × A))).trans e, fun g m ↦ ?_, ?_⟩
  · exact (congrArg e (sphereSumHomeomorph_smul ht₀ _ (fun _ _ ↦ rfl) g m)).trans (he g _)
  · exact (congrArg e (sphereSumHomeomorph_base ht₀ _)).trans heb

/-- The pointed `G`-space `Y` is concentrated at the closed subgroup `H`: only the base point is
fixed by closed subgroups larger than `H`, and if the closed subgroup `K` does not contain a
conjugate of `H`, then `Y` has a pointed `K`-contraction or the base point is the only point fixed
by `K`. -/
structure IsConcentratedAt (H : Subgroup G) {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    (y₀ : Y) : Prop where
  eq_base : ∀ K : Subgroup G, IsClosed (K : Set G) → H < K → ∀ y : Y, (∀ k ∈ K, k • y = y) → y = y₀
  contraction : ∀ K : Subgroup G, IsClosed (K : Set G) →
    (∀ g : G, ¬ H.map (MulAut.conj g).toMonoidHom ≤ K) →
      HasPointedContraction K y₀ ∨ ∀ y : Y, (∀ k ∈ K, k • y = y) → y = y₀

/-- If `Y` is concentrated at `H`, then `S ∧ Y` is concentrated at `H`. -/
theorem IsConcentratedAt.smash {H : Subgroup G} {S Y : Type*} [TopologicalSpace S] [MulAction G S]
    {s₀ : S} {hs₀ : ∀ g : G, g • s₀ = s₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
    (h : IsConcentratedAt H y₀) (hy₀ : ∀ g : G, g • y₀ = y₀) :
    IsConcentratedAt H (Smash.base : Smash hs₀ hy₀) where
  eq_base K hK hHK _ hp := Smash.eq_base_of_fixed (h.eq_base K hK hHK) hp
  contraction K hK hHK := (h.contraction K hK hHK).imp (fun h ↦ h.smash hy₀)
    fun h _ hp ↦ Smash.eq_base_of_fixed h hp

/-- If `Y` is concentrated at `H` and the closed subgroup `K` contains no conjugate of `H`, then
`Y^K` is contractible. -/
theorem IsConcentratedAt.contractibleSpace {H : Subgroup G} {Y : Type*} [TopologicalSpace Y]
    [MulAction G Y] {y₀ : Y} (h : IsConcentratedAt H y₀) (hy₀ : ∀ g : G, g • y₀ = y₀)
    {K : Subgroup G} (hK : IsClosed (K : Set G))
    (hHK : ∀ g : G, ¬ H.map (MulAut.conj g).toMonoidHom ≤ K) :
    ContractibleSpace (MulAction.fixedPoints K Y) := by
  rcases h.contraction K hK hHK with h | h
  · exact h.contractibleSpace hy₀
  · let _ : Unique (MulAction.fixedPoints K Y) :=
      { default := ⟨y₀, fun k ↦ hy₀ k⟩
        uniq := fun y ↦ Subtype.ext (h y fun k hk ↦ y.2 ⟨k, hk⟩) }
    infer_instance

end Conditions

section Injective

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G] {H : Subgroup G}

local notation "𝒩" => Subgroup.normalizer (H : Set G)

variable {T₀ Y₀ T Y : Type*} [TopologicalSpace T₀]
  [MulAction (NormalizerQuotient H) T₀] {t₀' : T₀} [TopologicalSpace Y₀]
  [MulAction (NormalizerQuotient H) Y₀] {y₀' : Y₀} [TopologicalSpace T] [MulAction G T]
  [ContinuousSMul G T] {t₀ : T} {ht₀ : ∀ g : G, g • t₀ = t₀} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- Two `G`-maps `S^V ∧ T → S^V ∧ Y` with homotopic maps of `H`-fixed points represent the same
stable map, for a stable sphere `T` and a space `Y` which is concentrated at `H`. -/
theorem stableClassOver_eq_of_isFixedMap (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hT : IsStableSphere ht₀) (hY : IsConcentratedAt H y₀)
    {ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀'}
    {hy₀' : ∀ w : NormalizerQuotient H, w • y₀' = y₀'}
    {j : FixedModel (weylProj H) t₀' t₀} {i : FixedModel (weylProj H) y₀' y₀}
    {U : ComplexRep (NormalizerQuotient H)} {V : ComplexRep G}
    (hV : V ∈ AdmissibleReps.continuous G) {ι : U →ₗ[ℂ] V}
    {hι : IsFixedRep (K := 𝒩) (weylProj H) ι}
    {f f' : PointedEquivariantMap G (RepSuspension G V ht₀) (RepSuspension G V hy₀) Smash.base
      Smash.base}
    {f₀ f₀' : PointedEquivariantMap (NormalizerQuotient H)
      (RepSuspension (NormalizerQuotient H) U ht₀') (RepSuspension (NormalizerQuotient H) U hy₀')
      Smash.base Smash.base} (hf : IsFixedMap j i hι (resMap 𝒩 f) f₀)
    (hf' : IsFixedMap j i hι (resMap 𝒩 f') f₀') (h : PointedEquivariantHomotopic f₀ f₀') :
    (stableClassOver hV (.mk f) : StableClassesOver _ ht₀ hy₀) = stableClassOver hV (.mk f') := by
  have := hG.isTopologicalGroup
  let jV : FixedModel (weylProj H) (Smash.base : RepSuspension _ U ht₀')
      (Smash.base : RepSuspension G V ht₀) := (hι.susp ht₀' (resFix 𝒩 ht₀) j).transHomeomorph
    (ofResHomeomorph 𝒩 ht₀ V) (fun k z ↦ (ofRes 𝒩 ht₀ V).1.map_smul k z) rfl
  let iV : FixedModel (weylProj H) (Smash.base : RepSuspension _ U hy₀')
      (Smash.base : RepSuspension G V hy₀) := (hι.susp hy₀' (resFix 𝒩 hy₀) i).transHomeomorph
    (ofResHomeomorph 𝒩 hy₀ V) (fun k z ↦ (ofRes 𝒩 hy₀ V).1.map_smul k z) rfl
  have hfix : ∀ (g : PointedEquivariantMap G (RepSuspension G V ht₀) (RepSuspension G V hy₀)
      Smash.base Smash.base) (g₀ : PointedEquivariantMap (NormalizerQuotient H)
      (RepSuspension (NormalizerQuotient H) U ht₀') (RepSuspension (NormalizerQuotient H) U hy₀')
      Smash.base Smash.base), IsFixedMap j i hι (resMap 𝒩 g) g₀ →
      ∀ z, iV.toMap (g₀.1 z) = g.1 (jV.toMap z) := fun g g₀ hg z ↦
    (congrArg (ofRes 𝒩 hy₀ V).1 (hg z)).trans (ofRes_toRes 𝒩 hy₀ _)
  -- a representation with a vector of isotropy group `N`
  obtain ⟨B, hB, v, hv⟩ : ∃ B : ComplexRep G, B ∈ AdmissibleReps.continuous G ∧
      ∃ v : B, ∀ g : G, g • v = v ↔ g ∈ 𝒩 := by
    obtain ⟨-, d, cs, hL⟩ := hG
    have : LieGroup (𝓡 d) ∞ G := hL
    exact exists_complexRep_isotropy (𝓡 d) (Subgroup.isClosed_normalizer hH)
  have hVc : ContinuousSMul G V := AdmissibleReps.mem_continuous_iff.1 hV
  have hBc : ContinuousSMul G B := AdmissibleReps.mem_continuous_iff.1 hB
  have hM := hT.repSuspension V B
  have h1 := StableOver.continuousSMul_repSuspension_of_compactGroup V ht₀
  have h2 := StableOver.continuousSMul_repSuspension_of_compactGroup V hy₀
  have h3 := StableOver.continuousSMul_repSuspension_of_compactGroup B (suspBase V ht₀)
  have h4 := StableOver.continuousSMul_repSuspension_of_compactGroup B (suspBase V hy₀)
  have h5 : T2Space (RepSuspension G B (suspBase V ht₀)) := by
    obtain ⟨_, _, _, _, _, _, _, e, -⟩ := hM
    exact e.symm.t2Space
  have key := homotopic_repSmashMap_of_fixedPoints (suspBase V ht₀) (suspBase V hy₀) hG hH hv
    Smash.smul_base Smash.smul_base jV iV hM (hY.smash hy₀).eq_base
    (fun K hK hHK ↦ ((hY.smash hy₀).smash _).contractibleSpace Smash.smul_base hK hHK)
    (hfix f f₀ hf) (hfix f' f₀' hf') h
  have hst : ∀ g : PointedEquivariantMap G (RepSuspension G V ht₀) (RepSuspension G V hy₀)
      Smash.base Smash.base, (stableClassOver hV (.mk g) : StableClassesOver _ ht₀ hy₀) =
        stableClassOver (AdmissibleReps.prod_mem hB hV) (.mk ((sphereSumMap hy₀
          (ComplexRep.Iso.refl (B.prod V)).real (ComplexRep.Iso.refl (B.prod V)).map_smul).comp
            ((repSmashMap (suspBase V ht₀) (suspBase V hy₀) B g).comp (sphereSumInv ht₀
              (ComplexRep.Iso.refl (B.prod V)).real
                (ComplexRep.Iso.refl (B.prod V)).map_smul)))) := fun g ↦
    (stableClassOver_stab (AdmissibleReps.prod_mem hB hV) (.refl _) (.mk g)).symm
  rw [hst f, hst f']
  exact congrArg _ (Quotient.sound
    ((PointedEquivariantHomotopic.refl _).comp (key.comp (.refl _))))

/-- **Injectivity of the passage to fixed points.** Let `H` be a closed subgroup of the compact Lie
group `G`, `T` a stable sphere and `Y` a pointed `G`-space which is concentrated at `H`. Then the
homomorphism `ω₀ᴳ(T; Y) → ω₀ᵂ(T^H; Y^H)`, `W = NH/H`, is injective. -/
theorem StableClassesOver.fixedPoints_resHom_injective [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hT : IsStableSphere ht₀) (hY : IsConcentratedAt H y₀)
    (ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀')
    (hy₀' : ∀ w : NormalizerQuotient H, w • y₀' = y₀')
    (j : FixedModel (weylProj H) t₀' t₀) (i : FixedModel (weylProj H) y₀' y₀) :
    Function.Injective fun z : StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀ ↦
      fixedPoints (ℬ := AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hy₀'
        (weylProj_surjective H)
        (AdmissibleReps.hasFixedReps_continuous (isOpenQuotientMap_weylProj H)) j i
        (resHomSubgroup 𝒩 z) := by
  have := hG.t2Space
  intro z z' hzz
  obtain ⟨V, hV, c, d, rfl, rfl⟩ := AdditiveSystem.exists_common_clsOver
    (T := stableMapSystem ht₀ hy₀) z z'
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h f' =>
  let V' : ComplexRep 𝒩 := V.res (Subgroup.subtype 𝒩)
  obtain ⟨N, ι, hι⟩ := exists_fixedRep (K := 𝒩) (weylProj_surjective H) V'
  have hN : IsFixedRep (U := N.toRep) (weylProj H) ι := hι
  obtain ⟨f₀, hf₀⟩ := IsFixedMap.exists (hy₀' := hy₀') (ht₀' := ht₀') (weylProj_surjective H) j i
    hN (resMap 𝒩 (V := V.carrier) f)
  obtain ⟨f₀', hf₀'⟩ := IsFixedMap.exists (hy₀' := hy₀') (ht₀' := ht₀') (weylProj_surjective H) j i
    hN (resMap 𝒩 (V := V.carrier) f')
  have hfix := AdmissibleReps.hasFixedReps_continuous (isOpenQuotientMap_weylProj H)
  have hle : AdmissibleReps.continuous G ≤ (AdmissibleReps.continuous 𝒩).comap
    (Subgroup.subtype 𝒩) := AdmissibleReps.continuous_le_comap _ continuous_subtype_val
  have hV' : V' ∈ AdmissibleReps.continuous 𝒩 := AdmissibleReps.mem_comap.1 (hle hV)
  have h1 : (stableClassOver (hfix V' N.toRep ι hN hV') (.mk f₀) :
      StableClassesOver _ ht₀' hy₀') = stableClassOver (hfix V' N.toRep ι hN hV') (.mk f₀') := by
    refine (fixedPoints_stableClassOver (hφ := weylProj_surjective H) (h𝒜 := hfix)
      (hV := hV') hf₀).symm.trans (Eq.trans ?_ (fixedPoints_stableClassOver
        (hφ := weylProj_surjective H) (h𝒜 := hfix) (hV := hV') hf₀'))
    refine Eq.trans ?_ (hzz.trans ?_)
    · exact congrArg _ (resHom_stableClassOver hle hV (.mk f)).symm
    · exact congrArg _ (resHom_stableClassOver hle hV (.mk f'))
  obtain ⟨P, W₁, hW₁, e, he⟩ := StableSystem.exists_map_eq_of_clsOver_eq
    (T := (stableMapSystem ht₀' hy₀').toStableSystem) h1
  have hP : P ∈ AdmissibleReps.continuous (NormalizerQuotient H) := AdmissibleReps.left_mem e hW₁
  -- the representation `P` in the restriction of a representation of `G`
  obtain ⟨Q, hQ, U', ⟨k⟩⟩ := AdmissibleReps.isCofinalAlong_continuous
    (Subgroup.isClosed_normalizer hH) (P.res (weylProj H)) (AdmissibleReps.mem_comap.1
      (AdmissibleReps.continuous_le_comap _ (isOpenQuotientMap_weylProj H).continuous hP))
  obtain ⟨R, ιR, hR⟩ := exists_fixedRep (K := 𝒩) (weylProj_surjective H) U'
  obtain ⟨ιV, hιV⟩ : ∃ ιV : (R.toRep.prod P) →ₗ[ℂ] (Q.res (Subgroup.subtype 𝒩)),
      IsFixedRep (weylProj H) ιV :=
    ⟨_, hR.sum (IsFixedRep.infl (weylProj H) P.carrier) k.map_smul⟩
  have hVM := hιV.sum hN (e := LinearEquiv.refl ℂ (Q.res (Subgroup.subtype 𝒩) × V'))
    (fun _ _ ↦ rfl)
  let ψ : (R.toRep.prod W₁).Iso ((R.toRep.prod P).prod N.toRep) :=
    ((ComplexRep.Iso.refl R.toRep).prod e.symm).trans (ComplexRep.Iso.assoc _ _ _).symm
  have h4 : ∀ c : RepClasses ht₀' hy₀' N.toRep,
      stab (ComplexRep.Iso.refl ((R.toRep.prod P).prod N.toRep)).toEquiv (fun _ _ ↦ rfl) c =
        stab ψ.toEquiv ψ.map_smul (stab e.toEquiv e.map_smul c) := fun c ↦ by
    have h5 : compIso ψ.toEquiv e.toEquiv =
        (ComplexRep.Iso.refl ((R.toRep.prod P).prod N.toRep)).toEquiv :=
      LinearEquiv.ext fun p ↦
        congrArg (fun q : P.carrier × N.toRep.carrier ↦ ((p.1.1, q.1), q.2))
          (e.toEquiv.symm_apply_apply (p.1.2, p.2))
    refine Eq.trans ?_ (stab_stab ψ.map_smul e.map_smul c).symm
    congr 1
    exact h5.symm
  have h6 := hf₀.stab (ιP := ιV) hVM
    (e₀ := LinearEquiv.refl ℂ ((R.toRep.prod P) × N.toRep)) (fun _ _ ↦ rfl)
    (e := LinearEquiv.refl ℂ (Q.res (Subgroup.subtype 𝒩) × V')) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  have h7 := hf₀'.stab (ιP := ιV) hVM
    (e₀ := LinearEquiv.refl ℂ ((R.toRep.prod P) × N.toRep)) (fun _ _ ↦ rfl)
    (e := LinearEquiv.refl ℂ (Q.res (Subgroup.subtype 𝒩) × V')) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  have hQV : Q.prod V ∈ AdmissibleReps.continuous G := AdmissibleReps.prod_mem hQ hV
  have h8 := stableClassOver_eq_of_isFixedMap (U := (R.toRep.prod P).prod N.toRep) (V := Q.prod V)
    hG hH hT hY hQV (j := j) (i := i) (hι := hVM)
    (h6.of_eq (resMap_stabMap 𝒩 (ComplexRep.Iso.refl (Q.prod V)).real (fun _ _ ↦ rfl) f))
    (h7.of_eq (resMap_stabMap 𝒩 (ComplexRep.Iso.refl (Q.prod V)).real (fun _ _ ↦ rfl) f'))
    (Quotient.exact ((h4 (.mk f₀)).trans ((congrArg _ he).trans (h4 (.mk f₀')).symm)))
  exact (stableClassOver_stab hQV (.refl _) (.mk f)).symm.trans
    (h8.trans (stableClassOver_stab hQV (.refl _) (.mk f')))

end Injective

end TopComb
