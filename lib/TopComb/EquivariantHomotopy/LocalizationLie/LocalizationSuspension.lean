module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalizationSuspension
public import TopComb.EquivariantHomotopy.LocalizationLie.LocalizationIso

/-!
# Suspensions of the localization, for compact Lie groups

Let `h` be a stable equivariant homology theory over a class `𝒜` of complex representations. The
suspension isomorphisms `σ` and `σ^V`, `V ∈ 𝒜`, of `h` commute with the Euler classes, so that they
extend to the localizations `S⁻¹h_*(X)` (`TopComb.StableHomologyTheoryOver.localizedLineSusp`,
`TopComb.StableHomologyTheoryOver.localizedSusp`). For an additive theory of a compact Lie group the
isomorphisms `(S⁻¹h_*(X))_a ≅ h_a[𝔉_∞, 𝔉_S](X)` are compatible with the suspensions
(`TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_susp`,
`TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_lineSusp`), and so are isomorphisms of
equivariant homology theories (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.11),
p. 194).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti OnePoint DirectSum

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps IsConeExact IsFamilyStable
open StableHomologyTheory (pointHom smashTwistHom smashLineTwistHom)

/-! ### Suspensions of the localization -/

namespace StableHomologyTheoryOver

section Localized

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] [DecidableEq A] (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)
  (hC : IsSuspensionStable C) (S : AddSubmonoid (ComplexRepClass G))

/-- The suspension isomorphism `σ^W : S⁻¹h_*(X) → S⁻¹h_*(S^W ∧ X)`, `x / s ↦ σ^W(x) / s`. -/
def localizedSusp {W : ComplexRep G} (hW : W ∈ 𝒜) (X : C.FullSubcategory) :
    T.Localized hC S X →ₗ[AddMonoidAlgebra ℤ 𝒜.toAddSubmonoid] T.Localized hC S (hC.obj W X) :=
  (T.eulerAction hC X).localizedMap (S.within 𝒜) (T.eulerAction hC (hC.obj W X)) (T.susp hC hW X)
    (T.susp_op hC hW X)

/-- The suspension isomorphism on fractions. -/
theorem localizedSusp_frac {W : ComplexRep G} (hW : W ∈ 𝒜) (X : C.FullSubcategory) (x)
    (s : S.within 𝒜) :
    T.localizedSusp hC S hW X ((T.eulerAction hC X).frac x s) =
      (T.eulerAction hC (hC.obj W X)).frac (T.susp hC hW X x) s :=
  (T.eulerAction hC X).localizedMap_frac _ _ _ _

/-- The suspension isomorphism `σ : S⁻¹h_*(X) → S⁻¹h_*(S¹ ∧ X)`, `x / s ↦ σ(x) / s`. -/
def localizedLineSusp (hL : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X))
    (X : C.FullSubcategory) : T.Localized hC S X →ₗ[AddMonoidAlgebra ℤ 𝒜.toAddSubmonoid]
      T.Localized hC S ⟨_, hL _ X.property⟩ :=
  (T.eulerAction hC X).localizedMap (S.within 𝒜) (T.eulerAction hC _) (T.lineSusp hL X)
    (T.lineSusp_op hC hL X)

/-- The suspension isomorphism on fractions. -/
theorem localizedLineSusp_frac (hL : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X))
    (X : C.FullSubcategory) (x) (s : S.within 𝒜) :
    T.localizedLineSusp hC S hL X ((T.eulerAction hC X).frac x s) =
      (T.eulerAction hC _).frac (T.lineSusp hL X x) s :=
  (T.eulerAction hC X).localizedMap_frac _ _ _ _

variable {T S}

/-- `σ^W : S⁻¹h_*(X) → S⁻¹h_*(S^W ∧ X)` is an isomorphism. -/
theorem localizedSusp_bijective {W : ComplexRep G} (hW : W ∈ 𝒜) (X : C.FullSubcategory) :
    Function.Bijective (T.localizedSusp hC S hW X) :=
  GradedMonoidAction.localizedMap_bijective_of_bijective _ _ (S.within 𝒜) _ _
    (T.susp_bijective hC hW X)

/-- `σ : S⁻¹h_*(X) → S⁻¹h_*(S¹ ∧ X)` is an isomorphism. -/
theorem localizedLineSusp_bijective (hL : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X))
    (X : C.FullSubcategory) : Function.Bijective (T.localizedLineSusp hC S hL X) :=
  GradedMonoidAction.localizedMap_bijective_of_bijective _ _ (S.within 𝒜) _ _
    (T.lineSusp_bijective hL X)

/-- `σ^W` maps fractions of degree `a` to fractions of degree `a + W`. -/
theorem localizedSusp_mem {W : ComplexRep G} (hW : W ∈ 𝒜) (X : C.FullSubcategory) (a : A) {z}
    (hz : z ∈ T.localizedPiece hC S X a) :
    T.localizedSusp hC S hW X z ∈ T.localizedPiece hC S (hC.obj W X) (a + T.ρ (classOf hW)) := by
  obtain ⟨s, x, rfl⟩ := hz
  rw [localizedSusp_frac, susp_of]
  exact (T.eulerAction hC _).frac_of_mem_piece s (add_right_comm _ _ _) _

/-- `σ` maps fractions of degree `a` to fractions of degree `a + 1`. -/
theorem localizedLineSusp_mem (hL : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X))
    (X : C.FullSubcategory) (a : A) {z} (hz : z ∈ T.localizedPiece hC S X a) :
    T.localizedLineSusp hC S hL X z ∈ T.localizedPiece hC S ⟨_, hL _ X.property⟩ (a + T.ι 1) := by
  obtain ⟨s, x, rfl⟩ := hz
  rw [localizedLineSusp_frac, lineSusp_of]
  exact (T.eulerAction hC _).frac_of_mem_piece s (add_right_comm _ _ _) _

end Localized

/-! ### Compatibility with the suspensions -/

section Families

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  [DecidableEq A] {T : StableHomologyTheoryOver.{u, u, w} 𝒜 C A}
  {S : AddSubmonoid (ComplexRepClass G)} (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hSA : S ≤ 𝒜.toAddSubmonoid) (hSc : S ≤ (AdmissibleReps.continuous G).toAddSubmonoid)
  (hC : IsFamilyStable C) {E : GTopPair G}
  (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair univ (eulerFamily S) E)
  (hT : T.IsAdditive) (e : E.carrier) (he : ∀ g : G, g • e = e)

/-- A homomorphism which commutes with the Euler classes and with the maps `x ↦ e ∧ x` commutes with
the isomorphisms of the localization with homology with families. -/
theorem localizationFamilyEquiv_shift {X X' : C.FullSubcategory} (f : T.Total X →+ T.Total X')
    (hf : ∀ n x, f ((T.eulerAction hC.suspension X).op n x) =
      (T.eulerAction hC.suspension X').op n (f x))
    (g : T.Total (hC.smashObj E hcof X) →+ T.Total (hC.smashObj E hcof X'))
    (hg : ∀ n x, g ((T.eulerAction hC.suspension _).op n x) =
      (T.eulerAction hC.suspension _).op n (g x))
    (hfg : ∀ x, g (T.push (pointHom hC hcof e he X) x) = T.push (pointHom hC hcof e he X') (f x))
    {a b : A} (z : T.localizedPiece hC.suspension S X a)
    (z' : T.localizedPiece hC.suspension S X' b)
    (hz : (T.eulerAction hC.suspension X).localizedMap (S.within 𝒜) (T.eulerAction hC.suspension X')
      f hf z =
      z') :
    DirectSum.of (fun a ↦ (T.h a).obj (hC.smashObj E hcof X')) b
        (localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X' b z') =
      g (.of _ a (localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X a z)) := by
  let α := T.eulerAction hC.suspension (hC.smashObj E hcof X)
  let β := T.eulerAction hC.suspension (hC.smashObj E hcof X')
  -- the fractions with denominator `1` are determined by their numerators
  have hinj : ∀ x y : T.Total (hC.smashObj E hcof X'), β.frac x (0 : S.within 𝒜) = β.frac y 0 → x =
    y := by
    intro x y h
    obtain ⟨⟨n, hn⟩, hu⟩ := β.frac_eq_frac_iff.1 h
    rw [ZeroMemClass.coe_zero, β.op_zero, β.op_zero] at hu
    obtain ⟨V, hV, rfl⟩ := exists_classMk_eq n
    have := mem_continuous_iff.1 (hSc hn)
    rw [T.eulerAction_op _ _ hV, T.eulerAction_op _ _ hV] at hu
    exact (T.bijective_euler_relSmash V hC hG hcof hE hV hn X').1 hu
  have h1 : ∀ (Y : C.FullSubcategory) (c : A) (w : T.localizedPiece hC.suspension S Y c),
      (T.eulerAction hC.suspension _).frac
        (DirectSum.of (fun a ↦ (T.h a).obj (hC.smashObj E hcof Y)) c
          (localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he Y c w)) (0 : S.within 𝒜) =
        T.localizedPush hC.suspension S (pointHom hC hcof e he Y) w := fun Y c w ↦
    congrArg Subtype.val (toLocalizedPiece_localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he Y c
      w)
  refine hinj _ _ ((h1 X' b z').trans ?_)
  rw [← hz, ← α.localizedMap_frac g hg]
  refine Eq.trans ?_ (congrArg (α.localizedMap (S.within 𝒜) β g hg) (h1 X a z)).symm
  obtain ⟨x, s, hx⟩ := GradedMonoidAction.exists_frac _ (z : T.Localized hC.suspension S X)
  rw [← hx, GradedMonoidAction.localizedMap_frac, localizedPush_frac, localizedPush_frac,
    GradedMonoidAction.localizedMap_frac, hfg]

/-- **The isomorphisms `(S⁻¹h_*(X))_a ≅ h_a[𝔉_∞, 𝔉_S](X)` are compatible with the suspension
isomorphisms `σ^W`** of the complex representations `W`. -/
theorem localizationFamilyEquiv_susp {W : ComplexRep G} (hW : W ∈ 𝒜) (X : C.FullSubcategory) (a : A)
    (z : T.localizedPiece hC.suspension S X a) :
    localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he (hC.suspension.obj W X)
      (a + T.ρ (classOf hW))
        ⟨_, localizedSusp_mem hC.suspension hW X a z.2⟩ =
      (T.h _).map (smashTwistHom hC hcof W X)
        (T.σRep W hW a (hC.smashObj E hcof X) (hC.suspension.obj W _).property
          (localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X a z)) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (hC.smashObj E hcof _)) _ ?_
  rw [← T.push_of, ← T.susp_of hC.suspension hW]
  refine localizationFamilyEquiv_shift hG hSA hSc hC hcof hE hT e he (T.susp hC.suspension hW X)
    (T.susp_op hC.suspension hW X)
    ((T.push (smashTwistHom hC hcof W X)).comp (T.susp hC.suspension hW _)) (fun n x ↦ ?_)
    (fun x ↦ ?_) z _ rfl
  · rw [AddMonoidHom.comp_apply, susp_op, push_op]
    rfl
  · rw [AddMonoidHom.comp_apply, susp_naturality, ← push_comp]
    exact congrArg (fun f ↦ T.push f _)
      (ObjectProperty.hom_ext _ (RelSmash.suspension_point_comp_twist E W X.obj e he))

/-- **The isomorphisms `(S⁻¹h_*(X))_a ≅ h_a[𝔉_∞, 𝔉_S](X)` are compatible with the suspension
isomorphism `σ`.** -/
theorem localizationFamilyEquiv_lineSusp (X : C.FullSubcategory) (a : A)
    (z : T.localizedPiece hC.suspension S X a) :
    localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he (hC.lineObj X) (a + T.ι 1)
        ⟨_, localizedLineSusp_mem hC.suspension hC.line X a z.2⟩ =
      (T.h _).map (smashLineTwistHom hC hcof X)
        (T.σ a (hC.smashObj E hcof X) (hC.lineObj _).property
          (localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X a z)) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (hC.smashObj E hcof _)) _ ?_
  rw [← T.push_of, ← T.lineSusp_of hC.line]
  refine localizationFamilyEquiv_shift hG hSA hSc hC hcof hE hT e he (T.lineSusp hC.line X)
    (T.lineSusp_op hC.suspension hC.line X)
    ((T.push (smashLineTwistHom hC hcof X)).comp (T.lineSusp hC.line _)) (fun n x ↦ ?_)
    (fun x ↦ ?_) z _ rfl
  · rw [AddMonoidHom.comp_apply, T.lineSusp_op hC.suspension, push_op]
    rfl
  · rw [AddMonoidHom.comp_apply, lineSusp_naturality, ← push_comp]
    exact congrArg (fun f ↦ T.push f _)
      (ObjectProperty.hom_ext _ (RelSmash.suspension_point_comp_twist E _ X.obj e he))

end Families

end StableHomologyTheoryOver

end TopComb
