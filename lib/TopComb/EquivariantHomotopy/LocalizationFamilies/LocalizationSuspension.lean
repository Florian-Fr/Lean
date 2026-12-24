module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalizationIso

/-!
# Suspensions of the localization and of homology with families

Let `h` be a stable equivariant homology theory. The suspension isomorphisms `σ` and `σ^V` of `h`
commute with the Euler classes, so that they extend to the localizations `S⁻¹h_*(X)`
(`TopComb.StableHomologyTheory.localizedLineSusp`, `TopComb.StableHomologyTheory.localizedSusp`).
The groups `h_a[𝔉_∞, 𝔉_S](X) = h_a(E ∧ X)` have the suspension maps

`h_a(E ∧ X) → h_{a+V}(S^V ∧ E ∧ X) → h_{a+V}(E ∧ S^V ∧ X)`,

the second one given by the exchange `v ∧ e ∧ x ↦ e ∧ v ∧ x` (`TopComb.RelSmash.twist`). This file
shows that the isomorphisms `(S⁻¹h_*(X))_a ≅ h_a[𝔉_∞, 𝔉_S](X)` are compatible with the suspensions
(`TopComb.StableHomologyTheory.localizationFamilyEquiv_susp`,
`TopComb.StableHomologyTheory.localizationFamilyEquiv_lineSusp`), and so are isomorphisms of
equivariant homology theories (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.11),
p. 194).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti OnePoint DirectSum

universe u v w

namespace TopComb

open PointedGSpace

/-! ### The exchange -/

namespace RelSmash

variable {G : Type u} [Group G] [TopologicalSpace G] (E : GTopPair G) (V : Type)
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V]
  (X : PointedGSpace.{u} G)

/-- The function `(v, e ∧ x) ↦ e ∧ v ∧ x`. -/
def twistFun (v : OnePoint V) : relSmash E X → relSmash E ((suspension V).obj X) :=
  AdjunctionSpace.desc
    ⟨fun p : E.carrier × X ↦ mk E ((suspension V).obj X) p.1 (Smash.mk v p.2),
      continuous_fst.relSmash_mk
        (Collapse.continuous_mk.comp (continuous_const.prodMk continuous_snd))⟩
    (ContinuousMap.const _ (relSmash E ((suspension V).obj X)).pt) (fun a : relSmashSub E X ↦
      a.2.elim (fun h ↦ mk_of_mem h _) fun h ↦
        (congrArg (mk E ((suspension V).obj X) a.1.1)
          ((congrArg (Smash.mk v) h).trans (Smash.mk_right v))).trans (mk_pt _))

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem twistFun_mk (v : OnePoint V) (e : E.carrier) (x : X) :
    twistFun E V X v (mk E X e x) = mk E ((suspension V).obj X) e (Smash.mk v x) := rfl

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem twistFun_pt (v : OnePoint V) :
    twistFun E V X v (relSmash E X).pt = (relSmash E ((suspension V).obj X)).pt := rfl

theorem continuous_twistFun :
    Continuous fun p : OnePoint V × relSmash E X ↦ twistFun E V X p.1 p.2 := by
  refine continuous_prod_iff.2 ⟨?_, continuous_const⟩
  exact (by fun_prop : Continuous fun p : OnePoint V × (E.carrier × X) ↦ p.2.1).relSmash_mk
    (X := (suspension V).obj X) (Collapse.continuous_mk.comp (by fun_prop))

/-- **The exchange `S^V ∧ E ∧ X → E ∧ S^V ∧ X`**, `v ∧ e ∧ x ↦ e ∧ v ∧ x`. -/
def twist : (suspension V).obj (relSmash E X) ⟶ relSmash E ((suspension V).obj X) :=
  Smash.desc onePoint_smul_infty (relSmash E X).smul_pt (relSmash E ((suspension V).obj X)).smul_pt
    (twistFun E V X) (continuous_twistFun E V X) (fun g v z ↦ by
      induction z using induction with
      | h e x => rfl
      | hpt => rw [(relSmash E X).smul_pt, twistFun_pt, twistFun_pt, PointedGSpace.smul_pt])
    (fun z ↦ by
      induction z using induction with
      | h e x =>
        rw [twistFun_mk]
        exact (congrArg (mk E ((suspension V).obj X) e) (Smash.mk_left x)).trans (mk_pt e)
      | hpt => rfl) (twistFun_pt E V X)

@[simp]
theorem twist_mk (v : OnePoint V) (e : E.carrier) (x : X) :
    (PointedGSpace.map (twist E V X)).1 (Smash.mk v (mk E X e x)) =
      mk E ((suspension V).obj X) e (Smash.mk v x) := rfl

/-- The exchange is compatible with the maps `x ↦ e ∧ x`. -/
theorem suspension_point_comp_twist (e : E.carrier) (he : ∀ g : G, g • e = e) :
    (suspension V).map (point E e he X) ≫ twist E V X = point E e he ((suspension V).obj X) := by
  refine hom_ext_apply fun z ↦ ?_
  induction z using Smash.mk_induction with
  | h v x => rfl

variable {X} in
/-- The exchange is natural. -/
theorem twist_naturality {X' : PointedGSpace.{u} G} (f : X ⟶ X') :
    (suspension V).map (map (𝟙 E) f) ≫ twist E V X' =
      twist E V X ≫ map (𝟙 E) ((suspension V).map f) := by
  refine hom_ext_apply fun z ↦ ?_
  induction z using Smash.mk_induction with
  | h v z =>
    induction z using induction with
    | h e x => rfl
    | hpt => rfl

end RelSmash

/-! ### Suspensions of the localization -/

namespace StableHomologyTheory

section Localized

variable {G : Type v} [Group G] [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] [DecidableEq A] (T : StableHomologyTheory.{u, v, w} C A)
  (hC : IsSuspensionStable C) (S : AddSubmonoid (ComplexRepClass G))

/-- The suspension isomorphism `σ^W : S⁻¹h_*(X) → S⁻¹h_*(S^W ∧ X)`, `x / s ↦ σ^W(x) / s`. -/
def localizedSusp (W : ComplexRep G) (X : C.FullSubcategory) :
    T.Localized hC S X →ₗ[AddMonoidAlgebra ℤ (ComplexRepClass G)] T.Localized hC S (hC.obj W X) :=
  (T.eulerAction hC X).localizedMap S (T.eulerAction hC (hC.obj W X)) (T.susp hC W X)
    (T.susp_op hC W X)

theorem localizedSusp_frac (W : ComplexRep G) (X : C.FullSubcategory) (x) (s : S) :
    T.localizedSusp hC S W X ((T.eulerAction hC X).frac x s) =
      (T.eulerAction hC (hC.obj W X)).frac (T.susp hC W X x) s :=
  (T.eulerAction hC X).localizedMap_frac _ _ _ _

/-- The suspension isomorphism `σ : S⁻¹h_*(X) → S⁻¹h_*(S¹ ∧ X)`, `x / s ↦ σ(x) / s`. -/
def localizedLineSusp (hL : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X))
    (X : C.FullSubcategory) : T.Localized hC S X →ₗ[AddMonoidAlgebra ℤ (ComplexRepClass G)]
      T.Localized hC S ⟨_, hL _ X.property⟩ :=
  (T.eulerAction hC X).localizedMap S (T.eulerAction hC _) (T.lineSusp hL X) (T.lineSusp_op hC hL X)

theorem localizedLineSusp_frac (hL : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X))
    (X : C.FullSubcategory) (x) (s : S) :
    T.localizedLineSusp hC S hL X ((T.eulerAction hC X).frac x s) =
      (T.eulerAction hC _).frac (T.lineSusp hL X x) s :=
  (T.eulerAction hC X).localizedMap_frac _ _ _ _

variable {T S}

/-- A bijective homomorphism which commutes with the Euler classes induces a bijection of the
localizations. -/
theorem _root_.TopComb.GradedMonoidAction.localizedMap_bijective_of_bijective {N : Type*}
    [AddCommMonoid N] {M M' : A → Type*} [∀ a, AddCommGroup (M a)] [∀ a, AddCommGroup (M' a)]
    (α : GradedMonoidAction N M) (β : GradedMonoidAction N M') (S : AddSubmonoid N)
    (f : (⨁ a, M a) →+ ⨁ a, M' a) (hf : ∀ n x, f (α.op n x) = β.op n (f x))
    (h : Function.Bijective f) : Function.Bijective (α.localizedMap S β f hf) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, s, rfl⟩ := α.exists_frac z
    rw [α.localizedMap_frac, β.frac_eq_zero_iff] at hz
    obtain ⟨u, hu⟩ := hz
    refine α.frac_eq_zero_iff.2 ⟨u, h.1 ?_⟩
    rw [hf, hu, map_zero]
  · intro z
    obtain ⟨y, s, rfl⟩ := β.exists_frac z
    obtain ⟨x, rfl⟩ := h.2 y
    exact ⟨α.frac x s, α.localizedMap_frac _ _ _ _⟩

/-- `σ^W : S⁻¹h_*(X) → S⁻¹h_*(S^W ∧ X)` is an isomorphism. -/
theorem localizedSusp_bijective (W : ComplexRep G) (X : C.FullSubcategory) :
    Function.Bijective (T.localizedSusp hC S W X) :=
  GradedMonoidAction.localizedMap_bijective_of_bijective _ _ S _ _ (T.susp_bijective hC W X)

/-- `σ : S⁻¹h_*(X) → S⁻¹h_*(S¹ ∧ X)` is an isomorphism. -/
theorem localizedLineSusp_bijective (hL : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X))
    (X : C.FullSubcategory) : Function.Bijective (T.localizedLineSusp hC S hL X) :=
  GradedMonoidAction.localizedMap_bijective_of_bijective _ _ S _ _ (T.lineSusp_bijective hL X)

/-- `σ^W` maps fractions of degree `a` to fractions of degree `a + W`. -/
theorem localizedSusp_mem (W : ComplexRep G) (X : C.FullSubcategory) (a : A) {z}
    (hz : z ∈ T.localizedPiece hC S X a) :
    T.localizedSusp hC S W X z ∈ T.localizedPiece hC S (hC.obj W X) (a + T.ρ W.repClass) := by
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

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A] [DecidableEq A]
  {T : StableHomologyTheory.{u, u, w} C A} (hC : IsFamilyStable C)
  {S : AddSubmonoid (ComplexRepClass G)} {E : GTopPair G}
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
    (hz : (T.eulerAction hC.suspension X).localizedMap S (T.eulerAction hC.suspension X') f hf z =
      z') :
    DirectSum.of (fun a ↦ (T.h a).obj (hC.smashObj E hcof X')) b
        (localizationFamilyEquiv hC hcof hE hT e he X' b z') =
      g (.of _ a (localizationFamilyEquiv hC hcof hE hT e he X a z)) := by
  let α := T.eulerAction hC.suspension (hC.smashObj E hcof X)
  let β := T.eulerAction hC.suspension (hC.smashObj E hcof X')
  -- the fractions with denominator `1` are determined by their numerators
  have hinj : ∀ x y : T.Total (hC.smashObj E hcof X'), β.frac x (0 : S) = β.frac y 0 → x = y := by
    intro x y h
    obtain ⟨⟨n, hn⟩, hu⟩ := β.frac_eq_frac_iff.1 h
    rw [ZeroMemClass.coe_zero, β.op_zero, β.op_zero] at hu
    induction n using ComplexRepClass.induction with | _ V
    exact (T.bijective_euler_relSmash V hC hcof hE hn X').1 hu
  have h1 : ∀ (Y : C.FullSubcategory) (c : A) (w : T.localizedPiece hC.suspension S Y c),
      (T.eulerAction hC.suspension _).frac
        (DirectSum.of (fun a ↦ (T.h a).obj (hC.smashObj E hcof Y)) c
          (localizationFamilyEquiv hC hcof hE hT e he Y c w)) (0 : S) =
        T.localizedPush hC.suspension S (pointHom hC hcof e he Y) w := fun Y c w ↦
    congrArg Subtype.val (toLocalizedPiece_localizationFamilyEquiv hC hcof hE hT e he Y c w)
  refine hinj _ _ ((h1 X' b z').trans ?_)
  rw [← hz, ← α.localizedMap_frac g hg]
  refine Eq.trans ?_ (congrArg (α.localizedMap S β g hg) (h1 X a z)).symm
  obtain ⟨x, s, hx⟩ := GradedMonoidAction.exists_frac _ (z : T.Localized hC.suspension S X)
  rw [← hx, GradedMonoidAction.localizedMap_frac, localizedPush_frac, localizedPush_frac,
    GradedMonoidAction.localizedMap_frac, hfg]

/-- The exchange `S^W ∧ E ∧ X → E ∧ S^W ∧ X` as a morphism of `C`. -/
abbrev smashTwistHom (W : ComplexRep G) (X : C.FullSubcategory) :
    hC.suspension.obj W (hC.smashObj E hcof X) ⟶ hC.smashObj E hcof (hC.suspension.obj W X) :=
  ObjectProperty.homMk (RelSmash.twist E W X.obj)

/-- The exchange `S¹ ∧ E ∧ X → E ∧ S¹ ∧ X` as a morphism of `C`. -/
abbrev smashLineTwistHom (X : C.FullSubcategory) :
    hC.lineObj (hC.smashObj E hcof X) ⟶ hC.smashObj E hcof (hC.lineObj X) :=
  ObjectProperty.homMk (RelSmash.twist E (TrivialRep G 1) X.obj)

/-- **The isomorphisms `(S⁻¹h_*(X))_a ≅ h_a[𝔉_∞, 𝔉_S](X)` are compatible with the suspension
isomorphisms `σ^W`** of the complex representations `W`. -/
theorem localizationFamilyEquiv_susp (W : ComplexRep G) (X : C.FullSubcategory) (a : A)
    (z : T.localizedPiece hC.suspension S X a) :
    localizationFamilyEquiv hC hcof hE hT e he (hC.suspension.obj W X) (a + T.ρ W.repClass)
        ⟨_, localizedSusp_mem hC.suspension W X a z.2⟩ =
      (T.h _).map (smashTwistHom hC hcof W X)
        (T.σRep W a (hC.smashObj E hcof X) (hC.suspension.obj W _).property
          (localizationFamilyEquiv hC hcof hE hT e he X a z)) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (hC.smashObj E hcof _)) _ ?_
  rw [← T.push_of, ← T.susp_of hC.suspension]
  refine localizationFamilyEquiv_shift hC hcof hE hT e he (T.susp hC.suspension W X)
    (T.susp_op hC.suspension W X)
    ((T.push (smashTwistHom hC hcof W X)).comp (T.susp hC.suspension W _)) (fun n x ↦ ?_)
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
    localizationFamilyEquiv hC hcof hE hT e he (hC.lineObj X) (a + T.ι 1)
        ⟨_, localizedLineSusp_mem hC.suspension hC.line X a z.2⟩ =
      (T.h _).map (smashLineTwistHom hC hcof X)
        (T.σ a (hC.smashObj E hcof X) (hC.lineObj _).property
          (localizationFamilyEquiv hC hcof hE hT e he X a z)) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (hC.smashObj E hcof _)) _ ?_
  rw [← T.push_of, ← T.lineSusp_of hC.line]
  refine localizationFamilyEquiv_shift hC hcof hE hT e he (T.lineSusp hC.line X)
    (T.lineSusp_op hC.suspension hC.line X)
    ((T.push (smashLineTwistHom hC hcof X)).comp (T.lineSusp hC.line _)) (fun n x ↦ ?_)
    (fun x ↦ ?_) z _ rfl
  · rw [AddMonoidHom.comp_apply, T.lineSusp_op hC.suspension, push_op]
    rfl
  · rw [AddMonoidHom.comp_apply, lineSusp_naturality, ← push_comp]
    exact congrArg (fun f ↦ T.push f _)
      (ObjectProperty.hom_ext _ (RelSmash.suspension_point_comp_twist E _ X.obj e he))

end Families

end StableHomologyTheory

end TopComb
