module

public import TopComb.TransformationGroups.AbelianBundleGeometric
public import TopComb.TransformationGroups.BorelComparisonClasses
public import TopComb.TransformationGroups.TwistedTransport

/-!
# Naturality of the Borel homomorphism

Pullback acts by substitution in the coordinates. A bundle map covering an
equivariant map presents the source as the pullback of the target. Applying
this fact to a map of diagonal quotients proves naturality of I (8.20).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TopComb.AbelianBundle

variable {G X Y E F : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
  (A : Type*) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- Pullback in local coordinates. -/
def pullData (f : EquivariantMap G X Y) : Data G Y A →* Data G X A where
  toFun d := ⟨(fun z => d.act (z.1, f z.2), fun x z => d.frame (f x) (f z)), by
    refine ⟨fun g h x => ?_, fun x => ?_, fun p => ?_⟩
    · change d.act (g * h, f x) = d.act (g, f (h • x)) * d.act (h, f x)
      rw [d.law, f.map_smul]
    · filter_upwards [f.continuous.continuousAt.eventually (d.overlap (f x))] with z hz
      exact hz.comp (f := f) f.continuous.continuousAt
    · have hc : ContinuousAt (fun z : G × X => (z.1, f z.2)) p :=
        (continuous_fst.prodMk (f.continuous.comp continuous_snd)).continuousAt
      refine ((d.action _).comp hc).congr (Eventually.of_forall fun z => ?_)
      change d.frame (p.1 • f p.2) (z.1 • f z.2) * d.act (z.1, f z.2) / d.frame (f p.2) (f z.2) =
        d.frame (f (p.1 • p.2)) (f (z.1 • z.2)) * d.act (z.1, f z.2) / d.frame (f p.2) (f z.2)
      rw [f.map_smul, f.map_smul]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem pull_gauge (f : EquivariantMap G X Y) :
    gauge G Y A ≤ (gauge G X A).comap (pullData A f) := by
  rintro d ⟨u, hu, hc⟩
  refine ⟨u ∘ f, fun g x => ?_, fun x => (hc (f x)).comp (f := f) f.continuous.continuousAt⟩
  change d.act (g, f x) = u (f x) / u (f (g • x))
  rw [hu, f.map_smul]

/-- The homomorphism induced by an equivariant map on the base. -/
def pull (f : EquivariantMap G X Y) : Classes G Y A →* Classes G X A :=
  QuotientGroup.map _ _ (pullData A f) (pull_gauge A f)

theorem pull_classOf (f : EquivariantMap G X Y) (d : Data G Y A) :
    pull A f (classOf d) = classOf (pullData A f d) :=
  QuotientGroup.map_mk _ _ _ _ _

/-- The ordinary pullback, with the trivial group on both base spaces. -/
def pullOrdinary (f : C(X, Y)) :
    Classes Unit Y A →* Classes Unit X A :=
  pull A (⟨f, fun _ _ => rfl⟩ : EquivariantMap Unit X Y)

variable {A} [TopologicalSpace E] [TopologicalSpace F] [MulAction A E] [MulAction A F]
  [MulAction G E] [MulAction G F] {p : E → X} {q : F → Y}

/-- Any bundle map over `f` identifies the class of the source with the pullback. -/
theorem bundleClass_eq_pull (h : IsTwistedBundle (1 : G →* MulAut A) p)
    (k : IsTwistedBundle (1 : G →* MulAut A) q)
    (f : EquivariantMap G X Y) (L : C(E, F)) (hp : ∀ z, q (L z) = f (p z))
    (ha : ∀ (a : A) z, L (a • z) = a • L z)
    (hg : ∀ (g : G) z, L (g • z) = g • L z) :
    bundleClass h = pull A f (bundleClass k) := by
  obtain ⟨d, s, hs⟩ := exists_presentation h
  obtain ⟨e, t, ht⟩ := exists_presentation k
  rw [hs.bundleClass_eq h, ht.bundleClass_eq k, pull_classOf]
  have he (x : X) : q (t (f x)) = q (L (s x)) := by rw [ht.over, hp, hs.over]
  choose u hu using fun x => k.principal.exists_smul_eq (he x)
  refine (classOf_eq_iff _ _).mpr ⟨u, fun g x => ?_, fun x => ?_⟩
  · change d.act (g, x) / e.act (g, f x) = _
    rw [div_eq_div_iff_mul_eq_mul]
    apply ratio_unique (fun _ _ h₀ => k.principal.eq_one_of_smul_eq h₀) (z := t (f (g • x)))
    rw [mul_smul, hu, ← ha, hs.move, hg, ← hu, k.twist, f.map_smul, mul_smul, ht.move]
    rfl
  · have h₁ := L.continuous.continuousAt.comp (hs.smooth x).self_of_nhds
    have h₂ := (ht.smooth (f x)).self_of_nhds.comp (f := f) (x := x) f.continuous.continuousAt
    refine continuousAt_ratio k.principal h₂ h₁ _ (fun z => ?_)
    change (d.frame x z / e.frame (f x) (f z) / u z) •
      L ((d.frame x z)⁻¹ • s z) = (e.frame (f x) (f z))⁻¹ • t (f z)
    rw [ha, ← hu, ← mul_smul, ← mul_smul]
    congr 1
    rw [div_div, div_eq_mul_inv, mul_inv_rev]
    simp [mul_comm, mul_left_comm]

variable [ContinuousSMul G X]

/-- Coordinate pullback agrees with the induced bundle. -/
theorem bundleClass_pullback (k : IsTwistedBundle (1 : G →* MulAut A) q)
    (f : EquivariantMap G X Y) :
    letI := InducedBundle.mulAction (f := f) k.principal.proj_smul
    letI := k.pullAction (f := f) f.map_smul
    bundleClass (k.pullback (f := f) f.map_smul f.continuous) = pull A f (bundleClass k) := by
  let := InducedBundle.mulAction (f := f) k.principal.proj_smul
  let := k.pullAction (f := f) f.map_smul
  exact bundleClass_eq_pull _ k f ⟨InducedBundle.toTotal, InducedBundle.continuous_toTotal⟩
    (fun z => z.proj_eq.symm) (fun _ _ => rfl) (fun _ _ => rfl)

variable [IsTopologicalGroup G] [ContinuousSMul G Y]

/-- **Naturality of the change of base.** The Borel image of the pullback along
`f` is the ordinary pullback along `EG ×_G f` of the Borel image. -/
theorem alpha_natural (f : EquivariantMap G X Y) (c : Classes G Y A) :
    alpha G X A (pull A f c) =
      pullOrdinary A (BorelComparison.map f) (alpha G Y A c) := by
  obtain ⟨d, hd⟩ := exists_bundleClass c
  let := Data.Total.action d
  let k := Data.Total.bundle d
  let := InducedBundle.mulAction (f := f) k.principal.proj_smul
  let := k.pullAction (f := f) f.map_smul
  let h := k.pullback (f := f) f.map_smul f.continuous
  let := borelAction h
  let := borelAction k
  rw [← hd, ← bundleClass_pullback k f, alpha_bundleClass, alpha_bundleClass]
  let L : EquivariantMap G (InducedBundle (Data.Total.base : d.Total → Y) f) d.Total :=
    ⟨⟨InducedBundle.toTotal, InducedBundle.continuous_toTotal⟩, fun _ _ => rfl⟩
  refine bundleClass_eq_pull (borelBundle h) (borelBundle k)
    (⟨BorelComparison.map f, fun _ _ => rfl⟩ : EquivariantMap Unit _ _)
    (BorelComparison.map L) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨z⟩
    exact congrArg (TauCeti.BalancedProduct.mk G z.1) z.2.proj_eq.symm
  · rintro a ⟨z⟩
    rfl

end TopComb.AbelianBundle
