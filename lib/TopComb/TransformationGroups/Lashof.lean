module

public import TopComb.TransformationGroups.LashofParacompact
public import TopComb.TransformationGroups.LashofComplex
public import TopComb.TransformationGroups.LashofCompact
public import TopComb.TransformationGroups.LashofSeparation

/-!
# The Lashof–May–Segal theorem for equivariant CW complexes

T. tom Dieck, *Transformation Groups*, I (8.21), p. 65.

For a compact Hausdorff group acting on a paracompact Hausdorff space, the
Borel construction is paracompact Hausdorff. The key points are σ-compactness
and regularity of the Milnor join. In particular, the change of base is an
isomorphism on all bundle classes over any equivariant CW complex.

See `LashofComparison` for the result on numerable bundles and homotopy
classes without any restrictions on the base.
-/

@[expose] public section

noncomputable section

namespace TopComb.Lashof

open AbelianBundle

variable (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

/-- The Borel construction of a Hausdorff space is Hausdorff. -/
theorem borel_t2 [T2Space X] : T2Space (Borel G X) := by
  have := t2_join G
  exact t2Space_orbitRel_quotient (G := G) (X := MilnorJoin G × X)

/-- The Borel construction preserves paracompactness of Hausdorff spaces. -/
theorem borel_paracompact [ParacompactSpace X] [T2Space X] :
    ParacompactSpace (Borel G X) := by
  have := regular_join G
  have := sigmaCompact_join G
  have : ParacompactSpace (MilnorJoin G × X) := paracompact_prod
  exact paracompactSpace_orbitRel_quotient (G := G) (X := MilnorJoin G × X)

include hA in
/-- For a compact Hausdorff acting group and a compact abelian Lie structure
group, the comparison is bijective for every paracompact Hausdorff base. -/
theorem alpha_bijective_of_paracompact [ParacompactSpace X] [T2Space X] :
    Function.Bijective (alpha G X A) := by
  have := borel_t2 G X
  have := borel_paracompact G X
  exact alpha_bijective G X hA

/-- The isomorphism on all bundle classes, without a numerability hypothesis. -/
def allEquiv [ParacompactSpace X] [T2Space X] :
    Classes G X A ≃* Classes Unit (Borel G X) A :=
  MulEquiv.ofBijective _ (alpha_bijective_of_paracompact G X hA)

@[simp]
theorem allEquiv_apply [ParacompactSpace X] [T2Space X] (c : Classes G X A) :
    allEquiv G X hA c = alpha G X A c := rfl

variable {G X}

include hA in
/-- **Lashof–May–Segal**, on all bundles over equivariant CW complexes. -/
theorem alpha_bijective_of_complex (K : GCWComplex G (Set.univ : Set X)) :
    Function.Bijective (alpha G X A) := by
  have := t2_of_complex K
  have := paracompact_of_complex K
  exact alpha_bijective_of_paracompact G X hA

/-- The inverse is natural for equivariant maps of paracompact Hausdorff spaces. -/
theorem inverse_natural [ParacompactSpace X] [T2Space X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [ParacompactSpace Y] [T2Space Y] (f : EquivariantMap G X Y)
    (b : Classes Unit (Borel G Y) A) :
    (allEquiv G X hA).symm (pullOrdinary A (BorelComparison.map f) b) =
      pull A f ((allEquiv G Y hA).symm b) := by
  apply (allEquiv G X hA).injective
  rw [MulEquiv.apply_symm_apply, allEquiv_apply, alpha_natural,
    ← allEquiv_apply G Y hA, MulEquiv.apply_symm_apply]

omit [T2Space G] in
/-- Every equivariant bundle over a paracompact Hausdorff space is numerable
when the acting group and the abelian structure group are compact Lie groups. -/
theorem all_numerable [ParacompactSpace X] [T2Space X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (c : Classes G X A) :
    c ∈ numerableClasses X hG hA := by
  induction c using QuotientGroup.induction_on with
  | H d => exact (numerable_iff_underlying hG hA d).mpr (ordinary_numerable hA _)

section Geometric

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [MulAction A E] [MulAction A F]

include hA in
omit [T2Space G] in
/-- An isomorphism between the two ordinary Borel bundles implies an
equivariant isomorphism of the original bundles, on any base. -/
theorem iso_of_borel_iso [MulAction G E] [MulAction G F] {p : E → X} {q : F → X}
    (h : IsTwistedBundle (1 : G →* MulAut A) p) (k : IsTwistedBundle (1 : G →* MulAut A) q)
    (e : Borel G E ≃ₜ Borel G F) (he : ∀ z, borelProjection k (e z) = borelProjection h z)
    (ha : letI := borelAction h
          letI := borelAction k
          ∀ (a : A) z, e (a • z) = a • e z) :
    ∃ f : E ≃ₜ F, (∀ w, q (f w) = p w) ∧
      (∀ (a : A) w, f (a • w) = a • f w) ∧ (∀ (g : G) w, f (g • w) = g • f w) := by
  let := borelAction h
  let := borelAction k
  apply (bundleClass_eq_iff_iso h k).mp
  apply alpha_injective G X hA
  rw [alpha_bundleClass h, alpha_bundleClass k]
  exact (bundleClass_eq_iff_iso (borelBundle h) (borelBundle k)).mpr
    ⟨e, he, ha, fun _ _ => rfl⟩

include hA in
/-- Every ordinary principal bundle on the Borel construction of a
paracompact Hausdorff base is isomorphic to the diagonal quotient of an
actual equivariant principal bundle. The witness uses the realization of
the descended bundle coordinates. -/
theorem exists_borel_iso [ContinuousSMul A F] [ParacompactSpace X] [T2Space X] {q : F → Borel G X}
    (h : HasEquivariantCharts A q) :
    ∃ d : Data G X A, letI := Data.Total.action d
      letI := borelAction (Data.Total.bundle d)
      ∃ f : Borel G d.Total ≃ₜ F, (∀ z, q (f z) = borelProjection (Data.Total.bundle d) z) ∧
        ∀ (a : A) z, f (a • z) = a • f z := by
  have k : IsTwistedBundle (1 : Unit →* MulAut A) q :=
    { continuous_aut := continuous_snd
      principal := h
      continuous_fiber := inferInstance
      continuous_total := ⟨continuous_snd⟩
      continuous_base := ⟨continuous_snd⟩
      proj_smul := fun _ _ => rfl
      twist := fun _ _ _ => rfl }
  obtain ⟨c, hc⟩ := (alpha_bijective_of_paracompact G X hA).2 (bundleClass k)
  obtain ⟨d, hd⟩ := exists_bundleClass c
  let := Data.Total.action d
  let := borelAction (Data.Total.bundle d)
  have he : bundleClass (borelBundle (Data.Total.bundle d)) = bundleClass k :=
    (alpha_bundleClass _).symm.trans ((congrArg (alpha G X A) hd).trans hc)
  obtain ⟨f, hp, ha, _⟩ := (bundleClass_eq_iff_iso (borelBundle (Data.Total.bundle d)) k).mp he
  exact ⟨d, f, hp, ha⟩

end Geometric

end TopComb.Lashof
