module

public import TopComb.TransformationGroups.BundleExercises.GraphSubgroups
public import TopComb.TransformationGroups.TwistedNumerableTransport
public import TopComb.EquivariantHomotopy.FamilyHomology.ParacompactNumerable

/-!
# Bundles from families of homomorphisms

Let `Γ`, `G` be compact Lie groups and `h : Γ × I → G` a homotopy of continuous homomorphisms. The
projection `I × G → I`, with `g (t, x) = (t, g x)` and `γ (t, x) = (t, x h(γ, t)⁻¹)`, is a numerable
`(Γ, G)`-bundle over the interval with trivial action of `Γ`
(`exists_isNumerable_homomorphismBundle`). By the homotopy theorem for numerable `(Γ, G)`-bundles
(T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), (8.15)), its restrictions to the end
points are isomorphic, and this means that `h(-, 0)` and `h(-, 1)` are conjugate
(`exists_conj_of_homotopy_of_transport`); compare (8.22), Exercise 1.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct Function
open scoped unitInterval

namespace TopComb.TwistedBundle

variable {Γ G : Type*} [Group Γ] [Group G]

/-- The action `g (t, x) = (t, g x)` of `G` on `I × G`. -/
abbrev cylinderLeftAction (G : Type*) [Group G] : MulAction G (I × G) where
  smul g z := (z.1, g * z.2)
  one_smul z := Prod.ext rfl (one_mul z.2)
  mul_smul a b z := Prod.ext rfl (mul_assoc a b z.2)

/-- The action `γ (t, x) = (t, x h_t(γ)⁻¹)` of `Γ` on `I × G` given by homomorphisms
`h_t : Γ → G`. -/
abbrev cylinderHomAction (h : I → Γ →* G) : MulAction Γ (I × G) where
  smul γ z := (z.1, z.2 * (h z.1 γ)⁻¹)
  one_smul z := Prod.ext rfl (by
    change z.2 * (h z.1 1)⁻¹ = z.2
    simp)
  mul_smul a b z := Prod.ext rfl (by
    change z.2 * (h z.1 (a * b))⁻¹ = z.2 * (h z.1 b)⁻¹ * (h z.1 a)⁻¹
    simp [mul_assoc])

/-- The trivial action of `Γ` on the interval. -/
abbrev intervalTrivialAction (Γ : Type*) [Group Γ] : MulAction Γ I where
  smul _ t := t
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable [TopologicalSpace Γ] [TopologicalSpace G] [IsTopologicalGroup Γ] [IsTopologicalGroup G]
  [CompactSpace Γ] [CompactSpace G]

/-- **The bundle of a homotopy of homomorphisms.** For compact Lie groups `Γ` and `G`, the
projection `I × G → I` is a numerable `(Γ, G)`-bundle. -/
theorem exists_isNumerable_homomorphismBundle
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : I → Γ →* G)
    (hh : Continuous fun z : Γ × I => h z.2 z.1) :
    letI := cylinderLeftAction G
    letI := cylinderHomAction h
    letI := intervalTrivialAction Γ
    ∃ b : IsTwistedBundle (1 : Γ →* MulAut G) (Prod.fst : I × G → I), b.IsNumerable := by
  let := cylinderLeftAction G
  let := cylinderHomAction h
  let := intervalTrivialAction Γ
  have : T2Space Γ := hΓ.1
  have : T2Space G := hG.1
  have hα : Continuous fun z : Γ × G => (1 : Γ →* MulAut G) z.1 z.2 := continuous_snd
  have := isTopologicalGroup hα
  have : CompactSpace (G ⋊[(1 : Γ →* MulAut G)] Γ) := compactSpace
  have hL := isFiniteDimRealLieGroup hα hΓ hG
  have : ContinuousSMul G (I × G) := ⟨(continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.mul (continuous_snd.comp continuous_snd))⟩
  have hq : Continuous fun z : Γ × I × G => (z.1, z.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hk : Continuous fun z : Γ × I × G => h z.2.1 z.1 := hh.comp hq
  have : ContinuousSMul Γ (I × G) := ⟨(continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).mul hk.inv)⟩
  have ht (γ : Γ) (g : G) (z : I × G) : γ • (g • z) = (1 : Γ →* MulAut G) γ g • (γ • z) :=
    Prod.ext rfl (mul_assoc g z.2 _)
  have hnum : letI := semidirectAction ht
      IsFamilyNumerable (graphFamily (1 : Γ →* MulAut G)) (I × G) := by
    let := semidirectAction ht
    have := continuousSMul_semidirectAction ht
    refine isFamilyNumerable_of_paracompactSpace hL fun z => ?_
    refine (mem_graphFamily_iff hΓ hα).2 ⟨?_, fun g hg => ?_⟩
    · exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
    have h1 : g • z = z := (semidirectAction_inl ht g z).symm.trans hg
    exact mul_eq_right.1 (congrArg Prod.snd h1)
  have b : IsTwistedBundle (1 : Γ →* MulAut G) (Prod.fst : I × G → I) := by
    refine isTwistedBundle_of_isFamilyNumerable ht hα isOpenQuotientMap_fst (fun _ _ => rfl)
      (fun x y hxy => ⟨y.2 * x.2⁻¹, Prod.ext hxy ?_⟩) (fun _ _ => rfl) hnum
    exact inv_mul_cancel_right y.2 x.2
  exact ⟨b, b.isNumerable_iff_isFamilyNumerable.2 hnum⟩

/-- **Homotopic homomorphisms of compact Lie groups are conjugate**, as a special case of the
homotopy theorem for numerable `(Γ, G)`-bundles (tom Dieck, *Transformation Groups*, (8.22),
Exercise 1). -/
theorem exists_conj_of_homotopy_of_transport
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : I → Γ →* G)
    (hh : Continuous fun z : Γ × I => h z.2 z.1) :
    ∃ c : G, ∀ γ : Γ, h 0 γ = c * h 1 γ * c⁻¹ := by
  let := cylinderLeftAction G
  let := cylinderHomAction h
  let := intervalTrivialAction Γ
  let : MulAction Γ Unit :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : ContinuousSMul Γ Unit := ⟨continuous_const⟩
  obtain ⟨b, hb⟩ := exists_isNumerable_homomorphismBundle hΓ hG h hh
  obtain ⟨e, he, heG, heΓ⟩ := b.pullbacksIso_of_numerable (Y := Unit) hΓ hG hb
    ⟨Prod.snd, continuous_snd⟩ (fun _ _ _ => rfl)
  let z₀ : InducedBundle (Prod.fst : I × G → I) (fun _ : Unit => (0 : I)) :=
    ⟨((), (0, 1)), rfl⟩
  let c : G := (e z₀).1.2.2
  have h1 : (e z₀).1.2.1 = 1 := (e z₀).2.symm
  refine ⟨c, fun γ => ?_⟩
  have k1 := heΓ γ z₀
  have k2 := heG (h 0 γ)⁻¹ z₀
  have k3 : (⟨((), γ • ((0, 1) : I × G)), rfl⟩ :
      InducedBundle (Prod.fst : I × G → I) (fun _ : Unit => (0 : I))) =
      ⟨((), (h 0 γ)⁻¹ • ((0, 1) : I × G)), rfl⟩ := by
    refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
    change 1 * (h 0 γ)⁻¹ = (h 0 γ)⁻¹ * 1
    simp
  have k4 := k1.symm.trans ((congrArg e k3).trans k2)
  have k5 : c * (h (e z₀).1.2.1 γ)⁻¹ = (h 0 γ)⁻¹ * c :=
    congrArg (fun z : InducedBundle (Prod.fst : I × G → I) (fun _ : Unit => (1 : I)) =>
      z.1.2.2) k4
  rw [h1] at k5
  rw [eq_mul_inv_iff_mul_eq, ← mul_right_inj (h 0 γ)⁻¹, inv_mul_cancel_left, ← mul_assoc, ← k5,
    inv_mul_cancel_right]

end TopComb.TwistedBundle
