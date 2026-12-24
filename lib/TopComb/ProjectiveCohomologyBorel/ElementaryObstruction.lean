module

public import TopComb.Cohomology.ElementaryFixed
public import TopComb.ProjectiveCohomologyBorel.CoefficientReduction
public import TopComb.BorelGeneralGroups.DiscreteComparison

/-!
# Elementary abelian subgroups and the extension of projective classes

Let `X` be a compact Hausdorff space with an action of a topological group `G`, and let `u` be a
projective class of height `n` in `H²(X; k)`. If `u` is the restriction of a class of `H²(X_G; k)`,
then `H*(BV; 𝔽_p) → H*_V(X; 𝔽_p)` is injective for every homomorphism `V → G` of an elementary
abelian `p`-group, and the fixed point theorem for elementary abelian groups gives a fixed point of
`V` on `X`.

* `TopComb.JoinBorel.injective_projHom_of_extension`: injectivity of `H*(BG; k) → H*_G(X; k)`;
* `TopComb.JoinBorel.nonempty_fixedPoints_of_extension`: the case `G = V`, `k = 𝔽_p`;
* `TopComb.JoinBorel.exists_fixedPoint_of_extension`: the case of a homomorphism `V → G`;
* `TopComb.JoinBorel.exists_fixedPoint_of_integral_extension`: the case of integral coefficients.

References: T. tom Dieck, *Transformation Groups*, III.(3.13), (3.14), and III.1, p. 183.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopCat Module MulAction AlgebraicTopology
open scoped DirectSum

namespace TopComb.JoinBorel

open MilnorJoin

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {k : Type} [CommRing k] {n : ℕ}

omit [ContinuousSMul G X] in
/-- The restriction to the fibre does not depend on the choice of the fibre. -/
theorem cohomologyMap_fiberIncl_eq (e e' : MilnorJoin G) (q : ℕ)
    (y : CohomologyGroup k (of (Space G X)) q) :
    cohomologyMap (fiberIncl G X e) q y = cohomologyMap (fiberIncl G X e') q y := by
  have := (isUniversalPrincipal_iff.1 (isUniversalPrincipal_milnorJoin (G := G))).2
  let δ : Path e e' := (PathConnectedSpace.joined e e').somePath
  let H : ContinuousMap.Homotopy (fiberIncl G X e).hom (fiberIncl G X e').hom :=
    { toFun := fun z ↦ Quotient.mk _ (δ z.1, z.2)
      continuous_toFun := continuous_quotient_mk'.comp (by fun_prop)
      map_zero_left := fun x ↦ by rw [δ.source]; rfl
      map_one_left := fun x ↦ by rw [δ.target]; rfl }
  exact ConcreteCategory.congr_hom
    (TopCat.Homotopy.congr_singularCohomologyMap (f := fiberIncl G X e) (g := fiberIncl G X e')
      H (ModuleCat.of k k) k (ModuleCat.of k k) q) y

/-- If a projective class is the restriction of a class of `H²(X_G; k)`, then the homomorphism
`H*(BG; k) → H*(X_G; k)` is injective. -/
theorem injective_projHom_of_extension {e : MilnorJoin G}
    {y : CohomologyGroup k (of (Space G X)) 2}
    (hy : IsProjectiveClass n (cohomologyMap (fiberIncl G X e) 2 y)) (q : ℕ) :
    Function.Injective (cohomologyMap (K := k) (projHom G X) q) := by
  let _ := ringModule G X k
  obtain ⟨b, hb⟩ := exists_basis_powers hy
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  have h₁ : cohomologyOf q a • b 0 = 0 := by
    change cohomologyRingMap (projHom G X) (cohomologyOf q a) * b 0 = 0
    rw [cohomologyRingMap_of, ha, map_zero, zero_mul]
  have h₂ := congrArg (fun z ↦ b.repr z 0) h₁
  simp only [map_smul, Basis.repr_self, Finsupp.smul_single, Finsupp.single_eq_same, map_zero,
    Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul, mul_one] at h₂
  exact DirectSum.of_injective q (h₂.trans (map_zero _).symm)

/-- **Fixed points of elementary abelian groups.** Let `V` be a finite abelian group with `vᵖ = 1`
for all `v`, let `X` be a compact Hausdorff `V`-space and let `y ∈ H²(X_V; 𝔽_p)` restrict to a
projective class of `X`. Then `V` has a fixed point on `X`. -/
theorem nonempty_fixedPoints_of_extension {V : Type} [CommGroup V] [Finite V] [TopologicalSpace V]
    [DiscreteTopology V] [IsTopologicalGroup V] [CompactSpace X] [T2Space X] [MulAction V X]
    [ContinuousSMul V X] {p : ℕ} [Fact p.Prime] (hV : ∀ v : V, v ^ p = 1) {e : MilnorJoin V}
    {y : CohomologyGroup (ZMod p) (of (Space V X)) 2}
    (hy : IsProjectiveClass n (cohomologyMap (fiberIncl V X e) 2 y)) :
    (fixedPoints V X).Nonempty := by
  refine ((ElementaryLocalization.fixed_section_injective hV
    (Cech.finitistic_of_compactSpace (X := X))).out 1 3).2 fun q a b hab ↦ ?_
  have h₁ := isIso_comparisonBase (G := V) (ModuleCat.of (ZMod p) (ZMod p)) (ZMod p)
    (ModuleCat.of (ZMod p) (ZMod p)) q
  have h₂ := isIso_comparisonMap (G := V) (X := X) (ModuleCat.of (ZMod p) (ZMod p)) (ZMod p)
    (ModuleCat.of (ZMod p) (ZMod p)) q
  have hc : ofHom (comparisonMap V X) ≫ projHom V X =
      ofHom (borelBaseProj V X) ≫ ofHom (comparisonBase V) :=
    TopCat.ext fun z ↦ by
      obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
      exact ((congrArg (comparisonBase V) (borelBaseProj_mk e x)).trans
        (comparisonBase_proj e)).symm
  have hsurj : Function.Surjective
      (cohomologyMap (K := ZMod p) (ofHom (comparisonBase V)) q) :=
    (ConcreteCategory.bijective_of_isIso
      (TopCat.singularCohomologyMap (ofHom (comparisonBase V)) q)).2
  have hinj : Function.Injective (cohomologyMap (K := ZMod p) (ofHom (comparisonMap V X)) q) :=
    (ConcreteCategory.bijective_of_isIso (TopCat.singularCohomologyMap (ofHom (comparisonMap V X))
      q)).1
  obtain ⟨a, rfl⟩ := hsurj a
  obtain ⟨b, rfl⟩ := hsurj b
  have h₃ (z : CohomologyGroup (ZMod p) (of (MilnorJoin.Base V)) q) :
      cohomologyMap (ofHom (comparisonMap V X)) q (cohomologyMap (projHom V X) q z) =
        cohomologyMap (ofHom (borelBaseProj V X)) q
          (cohomologyMap (ofHom (comparisonBase V)) q z) := by
    rw [← cohomologyMap_comp, ← cohomologyMap_comp, hc]
  refine congrArg _ (injective_projHom_of_extension hy q (hinj ?_))
  exact (h₃ a).trans (Eq.trans hab (h₃ b).symm)

/-- **Extension and fixed points of elementary abelian subgroups.** Let `X` be a compact Hausdorff
`G`-space with a projective class `u ∈ H²(X; 𝔽_p)` that is the restriction of a class of
`H²(X_G; 𝔽_p)`. Then for every homomorphism `φ : V → G` of a finite abelian group with `vᵖ = 1` for
all `v ∈ V` there is a point of `X` that is fixed by `φ(V)`. -/
theorem exists_fixedPoint_of_extension [CompactSpace X] [T2Space X] {p : ℕ} [Fact p.Prime]
    {e : MilnorJoin G} {y : CohomologyGroup (ZMod p) (of (Space G X)) 2}
    (hy : IsProjectiveClass n (cohomologyMap (fiberIncl G X e) 2 y)) {V : Type} [CommGroup V]
    [Finite V] (hV : ∀ v : V, v ^ p = 1) (φ : V →* G) : ∃ x : X, ∀ v, φ v • x = x := by
  let : TopologicalSpace V := ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  let φ' : V →ₜ* G := ⟨φ, continuous_of_discreteTopology⟩
  let : MulAction V X := MulAction.compHom X φ
  have : ContinuousSMul V X := ⟨(φ'.continuous.comp continuous_fst).smul continuous_snd⟩
  obtain ⟨e₀⟩ := nonempty_milnorJoin (G := V)
  let c : of (Space V X) ⟶ of (Space G X) := ofHom (change φ' (ContinuousMap.id X) fun _ _ ↦ rfl)
  have hc : fiberIncl V X e₀ ≫ c = fiberIncl G X (MilnorJoin.mapHom φ' e₀) := rfl
  have hy' : IsProjectiveClass n (cohomologyMap (fiberIncl V X e₀) 2 (cohomologyMap c 2 y)) := by
    rw [← cohomologyMap_comp, hc, cohomologyMap_fiberIncl_eq _ e]
    exact hy
  obtain ⟨x, hx⟩ := nonempty_fixedPoints_of_extension hV hy'
  exact ⟨x, hx⟩

/-- **Extension over the integers.** Let `X` be a compact Hausdorff `G`-space with a projective
class `u ∈ H²(X; ℤ)` that is the restriction of a class of `H²(X_G; ℤ)`. Then for every prime `p`
and every homomorphism `φ : V → G` of a finite abelian group with `vᵖ = 1` for all `v ∈ V` there is
a point of `X` that is fixed by `φ(V)`. -/
theorem exists_fixedPoint_of_integral_extension [CompactSpace X] [T2Space X] {e : MilnorJoin G}
    {y : CohomologyGroup ℤ (of (Space G X)) 2}
    (hy : IsProjectiveClass n (cohomologyMap (fiberIncl G X e) 2 y)) {p : ℕ} [Fact p.Prime]
    {V : Type} [CommGroup V] [Finite V] (hV : ∀ v : V, v ^ p = 1) (φ : V →* G) :
    ∃ x : X, ∀ v, φ v • x = x := by
  obtain ⟨y', hy'⟩ := IsReductionAlong.exists_reduction (Int.castRingHom (ZMod p)) y
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  exact exists_fixedPoint_of_extension (e := e) (hy.reduction (N := (p : ℤ))
    (ZMod.ringHom_surjective _) (ZMod.ker_intCastRingHom p)
      (fun r hr ↦ (mul_eq_zero.1 hr).resolve_left (by exact_mod_cast hp))
        (hy'.cohomologyMap (fiberIncl G X e))) hV φ

end TopComb.JoinBorel
