module

public import TopComb.Cohomology.PeriodicExtensions.CyclicInduction

/-!
# High degrees of the Borel cohomology of a pair for finite cyclic groups

Let `G = ℤ/m`, `m ≥ 1`, let `A` be an invariant subset of a `G`-space `X` and let `M` be a module
over a commutative ring `K`, for example an abelian group for `K = ℤ`. The class `t ∈ H²(BG; K)` is
the pullback of the generator of `H²(BS¹; K)` along the inclusion `G ⊂ S¹`. If `Hⁱ(X, A; M) = 0`
for `i > n`, then the product with `t` on `Hʳ_G(X, A; M)` is bijective for `r > n` and surjective
for `r > n - 1`, and the same holds for the passage to the colimit under `t`. See T. tom Dieck,
*Transformation Groups* (de Gruyter 1987), III.(4.7) and III.(4.8), pp. 197–199.

* `TopComb.PeriodicExtensions.cyclicGenerator`: the class `t` of `BG`;
* `TopComb.PeriodicExtensions.cyclicMul`: the product with `t`;
* `TopComb.PeriodicExtensions.cyclic_high_degree`: the product with `t` in high degrees;
* `TopComb.PeriodicExtensions.cyclic_high_degree_localization`: the passage to the colimit.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti
open TopComb.PairLocalization (H R pull rel)
open TopComb.RelativeDouble (pair relCup pairMap)
open TopComb.Volovikov.Periodicity (Cg)

namespace TopComb.PeriodicExtensions

/-- The product with a class of degree two is natural for maps of pairs. -/
theorem rel_relCup {K : Type} [CommRing K] (M : ModuleCat.{0} K) {Z Z' : Type}
    [TopologicalSpace Z] [TopologicalSpace Z'] {B : Set Z} {B' : Set Z'} (f : C(Z, Z'))
    (hf : MapsTo f B B') (e : CohomologyGroup K (TopCat.of Z') 2) (r s : ℕ) (h : 2 + r = s)
    (x : R M (pair B') r) :
    rel M (pairMap f hf) s (relCup M B' e r s h x) =
      relCup M B (cohomologyMap (TopCat.ofHom f) 2 e) r s h (rel M (pairMap f hf) r x) := by
  have he : TopPair.Hom.fst (pairMap f hf) = TopCat.ofHom f := TopPair.ofSubsetMap_fst _ _
  have hn := (TopPair.singularCup_naturality K (pairMap f hf) (λ_ (ModuleCat.of K K)).inv
    (λ_ M).hom _ _ _ h e x).symm
  rw [he] at hn
  exact hn

section Class

variable (m : ℕ) [NeZero m] (K : Type) [CommRing K] (X : Type) [TopologicalSpace X]
  [MulAction (Cg m) X]

/-- **The class** `t ∈ H²(BG; K)`, `G = ℤ/m`: the pullback of the generator of `H²(BS¹; K)` along
the map induced by the inclusion `G ⊂ S¹`. -/
def cyclicGenerator : CohomologyGroup K (TopCat.of (MilnorJoin.Base (Cg m))) 2 :=
  cohomologyMap (TopCat.ofHom (classifyingMap (rotHom m))) 2 (circleChern K)

/-- The class `t ∈ H²(X_G; K)`: the pullback of the class `t` of `BG`. -/
def cyclicClass : CohomologyGroup K (TopCat.of (BorelQuotient (Cg m) X)) 2 :=
  cohomologyMap (TopCat.ofHom (borelBase (Cg m) X)) 2 (cyclicGenerator m K)

/-- The class `t` of the induced circle space restricts to the class `t` of `X_G`. -/
theorem cohomologyMap_inductionMap :
    cohomologyMap (TopCat.ofHom (inductionMap m X)) 2
      (CircleBorel.baseChern K (RotationCircle.Orbit m X)) = cyclicClass m K X := by
  rw [cyclicClass, cyclicGenerator, CircleBorel.baseChern, ← cohomologyMap_comp,
    ← cohomologyMap_comp]
  exact congrArg (fun f ↦ cohomologyMap f 2 (circleChern K))
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

end Class

section Periodicity

variable (m : ℕ) [NeZero m] {K : Type} [CommRing K] (M : ModuleCat.{0} K) {X : Type}
  [TopologicalSpace X] [MulAction (Cg m) X] (A : SubMulAction (Cg m) X)

/-- **The product with** `t`, `Hʳ_G(X, A; M) → Hʳ⁺²_G(X, A; M)`, for `G = ℤ/m` (T. tom Dieck,
*Transformation Groups*, III.(4.3)). -/
abbrev cyclicMul (r : ℕ) : R M (pair (borelPart A)) r →ₗ[K] R M (pair (borelPart A)) (r + 2) :=
  relCup M (borelPart A) (cyclicClass m K X) r (r + 2) (add_comm 2 r)

variable [ContinuousConstSMul (Cg m) X]

/-- The products with the classes `t` correspond under the comparison of `(X, A)` with the induced
circle pair. -/
theorem inductionEquiv_mulT (r : ℕ) (x : R M (pair (borelPart (inducedPart m A))) r) :
    inductionEquiv m A M (r + 2) (CirclePeriodicity.mulT M (inducedPart m A) r x) =
      cyclicMul m M A r (inductionEquiv m A M r x) := by
  refine (rel_relCup M (inductionMap m X) (mapsTo_inductionMap m A)
    (CircleBorel.baseChern K (RotationCircle.Orbit m X)) r (r + 2) (add_comm 2 r) x).trans ?_
  rw [cohomologyMap_inductionMap]
  rfl

variable {n : ℕ} (hX : ∀ i, n < i → Subsingleton (R M (pair (A : Set X)) i))

include hX

/-- **High degrees** (T. tom Dieck, *Transformation Groups*, III.(4.7), for `G = ℤ/m`, pairs and
all coefficients). If `Hⁱ(X, A; M) = 0` for `i > n`, then the product with `t` on
`Hʳ_G(X, A; M)` is bijective for `r > n` and surjective for `r > n - 1`. -/
theorem cyclic_high_degree (r : ℕ) :
    (n < r → Function.Bijective (cyclicMul m M A r)) ∧
      (n < r + 1 → Function.Surjective (cyclicMul m M A r)) := by
  have hY (i : ℕ) (hi : n + 1 < i) :
      Subsingleton (R M (pair (inducedPart m A : Set (RotationCircle.Orbit m X))) i) :=
    RotationCircle.vanishing_orbit_pair M X m A n hX i hi
  have h := CirclePeriodicity.high_degree M (inducedPart m A) hY r
  have he : cyclicMul m M A r ∘ inductionEquiv m A M r =
      inductionEquiv m A M (r + 2) ∘ CirclePeriodicity.mulT M (inducedPart m A) r :=
    funext fun x ↦ (inductionEquiv_mulT m M A r x).symm
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · refine ((inductionEquiv m A M r).bijective.of_comp_iff _).1 ?_
    rw [he]
    exact (inductionEquiv m A M (r + 2)).bijective.comp (h.1 (by omega))
  · refine ((inductionEquiv m A M r).surjective.of_comp_iff _).1 ?_
    rw [he]
    exact (inductionEquiv m A M (r + 2)).surjective.comp (h.2 (by omega))

omit hX [ContinuousConstSMul (Cg m) X] in
/-- **The localization in degree `r`**: the colimit of `Hʳ_G(X, A; M) → Hʳ⁺²_G(X, A; M) → ⋯` under
the product with `t`, `G = ℤ/m`. -/
abbrev CyclicLocalized (r : ℕ) : Type :=
  SequentialColimit.Colimit (fun i ↦ R M (pair (borelPart A)) (r + 2 * i))
    fun i ↦ cyclicMul m M A (r + 2 * i)

omit hX [ContinuousConstSMul (Cg m) X] in
/-- The canonical map of `Hʳ_G(X, A; M)` to the degree `r` part of the localization. -/
abbrev toCyclicLocalized (r : ℕ) : R M (pair (borelPart A)) r →ₗ[K] CyclicLocalized m M A r :=
  SequentialColimit.ofZero (fun i ↦ R M (pair (borelPart A)) (r + 2 * i))
    fun i ↦ cyclicMul m M A (r + 2 * i)

/-- **High degrees of the localization** (T. tom Dieck, *Transformation Groups*, III.(4.8), for
`G = ℤ/m`, pairs and all coefficients). If `Hⁱ(X, A; M) = 0` for `i > n`, then the canonical map
`Hʳ_G(X, A; M) → (S⁻¹H_G^*(X, A; M))ʳ` is bijective for `r > n` and surjective for
`r > n - 1`. -/
theorem cyclic_high_degree_localization (r : ℕ) :
    (n < r → Function.Bijective (toCyclicLocalized m M A r)) ∧
      (n < r + 1 → Function.Surjective (toCyclicLocalized m M A r)) := by
  have hs : n < r + 1 → Function.Surjective (toCyclicLocalized m M A r) := fun hr ↦
    SequentialColimit.surjective_ofZero _ _ fun i ↦ (cyclic_high_degree m M A hX _).2 (by omega)
  exact ⟨fun hr ↦ ⟨SequentialColimit.injective_ofZero _ _ fun i ↦
    ((cyclic_high_degree m M A hX _).1 (by omega)).1, hs (by omega)⟩, hs⟩

end Periodicity

end TopComb.PeriodicExtensions
