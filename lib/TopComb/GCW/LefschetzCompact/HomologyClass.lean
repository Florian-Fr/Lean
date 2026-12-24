module

public import TopComb.GCW.LefschetzCompact.TranslationLefschetz
public import TopComb.GCW.LefschetzCompact.ContinuousClass
public import TopComb.EquivariantRetracts.Products
public import TopComb.EulerCharacteristic.Additivity
public import TauCeti.Topology.Algebra.Group.Connected

@[expose] public section

/-!
# The equivariant Euler characteristic for compact Lie groups

Let the compact Lie group `G` act on a compact `G`-ENR `X`, let `G₀` be the identity component of
`G` and `k` a field of characteristic zero.

* `translationRep k X n`: the representation of `G` on `Hₙ(X; k)`; `G₀` acts trivially
  (`translationRep_eq_one`), and `componentRep k X n` is the resulting representation of the finite
  group `G/G₀`;
* `componentEulerClass k G X = ∑ (-1)ⁱ [Hᵢ(X; k)] ∈ R(G/G₀; k)`, with the character
  `gG₀ ↦ χ(X^g)` (`IsGENR.character_componentEulerClass`);
* `homologyEulerClass k G X = ∑ (-1)ⁱ [Hᵢ(X; k)] ∈ R(G)`, in the ring of continuous representations
  over a topological field `k`; it is the inflation of `componentEulerClass k G X`
  (`IsGENR.homologyEulerClass_eq_inflation`);
* these classes depend only on the Euler characteristics `χ(X^H)` for the closed subgroups `H` of
  `G` (`IsGENR.componentEulerClass_congr`), they take disjoint unions to sums, products to products
  and the point to `1`. Hence they induce homomorphisms on the ring `A(G)` of compact `G`-ENRs (or
  finite `G`-complexes) modulo the relation `χ(X^H) = χ(Y^H)` for all closed `H`.

See T. tom Dieck, *Transformation Groups*, IV (2.7), p. 242.
-/

noncomputable section

open Set Topology MulAction TauCeti TopComb.Cech

universe v

namespace TopComb

section Representation

variable (k : Type) [Field k] {G : Type v} [Group G] [TopologicalSpace G] (X : Type)
  [TopologicalSpace X] [MulAction G X]

/-- **The representation of `G` on `Hₙ(X; k)`** by the maps induced by the left translations. -/
def translationRep [ContinuousConstSMul G X] (n : ℕ) :
    Representation k G (((singularChains k).obj (TopCat.of X)).homology n) where
  toFun g := (smulMap g : C(X, X)).singularHomologyMap k n
  map_one' := LinearMap.ext fun x => by
    rw [show (smulMap (1 : G) : C(X, X)) = ContinuousMap.id X from
      ContinuousMap.ext fun x => one_smul G x]
    exact ContinuousMap.singularHomologyMap_id x
  map_mul' g h := LinearMap.ext fun x => by
    rw [show (smulMap (g * h) : C(X, X)) = (smulMap g).comp (smulMap h) from
      ContinuousMap.ext fun x => mul_smul g h x]
    exact ContinuousMap.singularHomologyMap_comp _ _ x

variable [IsTopologicalGroup G] [LocallyPathConnectedSpace G] [ContinuousSMul G X]

/-- **The identity component acts trivially on homology.** -/
theorem translationRep_eq_one (n : ℕ) {s : G} (hs : s ∈ connectedComponent (1 : G)) :
    translationRep k X n s = 1 := by
  refine LinearMap.ext fun x => ?_
  change (smulMap s : C(X, X)).singularHomologyMap k n x = x
  rw [ContinuousMap.singularHomologyMap_eq_of_homotopic k n (smulMap_homotopic_id hs)]
  exact ContinuousMap.singularHomologyMap_id x

/-- **The representation of the component group `G/G₀` on `Hₙ(X; k)`.** -/
def componentRep (n : ℕ) : Representation k (G ⧸ Subgroup.connectedComponentOfOne G)
    (((singularChains k).obj (TopCat.of X)).homology n) :=
  QuotientGroup.lift _ (translationRep k X n) fun _ hs => translationRep_eq_one k X n hs

/-- The representation of `G` on `Hₙ(X; k)` is the one of `G/G₀`, composed with `G → G/G₀`. -/
theorem componentRep_comp_mk (n : ℕ) :
    (componentRep k X n).comp (QuotientGroup.mk' (Subgroup.connectedComponentOfOne G)) =
      translationRep k X n :=
  MonoidHom.ext fun _ => rfl

variable (G)

/-- **The equivariant Euler characteristic in `R(G/G₀; k)`**: `∑ (-1)ⁱ [Hᵢ(X; k)]`. -/
def componentEulerClass : repRing k (G ⧸ Subgroup.connectedComponentOfOne G) :=
  repEulerClass fun n => componentRep k X n

omit [IsTopologicalGroup G] [LocallyPathConnectedSpace G] in
/-- **The equivariant Euler characteristic** `χ_G(X) = ∑ (-1)ⁱ [Hᵢ(X; k)]` in the ring `R(G)` of
continuous finite-dimensional representations of `G` over the topological field `k`. -/
def homologyEulerClass [TopologicalSpace k] [IsTopologicalRing k] : contRepRing k G :=
  contRepEulerClass fun n => translationRep (G := G) k X n

end Representation

section Euler

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- `χ(X ⊔ Y) = χ(X) + χ(Y)` for spaces of finite type. -/
theorem eulerChar_sumSpace (hX : CohomologyFG X ∅ intCoeff.{0}) (hY : CohomologyFG Y ∅ intCoeff.{0})
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] :
    eulerChar (X ⊕ Y) ∅ = eulerChar X ∅ + eulerChar Y ∅ := by
  let e₁ : X ≃ₜ range (Sum.inl : X → X ⊕ Y) := IsEmbedding.inl.toHomeomorph
  let e₂ : Y ≃ₜ range (Sum.inr : Y → X ⊕ Y) := IsEmbedding.inr.toHomeomorph
  rw [eulerChar_of_disjoint_union isClosed_range_inl isClosed_range_inr
    isCompl_range_inl_range_inr.disjoint isCompl_range_inl_range_inr.sup_eq_top
    ((cohomologyFG_iff_of_homeomorph e₁ rfl).1 hX) ((cohomologyFG_iff_of_homeomorph e₂ rfl).1 hY),
    eulerChar_eq_of_homeomorph e₁ (A := ∅) (B := ∅) rfl,
    eulerChar_eq_of_homeomorph e₂ (A := ∅) (B := ∅) rfl]

end Euler

section Main

variable (k : Type) [Field k] [CharZero k] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyPathConnectedSpace G] [CompactSpace G]
  {X Y : Type} [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [CompactSpace Y] [MulAction G Y] [ContinuousSMul G Y]

omit [CompactSpace G] in
/-- The identity component of a locally path connected group is open. -/
theorem isOpen_connectedComponentOfOne :
    IsOpen (Subgroup.connectedComponentOfOne G : Set G) :=
  isOpen_connectedComponent

/-- The component group of a compact locally path connected group is finite. -/
theorem finite_quotient_connectedComponentOfOne :
    Finite (G ⧸ Subgroup.connectedComponentOfOne G) :=
  Subgroup.quotient_finite_of_isOpen _ isOpen_connectedComponentOfOne

/-- **The character of the equivariant Euler characteristic**: at the class of `g ∈ G` in `G/G₀` it
is the Lefschetz number `L(l_g)`. -/
theorem IsGENR.character_componentEulerClass_eq_lefschetzNumber (h : IsGENR G X) (g : G) :
    repRingCharacter k _ (componentEulerClass k G X) (g : G ⧸ Subgroup.connectedComponentOfOne G) =
      (smulMap g : C(X, X)).lefschetzNumber k := by
  have := finite_quotient_connectedComponentOfOne (G := G)
  rw [componentEulerClass, character_repEulerClass _ (h.isENR.gradedFG_singularHomology k),
    ContinuousMap.lefschetzNumber_def]
  rfl

/-- **The character of the equivariant Euler characteristic**: at the class of `g ∈ G` in `G/G₀` it
is `χ(X^g)`. -/
theorem IsGENR.character_componentEulerClass (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) (g : G) :
    repRingCharacter k _ (componentEulerClass k G X) (g : G ⧸ Subgroup.connectedComponentOfOne G) =
      (eulerChar (fixedBy X g) ∅ : k) := by
  rw [h.character_componentEulerClass_eq_lefschetzNumber k, h.lefschetzNumber_smul_compactLie k hG]

/-- The class in `R(G/G₀; k)` is determined by the Euler characteristics `χ(X^g)`, `g ∈ G`. -/
theorem IsGENR.componentEulerClass_eq_iff (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) (x : repRing k (G ⧸ Subgroup.connectedComponentOfOne G)) :
    componentEulerClass k G X = x ↔
      ∀ g : G, repRingCharacter k _ x (g : G ⧸ Subgroup.connectedComponentOfOne G) =
        (eulerChar (fixedBy X g) ∅ : k) := by
  have := finite_quotient_connectedComponentOfOne (G := G)
  refine ⟨?_, fun hx => repRingCharacter_injective (funext fun q => ?_)⟩
  · rintro rfl g
    exact h.character_componentEulerClass k hG g
  · induction q using QuotientGroup.induction_on with | H g => ?_
    rw [hx, h.character_componentEulerClass k hG]

/-- **The class in `R(G/G₀; k)` depends only on the Euler characteristics `χ(X^H)`**: if
`χ(X^H) = χ(Y^H)` for all closed subgroups `H` of `G`, then `X` and `Y` have the same equivariant
Euler characteristic. -/
theorem IsGENR.componentEulerClass_congr (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsGENR G X) (hY : IsGENR G Y)
    (h : ∀ H : Subgroup G, IsClosed (H : Set G) →
      eulerChar (fixedSubMulAction H X) ∅ = eulerChar (fixedSubMulAction H Y) ∅) :
    componentEulerClass k G X = componentEulerClass k G Y := by
  have := hX.isENR.metrizableSpace
  have := hY.isENR.metrizableSpace
  refine (hX.componentEulerClass_eq_iff k hG _).2 fun g => ?_
  rw [hY.character_componentEulerClass k hG, ← eulerChar_fixedSubMulAction_closure (X := X),
    ← eulerChar_fixedSubMulAction_closure (X := Y), h _ (Subgroup.isClosed_topologicalClosure _)]

/-- The equivariant Euler characteristic of a disjoint union is the sum. -/
theorem IsGENR.componentEulerClass_sum (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsGENR G X) (hY : IsGENR G Y) [ContinuousSMul G (X ⊕ Y)] :
    componentEulerClass k G (X ⊕ Y) = componentEulerClass k G X + componentEulerClass k G Y := by
  have := hX.isENR.metrizableSpace
  have := hY.isENR.metrizableSpace
  refine ((hX.sum hG hY).componentEulerClass_eq_iff k hG _).2 fun g => ?_
  rw [map_add, Pi.add_apply, hX.character_componentEulerClass k hG,
    hY.character_componentEulerClass k hG, ← Int.cast_add]
  congr 1
  simp only [← eulerChar_fixedSubMulAction_closure]
  have hc : ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [MulAction G Z]
      [ContinuousSMul G Z], CompactSpace
        (fixedSubMulAction (Subgroup.zpowers g).topologicalClosure Z) := by
    intro Z _ _ _ _ _
    refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
    have : (fixedSubMulAction (Subgroup.zpowers g).topologicalClosure Z : Set Z) =
        ⋂ s ∈ (Subgroup.zpowers g).topologicalClosure, {z | s • z = z} := by
      ext z
      simp only [mem_iInter]
      rfl
    rw [this]
    exact isClosed_biInter fun s _ => isClosed_eq (continuous_const_smul s) continuous_id
  have := hc (Z := X)
  have := hc (Z := Y)
  rw [← eulerChar_sumSpace (hX.fixedPoints _).isENR.cohomologyFG
    (hY.fixedPoints _).isENR.cohomologyFG]
  exact eulerChar_eq_of_homeomorph
    (fixedSubMulActionSumHomeomorph X Y (Subgroup.zpowers g).topologicalClosure) rfl

/-- The equivariant Euler characteristic of a product is the product. -/
theorem IsGENR.componentEulerClass_prod (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsGENR G X) (hY : IsGENR G Y) :
    componentEulerClass k G (X × Y) = componentEulerClass k G X * componentEulerClass k G Y := by
  have := hX.isENR.metrizableSpace
  have := hY.isENR.metrizableSpace
  refine ((hX.prod hG hY).componentEulerClass_eq_iff k hG _).2 fun g => ?_
  rw [map_mul, Pi.mul_apply, hX.character_componentEulerClass k hG,
    hY.character_componentEulerClass k hG, ← Int.cast_mul]
  congr 1
  have hcl : ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [MulAction G Z]
      [ContinuousSMul G Z], CompactSpace (fixedBy Z g) := fun {Z} _ _ _ _ _ =>
    isCompact_iff_compactSpace.1
      (isClosed_eq (continuous_const_smul g) continuous_id : IsClosed (fixedBy Z g)).isCompact
  have hE : ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [MulAction G Z]
      [ContinuousSMul G Z], IsGENR G Z → IsENR (fixedBy Z g) := fun {Z} _ _ _ _ _ hZ => by
    refine (hZ.fixedPoints (Subgroup.zpowers g)).isENR.of_homeomorph (Homeomorph.setCongr ?_)
    ext z
    exact ⟨fun hz => hz g (Subgroup.mem_zpowers g), fun hz s hs =>
      smul_eq_of_mem_closure_zpowers (Subgroup.le_topologicalClosure _ hs) hz⟩
  have := hcl (Z := X)
  have := hcl (Z := Y)
  rw [← (hE hX).eulerChar_prod (hE hY)]
  let e : fixedBy X g × fixedBy Y g ≃ₜ fixedBy (X × Y) g :=
    { toFun := fun p => ⟨(p.1, p.2), Prod.ext p.1.2 p.2.2⟩
      invFun := fun p => (⟨p.1.1, congrArg Prod.fst p.2⟩, ⟨p.1.2, congrArg Prod.snd p.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact eulerChar_eq_of_homeomorph e rfl

/-- **`χ_G(X) ∈ R(G)` is the inflation of the class in `R(G/G₀; k)`**, since the identity component
acts trivially on homology. -/
theorem IsGENR.homologyEulerClass_eq_inflation [TopologicalSpace k] [IsTopologicalRing k]
    (h : IsGENR G X) :
    homologyEulerClass k G X =
      inflation (Subgroup.connectedComponentOfOne G) isOpen_connectedComponentOfOne
        (componentEulerClass k G X) := by
  have := finite_quotient_connectedComponentOfOne (G := G)
  have hfg := h.isENR.gradedFG_singularHomology k
  rw [componentEulerClass, inflation_repEulerClass _ _ (fun n => componentRep k X n) hfg,
    homologyEulerClass]
  exact congrArg contRepEulerClass (funext fun n => (componentRep_comp_mk k X n).symm)

/-- **The character of `χ_G(X) ∈ R(G)`** at `g` is `L(l_g) = χ(X^g)`. -/
theorem IsGENR.character_homologyEulerClass [TopologicalSpace k] [IsTopologicalRing k]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : IsGENR G X) (g : G) :
    repRingCharacter k G (contRepRingToRepRing k G (homologyEulerClass k G X)) g =
      (eulerChar (fixedBy X g) ∅ : k) := by
  rw [h.homologyEulerClass_eq_inflation k, contRepRingToRepRing_inflation,
    repRingCharacter_repRingRes_apply]
  exact h.character_componentEulerClass k hG g

/-- The equivariant Euler characteristic of a point is `1`. -/
theorem IsGENR.componentEulerClass_of_unique [Unique X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : IsGENR G X) :
    componentEulerClass k G X = 1 := by
  have := h.isENR.metrizableSpace
  refine (h.componentEulerClass_eq_iff k hG _).2 fun g => ?_
  have hfix : ∀ x : X, x ∈ fixedBy X g := fun _ => Subsingleton.elim _ _
  let e : fixedBy X g ≃ₜ X := (Homeomorph.setCongr (eq_univ_of_forall hfix)).trans
    (Homeomorph.Set.univ X)
  rw [eulerChar_eq_of_homeomorph e (B := ∅) preimage_empty,
    eulerChar_of_contractibleSpace, map_one, Pi.one_apply, Int.cast_one]

section Continuous

variable [TopologicalSpace k] [IsTopologicalRing k]

/-- **`χ_G(X) ∈ R(G)` depends only on the Euler characteristics `χ(X^H)`** for the closed subgroups
`H` of `G`. -/
theorem IsGENR.homologyEulerClass_congr (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsGENR G X) (hY : IsGENR G Y)
    (h : ∀ H : Subgroup G, IsClosed (H : Set G) →
      eulerChar (fixedSubMulAction H X) ∅ = eulerChar (fixedSubMulAction H Y) ∅) :
    homologyEulerClass k G X = homologyEulerClass k G Y := by
  rw [hX.homologyEulerClass_eq_inflation k, hY.homologyEulerClass_eq_inflation k,
    hX.componentEulerClass_congr k hG hY h]

/-- `χ_G(X ⊔ Y) = χ_G(X) + χ_G(Y)` in `R(G)`. -/
theorem IsGENR.homologyEulerClass_sum (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsGENR G X) (hY : IsGENR G Y) [ContinuousSMul G (X ⊕ Y)] :
    homologyEulerClass k G (X ⊕ Y) = homologyEulerClass k G X + homologyEulerClass k G Y := by
  rw [(hX.sum hG hY).homologyEulerClass_eq_inflation k, hX.homologyEulerClass_eq_inflation k,
    hY.homologyEulerClass_eq_inflation k, hX.componentEulerClass_sum k hG hY, map_add]

/-- `χ_G(X × Y) = χ_G(X) χ_G(Y)` in `R(G)`. -/
theorem IsGENR.homologyEulerClass_prod (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsGENR G X) (hY : IsGENR G Y) :
    homologyEulerClass k G (X × Y) = homologyEulerClass k G X * homologyEulerClass k G Y := by
  rw [(hX.prod hG hY).homologyEulerClass_eq_inflation k, hX.homologyEulerClass_eq_inflation k,
    hY.homologyEulerClass_eq_inflation k, hX.componentEulerClass_prod k hG hY, map_mul]

/-- `χ_G` of a point is `1` in `R(G)`. -/
theorem IsGENR.homologyEulerClass_of_unique [Unique X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : IsGENR G X) :
    homologyEulerClass k G X = 1 := by
  rw [h.homologyEulerClass_eq_inflation k, h.componentEulerClass_of_unique k hG, map_one]

end Continuous

end Main

end TopComb
