module

public import TopComb.TransformationGroups.SecondClassificationSections
public import TopComb.TransformationGroups.SpaceOverPartsCylinder

/-!
# Self-equivalences of `G`-spaces over `X`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.7
(pp. 261–263). This file sets up the two sides of Theorem V.7.1.

* `TopComb.SpaceOver.SelfEquivalence s`: the self-equivalences of a `G`-space `W` over `X`
  (equivariant homeomorphisms commuting with the projection), and
  `TopComb.SpaceOver.SelfEquivalenceClasses s`, the set `π₀Homeo_X^G(W)` of their classes modulo
  homotopy through self-equivalences over `X`. For a compact group `G` and Hausdorff `W` these are
  the equivariant homotopy classes over `X` (`TopComb.SpaceOver.isSelfEquivalence_iff`), as in the
  remark after Theorem V.7.1.
* `TopComb.ReductionAut pY f`: for a principal `T`-bundle `pY : Y → X'` and a map `f : Q → Y`,
  the automorphisms `φ` of `Y` over `X'` with `φ(f(Q)) ⊆ f(Q)`, and
  `TopComb.ReductionAutClasses pY f`, their classes modulo homotopy through such automorphisms.
  For the principal `N`-bundle `P → X₁` of the regular bundle and an `S`-reduction `f` of `P|B₁`
  these are the sections of `Map^G(ρ, ρ)` with values in `S-Map^G(ξ, ξ)` over `B₁`, and the set
  `π₀Γ(Map^G(ρ, ρ); S-Map^G(ξ, ξ))` of the book.
* `TopComb.reductionAutFun`: such an automorphism restricts to the `S`-automorphism `k` of `Q`
  with `f ∘ k = φ ∘ f`.
* `TopComb.secondClassSelfEquiv`: the self-equivalence of `Y(ρ, (Q, f))` over `X` induced by such
  an automorphism: `[a, p] ↦ [a, φ p]` on `G/H ×_N P` and `[y, q] ↦ [y, k q]` on `G/K ×_S Q`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti

open scoped TopComb.SecondClassification

namespace TopComb

/-! ### Self-equivalences over `X` -/

namespace SpaceOver

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] {τ : X → OrbitType G}
  {W : Type*} [TopologicalSpace W] [MulAction G W]

/-- **A self-equivalence over `X`**: a map `W → W` that is an equivariant homeomorphism commuting
with the projection to `X`. -/
def IsSelfEquivalence (s : SpaceOver τ W) (f : C(W, W)) : Prop :=
  (∃ θ : EquivariantHomeomorph G W W, ⇑θ = ⇑f) ∧ ∀ w, s.proj (f w) = s.proj w

/-- **The self-equivalences of `W` over `X`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 262: `Homeo_X^G(W)`). -/
abbrev SelfEquivalence (s : SpaceOver τ W) : Type _ :=
  {f : C(W, W) // s.IsSelfEquivalence f}

/-- Homotopy through self-equivalences over `X`. -/
def selfEquivalenceSetoid (s : SpaceOver τ W) : Setoid (SelfEquivalence s) where
  r f g := ContinuousMap.HomotopicWith f.1 g.1 s.IsSelfEquivalence
  iseqv := ⟨fun f => ContinuousMap.HomotopicWith.refl f.1 f.2, fun h => h.symm,
    fun h h' => h.trans h'⟩

/-- **`π₀Homeo_X^G(W)`** (Bredon, *Introduction to Compact Transformation Groups*, p. 262): the
self-equivalences of `W` over `X` modulo homotopy through self-equivalences over `X`. -/
abbrev SelfEquivalenceClasses (s : SpaceOver τ W) : Type _ :=
  Quotient (selfEquivalenceSetoid s)

/-- **Self-equivalences are the equivariant maps over `X`** for a compact group `G` and Hausdorff
`W`: an equivariant map commuting with the projection is a homeomorphism. Hence homotopy through
self-equivalences over `X` is equivariant homotopy over `X` (Bredon, *Introduction to Compact
Transformation Groups*, p. 262). -/
theorem isSelfEquivalence_iff [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [ContinuousSMul G W] [T2Space W] (s : SpaceOver τ W) (f : C(W, W)) :
    s.IsSelfEquivalence f ↔ (∀ (g : G) w, f (g • w) = g • f w) ∧ ∀ w, s.proj (f w) = s.proj w := by
  refine ⟨fun ⟨⟨θ, hθ⟩, hp⟩ => ⟨fun g w => ?_, hp⟩, fun ⟨hG, hp⟩ => ⟨?_, hp⟩⟩
  · rw [← hθ, θ.map_smul]
  · exact exists_equivariantHomeomorph_of_map s s ⟨f, hG⟩ hp

end SpaceOver

/-! ### Automorphisms preserving a reduction -/

section ReductionAut

variable {T : Type*} [Group T] [TopologicalSpace T] {Y X' Q : Type*} [TopologicalSpace Y]
  [MulAction T Y] (pY : Y → X') (f : Q → Y)

/-- A map `Y → Y` is an automorphism of the principal bundle `pY` (over `X'`) carrying `f(Q)` into
itself. -/
def IsReductionAut (g : C(Y, Y)) : Prop :=
  (∃ φ : bundleAutGroup T pY, ⇑(φ : Y ≃ₜ Y) = ⇑g) ∧ ∀ q, ∃ q', g (f q) = f q'

/-- **The automorphisms of `Y` over `X'` carrying `f(Q)` into itself.** For the principal
`N`-bundle `P → X₁` of a regular bundle `ρ` and an `S`-reduction `f : Q → P|B₁`, these are the
sections of `Map^G(ρ, ρ)` taking values in `S-Map^G(ξ, ξ)` over `B₁` (Bredon, *Introduction to
Compact Transformation Groups*, p. 262). -/
abbrev ReductionAut : Type _ :=
  {g : C(Y, Y) // IsReductionAut (T := T) pY f g}

/-- Homotopy through automorphisms carrying `f(Q)` into itself. -/
def reductionAutSetoid : Setoid (ReductionAut (T := T) pY f) where
  r g g' := ContinuousMap.HomotopicWith g.1 g'.1 (IsReductionAut (T := T) pY f)
  iseqv := ⟨fun g => ContinuousMap.HomotopicWith.refl g.1 g.2, fun h => h.symm,
    fun h h' => h.trans h'⟩

/-- **`π₀Γ(Map^G(ρ, ρ); S-Map^G(ξ, ξ))`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 262): the automorphisms of `Y` carrying `f(Q)` into itself modulo homotopy through
such automorphisms. -/
abbrev ReductionAutClasses : Type _ :=
  Quotient (reductionAutSetoid (T := T) pY f)

variable {pY f}

omit [TopologicalSpace T] in
theorem IsReductionAut.smul {g : C(Y, Y)} (hg : IsReductionAut (T := T) pY f g) (t : T) (y : Y) :
    g (t • y) = t • g y := by
  obtain ⟨⟨φ, hφ⟩, -⟩ := hg
  rw [← hφ]
  exact bundleAutGroup_smul t y

omit [TopologicalSpace T] in
theorem IsReductionAut.proj {g : C(Y, Y)} (hg : IsReductionAut (T := T) pY f g) (y : Y) :
    pY (g y) = pY y := by
  obtain ⟨⟨φ, hφ⟩, -⟩ := hg
  rw [← hφ]
  exact bundleAutGroup_proj y

end ReductionAut

/-! ### The induced automorphism of `Q` -/

section Restriction

variable {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] {S : Subgroup N}
  {P Q B C : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace B]
  [TopologicalSpace C] [MulAction N P] [MulAction S Q] {pP : P → C} {pQ : Q → B}
  (hP : HasEquivariantCharts N pP) {j : B → C} {f : Q → P}
  (hQ : HasEquivariantCharts S pQ) (hfc : Continuous f)
  (hfp : ∀ q, pP (f q) = j (pQ q)) (hfs : ∀ (s : S) q, f (s • q) = (s : N) • f q)
  (hj : Injective j)

omit [IsTopologicalGroup N] in
include hP hQ hfp hfs hj in
/-- A reduction is injective. -/
theorem injective_of_reduction : Injective f := fun q₁ q₂ h => by
  obtain ⟨s, rfl⟩ := hQ.exists_smul_eq (x := q₁) (y := q₂) (hj (by rw [← hfp, ← hfp, h]))
  rw [hfs] at h
  rw [show s = 1 from Subtype.ext (hP.eq_one_of_smul_eq h.symm), one_smul]

variable {g : C(P, P)} (hgs : ∀ (n : N) p, g (n • p) = n • g p) (hgp : ∀ p, pP (g p) = pP p)
  (hgf : ∀ q, ∃ q', g (f q) = f q')

omit [IsTopologicalGroup N] [TopologicalSpace Q] in
include hP hgp in
variable (f) in
theorem mem_translationDomain_reductionAut (q : Q) :
    (f q, g (f q)) ∈ translationDomain N P :=
  hP.exists_smul_eq (hgp (f q)).symm

variable (f) in
/-- The element `n(q) ∈ N` with `g(f q) = n(q) f(q)`. -/
def reductionAutElt (q : Q) : N :=
  translationFunction (⟨_, mem_translationDomain_reductionAut hP f hgp q⟩ : translationDomain N P)

omit [IsTopologicalGroup N] [TopologicalSpace Q] in
theorem reductionAutElt_smul (q : Q) : reductionAutElt hP f hgp q • f q = g (f q) :=
  translationFunction_smul _

include hfc in
theorem continuous_reductionAutElt : Continuous (reductionAutElt hP f hgp) :=
  hP.continuous_translationFunction.comp ((hfc.prodMk (g.continuous.comp hfc)).subtype_mk _)

omit [IsTopologicalGroup N] in
include hQ hfp hfs hj hgf in
theorem reductionAutElt_mem (q : Q) : reductionAutElt hP f hgp q ∈ S := by
  obtain ⟨q', hq'⟩ := hgf q
  have hpq : pQ q = pQ q' := hj (by rw [← hfp, ← hfp, ← hq', hgp])
  obtain ⟨s, rfl⟩ := hQ.exists_smul_eq hpq
  have : reductionAutElt hP f hgp q = (s : N) :=
    translationFunction_eq (fun _ _ => hP.eq_one_of_smul_eq) (by
      change (s : N) • f q = g (f q)
      rw [hq', hfs])
  rw [this]
  exact s.2

/-- **The `S`-automorphism `k` of `Q` with `f ∘ k = g ∘ f`** induced by an automorphism `g` of `P`
carrying `f(Q)` into itself: `k(q) = n(q) q` where `g(f q) = n(q) f(q)`. -/
def reductionAutFun : C(Q, Q) where
  toFun q := (⟨reductionAutElt hP f hgp q, reductionAutElt_mem hP hQ hfp hfs hj hgp hgf q⟩ : S) • q
  continuous_toFun := by
    have := hQ.continuousSMul
    exact ((continuous_reductionAutElt hP hfc hgp).subtype_mk _).smul continuous_id

theorem apply_reductionAutFun (q : Q) :
    f (reductionAutFun hP hQ hfc hfp hfs hj hgp hgf q) = g (f q) := by
  change f ((⟨_, _⟩ : S) • q) = _
  rw [hfs]
  exact reductionAutElt_smul hP hgp q

theorem proj_reductionAutFun (q : Q) :
    pQ (reductionAutFun hP hQ hfc hfp hfs hj hgp hgf q) = pQ q :=
  hQ.proj_smul _ q

include hgs in
theorem reductionAutFun_smul (s : S) (q : Q) :
    reductionAutFun hP hQ hfc hfp hfs hj hgp hgf (s • q) =
      s • reductionAutFun hP hQ hfc hfp hfs hj hgp hgf q := by
  refine injective_of_reduction hP hQ hfp hfs hj ?_
  rw [apply_reductionAutFun hP hQ hfc hfp hfs hj hgp hgf, hfs, hfs,
    apply_reductionAutFun hP hQ hfc hfp hfs hj hgp hgf, hgs]

end Restriction

/-! ### The self-equivalence of `Y(ρ, (Q, f))` induced by an automorphism -/

section Second

attribute [local instance] balancedProductSMulLeft

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {τ : X → OrbitType G}
  {P : Type*} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
  {Q : Type*} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B}
  {f : Q → regularTop c hP}
  (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
  (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)

variable (f) in
/-- **The automorphisms of `P` over `X₁` carrying the reduction `f(Q) ⊆ P|B₁` into itself**: the
sections of `Map^G(ρ, ρ)` with values in `S-Map^G(ξ, ξ)` over `B₁` (Bredon, *Introduction to
Compact Transformation Groups*, p. 262). -/
abbrev SecondClassAut : Type _ :=
  ReductionAut (T := NormalizerQuotient H) pP fun q => (f q : P)

omit [IsTopologicalGroup G] in
include hf in
theorem pP_reduction (q : Q) : pP (f q : P) = c.top (pQ q) :=
  Subtype.ext (by rw [coe_pP_regularTop, hf.proj_apply, c.coe_top_apply])

omit [IsTopologicalGroup G] in
include hf in
theorem continuous_coe_reduction : Continuous fun q => (f q : P) :=
  continuous_subtype_val.comp hf.continuous

omit [IsTopologicalGroup G] in
include hf in
theorem coe_reduction_smul (s : normalizerInfQuotient hHK) (q : Q) :
    (f (s • q) : P) = (s : NormalizerQuotient H) • (f q : P) :=
  congrArg Subtype.val (hf.map_smul s q)

/-- **The `S`-automorphism `k` of `Q` with `f ∘ k = φ ∘ f`** induced by an automorphism `φ` of `P`
carrying `f(Q)` into itself. -/
def secondClassAutQ (φ : SecondClassAut c hP f) : C(Q, Q) :=
  reductionAutFun hP hf.hasEquivariantCharts (continuous_coe_reduction hHK c hP hf)
    (pP_reduction hHK c hP hf) (coe_reduction_smul hHK c hP hf) c.isEmbedding_top.injective
    φ.2.proj φ.2.2

theorem apply_secondClassAutQ (φ : SecondClassAut c hP f) (q : Q) :
    (f (secondClassAutQ hHK c hP hf φ q) : P) = φ.1 (f q : P) :=
  apply_reductionAutFun hP hf.hasEquivariantCharts (continuous_coe_reduction hHK c hP hf)
    (pP_reduction hHK c hP hf) (coe_reduction_smul hHK c hP hf) c.isEmbedding_top.injective
    φ.2.proj φ.2.2 q

theorem secondClassAutQ_smul (φ : SecondClassAut c hP f) (s : normalizerInfQuotient hHK)
    (q : Q) : secondClassAutQ hHK c hP hf φ (s • q) = s • secondClassAutQ hHK c hP hf φ q :=
  reductionAutFun_smul hP hf.hasEquivariantCharts (continuous_coe_reduction hHK c hP hf)
    (pP_reduction hHK c hP hf) (coe_reduction_smul hHK c hP hf) c.isEmbedding_top.injective
    φ.2.smul φ.2.proj φ.2.2 s q

theorem proj_secondClassAutQ (φ : SecondClassAut c hP f) (q : Q) :
    pQ (secondClassAutQ hHK c hP hf φ q) = pQ q :=
  hf.hasEquivariantCharts.proj_smul _ q

/-- The map `[a, p] ↦ [a, g p]` of `G/H ×_N P` of an `N`-equivariant map `g : P → P`. -/
def regularPartAutMap (g : C(P, P)) (hg : ∀ (n : NormalizerQuotient H) p, g (n • p) = n • g p) :
    EquivariantMap G (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P)
      (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) where
  toFun := balancedProductMap id (fun _ _ => rfl) g hg
  continuous_toFun := continuous_balancedProductMap _ _ continuous_id g.continuous
  map_smul' g z := by
    induction z using Quotient.inductionOn with
    | h z => rfl

omit [IsTopologicalGroup G] in
theorem regularPartAutMap_mk (g : C(P, P))
    (hg : ∀ (n : NormalizerQuotient H) p, g (n • p) = n • g p) (a : G ⧸ H) (p : P) :
    regularPartAutMap g hg (BalancedProduct.mk _ a p) = BalancedProduct.mk _ a (g p) :=
  rfl

theorem regularSpaceOver_proj_regularPartAutMap (hτH' : ∀ x : c.regular, τ x = OrbitType.mk H)
    (g : C(P, P)) (hg : ∀ (n : NormalizerQuotient H) p, g (n • p) = n • g p)
    (hgp : ∀ p, pP (g p) = pP p) (z : BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) :
    (regularSpaceOver c hP hτH').proj (regularPartAutMap g hg z) =
      (regularSpaceOver c hP hτH').proj z := by
  induction z using Quotient.inductionOn with
  | h z =>
  change (regularSpaceOver c hP hτH').proj (BalancedProduct.mk _ z.1 (g z.2)) =
    (regularSpaceOver c hP hτH').proj (BalancedProduct.mk _ z.1 z.2)
  rw [regularSpaceOver_proj, regularSpaceOver_proj, hgp]

/-- The map `[y, q] ↦ [y, k q]` of `G/K ×_S Q` of an `S`-equivariant map `k : Q → Q`. -/
def singularAutMap (k : C(Q, Q)) (hk : ∀ (s : normalizerInfQuotient hHK) q, k (s • q) = s • k q) :
    EquivariantMap G (BalancedProduct (normalizerInfQuotient hHK) (G ⧸ K) Q)
      (BalancedProduct (normalizerInfQuotient hHK) (G ⧸ K) Q) where
  toFun := balancedProductMap id (fun _ _ => rfl) k hk
  continuous_toFun := continuous_balancedProductMap _ _ continuous_id k.continuous
  map_smul' g z := by
    induction z using Quotient.inductionOn with
    | h z => rfl

theorem singularAutMap_mk (k : C(Q, Q))
    (hk : ∀ (s : normalizerInfQuotient hHK) q, k (s • q) = s • k q) (y : G ⧸ K) (q : Q) :
    singularAutMap hHK k hk (BalancedProduct.mk _ y q) = BalancedProduct.mk _ y (k q) :=
  rfl

/-- `ψ ∘ μ| = θ ∘ ψ` for the maps `μ = [a, p] ↦ [a, φ p]` and `θ = [y, q] ↦ [y, k q]`. -/
theorem secondClassPsi_regularPartAutMap (φ : SecondClassAut c hP f)
    (a : topPart c (regularSpaceOver c hP (orbitType_regular_of_forall_ne c hτH))) :
    secondClassPsi hHK c hP hf hτH (topPartMap (regularPartAutMap φ.1 φ.2.smul)
      (regularSpaceOver_proj_regularPartAutMap c hP _ φ.1 φ.2.smul φ.2.proj) a) =
      singularAutMap hHK (secondClassAutQ hHK c hP hf φ) (secondClassAutQ_smul hHK c hP hf φ)
        (secondClassPsi hHK c hP hf hτH a) := by
  obtain ⟨z, rfl⟩ := (secondClassTopHomeomorph hHK c hP hf hτH).surjective a
  induction z using Quotient.inductionOn with
  | h z =>
  obtain ⟨a₀, q⟩ := z
  have h1 : topPartMap (regularPartAutMap φ.1 φ.2.smul)
      (regularSpaceOver_proj_regularPartAutMap c hP _ φ.1 φ.2.smul φ.2.proj)
      (secondClassTopHomeomorph hHK c hP hf hτH (BalancedProduct.mk _ a₀ q)) =
      secondClassTopHomeomorph hHK c hP hf hτH
        (BalancedProduct.mk _ a₀ (secondClassAutQ hHK c hP hf φ q)) := by
    refine Subtype.ext ?_
    rw [coe_topPartMap, coe_secondClassTopHomeomorph_mk, coe_secondClassTopHomeomorph_mk,
      regularPartAutMap_mk, apply_secondClassAutQ]
  change secondClassPsi hHK c hP hf hτH (topPartMap _ _ _) = _
  rw [h1]
  erw [secondClassPsi_secondClassTopHomeomorph, secondClassPsi_secondClassTopHomeomorph]
  rfl

variable [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)

/-- **The self-map of `Y(ρ, (Q, f))` induced by an automorphism `φ` of `P` carrying `f(Q)` into
itself** (Bredon, *Introduction to Compact Transformation Groups*, pp. 255 and 262): `[a, p] ↦
[a, φ p]` on `G/H ×_N P`, and on the mapping cylinder `[t, x] ↦ [t, φ x]`, `[y, q] ↦ [y, k q]`
for the `S`-automorphism `k` of `Q` with `f ∘ k = φ ∘ f`. -/
def secondClassAutMap (φ : SecondClassAut c hP f) :
    EquivariantMap G (secondClassSpace hHK c hP hf hτH) (secondClassSpace hHK c hP hf hτH) :=
  glueMap (regularPartAutMap φ.1 φ.2.smul)
    (regularSpaceOver_proj_regularPartAutMap c hP _ φ.1 φ.2.smul φ.2.proj)
    (singularAutMap hHK (secondClassAutQ hHK c hP hf φ) (secondClassAutQ_smul hHK c hP hf φ))
    (secondClassPsi_regularPartAutMap hHK c hP hf hτH φ)

omit [CompactSpace G] in
theorem secondClassAutMap_inlMap (φ : SecondClassAut c hP f) (a : G ⧸ H) (p : P) :
    secondClassAutMap hHK c hP hf hτH φ (CylinderAttach.inlMap _ _ (BalancedProduct.mk _ a p)) =
      CylinderAttach.inlMap _ _ (BalancedProduct.mk _ a (φ.1 p)) :=
  rfl

include hG hH hK hτK in
theorem proj_secondClassAutMap (φ : SecondClassAut c hP f) (w : secondClassSpace hHK c hP hf hτH) :
    (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj
      (secondClassAutMap hHK c hP hf hτH φ w) =
      (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj w := by
  have := continuousConstSMul_balancedProductSMulLeft (G := G) (S := NormalizerQuotient H)
    (X₀ := G ⧸ H) (P := P)
  have := continuousConstSMul_balancedProductSMulLeft (G := G) (S := normalizerInfQuotient hHK)
    (X₀ := G ⧸ K) (P := Q)
  exact glueProj_glueMap (secondClassPsi_proj hHK c hP hf hG hH hK hτK hτH)
    (secondClassPsi_proj hHK c hP hf hG hH hK hτK hτH) _ _ _
    (fun z => by
      induction z using Quotient.inductionOn with
      | h z =>
      change (singularSpaceOver hHK c hG hH hK hf.hasEquivariantCharts hτK).proj
          (BalancedProduct.mk _ z.1 (secondClassAutQ hHK c hP hf φ z.2)) =
        (singularSpaceOver hHK c hG hH hK hf.hasEquivariantCharts hτK).proj
          (BalancedProduct.mk _ z.1 z.2)
      rw [singularSpaceOver_proj, singularSpaceOver_proj, proj_secondClassAutQ hHK c hP hf]) _ w

include hG hH hK in
/-- **`Y(ρ, (Q, f))` is Hausdorff** for Hausdorff `P` and `Q`. -/
theorem t2Space_secondClassSpace_of_t2Space [T2Space P] [T2Space Q] :
    T2Space (secondClassSpace hHK c hP hf hτH) := by
  have : IsClosed (H : Set G) := hH
  have : IsClosed (K : Set G) := hK
  have := hP.continuousSMul
  have := hf.hasEquivariantCharts.continuousSMul
  have := t2Space_balancedProduct (G := G) (E := P) hH
  have := compactSpace_normalizerInfQuotient hHK hH hK
  have := continuousSMul_normalizerInfQuotient_target hHK hH hK hG
  have : T2Space (BalancedProduct (normalizerInfQuotient hHK) (G ⧸ K) Q) :=
    t2Space_orbitRel_quotient
  infer_instance

include hG hH hK in
/-- **`G` acts continuously on `Y(ρ, (Q, f))`** for Hausdorff `P` and `Q`. -/
theorem continuousSMul_secondClassSpace_of_t2Space [T2Space P] [T2Space Q] :
    ContinuousSMul G (secondClassSpace hHK c hP hf hτH) := by
  have : IsClosed (H : Set G) := hH
  have : IsClosed (K : Set G) := hK
  have := hP.continuousSMul
  have := hf.hasEquivariantCharts.continuousSMul
  have := t2Space_balancedProduct (G := G) (E := P) hH
  have := compactSpace_normalizerInfQuotient hHK hH hK
  have := continuousSMul_normalizerInfQuotient_target hHK hH hK hG
  have : T2Space (BalancedProduct (normalizerInfQuotient hHK) (G ⧸ K) Q) :=
    t2Space_orbitRel_quotient
  have := smulCommClass_normalizerInfQuotient_target hHK
  have : ContinuousSMul G (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) :=
    continuousSMul_balancedProductLeft
  have : ContinuousSMul G (BalancedProduct (normalizerInfQuotient hHK) (G ⧸ K) Q) :=
    continuousSMul_balancedProductLeft
  exact continuousSMul_glueSpace

/-- **The self-equivalence of `Y(ρ, (Q, f))` over `X` induced by an automorphism `φ` of `P`
carrying `f(Q)` into itself** (Bredon, *Introduction to Compact Transformation Groups*, p. 262):
the natural map of Theorem V.7.1. -/
def secondClassSelfEquiv [T2Space P] [T2Space Q] (φ : SecondClassAut c hP f) :
    SpaceOver.SelfEquivalence (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH) :=
  haveI := t2Space_secondClassSpace_of_t2Space hHK c hP hf hτH hG hH hK
  haveI := continuousSMul_secondClassSpace_of_t2Space hHK c hP hf hτH hG hH hK
  ⟨(secondClassAutMap hHK c hP hf hτH φ).toContinuousMap,
    ((SpaceOver.isSelfEquivalence_iff _ _).2 ⟨(secondClassAutMap hHK c hP hf hτH φ).map_smul,
      proj_secondClassAutMap hHK c hP hf hτH hG hH hK hτK φ⟩)⟩

theorem coe_secondClassSelfEquiv [T2Space P] [T2Space Q] (φ : SecondClassAut c hP f) :
    ⇑(secondClassSelfEquiv hHK c hP hf hτH hG hH hK hτK φ).1 =
      secondClassAutMap hHK c hP hf hτH φ :=
  rfl

end Second

end TopComb
