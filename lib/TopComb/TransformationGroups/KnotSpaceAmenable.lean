module

public import TopComb.TransformationGroups.KnotSpaceExhaust
public import TopComb.TransformationGroups.KnotSpaceHomology

/-!
# Amenable orthogonal group spaces

Let `X` be a compact contractible `(k + 3)`-manifold with boundary `B`, `k ≥ 1`, and `A ⊆ B` a
closed oriented `k`-manifold, possibly wild. The `O(n)`-spaces over `X`, `n ≥ 2`, with orbit types
`O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on `B - A` and `O(n)/O(n - 2)` on `X - B` are the spaces
`W(S)` of families `S` of Gram matrices. The equivalence class of `W(S)` over `X` is the locally
constant function on `A` with the value of the angle of `S` on the meridians, up to sign
(`TopComb.BoundaryCollar.gramSpaceOver_equivalent_iff`), and every locally constant function occurs
(`TopComb.BoundaryCollar.exists_gramFamily_values`). The space is *amenable* when the values are
`±1` (`TopComb.BoundaryCollar.IsAmenable`). For `A` nonempty with `r` components there are exactly
`2^{r-1}` classes of amenable spaces over `X` (`TopComb.BoundaryCollar.exists_amenable_classes`).

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
  Section V.10, pp. 283–285.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace TauCeti Module Matrix MulAction

namespace TopComb.BoundaryCollar

open AlexanderDuality

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {A : Set B} (hA : IsClosed A) {S S' : C(X, gramCone)}

theorem bottom_bottomHomeomorph_symm (x : ↥(range c.bottom)) :
    c.bottom (c.bottomHomeomorph.symm x) = x :=
  congrArg Subtype.val (c.bottomHomeomorph.apply_symm_apply x)

/-- The complement `B - A`, as a subspace of `X`. -/
def complHomeomorph : complOpens hA ≃ₜ ↥(range c.bottom \ c.bottom '' A) where
  toFun b := ⟨c.bottom b, mem_range_self _,
    fun ⟨_, ha, h⟩ => b.2 (c.isClosedEmbedding_bottom.injective h ▸ ha)⟩
  invFun x := ⟨c.bottomHomeomorph.symm ⟨x, x.2.1⟩, fun h => x.2.2 ⟨_, h,
    c.bottom_bottomHomeomorph_symm ⟨x, x.2.1⟩⟩⟩
  left_inv b := Subtype.ext (c.bottomHomeomorph.symm_apply_apply b)
  right_inv x := Subtype.ext (c.bottom_bottomHomeomorph_symm ⟨x, x.2.1⟩)
  continuous_toFun := by fun_prop
  continuous_invFun := (c.bottomHomeomorph.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- **The angle on `B - A`** of a family `S` of Gram matrices: the map `B - A → S¹`, `w/r` for
`S = (r, w)`. -/
def knotAngle (h : IsGramFamily (range c.bottom) (c.bottom '' A) S) : C(complOpens hA, Circle) :=
  (gramAngle h).comp (c.complHomeomorph hA)

theorem knotAngle_homotopic_iff (h : IsGramFamily (range c.bottom) (c.bottom '' A) S)
    (h' : IsGramFamily (range c.bottom) (c.bottom '' A) S') :
    (c.knotAngle hA h).Homotopic (c.knotAngle hA h') ↔ (gramAngle h).Homotopic (gramAngle h') := by
  refine ⟨fun H => ?_, fun H => H.comp (.refl _)⟩
  let e : C(↥(range c.bottom \ c.bottom '' A), complOpens hA) :=
    ⟨(c.complHomeomorph hA).symm, (c.complHomeomorph hA).symm.continuous⟩
  have he {S : C(X, gramCone)} (h : IsGramFamily (range c.bottom) (c.bottom '' A) S) :
      (c.knotAngle hA h).comp e = gramAngle h := ContinuousMap.ext fun x =>
    congrArg (gramAngle h) ((c.complHomeomorph hA).apply_symm_apply x)
  have := H.comp (.refl e)
  rwa [he, he] at this

theorem knotAngle_homotopic_inv_iff (h : IsGramFamily (range c.bottom) (c.bottom '' A) S)
    (h' : IsGramFamily (range c.bottom) (c.bottom '' A) S') :
    (c.knotAngle hA h).Homotopic (c.knotAngle hA h')⁻¹ ↔
      (gramAngle h).Homotopic (gramAngle h')⁻¹ := by
  have h₁ : (gramAngle h')⁻¹ = gramAngle h'.conj := ContinuousMap.ext fun x =>
    (gramAngle_conj h' x).symm
  have h₂ : (c.knotAngle hA h')⁻¹ = c.knotAngle hA h'.conj := ContinuousMap.ext fun x =>
    (gramAngle_conj h' _).symm
  rw [h₁, h₂, knotAngle_homotopic_iff]

variable [T2Space X] [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X] {k : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ]
  [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B]
  (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) {n : ℕ} (hn : 2 ≤ n)

/-- **The invariant `γ_a`** of a family of Gram matrices: the value of its angle on the meridian
of `A` at `a`. -/
def knotDegree (h : IsGramFamily (range c.bottom) (c.bottom '' A) S) (a : A) : ℤ :=
  circlePairing (c.knotAngle hA h) (knotMeridian oB hA oA a)

/-- **Classification by the invariants**: `W(S)` and `W(S')` are equivalent over `X` exactly when
their invariants agree or are opposite, for all components of `A` at once. -/
theorem gramSpaceOver_equivalent_iff
    (h : IsGramFamily (range c.bottom) (c.bottom '' A) S)
    (h' : IsGramFamily (range c.bottom) (c.bottom '' A) S') :
    (gramSpaceOver hn S (h.knotStructure_eq (n := n))).Equivalent
        (gramSpaceOver hn S' (h'.knotStructure_eq (n := n))) ↔
      (∀ a, c.knotDegree hA oB oA h' a = c.knotDegree hA oB oA h a) ∨
        ∀ a, c.knotDegree hA oB oA h' a = -c.knotDegree hA oB oA h a := by
  have := c.contractibleSpace_interior
  have := c.contractibleSpace_compl A
  have := c.pathConnectedSpace_compl hA oB oA
  have : MetrizableSpace X := metrizableSpace_of_t3_secondCountable X
  have hAB : c.bottom '' A ⊆ range c.bottom := image_subset_range _ _
  have h₁ : (gramAngle h').Homotopic (gramAngle h) ↔
      ∀ a, c.knotDegree hA oB oA h' a = c.knotDegree hA oB oA h a := by
    rw [← c.knotAngle_homotopic_iff hA, c.homotopic_iff_meridian oB hA oA]
    rfl
  have h₂ : (gramAngle h').Homotopic (gramAngle h)⁻¹ ↔
      ∀ a, c.knotDegree hA oB oA h' a = -c.knotDegree hA oB oA h a := by
    rw [← c.knotAngle_homotopic_inv_iff hA, c.homotopic_iff_meridian oB hA oA,
      circlePairing_inv]
    rfl
  rw [← h₁, ← h₂]
  exact ⟨homotopic_of_gramSpaceOver_equivalent hn hAB
      (isPreconnected_iff_preconnectedSpace.2 inferInstance) h h',
    gramSpaceOver_equivalent_of_homotopic hn c.isClosed_range_bottom
      (c.isClosedEmbedding_bottom.isClosedMap _ hA) hAB h h'⟩

omit [ContractibleSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ]
  [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B] [ChartedSpace (EuclideanSpace ℝ (Fin k)) A] in
/-- Every map `B - A → S¹` is the angle of a family of Gram matrices. -/
theorem exists_knotAngle_eq (γ : C(complOpens hA, Circle)) :
    ∃ (S : C(X, gramCone)) (h : IsGramFamily (range c.bottom) (c.bottom '' A) S),
      c.knotAngle hA h = γ := by
  have : MetrizableSpace X := metrizableSpace_of_t3_secondCountable X
  obtain ⟨S, h, hS⟩ := exists_isGramFamily c.isClosed_range_bottom
    (c.isClosedEmbedding_bottom.isClosedMap _ hA) (image_subset_range _ _)
    (γ.comp ((c.complHomeomorph hA).symm : C(_, _)))
  refine ⟨S, h, ?_⟩
  rw [knotAngle, hS]
  ext x
  simp

/-- **Every locally constant function on `A` is the invariant of a family of Gram matrices.** -/
theorem exists_gramFamily_values (hk : k ≠ 0) (w : LocallyConstant A ℤ) :
    ∃ (S : C(X, gramCone)) (h : IsGramFamily (range c.bottom) (c.bottom '' A) S),
      ∀ a, c.knotDegree hA oB oA h a = w a := by
  obtain ⟨γ, hγ⟩ := c.exists_meridian_values oB hA oA hk w
  obtain ⟨S, h, hS⟩ := c.exists_knotAngle_eq hA γ
  exact ⟨S, h, fun a => by rw [knotDegree, hS, hγ]⟩

section Space

variable {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]

/-- **Amenable `O(n)`-spaces**: the `O(n)`-space over `X` is equivalent over `X` to the space of
a family of Gram matrices with all invariants `±1`. -/
def IsAmenable (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) W) : Prop :=
  ∃ (S : C(X, gramCone)) (h : IsGramFamily (range c.bottom) (c.bottom '' A) S),
    s.Equivalent (gramSpaceOver hn S (h.knotStructure_eq (n := n))) ∧
      ∀ a, IsUnit (c.knotDegree hA oB oA h a)

omit [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] in
/-- Amenability can be read off from any equivalent space of Gram matrices. -/
theorem isAmenable_iff
    {s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) W}
    (h : IsGramFamily (range c.bottom) (c.bottom '' A) S)
    (hs : s.Equivalent (gramSpaceOver hn S (h.knotStructure_eq (n := n)))) :
    c.IsAmenable hA oB oA hn s ↔ ∀ a, IsUnit (c.knotDegree hA oB oA h a) := by
  refine ⟨fun ⟨S', h', hs', hu⟩ a => ?_, fun hu => ⟨S, h, hs, hu⟩⟩
  rcases (c.gramSpaceOver_equivalent_iff hA oB oA hn h' h).1 (hs'.symm.trans hs) with e | e
  · rw [e]
    exact hu a
  · rw [e]
    exact (hu a).neg

end Space

/-- **The classes of amenable actions** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.10.2 (p. 285), the count): if `A ≠ ∅` has `r` components, then there are exactly
`2^{r-1}` equivalence classes over `X` of amenable `O(n)`-spaces. -/
theorem exists_amenable_classes (hk : k ≠ 0) [Nonempty A] :
    Finite (ConnectedComponents A) ∧
    ∃ (S : Fin (2 ^ (Nat.card (ConnectedComponents A) - 1)) → C(X, gramCone))
      (h : ∀ i, IsGramFamily (range c.bottom) (c.bottom '' A) (S i)),
      (∀ i, c.IsAmenable hA oB oA hn (gramSpaceOver hn (S i) ((h i).knotStructure_eq (n := n)))) ∧
      ∀ (W : Type) [TopologicalSpace W] [T2Space W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
        [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
        (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) W),
        c.IsAmenable hA oB oA hn s →
          ∃! i, s.Equivalent (gramSpaceOver hn (S i) ((h i).knotStructure_eq (n := n))) := by
  classical
  have := isCompact_iff_compactSpace.1 hA.isCompact
  have : LocallyConnectedSpace A :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin k)) A
  let K := ConnectedComponents A
  have : Fintype K := Fintype.ofFinite K
  refine ⟨inferInstance, ?_⟩
  let a₀ : A := Classical.arbitrary A
  let k₀ : K := a₀
  let T := {x : K // x ≠ k₀} → ℤˣ
  have hT : Nat.card T = 2 ^ (Nat.card K - 1) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := {x : K // x ≠ k₀}),
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  let E : T ≃ Fin (2 ^ (Nat.card K - 1)) := Finite.equivFinOfCardEq hT
  -- the locally constant function of a choice of signs
  let u : T → K → ℤˣ := fun t x => if h : x = k₀ then 1 else t ⟨x, h⟩
  let w : T → LocallyConstant A ℤ := fun t =>
    ⟨fun a => u t a, (IsLocallyConstant.of_discrete fun x : K => (u t x : ℤ)).comp_continuous
      ConnectedComponents.continuous_coe⟩
  choose S h hS using fun i => c.exists_gramFamily_values hA oB oA hk (w (E.symm i))
  have hS' (i) (a : A) : c.knotDegree hA oB oA (h i) a = u (E.symm i) a := hS i a
  have hu₀ (t : T) : u t k₀ = 1 := dite_eq_left rfl
  have hu₁ (t : T) (x : K) (hx : x ≠ k₀) : u t x = t ⟨x, hx⟩ := dite_eq_right hx
  refine ⟨S, h, fun i => ⟨S i, h i, (c.gramSpaceOver_equivalent_iff hA oB oA hn (h i) (h i)).2
    (.inl fun _ => rfl), fun a => ?_⟩, ?_⟩
  · rw [hS']
    exact Units.isUnit _
  intro W _ _ _ _ s hs
  obtain ⟨S', h', hs', hu⟩ := hs
  choose v hv using hu
  have hvl : IsLocallyConstant v := by
    have := c.isLocallyConstant_circlePairing_meridian oB hA oA hk (c.knotAngle hA h')
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 this a] with b hb
    exact Units.ext ((hv b).trans (hb.trans (hv a).symm))
  obtain ⟨v', hv'⟩ : ∃ v' : K → ℤˣ, ∀ a : A, v' a = v a :=
    ⟨hvl.continuous.connectedComponentsLift, fun a => rfl⟩
  have key (i) : s.Equivalent (gramSpaceOver hn (S i) ((h i).knotStructure_eq (n := n))) ↔
      ∀ x : K, u (E.symm i) x = v' k₀ * v' x := by
    have h₁ : s.Equivalent (gramSpaceOver hn (S i) ((h i).knotStructure_eq (n := n))) ↔
        (gramSpaceOver hn S' (h'.knotStructure_eq (n := n))).Equivalent
          (gramSpaceOver hn (S i) ((h i).knotStructure_eq (n := n))) :=
      ⟨fun e => hs'.symm.trans e, fun e => hs'.trans e⟩
    have h₂ (a : A) : c.knotDegree hA oB oA h' a = (v' a : ℤ) := by rw [hv', hv]
    rw [h₁, c.gramSpaceOver_equivalent_iff hA oB oA hn h' (h i)]
    simp only [hS', h₂]
    have h₃ : (∀ x : K, u (E.symm i) x = v' k₀ * v' x) ↔
        ∀ a : A, u (E.symm i) a = v' k₀ * v' a :=
      ⟨fun h a => h a, fun h x => by obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe x
                                     exact h a⟩
    rw [h₃]
    constructor
    · rintro (e | e)
      · have h₄ : v' k₀ = 1 := by rw [← hu₀ (E.symm i)]; exact Units.ext (e a₀).symm
        exact fun a => by rw [h₄, one_mul]; exact Units.ext (e a)
      · have h₄ : v' k₀ = -1 := by
          have : u (E.symm i) k₀ = -v' k₀ := Units.ext (e a₀)
          rw [← hu₀ (E.symm i), this, neg_neg]
        exact fun a => by rw [h₄, neg_one_mul]; exact Units.ext (e a)
    · intro e
      rcases Int.units_eq_one_or (v' k₀) with h₄ | h₄
      · exact .inl fun a => by rw [e, h₄, one_mul]
      · exact .inr fun a => by rw [e, h₄, neg_one_mul]; rfl
  refine ⟨E fun x => v' k₀ * v' x, (key _).2 fun x => ?_, fun j hj => ?_⟩
  · rw [E.symm_apply_apply]
    by_cases hx : x = k₀
    · rw [hx, Int.units_mul_self]
      exact hu₀ fun x => v' k₀ * v' x
    · exact hu₁ (fun x => v' k₀ * v' x) x hx
  · rw [← E.symm_apply_eq]
    funext x
    rw [← (key j).1 hj x]
    exact (hu₁ _ x x.2).symm

end TopComb.BoundaryCollar
