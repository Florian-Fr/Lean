module

public import TopComb.Cech.FixedSetHomologous
public import TopComb.Cech.Acyclic

@[expose] public section

/-!
# Corollaries of the homology of fixed sets of maps of prime period

Bredon, *Introduction to Compact Transformation Groups*, Corollaries IV.2.3–IV.2.5 (p. 178), for a
cyclic group `G` of prime order `p` acting with linear fixed cells on a compact manifold `M`:

* `Cech.fixedPoints_ne_singleton` (IV.2.3): if `M` is `ℤ_p`-orientable of dimension `n > 0`, the
  action does not have exactly one fixed point;
* `Cech.even_card_fixedPoints` (IV.2.4): an involution of `M` (dimension `n > 0`) with only
  isolated fixed points has a finite, even number of them;
* `Cech.not_exists_retraction_connectedComponent` (IV.2.5): for `M` connected and
  `ℤ_p`-orientable and a nontrivial action, if `F` is the only component of `M^G` of the maximal
  dimension `r`, then `F` is not a retract of `M* = M/G`.

For IV.2.3 and IV.2.4, Theorem IV.2.2 is applied to the invariant component of `M` through a
fixed point (`Cech.invariantSubMulAction`,
`Cech.exists_fixedPoints_homologous_zero_connectedComponent`).
-/

noncomputable section

open Set Topology CategoryTheory MulAction

namespace TopComb.Cech

universe u v

section Euclidean

variable {X : Type u} [TopologicalSpace X]

/-- **A one-point space is locally Euclidean of dimension `0`.** -/
theorem isLocallyEuclidean_zero_of_subsingleton [Subsingleton X] : IsLocallyEuclidean 0 X := by
  intro x
  have : Unique X := uniqueOfSubsingleton x
  exact ⟨univ, ⟨isOpen_univ, ⟨(Homeomorph.Set.univ X).trans
    (Homeomorph.homeomorphOfUnique X (EuclideanSpace ℝ (Fin 0)))⟩⟩, mem_univ x⟩

/-- **No point of a locally Euclidean space of positive dimension is isolated.** -/
theorem IsLocallyEuclidean.not_isOpen_singleton {n : ℕ} (hX : IsLocallyEuclidean n X)
    (hn : 0 < n) (x : X) : ¬IsOpen ({x} : Set X) := fun h => by
  have h₁ := hX.subtype h
  have : Nonempty ({x} : Set X) := ⟨⟨x, rfl⟩⟩
  exact hn.ne' (h₁.eq isLocallyEuclidean_zero_of_subsingleton)

/-- **The components of a locally Euclidean space are open.** -/
theorem IsLocallyEuclidean.isOpen_connectedComponent {n : ℕ} (hX : IsLocallyEuclidean n X)
    (x : X) : IsOpen (connectedComponent x) :=
  isOpen_connectedComponent_of_forall_exists (fun y => by
    obtain ⟨U, hU, hyU⟩ := hX y
    exact ⟨U, hU.isOpen, hyU, hU.isPreconnected⟩) x

end Euclidean

section Discrete

variable {R : Type v} [CommRing R]

omit [CommRing R] in
/-- **Restrictions to subsets of a subspace**: if `x ∈ Ȟⁿ(Y; M)` restricts to zero on `S'`, then
its restriction to `S` restricts to zero on every `T ⊆ S` with `T ⊆ S'`. -/
theorem cohomologyRestriction_cohomologyRestriction_eq_zero [CommRing R] {Y : Type u}
    [TopologicalSpace Y] (M : ModuleCat.{max u v} R) (n : ℕ) {S S' : Set Y} {T : Set S}
    (hT : ∀ t ∈ T, (t : Y) ∈ S') {x : cohomology PUnit.{1} Y ∅ M n}
    (hx : (cohomologyRestriction S' M n).hom x = 0) :
    (cohomologyRestriction T M n).hom ((cohomologyRestriction S M n).hom x) = 0 := by
  have hc : Continuous fun t : T => (⟨(t : S), hT t t.2⟩ : S') :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  rw [cohomologyMap_cohomologyMap_apply M n continuous_subtype_val continuous_subtype_val
    (continuous_subtype_val.comp continuous_subtype_val) (fun _ => rfl) (empty_subset _)
    (empty_subset _) (empty_subset _), ← cohomologyMap_cohomologyMap_apply M n hc
    continuous_subtype_val _ (fun _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _), hx,
    map_zero]

/-- **Classes on a finite discrete space** are determined by their restrictions to the points. -/
theorem eq_zero_of_forall_cohomologyRestriction_singleton_eq_zero (M : ModuleCat.{max u v} R)
    (n : ℕ) : ∀ (k : ℕ) {Y : Type u} [TopologicalSpace Y] [DiscreteTopology Y] [Finite Y],
      Nat.card Y ≤ k → ∀ x : cohomology PUnit.{1} Y ∅ M n,
        (∀ y : Y, (cohomologyRestriction {y} M n).hom x = 0) → x = 0
  | 0, Y, _, _, _, hk, x, _ => by
    have : IsEmpty Y := Finite.card_eq_zero_iff.1 (by omega)
    have := subsingleton_cohomology_of_isEmpty (G := PUnit.{1}) (∅ : Set Y) .rel M n
    exact Subsingleton.elim _ _
  | k + 1, Y, _, _, _, hk, x, hx => by
    rcases isEmpty_or_nonempty Y with hY | ⟨⟨y⟩⟩
    · have := subsingleton_cohomology_of_isEmpty (G := PUnit.{1}) (∅ : Set Y) .rel M n
      exact Subsingleton.elim _ _
    refine eq_zero_of_cohomologyRestriction_eq_zero M n (isClopen_discrete {y}) (hx y) ?_
    have hcard : Nat.card ({y}ᶜ : Set Y) ≤ k := by
      have : Nat.card ({y}ᶜ : Set Y) < Nat.card Y :=
        Finite.card_subtype_lt (p := (· ∈ ({y}ᶜ : Set Y))) (x := y) (by simp)
      omega
    exact eq_zero_of_forall_cohomologyRestriction_singleton_eq_zero M n k hcard _ fun z =>
      cohomologyRestriction_cohomologyRestriction_eq_zero M n
        (fun t ht => (show (t : Y) = z by rw [mem_singleton_iff.1 ht]) ▸ mem_singleton _) (hx z)

end Discrete

section Point

variable {Y : Type u} [TopologicalSpace Y] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The cohomology of a one-point space** is that of the point: `Ȟⁿ(pt; M) → Ȟⁿ(Y; M)` is
bijective for a space `Y` with exactly one point. -/
theorem bijective_pointCohomologyMap [Unique Y] :
    Function.Bijective (pointCohomologyMap Y M n).hom :=
  bijective_cohomologyMap_homeomorph M n (Homeomorph.homeomorphOfUnique Y PUnit.{u + 1}) rfl

/-- **Two nonzero classes of a one-point space with coefficients in `ℤ₂` are equal.** -/
theorem eq_of_ne_zero_zmod_two [Unique Y]
    {a b : cohomology PUnit.{1} Y ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 0} (ha : a ≠ 0)
    (hb : b ≠ 0) : a = b := by
  have hr := rankENat_cohomology_point_le.{u} 2
  have hr' : Module.rank (ZMod 2)
      (cohomology PUnit.{1} PUnit.{u + 1} ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 0) ≤ 1 :=
    Cardinal.toENat_le_one.1 hr
  obtain ⟨v, hv⟩ := rank_le_one_iff.1 hr'
  have hB := bijective_pointCohomologyMap (Y := Y) (Smith.fieldCoeff.{0, u} (ZMod 2)) 0
  obtain ⟨a, rfl⟩ := hB.2 a
  obtain ⟨b, rfl⟩ := hB.2 b
  obtain ⟨c, rfl⟩ := hv a
  obtain ⟨d, rfl⟩ := hv b
  have hc : c ≠ 0 := fun h => ha (by rw [h, zero_smul, map_zero])
  have hd : d ≠ 0 := fun h => hb (by rw [h, zero_smul, map_zero])
  have h2 : ∀ e : ZMod 2, e ≠ 0 → e = 1 := by decide
  rw [h2 c hc, h2 d hd]

end Point

section Invariant

variable {G : Type*} [Group G] {M : Type u} [TopologicalSpace M] [MulAction G M] {N : Set M}
  (hN : ∀ c : G, ∀ z ∈ N, c • z ∈ N)

/-- **An invariant set** `N`, as a set with the action `c • z = c z`. -/
def invariantSubMulAction : SubMulAction G M where
  carrier := N
  smul_mem' c z hz := hN c z hz

omit [TopologicalSpace M] in
theorem mem_fixedPoints_invariant_iff (z : invariantSubMulAction hN) :
    z ∈ fixedPoints G (invariantSubMulAction hN) ↔ (z : M) ∈ fixedPoints G M :=
  forall_congr' fun _ => Subtype.ext_iff

instance continuousConstSMul_subMulAction [ContinuousConstSMul G M] (S : SubMulAction G M) :
    ContinuousConstSMul G S :=
  ⟨fun c => ((continuous_const_smul c).comp continuous_subtype_val).subtype_mk _⟩

/-- **Linear fixed cells on a clopen invariant set.** -/
theorem hasLinearFixedCells_invariant (hY : HasLinearFixedCells G M) (hNc : IsClopen N) :
    HasLinearFixedCells G (invariantSubMulAction hN) := by
  intro y hy
  obtain ⟨U, m, e, V, hUo, hyU, hUG, hfix⟩ :=
    hY y ((mem_fixedPoints_invariant_iff hN y).1 hy)
  have : ConnectedSpace U := e.symm.surjective.connectedSpace e.symm.continuous
  have hUN : U ⊆ N := (isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_isClopen
    hNc ⟨y, hyU, y.2⟩
  let φ : (Subtype.val ⁻¹' U : Set (invariantSubMulAction hN)) ≃ₜ U :=
    { toFun := fun z => ⟨z.1.1, z.2⟩
      invFun := fun z => ⟨⟨z.1, hUN z.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.subtype_mk fun z => hUN z.2).subtype_mk _ }
  exact ⟨Subtype.val ⁻¹' U, m, φ.trans e, V, hUo.preimage continuous_subtype_val, hyU,
    fun c z hz => hUG c z hz, fun z => (mem_fixedPoints_invariant_iff hN z).trans (hfix (φ z))⟩

end Invariant

section Corollaries

variable {G : Type*} [Group G] [Finite G] {M : Type u} [TopologicalSpace M] [CompactSpace M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContinuousConstSMul G M]
  {p : ℕ} [Fact p.Prime] {g : G}

/-- **Theorem IV.2.2 on the component of a fixed point** (Bredon, p. 177): the conclusion of
`Cech.exists_fixedPoints_homologous_zero` for the action on the component `N` of `M` through a
fixed point `x₀`, if `G` does not fix `N` pointwise. -/
theorem exists_fixedPoints_homologous_zero_connectedComponent (hG : Nat.card G = p)
    (hg : ∀ h : G, h ∈ Subgroup.zpowers g) (hY : HasLinearFixedCells G M) {n : ℕ}
    (hM : IsLocallyEuclidean n M) (ho : IsOrientable (ZMod p) n M) {x₀ : M}
    (hnt : ¬connectedComponent x₀ ⊆ fixedPoints G M) (r : ℕ)
    (hN : ∀ c : G, ∀ z ∈ connectedComponent x₀, c • z ∈ connectedComponent x₀) :
    ∃ l : fixedPoints G (invariantSubMulAction hN) → cohomology PUnit.{1}
        (fixedPoints G (invariantSubMulAction hN)) ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) r,
      (∀ x, IsLocallyEuclidean r (connectedComponent x) →
        (cohomologyRestriction (connectedComponent x) _ r).hom (l x) ≠ 0 ∧
        ∀ y, connectedComponent y ≠ connectedComponent x →
          (cohomologyRestriction (connectedComponent y) _ r).hom (l x) = 0) ∧
      ∀ (s : Finset (fixedPoints G (invariantSubMulAction hN))) (a : _ → ZMod p),
        (∀ x ∈ s, IsLocallyEuclidean r (connectedComponent x)) →
        ∑ x ∈ s, a x • l x ∈ range (cohomologyMap (G := PUnit.{1}) .rel
          (Smith.fieldCoeff.{0, u} (ZMod p)) r
          (continuous_quotient_mk'.comp continuous_subtype_val :
            Continuous fun z : fixedPoints G (invariantSubMulAction hN) =>
              Quotient.mk (orbitRel G (invariantSubMulAction hN)) (z : invariantSubMulAction hN))
          (fun _ _ => rfl)
          (empty_subset (_ ⁻¹' (∅ : Set (orbitRel.Quotient G (invariantSubMulAction hN)))))).hom →
        ∑ x ∈ s, a x = 0 := by
  have := hM.locallyCompactSpace
  have hNc : IsClopen (connectedComponent x₀) :=
    ⟨isClosed_connectedComponent, hM.isOpen_connectedComponent x₀⟩
  have : CompactSpace (invariantSubMulAction hN) :=
    isCompact_iff_compactSpace.1 hNc.isClosed.isCompact
  have : PreconnectedSpace (invariantSubMulAction hN) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponent
  have : SecondCountableTopology (invariantSubMulAction hN) :=
    TopologicalSpace.Subtype.secondCountableTopology (connectedComponent x₀)
  refine exists_fixedPoints_homologous_zero hG hg (hasLinearFixedCells_invariant hN hY hNc)
    (hM.subtype hNc.isOpen) (ho.subtype hNc.isOpen) (fun h => hnt fun z hz => ?_) r
  exact (mem_fixedPoints_invariant_iff hN ⟨z, hz⟩).1 (h ▸ mem_univ _)

omit [Finite G] [CompactSpace M] [T2Space M] [SecondCountableTopology M] in
/-- **A component through a fixed point is invariant.** -/
theorem smul_mem_connectedComponent {n : ℕ} (hM : IsLocallyEuclidean n M) {x₀ : M}
    (hx₀ : x₀ ∈ fixedPoints G M) (c : G) {z : M} (hz : z ∈ connectedComponent x₀) :
    c • z ∈ connectedComponent x₀ :=
  smul_mem_of_isClopen ⟨isClosed_connectedComponent, hM.isOpen_connectedComponent x₀⟩
    isPreconnected_connectedComponent hx₀ mem_connectedComponent c hz

/-- **Corollary IV.2.3** (Bredon, *Introduction to Compact Transformation Groups*, Corollary
IV.2.3, p. 178): a cyclic group `G` of prime order `p` acting with linear fixed cells on a
compact, Hausdorff, second countable, `ℤ_p`-orientable space `M` that is locally Euclidean of
dimension `n > 0` does not have exactly one fixed point. -/
theorem fixedPoints_ne_singleton (hG : Nat.card G = p) (hg : ∀ h : G, h ∈ Subgroup.zpowers g)
    (hY : HasLinearFixedCells G M) {n : ℕ} (hn : 0 < n) (hM : IsLocallyEuclidean n M)
    (ho : IsOrientable (ZMod p) n M) (x₀ : M) : fixedPoints G M ≠ {x₀} := by
  intro hfix
  have hx₀ : x₀ ∈ fixedPoints G M := hfix ▸ rfl
  have hnt : ¬connectedComponent x₀ ⊆ fixedPoints G M := fun h => by
    have hNc := hM.isOpen_connectedComponent x₀
    rw [Subset.antisymm (hfix ▸ h) (singleton_subset_iff.2 mem_connectedComponent)] at hNc
    exact hM.not_isOpen_singleton hn x₀ hNc
  have hN := smul_mem_connectedComponent hM hx₀
  obtain ⟨l, -, hsum⟩ :=
    exists_fixedPoints_homologous_zero_connectedComponent hG hg hY hM ho hnt 0 hN
  let x : fixedPoints G (invariantSubMulAction hN) := ⟨⟨x₀, mem_connectedComponent⟩,
    (mem_fixedPoints_invariant_iff hN _).2 hx₀⟩
  have : Subsingleton (fixedPoints G (invariantSubMulAction hN)) := ⟨fun a b => by
    have ha := (mem_fixedPoints_invariant_iff hN _).1 a.2
    have hb := (mem_fixedPoints_invariant_iff hN _).1 b.2
    rw [hfix] at ha hb
    exact Subtype.ext (Subtype.ext (ha.trans hb.symm))⟩
  have : Unique (fixedPoints G (invariantSubMulAction hN)) := uniqueOfSubsingleton x
  have h1 := hsum {x} 1 (by simpa using isLocallyEuclidean_zero_of_subsingleton) ?_
  · simp at h1
  obtain ⟨u, hu⟩ := (bijective_pointCohomologyMap (Y := fixedPoints G (invariantSubMulAction hN))
    (Smith.fieldCoeff.{0, u} (ZMod p)) 0).2 (l x)
  refine ⟨(pointCohomologyMap (orbitRel.Quotient G (invariantSubMulAction hN))
    (Smith.fieldCoeff.{0, u} (ZMod p)) 0).hom u, ?_⟩
  rw [Finset.sum_singleton, Pi.one_apply, one_smul]
  exact (cohomologyMap_cohomologyMap_apply (Smith.fieldCoeff.{0, u} (ZMod p)) 0 _ continuous_const
    continuous_const (fun _ => rfl) _ _ _ u).trans hu

omit [Finite G] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
  [ContinuousConstSMul G M] in
/-- **A fixed point isolated in `M^G`** has a neighborhood `W` with `W ∩ M^G = {x₀}`; so a
component of `M` through `x₀` that consists of fixed points is the open set `{x₀}`. -/
theorem not_connectedComponent_subset_fixedPoints {n : ℕ} (hn : 0 < n)
    (hM : IsLocallyEuclidean n M) {x₀ : M} (hx₀ : x₀ ∈ fixedPoints G M)
    (hiso : IsOpen ({⟨x₀, hx₀⟩} : Set (fixedPoints G M))) :
    ¬connectedComponent x₀ ⊆ fixedPoints G M := fun h => by
  obtain ⟨W, hWo, hW⟩ := isOpen_induced_iff.1 hiso
  refine hM.not_isOpen_singleton hn x₀ ?_
  have : connectedComponent x₀ ∩ W = {x₀} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2
      ⟨mem_connectedComponent, (show (⟨x₀, hx₀⟩ : fixedPoints G M) ∈ Subtype.val ⁻¹' W from
        hW ▸ rfl)⟩)
    have : (⟨z, h hz.1⟩ : fixedPoints G M) ∈ Subtype.val ⁻¹' W := hz.2
    rw [hW] at this
    exact congrArg Subtype.val this
  exact this ▸ (hM.isOpen_connectedComponent x₀).inter hWo

/-- **Corollary IV.2.4** (Bredon, *Introduction to Compact Transformation Groups*, Corollary
IV.2.4, p. 178): an involution (a group `G` of order `2`) acting with linear fixed cells on a
compact, Hausdorff, second countable space `M` that is locally Euclidean of dimension `n > 0`,
with only isolated fixed points, has finitely many fixed points, and their number is even. -/
theorem even_card_fixedPoints (hG : Nat.card G = 2) (hg : ∀ h : G, h ∈ Subgroup.zpowers g)
    (hY : HasLinearFixedCells G M) {n : ℕ} (hn : 0 < n) (hM : IsLocallyEuclidean n M)
    [DiscreteTopology (fixedPoints G M)] :
    Finite (fixedPoints G M) ∧ Even (Nat.card (fixedPoints G M)) := by
  classical
  have : CompactSpace (fixedPoints G M) := isCompact_iff_compactSpace.1
    (TauCeti.isClosed_fixedPoints_of_continuousConstSMul (M := G) (X := M)).isCompact
  have hfin : Finite (fixedPoints G M) := finite_of_compact_of_discrete
  refine ⟨hfin, ?_⟩
  set 𝔽 := Smith.fieldCoeff.{0, u} (ZMod 2)
  -- each component of `M` through a fixed point contains an even number of fixed points
  have key : ∀ x₀ ∈ fixedPoints G M,
      Even (Nat.card {x : fixedPoints G M // (x : M) ∈ connectedComponent x₀}) := by
    intro x₀ hx₀
    have hN := smul_mem_connectedComponent hM hx₀
    obtain ⟨l, hl, hsum⟩ := exists_fixedPoints_homologous_zero_connectedComponent hG hg hY hM
      (isOrientable_zmod_two hM) (not_connectedComponent_subset_fixedPoints hn hM hx₀
        (isOpen_discrete _)) 0 hN
    let j : fixedPoints G (invariantSubMulAction hN) → fixedPoints G M := fun z =>
      ⟨z.1.1, (mem_fixedPoints_invariant_iff hN z.1).1 z.2⟩
    have hvv : IsEmbedding fun z : fixedPoints G (invariantSubMulAction hN) => (z.1.1 : M) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have hj : IsEmbedding j :=
      ((IsEmbedding.subtypeVal (p := (· ∈ fixedPoints G M))).of_comp_iff (f := j)).1 hvv
    have : DiscreteTopology (fixedPoints G (invariantSubMulAction hN)) := hj.discreteTopology
    have : Finite (fixedPoints G (invariantSubMulAction hN)) := Finite.of_injective j hj.injective
    have := Fintype.ofFinite (fixedPoints G (invariantSubMulAction hN))
    have e : fixedPoints G (invariantSubMulAction hN) ≃
        {x : fixedPoints G M // (x : M) ∈ connectedComponent x₀} :=
      { toFun := fun z => ⟨j z, z.1.2⟩
        invFun := fun x => ⟨⟨x.1.1, x.2⟩, (mem_fixedPoints_invariant_iff hN _).2 x.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcc : ∀ y : fixedPoints G (invariantSubMulAction hN), connectedComponent y = {y} :=
      fun y => connectedComponent_eq_singleton y
    have hdim : ∀ y : fixedPoints G (invariantSubMulAction hN),
        IsLocallyEuclidean 0 (connectedComponent y) := fun y => by
      rw [hcc y]
      exact isLocallyEuclidean_zero_of_subsingleton
    have hl₁ : ∀ y, (cohomologyRestriction {y} 𝔽 0).hom (l y) ≠ 0 := fun y => by
      have := (hl y (hdim y)).1
      rwa [hcc y] at this
    have hl₂ : ∀ y z, z ≠ y → (cohomologyRestriction {z} 𝔽 0).hom (l y) = 0 := fun y z hzy => by
      have := (hl y (hdim y)).2 z (by
        rw [hcc, hcc]
        exact fun h => hzy (singleton_eq_singleton_iff.1 h))
      rwa [hcc z] at this
    obtain ⟨y₀⟩ : Nonempty (fixedPoints G (invariantSubMulAction hN)) :=
      ⟨⟨⟨x₀, mem_connectedComponent⟩, (mem_fixedPoints_invariant_iff hN _).2 hx₀⟩⟩
    obtain ⟨u, hu⟩ := (bijective_pointCohomologyMap (Y := ({y₀} : Set _)) 𝔽 0).2
      ((cohomologyRestriction {y₀} 𝔽 0).hom (l y₀))
    have hu0 : u ≠ 0 := fun h => hl₁ y₀ (by rw [← hu, h, map_zero])
    have heq : ∑ y, (1 : ZMod 2) • l y =
        (pointCohomologyMap (fixedPoints G (invariantSubMulAction hN)) 𝔽 0).hom u := by
      rw [← sub_eq_zero]
      refine eq_zero_of_forall_cohomologyRestriction_singleton_eq_zero 𝔽 0 _ le_rfl _ fun y => ?_
      rw [map_sub, sub_eq_zero, map_sum, Finset.sum_eq_single y (fun z _ hzy => by
          rw [one_smul, hl₂ z y (Ne.symm hzy)]) (fun h => absurd (Finset.mem_univ y) h),
        one_smul]
      refine eq_of_ne_zero_zmod_two (hl₁ y) ?_
      rw [cohomologyMap_cohomologyMap_apply 𝔽 0 continuous_subtype_val continuous_const
        continuous_const (fun _ => rfl) _ _ (empty_subset _) u]
      exact fun h => hu0 ((bijective_pointCohomologyMap (Y := ({y} : Set _)) 𝔽 0).1
        (h.trans (map_zero _).symm))
    have hs := hsum Finset.univ 1 (fun y _ => hdim y) ⟨(pointCohomologyMap
      (orbitRel.Quotient G (invariantSubMulAction hN)) 𝔽 0).hom u, ?_⟩
    · rw [← Nat.card_congr e, ← ZMod.natCast_eq_zero_iff_even, Nat.card_eq_fintype_card]
      simpa using hs
    simp only [Pi.one_apply]
    rw [heq]
    exact cohomologyMap_cohomologyMap_apply 𝔽 0 _ continuous_const continuous_const
      (fun _ => rfl) _ _ _ u
  -- the fixed points, sorted by the components of `M`
  have := Fintype.ofFinite (fixedPoints G M)
  let f : fixedPoints G M → ConnectedComponents M := fun x => ((x : M) : ConnectedComponents M)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_image f]
  refine Finset.even_sum _ fun c hc => ?_
  obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.1 hc
  convert key x₀ x₀.2 using 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
  exact ConnectedComponents.coe_eq_coe'

omit [Finite G] in
/-- **The fixed set without a component of top dimension has smaller covering dimension**: if
`F` is the only component of `M^G` of the maximal dimension `r`, then
`Ȟʳ(M^G − F; M) = 0` for every coefficient module. -/
theorem subsingleton_cohomology_compl_connectedComponent [PreconnectedSpace M]
    (hY : HasLinearFixedCells G M) {n : ℕ} (hM : IsLocallyEuclidean n M)
    (hnt : fixedPoints G M ≠ univ) {x : fixedPoints G M} {r : ℕ}
    (hmax : ∀ y : fixedPoints G M, ∀ k, IsLocallyEuclidean k (connectedComponent y) → k ≤ r)
    (huniq : ∀ y : fixedPoints G M, IsLocallyEuclidean r (connectedComponent y) →
      connectedComponent y = connectedComponent x)
    {R : Type v} [CommRing R] (A : ModuleCat.{max u v} R) :
    Subsingleton (cohomology PUnit.{1} ↥(connectedComponent x)ᶜ ∅ A r) := by
  have hlt := exists_lt_isLocallyEuclidean_connectedComponent hY hM hnt
  have : CompactSpace (fixedPoints G M) := isCompact_iff_compactSpace.1
    (TauCeti.isClosed_fixedPoints_of_continuousConstSMul (M := G) (X := M)).isCompact
  have : CompactSpace ↥(connectedComponent x)ᶜ := isCompact_iff_compactSpace.1
    (hY.isOpen_connectedComponent x).isClosed_compl.isCompact
  -- every point outside `F` lies in a cell of dimension `< r` inside `M^G − F`
  have hcell : ∀ z : ↥(connectedComponent x)ᶜ, ∃ k < r, IsLocallyEuclideanAt z k := by
    intro z
    obtain ⟨k, -, ⟨φ, hφ, hz⟩, hk⟩ := hlt z
    have hkr : k < r := lt_of_le_of_ne (hmax z k hk) fun h => z.2 (by
      have e := huniq z (h ▸ hk)
      have hm : (z : fixedPoints G M) ∈ connectedComponent (z : fixedPoints G M) :=
        mem_connectedComponent
      rwa [e] at hm)
    have hU := isOpenCell_range hφ
    have hUF : range φ ⊆ (connectedComponent x)ᶜ := by
      refine (hU.isPreconnected.subset_connectedComponent hz).trans fun y hy hyx => z.2 ?_
      have e := (connectedComponent_eq hy).trans (connectedComponent_eq hyx).symm
      have hm : (z : fixedPoints G M) ∈ connectedComponent (z : fixedPoints G M) :=
        mem_connectedComponent
      rwa [e] at hm
    exact ⟨k, hkr, (hU.preimage_val hUF).isLocallyEuclideanAt (x := z) hz⟩
  rcases isEmpty_or_nonempty ↥(connectedComponent x)ᶜ with h | ⟨⟨z⟩⟩
  · exact subsingleton_cohomology_of_isEmpty (G := PUnit.{1}) ∅ .rel A r
  obtain ⟨k, hkr, -⟩ := hcell z
  have : TopologicalSpace.MetrizableSpace ↥(connectedComponent x)ᶜ :=
    metrizableSpace_of_forall_isLocallyEuclideanAt fun z => (hcell z).imp fun _ h => h.2
  have hdim : coveringDim ↥(connectedComponent x)ᶜ ≤ ((r - 1 : ℕ) : WithBot ℕ∞) :=
    coveringDim_le_of_forall_isLocallyEuclideanAt fun z => (hcell z).imp fun j h =>
      ⟨show j ≤ r - 1 by have := h.1; omega, h.2⟩
  exact subsingleton_cohomology_of_coveringDimLE
    (coveringDimLE_iff_hasCoveringDimLE.2 (coveringDim_le_iff.1 hdim)) ∅ A
    (show r - 1 < r by omega)

/-- **Corollary IV.2.5** (Bredon, *Introduction to Compact Transformation Groups*, Corollary
IV.2.5, p. 178): let `G` be cyclic of prime order `p` act nontrivially with linear fixed cells on
a compact, connected, Hausdorff, second countable, `ℤ_p`-orientable space `M` that is locally
Euclidean of dimension `n`, let `r` be the maximal dimension of the components of `M^G` and
suppose that `M^G` has just one component `F` of dimension `r`. Then `F` is not a retract of
`M* = M/G`: there is no map `ρ : M* → M` with values in `F` such that `ρ(π(z)) = z` for
`z ∈ F`. -/
theorem not_exists_retraction_connectedComponent (hG : Nat.card G = p)
    (hg : ∀ h : G, h ∈ Subgroup.zpowers g) [PreconnectedSpace M] (hY : HasLinearFixedCells G M)
    {n : ℕ} (hM : IsLocallyEuclidean n M) (ho : IsOrientable (ZMod p) n M)
    (hnt : fixedPoints G M ≠ univ) {x : fixedPoints G M} {r : ℕ}
    (hF : IsLocallyEuclidean r (connectedComponent x))
    (hmax : ∀ y : fixedPoints G M, ∀ k, IsLocallyEuclidean k (connectedComponent y) → k ≤ r)
    (huniq : ∀ y : fixedPoints G M, IsLocallyEuclidean r (connectedComponent y) →
      connectedComponent y = connectedComponent x) :
    ¬∃ ρ : orbitRel.Quotient G M → M, Continuous ρ ∧
      (∀ q, ρ q ∈ Subtype.val '' connectedComponent x) ∧
      ∀ z ∈ connectedComponent x, ρ (Quotient.mk (orbitRel G M) (z : M)) = z := by
  rintro ⟨ρ, hρc, hρF, hρ⟩
  set 𝔽 := Smith.fieldCoeff.{0, u} (ZMod p)
  set F := connectedComponent x
  obtain ⟨l, -, hsum⟩ := exists_fixedPoints_homologous_zero hG hg hY hM ho hnt r
  -- the retraction `M* → F`
  have hmem : ∀ q, ∃ z : F, ((z : fixedPoints G M) : M) = ρ q := fun q => by
    obtain ⟨z, hz, hzq⟩ := hρF q
    exact ⟨⟨z, hz⟩, hzq⟩
  choose ρ' hρ' using hmem
  have hvv : IsEmbedding fun z : F => ((z : fixedPoints G M) : M) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hρ'c : Continuous ρ' := hvv.continuous_iff.2 (by
    change Continuous fun q => ((ρ' q : fixedPoints G M) : M)
    simp only [hρ']
    exact hρc)
  have hρ'F : ∀ z : F, ρ' (Quotient.mk (orbitRel G M) ((z : fixedPoints G M) : M)) = z :=
    fun z => hvv.injective ((hρ' _).trans (hρ z z.2))
  have hFc : IsClopen F := ⟨isClosed_connectedComponent, hY.isOpen_connectedComponent x⟩
  set γ := (cohomologyRestriction F 𝔽 r).hom (l x)
  set β := (cohomologyMap (G := PUnit.{1}) .rel 𝔽 r hρ'c (fun _ _ => rfl)
    (empty_subset (ρ' ⁻¹' (∅ : Set F)))).hom γ
  have hres : (cohomologyMap (G := PUnit.{1}) .rel 𝔽 r
      (continuous_quotient_mk'.comp continuous_subtype_val :
        Continuous fun z : fixedPoints G M => Quotient.mk (orbitRel G M) (z : M))
      (fun _ _ => rfl) (empty_subset (_ ⁻¹' (∅ : Set (orbitRel.Quotient G M))))).hom β = l x := by
    rw [← sub_eq_zero]
    refine eq_zero_of_cohomologyRestriction_eq_zero 𝔽 r hFc ?_ ?_
    · rw [map_sub, sub_eq_zero, cohomologyMap_cohomologyMap_apply 𝔽 r _ hρ'c
        (hρ'c.comp (continuous_quotient_mk'.comp continuous_subtype_val)) (fun _ => rfl) _ _
        (empty_subset _), cohomologyMap_cohomologyMap_apply 𝔽 r continuous_subtype_val
        (hρ'c.comp (continuous_quotient_mk'.comp continuous_subtype_val))
        (hρ'c.comp ((continuous_quotient_mk'.comp continuous_subtype_val).comp
          continuous_subtype_val)) (fun _ => rfl) _ _ (empty_subset _),
        cohomologyMap_eq_id .rel 𝔽 r _ _ (funext hρ'F)]
      rfl
    · have := subsingleton_cohomology_compl_connectedComponent hY hM hnt hmax huniq 𝔽
      exact Subsingleton.elim _ _
  have h1 := hsum {x} 1 (by simpa using hF) ⟨β, by
    rw [Finset.sum_singleton, Pi.one_apply, one_smul]
    exact hres⟩
  simp at h1

end Corollaries

end TopComb.Cech
