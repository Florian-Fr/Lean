module

public import TopComb.GCW.HopfTheorem.FreePair
public import TopComb.GCW.Weyl
public import TopComb.GCW.RelSubcomplex

/-!
# The pair `(X^H, X^{>H})` as a relative complex over the Weyl group

Let `G` be a finite group and `(C, D)` a relative `G`-complex in `X`. The fixed points `C^H` form
a relative complex for the Weyl group `WH = NH/H` in the space `X^H`, with skeleta `Xₙ^H`
(T. tom Dieck, *Transformation Groups*, II(1.14)). For a subcomplex `A` of a `G`-complex `X`, this
applies to the pairs `(X, A)` and `(A, ∅)`:

* `TopComb.RelGCWComplex.weylPair`: the relative `WH`-complex `(C^H, D^H)` in `X^H`;
* `TopComb.RelGCWComplex.IsSubcomplex.weylRel`: the relative `WH`-complex `(X^H, A^H)`;
* `TopComb.RelGCWComplex.IsSubcomplex.isZero_integralCohomology`: `H^q(A^H; ℤ) = 0` if
  `q > dim A^H`.

For a closed family `𝔉` of subgroups which contains all subgroups larger than `H`, but not `H`, the
Weyl group acts freely on `X^H ∖ X(𝔉)` (`TopComb.weyl_stabilizer_eq_bot`), and `X(𝔉)^H` is the
set `X^{>H}` of the points of `X^H` whose isotropy group is not `H`
(`TopComb.isotropyIn_inter_fixedPoints`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G] {X : Type} [MulAction G X] (H : Subgroup G)

instance [TopologicalSpace G] [DiscreteTopology G] : DiscreteTopology (NormalizerQuotient H) :=
  QuotientGroup.discreteTopology (isOpen_discrete _)

instance [Finite G] : Finite (NormalizerQuotient H) :=
  inferInstanceAs (Finite (_ ⧸ _))

/-- For discrete `G` the action of `WH` on `X^H` is continuous. -/
instance [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [ContinuousSMul G X] :
    ContinuousSMul (NormalizerQuotient H) (MulAction.fixedPoints H X) := by
  have : ContinuousConstSMul (NormalizerQuotient H) (MulAction.fixedPoints H X) := by
    refine ⟨fun w ↦ ?_⟩
    induction w using QuotientGroup.induction_on with | H n =>
    exact ((continuous_const_smul (n : G)).comp continuous_subtype_val).subtype_mk _
  refine ⟨continuous_iff_continuousAt.2 fun p ↦ ?_⟩
  have h1 : ContinuousAt (fun q : NormalizerQuotient H × MulAction.fixedPoints H X ↦ p.1 • q.2) p :=
    ((continuous_const_smul p.1).comp continuous_snd).continuousAt
  refine h1.congr ?_
  have h2 : {q : NormalizerQuotient H × MulAction.fixedPoints H X | q.1 = p.1} ∈ nhds p :=
    ((isOpen_discrete {p.1}).preimage continuous_fst).mem_nhds rfl
  filter_upwards [h2] with q hq
  rw [show q.1 = p.1 from hq]

section Families

/-- A **closed family** of subgroups: closed under conjugation and under passing to larger
subgroups. -/
structure IsClosedFamily (𝔉 : Set (Subgroup G)) : Prop where
  conj : ∀ L ∈ 𝔉, ∀ g : G, L.map (MulAut.conj g).toMonoidHom ∈ 𝔉
  mono : ∀ L ∈ 𝔉, ∀ L' : Subgroup G, L ≤ L' → L' ∈ 𝔉

variable {H} {𝔉 : Set (Subgroup G)}

/-- If `𝔉` contains all subgroups larger than `H`, a point of `X^H` outside `X(𝔉)` has isotropy
group `H`. -/
theorem stabilizer_eq_of_notMem (hH' : ∀ L, H < L → L ∈ 𝔉) {x : X}
    (hx : x ∈ MulAction.fixedPoints H X) (hx' : MulAction.stabilizer G x ∉ 𝔉) :
    MulAction.stabilizer G x = H := by
  have h1 : H ≤ MulAction.stabilizer G x := fun h hh ↦ hx ⟨h, hh⟩
  by_contra h2
  exact hx' (hH' _ (lt_of_le_of_ne h1 (Ne.symm h2)))

variable (H) in
/-- The set `X^{>H}` of the points of `X^H` whose isotropy group is larger than `H`. -/
def fixedAbove (X : Type) [MulAction G X] : Set X :=
  {x | x ∈ MulAction.fixedPoints H X ∧ MulAction.stabilizer G x ≠ H}

theorem isotropyIn_inter_fixedPoints (hH : H ∉ 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉) :
    isotropyIn 𝔉 ∩ MulAction.fixedPoints H X = fixedAbove H X := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun h3 ↦ hH ?_⟩
    rw [← h3]
    exact h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    by_contra h3
    exact h2 (stabilizer_eq_of_notMem hH' h1 h3)

/-- `WH` acts freely on `X^H ∖ X(𝔉)`. -/
theorem weyl_stabilizer_eq_bot (hH' : ∀ L, H < L → L ∈ 𝔉) (x : MulAction.fixedPoints H X)
    (hx : (x : X) ∉ isotropyIn 𝔉) :
    MulAction.stabilizer (NormalizerQuotient H) x = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  induction w using QuotientGroup.induction_on with | H n =>
  have h1 : (n : G) • (x : X) = x := congrArg Subtype.val hw
  have h2 : (n : G) ∈ H := (stabilizer_eq_of_notMem hH' x.2 hx).le h1
  rw [Subgroup.mem_bot]
  exact (QuotientGroup.eq_one_iff n).2 (Subgroup.mem_subgroupOf.2 h2)

end Families

namespace RelGCWComplex

variable [TopologicalSpace G] [DiscreteTopology G] [Finite G] [TopologicalSpace X] [T2Space X]
  [ContinuousSMul G X] {C D : Set X}

/-- **tom Dieck II(1.14)** for finite `G`: the relative `WH`-complex `(C^H, D^H)` in the space
`X^H`. -/
def weylPair (K : RelGCWComplex.{0, 0} G C D) :
    RelGCWComplex.{0, 0} (NormalizerQuotient H)
      ((↑) ⁻¹' C : Set (MulAction.fixedPoints H X)) ((↑) ⁻¹' D) :=
  have hn (E : Set X) : ((↑) ⁻¹' E : Set (MulAction.fixedPoints H X)) =
      (↑) ⁻¹' (E ∩ MulAction.fixedPoints H X) := by
    ext x
    exact ⟨fun h ↦ ⟨h, x.2⟩, fun h ↦ h.1⟩
  ((K.fixedPoints H (isClosed_discrete _) fun _ _ ↦ inferInstance).toWeyl H inter_subset_right
    (isClosed_fixedPoints_of_subgroup H)).copy (hn C) (hn D)

theorem mem_weylPair_skeletonLT (K : RelGCWComplex.{0, 0} G C D) (n : ℕ)
    (x : MulAction.fixedPoints H X) :
    x ∈ (K.weylPair H).skeletonLT n ↔ (x : X) ∈ K.skeletonLT n :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.2⟩⟩

omit [Finite G] in
/-- The integral cohomology of a complex vanishes above its dimension. -/
theorem isZero_integralCohomology {C : Set X} (K : RelGCWComplex.{0, 0} G C ∅) {n q : ℕ}
    (hn : C ⊆ K.skeletonLT n) (hq : n ≤ q) (hq0 : 0 < q) : IsZero (integralCohomology C q) := by
  let := K.toRelCWComplex
  let : CWComplex C := RelCWComplex.toCWComplex C
  refine isZero_singularCohomology_of_isEmpty_cell_gt C Fundamental.Z Fundamental.Z (d := q - 1)
    (fun m hm ↦ ?_) (by omega)
  rw [RelCWComplex.toCWComplex_eq]
  refine ⟨fun j ↦ ?_⟩
  exact (K.charMap_center_mem m j.1).2 (K.skeletonLT_mono (by omega)
    (hn (K.skeletonLT_subset _ (K.charMap_center_mem m j.1).1)))

variable {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {A : Set X}

namespace IsSubcomplex

variable (hA : K.IsSubcomplex A ∅)

/-- The relative `WH`-complex `(X^H, A^H)` in `X^H`, for a subcomplex `A` of the `G`-complex
`X`. -/
def weylRel : RelGCWComplex.{0, 0} (NormalizerQuotient H)
    (univ : Set (MulAction.fixedPoints H X)) ((↑) ⁻¹' A) :=
  (hA.rel.weylPair H).copy rfl rfl

theorem mem_weylRel_skeletonLT (n : ℕ) (x : MulAction.fixedPoints H X) :
    x ∈ (hA.weylRel H).skeletonLT n ↔ (x : X) ∈ A ∪ K.skeletonLT n :=
  (hA.rel).mem_weylPair_skeletonLT H n x

/-- The dimension of `(X^H, A^H)` is at most that of `X^H`. -/
theorem univ_subset_weylRel {n : ℕ} (hn : MulAction.fixedPoints H X ⊆ K.skeletonLT n) :
    univ ⊆ (hA.weylRel H).skeletonLT n :=
  fun x _ ↦ (hA.mem_weylRel_skeletonLT H n x).2 (.inr (hn x.2))

include hA in
/-- `H^q(A^H; ℤ) = 0` if `A^H` has dimension less than `q`. -/
theorem isZero_integralCohomology {n q : ℕ} (hn : A ∩ MulAction.fixedPoints H X ⊆ K.skeletonLT n)
    (hq : n ≤ q) (hq0 : 0 < q) :
    IsZero (integralCohomology ((↑) ⁻¹' A : Set (MulAction.fixedPoints H X)) q) := by
  let L := (hA.toRelGCWComplex.weylPair H).copy rfl (preimage_empty (f := Subtype.val)).symm
  refine RelGCWComplex.isZero_integralCohomology L (n := n) (fun x hx ↦ ?_) hq hq0
  exact (hA.toRelGCWComplex.mem_weylPair_skeletonLT H n x).2 ⟨hx, hn ⟨hx, x.2⟩⟩

end IsSubcomplex

omit [DiscreteTopology G] [Finite G] [T2Space X] [ContinuousSMul G X] in
/-- The points with isotropy group in a closed family form a subcomplex. -/
theorem isSubcomplex_of_isClosedFamily (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅)
    {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉) : K.IsSubcomplex (isotropyIn 𝔉) ∅ := by
  have h := K.isSubcomplex_isotropyIn h𝔉.conj h𝔉.mono (by
    rw [empty_inter]
    exact isClosed_empty)
  rwa [univ_inter, empty_inter] at h

end RelGCWComplex

end TopComb
