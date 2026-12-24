module

public import TopComb.EquivariantHomotopy.HomotopyRep.CellDimension
public import TopComb.EquivariantHomotopy.HomotopyRepresentation
public import TopComb.EquivariantHomotopy.PicardRealization.DegreeCone
public import TopComb.GCW.HopfTheorem.WeylPair

/-!
# Homotopy representations from complexes with spherical homology

Let `X` be a pointed `G`-complex of a finite group `G` in which each point `x` lies in the
skeleton of dimension `n(G_x)`, for a strictly decreasing function `n` on the subgroups. Suppose
that `X^H` is simply connected and has the homology of the sphere of dimension `n(H) ≥ 2`, for each
subgroup `H`. Then

* `X^H` has cells of dimension `n(H)`, and their interior points have the isotropy group `H`
  (`TopComb.PointedGSpace.exists_stabilizer_eq`),
* `X` is a homotopy representation, with `X^H` homotopy equivalent to the sphere of dimension
  `n(H)` (`TopComb.PointedGSpace.ordinary_of_isFixedSphere`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Function Topology Set TopComb.PointedGSpace TopComb.GTopPair
  TopComb.GHomologyTheory TopComb.HomotopyRep TopComb.HomotopySphere

namespace TopComb.PointedGSpace

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

/-! ### The complexes of the fixed point sets -/

section Complex

variable {X : PointedGSpace.{0} G} [ContinuousSMul G X] [T2Space X]

/-- The fixed point set `X^H` as a complex of the group `WH`, in which the base point is a
`0`-cell. -/
def fixedComplex (K : RelGCWComplex G (univ : Set X) {X.pt}) (H : Subgroup G) :
    GCWComplex (NormalizerQuotient H) (univ : Set (MulAction.fixedPoints H X)) :=
  ((K.weylPair H).copy (D' := {⟨X.pt, fun g ↦ X.smul_pt (g : G)⟩}) rfl (by
    ext x
    exact Subtype.ext_iff)).ofPoint fun g ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
      exact Subtype.ext (X.smul_pt (g : G))

theorem mem_fixedComplex_skeletonLT (K : RelGCWComplex G (univ : Set X) {X.pt}) (H : Subgroup G)
    {m : ℕ} (hm : m ≠ 0) (x : MulAction.fixedPoints H X) :
    x ∈ (fixedComplex K H).skeletonLT m ↔ (x : X) ∈ K.skeletonLT m := by
  rw [← K.mem_weylPair_skeletonLT H]
  change x ∈ (if m = 0 then ∅ else _ : Set _) ↔ _
  rw [ite_eq_right hm]
  rfl

/-- The ordinary cells of `X^H`. -/
@[instance_reducible]
def fixedCWComplex (K : RelGCWComplex G (univ : Set X) {X.pt}) (H : Subgroup G) :
    CWComplex (univ : Set (MulAction.fixedPoints H X)) :=
  let := (fixedComplex K H).toRelCWComplex
  RelCWComplex.toCWComplex _

/-- If `X^H` lies in the skeleton of dimension less than `n`, its cells have dimension less than
`n`. -/
theorem isEmpty_fixedCell (K : RelGCWComplex G (univ : Set X) {X.pt}) (H : Subgroup G) {n m : ℕ}
    (hn : n ≠ 0) (h : ∀ x ∈ MulAction.fixedPoints H X, x ∈ K.skeletonLT n) (hm : n ≤ m) :
    letI := fixedCWComplex K H
    IsEmpty (RelCWComplex.cell (univ : Set (MulAction.fixedPoints H X)) m) := by
  let L := fixedComplex K H
  let := fixedCWComplex K H
  refine ⟨fun (j : L.OrdCell m) ↦ ?_⟩
  exact (L.charMap_center_mem m j.1).2 (L.skeletonLT_mono hm
    ((mem_fixedComplex_skeletonLT K H hn _).2 (h _ (Subtype.prop _))))

theorem cwType_fixedPoints (K : RelGCWComplex G (univ : Set X) {X.pt}) (H : Subgroup G) :
    CWType (MulAction.fixedPoints H X) :=
  let := fixedCWComplex K H
  CWType.of_cwComplex_univ _

end Complex

/-! ### Points with a given isotropy group -/

section Isotropy

variable {X : PointedGSpace.{0} G} [ContinuousSMul G X]
  {K : RelGCWComplex G (univ : Set X) {X.pt}} {N : Subgroup G → ℕ}

omit [DiscreteTopology G] [Finite G] in
/-- The homology of a homology sphere in its dimension does not vanish. -/
theorem not_isZero_of_isFixedSphere {H : Subgroup G} {n : ℕ} (hX : IsFixedSphere H X (n + 1)) :
    ¬ Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (MulAction.fixedPoints H X))) := by
  intro h1
  have h2 : Subsingleton (HZ (n + 1) (MulAction.fixedPoints H X)) :=
    ModuleCat.subsingleton_of_isZero h1
  obtain ⟨x, hx⟩ := hX.exists_generator
  have h3 : Subsingleton (red (fixTheory H) ((n + 1 : ℕ) : ℤ) X) :=
    (fixedEquiv H X n).symm.injective.subsingleton
  exact one_ne_zero (hx.1 (Subsingleton.elim ((1 : ℤ) • x) ((0 : ℤ) • x)))

/-- If `X^H` has the homology of the sphere of dimension `n`, it is not contained in the skeleton
of dimension `n - 1`. -/
theorem exists_notMem_skeletonLT (K : RelGCWComplex G (univ : Set X) {X.pt}) {H : Subgroup G}
    {n : ℕ} (hX : IsFixedSphere H X (n + 1)) :
    ∃ x ∈ MulAction.fixedPoints H X, x ∉ K.skeletonLT (n + 1) := by
  by_contra! h
  have := t2Space_of_complex K
  let := fixedCWComplex K H
  have h1 := isZero_singularHomology_univ_of_isEmpty_cell_gt (MulAction.fixedPoints H X)
    (ModuleCat.of ℤ ℤ) (d := n) (n := n + 1)
    (fun m hm ↦ isEmpty_fixedCell K H n.succ_ne_zero h hm) n.lt_succ_self
  exact not_isZero_of_isFixedSphere hX h1

/-- Under the assumptions on the dimensions each subgroup is an isotropy group. -/
theorem exists_stabilizer_eq (hK : CellDimLE K N) (hN : StrictAnti N) {H : Subgroup G}
    (h0 : N H ≠ 0) (hX : IsFixedSphere H X (N H)) :
    ∃ x : X, MulAction.stabilizer G x = H := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨x, hx, hx'⟩ := exists_notMem_skeletonLT K (n := n) (hn ▸ hX)
  refine ⟨x, ?_⟩
  by_contra hne
  have hle : H ≤ MulAction.stabilizer G x := fun g hg ↦ hx ⟨g, hg⟩
  have := hN (lt_of_le_of_ne hle (Ne.symm hne))
  exact hx' (K.skeletonLT_mono (by omega) (hK x))

end Isotropy

/-! ### The conditions for a homotopy representation -/

variable {X : PointedGSpace.{0} G} [ContinuousSMul G X] {N : Subgroup G → ℕ}

/-- The expected dimension of the fixed point sets. -/
theorem hasExpectedDimension_fixedPoints {K : RelGCWComplex G (univ : Set X) {X.pt}}
    (hK : CellDimLE K N) (hN : StrictAnti N) {H : Subgroup G} (h0 : N H ≠ 0)
    (hX : IsFixedSphere H X (N H)) :
    HasExpectedDimension (MulAction.fixedPoints H X) (N H + 1) := by
  have := t2Space_of_complex K
  let := fixedCWComplex K H
  have hu {k : ℕ} : HasCoveringDimLT (MulAction.fixedPoints H X) k ↔
      HasCoveringDimLT (univ : Set (MulAction.fixedPoints H X)) k :=
    ⟨(Homeomorph.Set.univ _).isClosedEmbedding.hasCoveringDimLT,
      (Homeomorph.Set.univ _).symm.isClosedEmbedding.hasCoveringDimLT⟩
  refine hasExpectedDimension_iff.2 ⟨hu.2 (hasCoveringDimLT_of_cells isClosed_univ ?_), ?_⟩
  · intro m j _
    by_contra! hm
    refine (isEmpty_fixedCell K H (N H).succ_ne_zero (fun x hx ↦ ?_) hm).false j
    have hle : H ≤ MulAction.stabilizer G x := fun g hg ↦ hx ⟨g, hg⟩
    exact K.skeletonLT_mono (Nat.succ_le_succ (hN.antitone hle)) (hK x)
  · intro m hm hlt
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have h1 := isZero_singularHomology_univ_of_isEmpty_cell_gt (MulAction.fixedPoints H X)
      (ModuleCat.of ℤ ℤ) (d := n) (n := n + 1) (fun k hk ↦ ⟨fun j ↦
        not_hasCoveringDimLT_of_cell (subset_univ (RelCWComplex.openCell k j))
          ((hu.1 hlt).mono (by omega))⟩) n.lt_succ_self
    rw [hn] at hX
    exact not_isZero_of_isFixedSphere hX h1

/-- **A complex with spherical homology of the fixed point sets is a homotopy representation.** The
value of the dimension function at `H` is `n(H) + 1`, where `n(H)` is the dimension of the sphere
`X^H`. -/
theorem ordinary_of_isFixedSphere (hC : HasCellDim X N) (hN : StrictAnti N) (h2 : ∀ H, 2 ≤ N H)
    (hs : ∀ H : Subgroup G, SimplyConnectedSpace (MulAction.fixedPoints H X))
    (hX : ∀ H, IsFixedSphere H X (N H)) : Ordinary X fun H ↦ N H + 1 := by
  obtain ⟨K, hK⟩ := hC
  have := t2Space_of_complex K
  have h0 (H : Subgroup G) : N H ≠ 0 := by have := h2 H; omega
  have hst (H : Subgroup G) := exists_stabilizer_eq hK hN (h0 H) (hX H)
  refine ⟨⟨⟨inferInstance, ⟨K.ofPoint X.smul_pt, N ⊥, ?_⟩, toFinite _, fun H _ ↦ ?_⟩,
    fun H _ ↦ hasExpectedDimension_fixedPoints hK hN (h0 H) (hX H)⟩,
    fun x L _ h ↦ Nat.succ_lt_succ (hN h), fun x y ↦ hst _⟩
  · refine eq_univ_of_forall fun x ↦ ?_
    exact K.skeletonLT_mono (Nat.succ_le_succ (hN.antitone bot_le)) (hK x)
  · obtain ⟨n, hn⟩ : ∃ n, N H = n + 2 := ⟨N H - 2, by have := h2 H; omega⟩
    have hX' : IsFixedSphere H X (n + 2) := hn ▸ hX H
    have := cwType_fixedPoints K H
    obtain ⟨x, hx⟩ := hX'.exists_generator
    rw [hn]
    refine hasIndex_of_homology (hx.map (fixedEquiv H X (n + 1)).symm) fun q hq hqn ↦ ?_
    obtain ⟨q, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have := hX'.subsingleton ((q + 1 : ℕ) : ℤ) fun h ↦ hqn (Int.natCast_inj.1 h)
    exact (fixedEquiv H X q).injective.subsingleton

end TopComb.PointedGSpace
