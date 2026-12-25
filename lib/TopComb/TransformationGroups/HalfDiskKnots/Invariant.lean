module

public import TopComb.TransformationGroups.HalfDiskKnots.Mirror
public import TopComb.TransformationGroups.HalfDiskKnots.Double
public import TopComb.TransformationGroups.KnotSpaceTransfer

/-!
# Families of Gram matrices over the half disk and their doubles

Let `W ⊆ B` be a properly flat connected `(k + 1)`-manifold in the half sphere `B ⊆ ∂D₊^{k+4}`, with
`W - ∂B` orientable. A family `S` of Gram matrices over `D₊^{k+4}` with the strata `W ⊆ B` has the
double `S ∘ f` over the ball `D^{k+4}`, `f` the folding map, with the strata `W ∪ r(W) ⊆ S^{k+3}`.
The invariants of the double at the points of `W ∪ r(W)` are all `±1` if `W(S)` has linear slices
at the points off the flat part of the half disk (`TopComb.IsProperlyFlat.isUnit_doubleDegree`).
Such
families exist (`TopComb.IsProperlyFlat.exists_isGramFamily_isUnit`), and the spaces of two of them
are equivalent over the half disk (`TopComb.IsProperlyFlat.gramSpaceOver_equivalent`). The double of
`W` can have two components; the invariants on both are related by the reflection.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
  Section V.10, p. 285, and Section VI.7, p. 336.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Module Metric TauCeti

namespace TopComb

open AlexanderDuality UpperBall

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-- The collar of the sphere `S^{k+3}` in the ball `D^{k+4}`. -/
abbrev ballDoubleCollar (k : ℕ) : BoundaryCollar (DoubleSphere (k + 1 + 2))
    (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1 + 2 + 1))) 1) :=
  closedBallCollar _

/-- The charts of the interior of the ball. -/
@[implicit_reducible]
def chartedSpaceInteriorBall (k : ℕ) : ChartedSpace (EuclideanSpace ℝ (Fin (k + 1 + 3)))
    ↥(range (ballDoubleCollar k).bottom)ᶜ :=
  have : Nonempty ↥(range (ballDoubleCollar k).bottom)ᶜ := by
    refine ⟨⟨⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩⟩
    rintro ⟨y, hy⟩
    have h : y.1 = 0 := (closedBallCollar_bottom _ y).symm.trans (congrArg Subtype.val hy)
    have h₁ := mem_sphere_zero_iff_norm.1 y.2
    rw [h, norm_zero] at h₁
    exact zero_ne_one h₁
  (isOpenEmbedding_interior_closedBallCollar (EuclideanSpace ℝ (Fin (k + 1 + 2 + 1))))
    |>.singletonChartedSpace

attribute [local instance] chartedSpaceInteriorBall contractibleSpace_closedBall_one

theorem mem_range_ballDoubleCollar {k : ℕ}
    {x : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1 + 2 + 1))) 1} :
    x ∈ range (ballDoubleCollar k).bottom ↔ ‖(x : EuclideanSpace ℝ (Fin (k + 1 + 2 + 1)))‖ = 1 :=
  mem_range_closedBallCollar

/-- The sphere `S^{k+3}` is orientable. -/
theorem nonempty_orientation_sphere (k : ℕ) :
    Nonempty (HomologicalOrientation (DoubleSphere (k + 1 + 2))
      (EuclideanSpace ℝ (Fin (k + 1 + 2))) (k + 1 + 2)) := by
  have : SimplyConnectedSpace (DoubleSphere (k + 1 + 2)) :=
    simplyConnectedSpace_sphere_euclideanSpace (by omega)
  exact HomologicalOrientation.nonempty_of_simplyConnectedSpace finrank_euclideanSpace_fin

namespace IsProperlyFlat

variable {k : ℕ} {W : Set (UpperBall (k + 1 + 2))} (hW : IsProperlyFlat k W)
  {S S' : C(UpperBall (k + 1 + 2), gramCone)}

theorem foldBall_bottom (b : DoubleSphere (k + 1 + 2)) :
    foldBall _ ((ballDoubleCollar k).bottom b) = (foldSphere _ b).1 :=
  Subtype.ext (congrArg foldPt (closedBallCollar_bottom _ b))

include hW

theorem mem_image_ballDoubleCollar {x : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1 + 2 + 1))) 1} :
    x ∈ (ballDoubleCollar k).bottom '' double W ↔ foldBall _ x ∈ W := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [foldBall_bottom]
    exact hb
  · intro h
    have h₀ : foldBall _ x ∈ cap (k + 1 + 2) := hW.subset_cap h
    rw [mem_cap, coe_foldBall, norm_foldPt] at h₀
    obtain ⟨b, rfl⟩ := mem_range_ballDoubleCollar.2 h₀
    exact ⟨b, by rwa [foldBall_bottom] at h, rfl⟩

/-- **The double `S ∘ f`** of a family over the half disk is a family over the ball. -/
theorem isGramFamily_double (h : IsGramFamily (cap _) W S) :
    IsGramFamily (range (ballDoubleCollar k).bottom) ((ballDoubleCollar k).bottom '' double W)
      (S.comp (foldBall _)) :=
  h.comap _ (fun _ => hW.mem_image_ballDoubleCollar) fun x => by
    rw [mem_range_ballDoubleCollar, mem_cap, coe_foldBall, norm_foldPt]

/-- **The restriction to the half disk** of a family over the ball. -/
theorem isGramFamily_restrict {S₁ : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1 + 2 + 1))) 1,
    gramCone)} (h : IsGramFamily (range (ballDoubleCollar k).bottom)
      ((ballDoubleCollar k).bottom '' double W) S₁) :
    IsGramFamily (cap _) W (S₁.comp (inclBall _)) :=
  h.comap _ (fun x => by rw [hW.mem_image_ballDoubleCollar, foldBall_inclBall])
    fun x => by
      rw [mem_range_ballDoubleCollar, mem_cap, coe_inclBall]

omit hW in
/-- The complement of the flat part is open in the ball. -/
theorem isOpenEmbedding_inclBall_compl : IsOpenEmbedding
    ((inclBall (k + 1 + 2)).comp ⟨fun x : ↥(flat (k + 1 + 2))ᶜ => x.1, continuous_subtype_val⟩) :=
    by
  have hc : IsClosedEmbedding (inclBall (k + 1 + 2)) :=
    (inclBall _).continuous.isClosedEmbedding
      (LeftInverse.injective (g := foldBall _) foldBall_inclBall)
  refine ⟨hc.isEmbedding.comp .subtypeVal, ?_⟩
  convert isOpen_lt (f := fun _ : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1 + 2 + 1))) 1 =>
    (0 : ℝ)) (g := fun x => x.1 (Fin.last _)) continuous_const (by fun_prop) using 1
  ext x
  constructor
  · rintro ⟨x, rfl⟩
    exact lt_of_le_of_ne x.1.2.2 (Ne.symm x.2)
  · intro hx
    exact ⟨⟨⟨x, mem_closedBall_zero_iff.1 x.2, le_of_lt hx⟩, ne_of_gt hx⟩, rfl⟩

variable {n : ℕ} (hn : 2 ≤ n)

/-- **Slices off the flat part** can be compared with the slices of a family over the ball with the
same values on the half disk. -/
theorem exists_isLinearSlice_iff {S₁ : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1 + 2 + 1))) 1,
    gramCone)} (h : IsGramFamily (cap _) W S) (hS : S₁.comp (inclBall _) = S)
    {x : UpperBall (k + 1 + 2)} (hx : x ∉ flat _) :
    (∀ p : GramSpace hn S₁, Pullback.fst _ p = inclBall _ x →
      ∃ F : Set (GramSpace hn S₁), IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F) ↔
    ∀ p : GramSpace hn S, Pullback.fst _ p = x →
      ∃ F : Set (GramSpace hn S), IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F := by
  subst hS
  let j : C(↥(flat (k + 1 + 2))ᶜ, UpperBall (k + 1 + 2)) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := isClosed_flat.isOpen_compl.isOpenEmbedding_subtypeVal
  have h₁ := h.comap (A' := j ⁻¹' W) (B' := j ⁻¹' cap _) j (fun _ => Iff.rfl) fun _ => Iff.rfl
  have hj' := isOpenEmbedding_inclBall_compl (k := k)
  have hB := isClosed_cap.preimage j.continuous
  have hA := hW.isClosed.preimage j.continuous
  have hAB : j ⁻¹' W ⊆ j ⁻¹' cap _ := preimage_mono hW.subset_cap
  constructor
  · intro hs p hp
    exact exists_isLinearSlice_transfer hn hj hj' hB hA hAB h₁ h₁ (.inl (.refl _)) (t := ⟨x, hx⟩)
      hs p hp
  · intro hs p hp
    exact exists_isLinearSlice_transfer hn hj' hj hB hA hAB h₁ h₁ (.inl (.refl _)) (t := ⟨x, hx⟩)
      hs p hp

/-! ### The invariants -/

/-- The points of `W` in the double. -/
def liftPt (w : W) : double W :=
  ⟨inclSphere _ ⟨w, hW.subset_cap w.2⟩, by
    rw [mem_double, foldSphere_inclSphere]
    exact w.2⟩

theorem continuous_liftPt : Continuous hW.liftPt := by
  exact ((inclSphere _).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- Every point of the double is a point of `W` or its mirror image. -/
theorem exists_liftPt (a : double W) : ∃ w : W, a = hW.liftPt w ∨
    a = ⟨mirrorSphere _ (hW.liftPt w), (mirrorSphere_mem_double _).2 (hW.liftPt w).2⟩ := by
  refine ⟨⟨(foldSphere _ a.1).1, a.2⟩, ?_⟩
  rcases le_total 0 (a.1.1 (Fin.last _)) with h | h
  · exact .inl (Subtype.ext (Subtype.ext (foldPt_of_nonneg h).symm))
  · refine .inr (Subtype.ext (Subtype.ext ?_))
    change _ = mirrorPt (foldPt a.1.1)
    rw [foldPt_of_nonpos h, mirrorPt_mirrorPt]

/-- `W` has points off the flat part. -/
theorem exists_notMem_flat [Nonempty W] : ∃ w : W, w.1 ∉ flat (k + 1 + 2) := by
  obtain ⟨w⟩ := ‹Nonempty W›
  by_cases h : w.1 ∈ flat (k + 1 + 2)
  · obtain ⟨φ, -, hφW, hφf, -⟩ := hW.boundary _ w.2 h
    exact ⟨⟨_, (hφW ((0, ⟨1, zero_le_one⟩), 0)).2 rfl⟩, fun h => one_ne_zero ((hφf _).1 h)⟩
  · exact ⟨w, h⟩

section Invariants

variable [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) (double W)]
  (oB : HomologicalOrientation (DoubleSphere (k + 1 + 2)) (EuclideanSpace ℝ (Fin (k + 1 + 2)))
    (k + 1 + 2))
  (oA : HomologicalOrientation (double W) (EuclideanSpace ℝ (Fin (k + 1))) (k + 1))

/-- **The invariants of the double of a family** over the half disk. -/
def doubleDegree (h : IsGramFamily (cap _) W S) (a : double W) : ℤ :=
  (ballDoubleCollar k).knotDegree hW.isClosed_double oB oA (hW.isGramFamily_double h) a

/-- **The invariants at mirror images** agree up to a sign that does not depend on the family. -/
theorem exists_unit_doubleDegree (w : W) : ∃ u : ℤˣ, ∀ (S : C(UpperBall (k + 1 + 2), gramCone))
    (h : IsGramFamily (cap _) W S), hW.doubleDegree oB oA h
      ⟨mirrorSphere _ (hW.liftPt w), (mirrorSphere_mem_double _).2 (hW.liftPt w).2⟩ =
        u * hW.doubleDegree oB oA h (hW.liftPt w) := by
  obtain ⟨u, hu⟩ := (ballDoubleCollar k).exists_unit_knotDegree_symm hW.isClosed_double oB oA
    (mirrorSphere _) mirrorSphere_mem_double (hW.liftPt w)
    (hW.isLocallyFlatAt_double (hW.liftPt w).2)
  refine ⟨u, fun S h => hu _ (hW.isGramFamily_double h) fun b => ?_⟩
  change S (foldBall _ _) = S (foldBall _ _)
  rw [foldBall_bottom, foldBall_bottom, foldSphere_mirrorSphere]

/-- The invariants are constant on a connected `W`. -/
theorem doubleDegree_liftPt_eq [PreconnectedSpace W] (h : IsGramFamily (cap _) W S) (w w' : W) :
    hW.doubleDegree oB oA h (hW.liftPt w) = hW.doubleDegree oB oA h (hW.liftPt w') :=
  (((ballDoubleCollar k).isLocallyConstant_circlePairing_meridian oB hW.isClosed_double oA
    k.succ_ne_zero _).comp_continuous hW.continuous_liftPt).apply_eq_of_isPreconnected
      isPreconnected_univ (mem_univ w) (mem_univ w')

/-- If one of the invariants on `W` is `±1`, then all invariants are. -/
theorem isUnit_doubleDegree_of_isUnit [PreconnectedSpace W] (h : IsGramFamily (cap _) W S) {w : W}
    (hw : IsUnit (hW.doubleDegree oB oA h (hW.liftPt w))) (a : double W) :
    IsUnit (hW.doubleDegree oB oA h a) := by
  obtain ⟨w', rfl | rfl⟩ := hW.exists_liftPt a
  · rwa [hW.doubleDegree_liftPt_eq oB oA h w' w]
  · obtain ⟨u, hu⟩ := hW.exists_unit_doubleDegree oB oA w'
    rw [hu S h, hW.doubleDegree_liftPt_eq oB oA h w' w]
    exact u.isUnit.mul hw

/-- **Linear slices give invariants `±1`**: if `W` is connected and `W(S)` has linear slices at the
points off the flat part, then all invariants of the double of `S` are `±1`. -/
theorem isUnit_doubleDegree [ConnectedSpace W] (h : IsGramFamily (cap _) W S)
    (hs : ∀ p : GramSpace hn S, Pullback.fst _ p ∉ flat _ →
      ∃ F : Set (GramSpace hn S), IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F) (a : double W) :
    IsUnit (hW.doubleDegree oB oA h a) := by
  obtain ⟨w, hw⟩ := hW.exists_notMem_flat
  refine hW.isUnit_doubleDegree_of_isUnit oB oA h (w := w) ?_ a
  have hS : (S.comp (foldBall _)).comp (inclBall _) = S :=
    ContinuousMap.ext fun x => congrArg S (foldBall_inclBall x)
  have h₁ := (hW.exists_isLinearSlice_iff hn h hS hw).2 fun p hp => hs p (hp ▸ hw)
  have hb : (ballDoubleCollar k).bottom (hW.liftPt w).1 = inclBall _ w.1 :=
    Subtype.ext (closedBallCollar_bottom _ _)
  have hf : pairGram (0 : FramePair n) = (S.comp (foldBall _)) (inclBall _ w.1) := by
    change _ = (S (foldBall _ _)).1
    rw [foldBall_inclBall, pairGram_zero]
    have h₂ := h.zero _ w.2
    refine Prod.ext h₂.symm (norm_le_zero_iff.1 ?_).symm
    exact (S w.1).2.trans h₂.le
  obtain ⟨F, hF⟩ := h₁ (GramSpace.mk _ 0 hf) rfl
  exact ((ballDoubleCollar k).isLocallyFlatAt_of_gramSpace oB hW.isClosed_double oA hn
    (hW.isGramFamily_double h) (p := GramSpace.mk _ 0 hf) hb.symm hF).2

/-- **Invariants `±1` give linear slices** off the flat part. -/
theorem exists_isLinearSlice_of_isUnit (h : IsGramFamily (cap _) W S)
    (hu : ∀ a, IsUnit (hW.doubleDegree oB oA h a)) (p : GramSpace hn S)
    (hp : Pullback.fst _ p ∉ flat _) :
    ∃ F : Set (GramSpace hn S), IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F := by
  have hS : (S.comp (foldBall _)).comp (inclBall _) = S :=
    ContinuousMap.ext fun x => congrArg S (foldBall_inclBall x)
  have : T2Space (GramSpace hn (S.comp (foldBall (k + 1 + 2)))) :=
    inferInstanceAs (T2Space (Subtype _))
  refine (hW.exists_isLinearSlice_iff hn h hS hp).1 (fun q _ => ?_) p rfl
  exact (ballDoubleCollar k).exists_isLinearSlice_of_isAmenable oB hW.isClosed_double oA hn
    (gramSpaceOver hn _ ((hW.isGramFamily_double h).knotStructure_eq (n := n)))
    ⟨_, hW.isGramFamily_double h, ⟨.refl _ _, fun _ => rfl⟩, hu⟩
    fun a _ => hW.isLocallyFlatAt_double a.2

/-- **Existence of families with invariants `±1`.** -/
theorem exists_isGramFamily_isUnit [ConnectedSpace W] :
    ∃ (S : C(UpperBall (k + 1 + 2), gramCone)) (h : IsGramFamily (cap _) W S),
      ∀ a, IsUnit (hW.doubleDegree oB oA h a) := by
  obtain ⟨S₁, h₁, hS₁⟩ := (ballDoubleCollar k).exists_gramFamily_values hW.isClosed_double oB oA
    k.succ_ne_zero (LocallyConstant.const _ 1)
  have h := hW.isGramFamily_restrict h₁
  refine ⟨_, h, hW.isUnit_doubleDegree le_rfl oB oA h fun p hp => ?_⟩
  have : T2Space (GramSpace le_rfl S₁) := inferInstanceAs (T2Space (Subtype _))
  refine (hW.exists_isLinearSlice_iff (S₁ := S₁) le_rfl h rfl hp).1 (fun q _ => ?_) p rfl
  exact (ballDoubleCollar k).exists_isLinearSlice_of_isAmenable oB hW.isClosed_double oA le_rfl
    (gramSpaceOver le_rfl S₁ (h₁.knotStructure_eq (n := 2)))
    ⟨S₁, h₁, ⟨.refl _ _, fun _ => rfl⟩, fun a => (hS₁ a) ▸ isUnit_one⟩
    fun a _ => hW.isLocallyFlatAt_double a.2

omit [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) (double W)] in
/-- Homotopies of the angles of the doubles give homotopies of the angles over the half disk. -/
theorem gramAngle_double_comp :
    ∃ ρ : C(↥(cap (k + 1 + 2) \ W), ↥(range (ballDoubleCollar k).bottom \
      (ballDoubleCollar k).bottom '' double W)), ∀ (S : C(UpperBall (k + 1 + 2), gramCone))
        (h : IsGramFamily (cap _) W S),
          (gramAngle (hW.isGramFamily_double h)).comp ρ = gramAngle h := by
  refine ⟨⟨fun x => ⟨inclBall _ x.1, mem_range_ballDoubleCollar.2 x.2.1, fun hx => x.2.2 ?_⟩,
    by fun_prop⟩, fun S h => ContinuousMap.ext fun x => Subtype.ext ?_⟩
  · rwa [hW.mem_image_ballDoubleCollar, foldBall_inclBall] at hx
  · refine Eq.trans ?_ (coe_gramAngle h x).symm
    refine (coe_gramAngle (hW.isGramFamily_double h) _).trans ?_
    exact congrArg (fun y => (S y).1.2 / ((S y).1.1 : ℂ)) (foldBall_inclBall x.1)

/-- **Uniqueness**: the spaces of two families over the half disk with invariants `±1` are
equivalent over the half disk, if `W` is connected. -/
theorem gramSpaceOver_equivalent [ConnectedSpace W] (h : IsGramFamily (cap _) W S)
    (h' : IsGramFamily (cap _) W S') (hu : ∀ a, IsUnit (hW.doubleDegree oB oA h a))
    (hu' : ∀ a, IsUnit (hW.doubleDegree oB oA h' a)) :
    (gramSpaceOver hn S (h.knotStructure_eq (n := n))).Equivalent
      (gramSpaceOver hn S' (h'.knotStructure_eq (n := n))) := by
  obtain ⟨w⟩ : Nonempty W := inferInstance
  have key (ε : ℤ) (hε : hW.doubleDegree oB oA h' (hW.liftPt w) =
      ε * hW.doubleDegree oB oA h (hW.liftPt w)) (a) :
      hW.doubleDegree oB oA h' a = ε * hW.doubleDegree oB oA h a := by
    obtain ⟨w', rfl | rfl⟩ := hW.exists_liftPt a
    · rw [hW.doubleDegree_liftPt_eq oB oA h' w' w, hε, hW.doubleDegree_liftPt_eq oB oA h w' w]
    · obtain ⟨u, hu⟩ := hW.exists_unit_doubleDegree oB oA w'
      rw [hu S h, hu S' h', hW.doubleDegree_liftPt_eq oB oA h' w' w, hε,
        hW.doubleDegree_liftPt_eq oB oA h w' w, mul_left_comm]
  have hd : (∀ a, hW.doubleDegree oB oA h' a = hW.doubleDegree oB oA h a) ∨
      ∀ a, hW.doubleDegree oB oA h' a = -hW.doubleDegree oB oA h a := by
    rcases Int.isUnit_eq_or_eq_neg (hu' (hW.liftPt w)) (hu (hW.liftPt w)) with h₁ | h₁
    · exact .inl fun a => (key 1 (by rw [h₁, one_mul]) a).trans (one_mul _)
    · exact .inr fun a => (key (-1) (by rw [h₁, neg_one_mul]) a).trans (neg_one_mul _)
  have e := ((ballDoubleCollar k).gramSpaceOver_equivalent_iff hW.isClosed_double oB oA hn
    (hW.isGramFamily_double h) (hW.isGramFamily_double h')).2 hd
  have := (ballDoubleCollar k).contractibleSpace_interior
  have := (ballDoubleCollar k).contractibleSpace_compl (double W)
  have hh := homotopic_of_gramSpaceOver_equivalent hn (image_subset_range _ _)
    (isPreconnected_iff_preconnectedSpace.2 inferInstance) (hW.isGramFamily_double h)
    (hW.isGramFamily_double h') e
  obtain ⟨ρ, hρ⟩ := hW.gramAngle_double_comp
  refine gramSpaceOver_equivalent_of_homotopic hn isClosed_cap hW.isClosed hW.subset_cap h h' ?_
  rw [← hρ S h, ← hρ S' h']
  exact hh.imp (fun H => H.comp (.refl ρ)) fun H => H.comp (.refl ρ)

include oB oA in
/-- **The complement `B - W` is connected.** -/
theorem connectedSpace_compl : ConnectedSpace ↥(Subtype.val ⁻¹' W : Set (cap (k + 1 + 2)))ᶜ := by
  have := (ballDoubleCollar k).pathConnectedSpace_compl hW.isClosed_double oB oA
  let f : complOpens hW.isClosed_double → ↥(Subtype.val ⁻¹' W : Set (cap (k + 1 + 2)))ᶜ :=
    fun x => ⟨foldSphere _ x.1, x.2⟩
  have hf : Surjective f := fun b => by
    refine ⟨⟨inclSphere _ b.1, fun h => b.2 ?_⟩, Subtype.ext (foldSphere_inclSphere _)⟩
    have h' : (foldSphere _ (inclSphere _ b.1)).1 ∈ W := h
    rwa [foldSphere_inclSphere] at h'
  exact hf.connectedSpace (((foldSphere _).continuous.comp continuous_subtype_val).subtype_mk _)

end Invariants

/-! ### Spaces over the half disk -/

/-- **Every `O(n)`-space over the half disk** with the orbit types given by `W ⊆ B` is `W(S)` for a
family `S` of Gram matrices. -/
theorem exists_family
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) ↥(W \ flat (k + 1 + 2))]
    (o : HomologicalOrientation ↥(W \ flat (k + 1 + 2)) (EuclideanSpace ℝ (Fin (k + 1))) (k + 1))
    {M : Type} [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
    (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M) :
    ∃ (S : C(UpperBall (k + 1 + 2), gramCone)) (h : IsGramFamily (cap _) W S),
      s.Equivalent (gramSpaceOver hn S (h.knotStructure_eq (n := n))) := by
  obtain ⟨_, ⟨oA⟩⟩ := hW.exists_orientation_double o
  obtain ⟨oB⟩ := nonempty_orientation_sphere k
  have := hW.connectedSpace_compl oB oA
  have hb (b : cap (k + 1 + 2)) : (capCollar _).bottom b = b := capCollar_bottom b
  have key {P Q : Set (UpperBall (k + 1 + 2))} (hP : range (capCollar _).bottom = P)
      (hQ : (capCollar _).bottom '' (Subtype.val ⁻¹' W) = Q)
      (s : SpaceOver (knotStructure n P Q) M) : ∃ (S : C(UpperBall (k + 1 + 2), gramCone))
      (h : IsGramFamily P Q S),
        s.Equivalent (gramSpaceOver hn S (h.knotStructure_eq (n := n))) := by
    subst hP hQ
    exact exists_gramSpaceOver_equivalent hn (capCollar _)
      (hW.isClosed.preimage continuous_subtype_val) s
  exact key range_capCollar_bottom (by
    rw [funext hb]
    exact (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 hW.subset_cap)) s

end IsProperlyFlat

end TopComb
