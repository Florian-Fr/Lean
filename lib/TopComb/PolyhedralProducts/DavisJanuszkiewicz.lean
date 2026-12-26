module

public import TopComb.AlexanderSpanier.StageComparison
public import TopComb.ClassifyingSpaces.Circle.TorusRing
public import TopComb.PolyhedralProducts.FaceRingCohomology

/-!
# The Davis–Januszkiewicz space and its cohomology ring

Let `K` be a simplicial complex on a finite set `ι`. The Davis–Januszkiewicz space of `K` is the
polyhedral product `(BS¹, b)^K`, a subspace of the classifying space `(BS¹)^ι` of the torus
`(S¹)^ι`. Here `BS¹`, which is a model of the infinite complex projective space, is Milnor's
classifying space, and `b` is the orbit of a vertex of the join.

For every commutative ring `K₀` the cohomology ring of the Davis–Januszkiewicz space is the face
ring `K₀[K]`, with the variables in degree two.

## Main statements

* `isContractionNhd_base`: in Milnor's classifying space `BG` of a topological group, the points
  whose weight at the first vertex is greater than `1/2` form a neighbourhood of the base point that
  contracts to it.
* `davisJanuszkiewiczSpace`: the Davis–Januszkiewicz space.
* `davisJanuszkiewiczRingEquiv`, `davisJanuszkiewiczRingEquiv_X`: the isomorphism of the face ring
  with the cohomology ring.
* `surjective_ringPull_davisJanuszkiewiczSpace`: the restriction from the cohomology of `(BS¹)^ι` is
  surjective.

## References

* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, 1991.
* V. M. Buchstaber, T. E. Panov, *Toric Topology*, 2015.
-/

@[expose] public section

open Set CategoryTheory TauCeti PreAbstractSimplicialComplex MulAction
open scoped unitInterval
open TopComb.JoinStages (vertexPoint vertexWeight weight_vertexPoint_self)

namespace TopComb.PolyhedralProducts

/-! ### The contraction of a neighbourhood of a vertex -/

section Shrink

variable {L : Type*}

/-- The factor `1 - s min(1, 2 w)` for the weights different from the first one. -/
noncomputable def shrinkFactor (s w : ℝ) : ℝ := 1 - s * min 1 (2 * w)

/-- The sum of the weights before the normalization. -/
noncomputable def shrinkTotal (s w : ℝ) : ℝ := w + shrinkFactor s w * (1 - w)

theorem shrinkFactor_mem {s w : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hw : 0 ≤ w) :
    shrinkFactor s w ∈ Icc (0 : ℝ) 1 := by
  have h₀ : 0 ≤ min 1 (2 * w) := le_min zero_le_one (by linarith)
  have h₁ : min 1 (2 * w) ≤ 1 := min_le_left _ _
  constructor
  · have := (mul_le_of_le_one_left h₀ hs.2).trans h₁
    unfold shrinkFactor
    linarith
  · have := mul_nonneg hs.1 h₀
    unfold shrinkFactor
    linarith

theorem shrinkTotal_pos {s w : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    0 < shrinkTotal s w := by
  have h := shrinkFactor_mem hs hw
  rcases hw.eq_or_lt with rfl | hw₀
  · simp [shrinkTotal, shrinkFactor]
  · have := mul_nonneg h.1 (sub_nonneg.mpr hw')
    unfold shrinkTotal
    linarith

theorem shrinkTotal_le_one {s w : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    shrinkTotal s w ≤ 1 := by
  have := mul_le_of_le_one_left (sub_nonneg.mpr hw') (shrinkFactor_mem hs hw).2
  unfold shrinkTotal
  linarith

theorem weight_le_one (x : MilnorJoin L) (n : ℕ) : x.weight n ≤ 1 :=
  le_hasSum x.sum n fun m _ => x.nonneg m

/-- The weights of the deformed point. -/
noncomputable def shrinkWeight (s : I) (x : MilnorJoin L) (n : ℕ) : ℝ :=
  (shrinkFactor s (x.weight 0) * x.weight n +
    if n = 0 then (1 - shrinkFactor s (x.weight 0)) * x.weight 0 else 0) /
      shrinkTotal s (x.weight 0)

theorem shrinkWeight_nonneg (s : I) (x : MilnorJoin L) (n : ℕ) : 0 ≤ shrinkWeight s x n := by
  have h := shrinkFactor_mem s.2 (x.nonneg 0)
  refine div_nonneg (add_nonneg (mul_nonneg h.1 (x.nonneg n)) ?_)
    (shrinkTotal_pos s.2 (x.nonneg 0) (weight_le_one x 0)).le
  split_ifs
  · exact mul_nonneg (sub_nonneg.mpr h.2) (x.nonneg 0)
  · exact le_rfl

theorem weight_pos_of_shrinkWeight_pos {s : I} {x : MilnorJoin L} {n : ℕ}
    (h : 0 < shrinkWeight s x n) : 0 < x.weight n := by
  refine (x.nonneg n).lt_of_ne' fun h₀ => h.ne' ?_
  unfold shrinkWeight
  by_cases hn : n = 0
  · subst hn
    simp [h₀]
  · simp [h₀, hn]

/-- The deformation of the join that increases the weight of the first vertex. -/
noncomputable def shrink (s : I) (x : MilnorJoin L) : MilnorJoin L where
  weight := shrinkWeight s x
  nonneg := shrinkWeight_nonneg s x
  finite := x.finite.subset fun n hn => (weight_pos_of_shrinkWeight_pos
    ((shrinkWeight_nonneg s x n).lt_of_ne' hn)).ne'
  sum := by
    have h := ((x.sum.mul_left (shrinkFactor s (x.weight 0))).add
      (hasSum_ite_eq 0 ((1 - shrinkFactor s (x.weight 0)) * x.weight 0))).div_const
        (shrinkTotal s (x.weight 0))
    have h₁ : (shrinkFactor s (x.weight 0) * 1 + (1 - shrinkFactor s (x.weight 0)) * x.weight 0) /
        shrinkTotal s (x.weight 0) = 1 := by
      rw [div_eq_one_iff_eq (shrinkTotal_pos s.2 (x.nonneg 0) (weight_le_one x 0)).ne',
        shrinkTotal]
      ring
    rwa [h₁] at h
  label n h := x.label n (weight_pos_of_shrinkWeight_pos h)

theorem shrink_zero (x : MilnorJoin L) : shrink 0 x = x := by
  refine MilnorJoin.ext (fun n => ?_) fun _ _ _ => rfl
  change shrinkWeight 0 x n = x.weight n
  simp [shrinkWeight, shrinkFactor, shrinkTotal]

/-- The weight of the first vertex does not decrease. -/
theorem le_weight_shrink (s : I) (x : MilnorJoin L) : x.weight 0 ≤ (shrink s x).weight 0 := by
  change x.weight 0 ≤ shrinkWeight s x 0
  rw [shrinkWeight, ite_eq_left rfl, le_div_iff₀
    (shrinkTotal_pos s.2 (x.nonneg 0) (weight_le_one x 0))]
  have := mul_le_of_le_one_right (x.nonneg 0)
    (shrinkTotal_le_one s.2 (x.nonneg 0) (weight_le_one x 0))
  linarith

/-- At the end of the deformation the points of weight at least `1/2` are carried to the first
vertex. -/
theorem weight_shrink_one {x : MilnorJoin L} (h : 1 / 2 ≤ x.weight 0) :
    (shrink 1 x).weight 0 = 1 := by
  change shrinkWeight 1 x 0 = 1
  have h₁ : shrinkFactor ((1 : I) : ℝ) (x.weight 0) = 0 := by
    rw [shrinkFactor, min_eq_left (by linarith), Icc.coe_one]
    norm_num
  rw [shrinkWeight, shrinkTotal, h₁, ite_eq_left rfl]
  simp only [zero_mul, zero_add, sub_zero, one_mul, add_zero]
  exact div_self (by linarith)

theorem continuous_shrink [TopologicalSpace L] :
    Continuous fun p : I × MilnorJoin L => shrink p.1 p.2 := by
  have hw (n : ℕ) : Continuous fun p : I × MilnorJoin L => p.2.weight n :=
    (MilnorJoin.continuous_weight n).comp continuous_snd
  have hs : Continuous fun p : I × MilnorJoin L => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hf : Continuous fun p : I × MilnorJoin L => shrinkFactor p.1 (p.2.weight 0) :=
    continuous_const.sub (hs.mul (continuous_const.min (continuous_const.mul (hw 0))))
  refine MilnorJoin.continuous (fun n => ?_) fun n => ?_
  · refine Continuous.div ((hf.mul (hw n)).add ?_) ((hw 0).add (hf.mul (continuous_const.sub
      (hw 0)))) fun p => (shrinkTotal_pos p.1.2 (p.2.nonneg 0) (weight_le_one p.2 0)).ne'
    by_cases hn : n = 0
    · simp only [hn, ite_true]
      exact (continuous_const.sub hf).mul (hw 0)
    · simp only [hn, ite_false]
      exact continuous_const
  · exact (MilnorJoin.continuous_label n).comp
      (f := fun p : {p : I × MilnorJoin L // 0 < (shrink p.1 p.2).weight n} =>
        (⟨p.1.2, weight_pos_of_shrinkWeight_pos p.2⟩ : {x : MilnorJoin L // 0 < x.weight n}))
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

end Shrink

/-! ### Milnor's classifying space -/

section Base

variable {G : Type*} [Group G]

theorem shrink_smul (s : I) (g : G) (x : MilnorJoin G) : shrink s (g • x) = g • shrink s x := rfl

variable (G) in
/-- The base point of the classifying space. -/
noncomputable def basePoint : MilnorJoin.Base G := Quotient.mk _ (vertexPoint 0 1)

/-- The points of weight one at the first vertex form one orbit. -/
theorem mk_eq_basePoint {x : MilnorJoin G} (h : x.weight 0 = 1) :
    (Quotient.mk _ x : MilnorJoin.Base G) = basePoint G := by
  have h₀ : ∀ n ≠ 0, x.weight n = 0 := fun n hn => by
    have h₁ := sum_le_hasSum {0, n} (fun m _ => x.nonneg m) x.sum
    rw [Finset.sum_pair hn.symm, h] at h₁
    linarith [x.nonneg n]
  have h₁ : 0 < x.weight 0 := by rw [h]; exact one_pos
  refine Quotient.sound ⟨x.label 0 h₁, MilnorJoin.ext (fun n => ?_) fun n hx hy => ?_⟩
  · change vertexWeight 0 n = x.weight n
    unfold vertexWeight
    split_ifs with hn
    · rw [hn, h]
    · exact (h₀ n hn).symm
  · obtain rfl : n = 0 := by
      by_contra hn
      exact hy.ne' (h₀ n hn)
    exact mul_one _

/-- The deformation of the classifying space. -/
noncomputable def baseShrink (s : I) : MilnorJoin.Base G → MilnorJoin.Base G :=
  Quotient.map (shrink s) (by rintro x y ⟨g, rfl⟩; exact ⟨g, rfl⟩)

/-- The weight of the first vertex on the classifying space. -/
noncomputable def firstWeight : MilnorJoin.Base G → ℝ :=
  Quotient.lift (fun x => x.weight 0) (by rintro x y ⟨g, rfl⟩; rfl)

theorem firstWeight_basePoint : firstWeight (basePoint G) = 1 := by
  exact weight_vertexPoint_self 0 1

theorem firstWeight_le_baseShrink (s : I) (x : MilnorJoin.Base G) :
    firstWeight x ≤ firstWeight (baseShrink s x) := by
  induction x using Quotient.inductionOn with
  | h x => exact le_weight_shrink s x

theorem baseShrink_basePoint (s : I) : baseShrink s (basePoint G) = basePoint G := by
  refine mk_eq_basePoint (x := shrink s (vertexPoint 0 1)) (le_antisymm (weight_le_one _ 0) ?_)
  exact (firstWeight_basePoint (G := G)).ge.trans (le_weight_shrink s (vertexPoint 0 1))

variable [TopologicalSpace G]

theorem continuous_firstWeight : Continuous (firstWeight : MilnorJoin.Base G → ℝ) :=
  (MilnorJoin.continuous_weight 0).quotient_lift _

theorem continuous_baseShrink [IsTopologicalGroup G] :
    Continuous fun p : I × MilnorJoin.Base G => baseShrink p.1 p.2 := by
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G (MilnorJoin G))) :=
    isOpenQuotientMap_quotientMk
  refine (IsOpenQuotientMap.id.prodMap hq).isQuotientMap.continuous_iff.mpr ?_
  exact continuous_quotient_mk'.comp continuous_shrink

variable (G) in
/-- **A contractible neighbourhood of the base point.** In Milnor's classifying space the points
whose weight at the first vertex is greater than `1/2` form an open neighbourhood of the base point
that a deformation shrinks to it. -/
theorem isContractionNhd_base [IsTopologicalGroup G] :
    IsContractionNhd {x : MilnorJoin.Base G | 1 / 2 < firstWeight x} (basePoint G) := by
  refine ⟨isOpen_lt continuous_const continuous_firstWeight, ?_,
    ⟨baseShrink 1, continuous_baseShrink.comp (continuous_const.prodMk continuous_id)⟩, ?_,
    ⟨⟨⟨⟨fun p => baseShrink (unitInterval.symm p.1) p.2, continuous_baseShrink.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩, ?_, ?_⟩, ?_⟩⟩⟩
  · rw [mem_ofPred_eq, firstWeight_basePoint]
    norm_num
  · intro x hx
    induction x using Quotient.inductionOn with
    | h x => exact mk_eq_basePoint (weight_shrink_one (le_of_lt hx))
  · intro x
    change baseShrink (unitInterval.symm 0) x = baseShrink 1 x
    rw [unitInterval.symm_zero]
  · intro x
    change baseShrink (unitInterval.symm 1) x = x
    rw [unitInterval.symm_one]
    induction x using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (shrink_zero x)
  · exact fun t => ⟨fun x hx => lt_of_lt_of_le hx (firstWeight_le_baseShrink _ x),
      baseShrink_basePoint _⟩

end Base

/-! ### The Davis–Januszkiewicz space -/

section Space

variable {ι : Type} [Fintype ι] (K : PreAbstractSimplicialComplex ι) (K₀ : Type) [CommRing K₀]

/-- **The Davis–Januszkiewicz space** of a simplicial complex `K`: the polyhedral product
`(BS¹, b)^K`. -/
noncomputable abbrev davisJanuszkiewiczSpace {ι : Type} (K : PreAbstractSimplicialComplex ι) :
    Set (ι → MilnorJoin.Base Circle) :=
  polyhedralProduct K fun _ => {basePoint Circle}

omit [Fintype ι] in
/-- The variables of a polynomial presentation of the cohomology ring of a power can be renamed. -/
theorem exists_powerRingEquiv_of_equiv {κ Y : Type} [TopologicalSpace Y] (f : ι ≃ κ)
    (c : CohomologyRing K₀ (TopCat.of Y))
    (e : MvPolynomial κ K₀ ≃ₐ[K₀] CohomologyRing K₀ (TopCat.of (κ → Y)))
    (he : ∀ i, e (MvPolynomial.X i) = ringPull K₀ (ContinuousMap.eval i : C(κ → Y, Y)) c) :
    ∃ e' : MvPolynomial ι K₀ ≃ₐ[K₀] CohomologyRing K₀ (TopCat.of (ι → Y)),
      ∀ i, e' (MvPolynomial.X i) = ringPull K₀ (ContinuousMap.eval i : C(ι → Y, Y)) c := by
  let h : ContinuousMap.HomotopyEquiv (ι → Y) (κ → Y) :=
    (Homeomorph.piCongrLeft (Y := fun _ => Y) f).toHomotopyEquiv
  let q : CohomologyRing K₀ (TopCat.of (κ → Y)) ≃ₐ[K₀] CohomologyRing K₀ (TopCat.of (ι → Y)) :=
    AlgEquiv.ofBijective (ringPull K₀ h.toFun) (bijective_ringPull K₀ h)
  refine ⟨((MvPolynomial.renameEquiv K₀ f).trans e).trans q, fun i => ?_⟩
  change ringPull K₀ h.toFun (e (MvPolynomial.rename f (MvPolynomial.X i))) = _
  rw [MvPolynomial.rename_X, he, ← ringPull_comp]
  exact congrArg (fun u => ringPull K₀ u c) (ContinuousMap.ext fun x =>
    Equiv.piCongrLeft_apply_apply (fun _ => Y) f x i)

variable (ι) in
/-- The cohomology ring of a power of `BS¹` with an arbitrary finite index set. -/
theorem exists_circlePowerRingEquiv_fintype :
    ∃ e : MvPolynomial ι K₀ ≃ₐ[K₀] CohomologyRing K₀ (TopCat.of (ι → MilnorJoin.Base Circle)),
      ∀ i, e (MvPolynomial.X i) =
        ringPull K₀ (ContinuousMap.eval i : C(ι → MilnorJoin.Base Circle, MilnorJoin.Base Circle))
          (cohomologyOf 2 (circleChern K₀)) := by
  obtain ⟨e, he⟩ := exists_circlePowerRingEquiv K₀ (Fintype.card ι)
  exact exists_powerRingEquiv_of_equiv K₀ (Fintype.equivFin ι) _ e fun i =>
    (he i).trans (cohomologyRingMap_of _ _ _).symm

/-- **The cohomology ring of the Davis–Januszkiewicz space is the face ring** (M. W. Davis and
T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, 1991), for every
simplicial complex on a finite set and every commutative ring of coefficients. -/
noncomputable def davisJanuszkiewiczRingEquiv [DecidableEq ι] :
    K.StanleyReisnerRing K₀ ≃ₐ[K₀] CohomologyRing K₀ (TopCat.of (davisJanuszkiewiczSpace K)) :=
  faceRingEquiv K (fun _ => isContractionNhd_base Circle)
    (exists_circlePowerRingEquiv_fintype ι K₀).choose (d := fun _ => 2) (fun _ => two_ne_zero)
    (fun _ => circleChern K₀) (exists_circlePowerRingEquiv_fintype ι K₀).choose_spec

/-- The isomorphism maps the variable of the vertex `i` to the pullback of the generator of
`H²(BS¹)` along the `i`-th coordinate. -/
theorem davisJanuszkiewiczRingEquiv_X [DecidableEq ι] (i : ι) :
    davisJanuszkiewiczRingEquiv K K₀ (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
      ringPull K₀ ((ContinuousMap.eval i).comp
        (ContinuousMap.subtypeVal (davisJanuszkiewiczSpace K))) (cohomologyOf 2 (circleChern K₀)) :=
  faceRingEquiv_X K (fun _ => isContractionNhd_base Circle)
    (exists_circlePowerRingEquiv_fintype ι K₀).choose (d := fun _ => 2) (fun _ => two_ne_zero)
    (fun _ => circleChern K₀) (exists_circlePowerRingEquiv_fintype ι K₀).choose_spec i

/-- The restriction from the cohomology of `(BS¹)^ι` to that of the Davis–Januszkiewicz space is
surjective. -/
theorem surjective_ringPull_davisJanuszkiewiczSpace :
    Function.Surjective (ringPull K₀ (ContinuousMap.subtypeVal (davisJanuszkiewiczSpace K))) := by
  classical
  intro z
  obtain ⟨p, hp⟩ := (restrictsToFaceRing K (fun _ => isContractionNhd_base Circle)
    (exists_circlePowerRingEquiv_fintype ι K₀).choose (d := fun _ => 2) (fun _ => two_ne_zero)
    (fun _ => circleChern K₀) (exists_circlePowerRingEquiv_fintype ι K₀).choose_spec).1 z
  exact ⟨_, hp⟩

end Space

end TopComb.PolyhedralProducts
