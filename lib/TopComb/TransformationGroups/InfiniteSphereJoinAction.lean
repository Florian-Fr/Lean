module

public import TopComb.TransformationGroups.InfiniteSphereJoinTopology
public import TopComb.Cech.InfiniteSphere
public import TopComb.Cech.FiniteDisjointUnion
public import TopComb.TransformationGroups.BrieskornRoundSphere

/-!
# The spaces `S^∞ * K` and `(S^∞ * K) × Sⁿ`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), remark after
Corollary III.7.15 (p. 148): the assumption that the spaces are finitistic is essential in Section
III.7. The infinite sphere `S^∞` carries a free involution and is contractible; so, for any `K`,
the join `S^∞ * K` is contractible and carries an involution with fixed set `K` and orbit space
`P^∞ * K`, and `(S^∞ * K) × Sⁿ` is a homology `n`-sphere and carries an involution with fixed set
`K × Sⁿ`.

For a `G`-space `X` and a space `K`, `TopComb.LeftJoin X K` is the join `X * K` with the Milnor
topology (`TopComb.MilnorJoinPair`), on which `G` acts by `g ((1 - t) x, t y) = ((1 - t) g x, t y)`.

* `LeftJoin.fixedHomeomorph`: if `X` has no fixed points, the fixed set of `X * K` is `K`, the set
  `t = 1`;
* `LeftJoin.orbitHomeomorph`: `(X * K)/G ≅ (X/G) * K`;
* `LeftJoin.zeroHomeomorph`: `X` is the closed subspace `t = 0`; so `X * K` and `(X * K) × T`,
  for nonempty `T`, are not finitistic if `X` is not (`LeftJoin.not_finitistic`,
  `LeftJoin.not_finitistic_prod`);
* `LeftJoin.prodHomotopyEquiv`: `(X * K) × T ≃ T` for contractible `X`, by the projection;
* `Cech.IsIntCohomologySphere.of_homotopyEquiv`: homotopy equivalent paracompact Hausdorff spaces
  are integral Čech cohomology `n`-spheres simultaneously;
* `Cech.isIntCohomologySphere_euclideanSphere`: the unit sphere of `ℝⁿ⁺¹` is an integral Čech
  cohomology `n`-sphere for every `n ≥ 0`; for `n = 0` it is a space of two points;
* `LeftJoin.isIntCohomologySphere_prod`: for contractible `X`, `(X * K) × Sⁿ` is an integral Čech
  cohomology `n`-sphere;
* `LeftJoin.prodFixedHomeomorph`: the map `(z, v) ↦ (g z, v)` of `(X * K) × T` has the fixed set
  `K × T`, if `g` has no fixed points on `X`;
* the antipodal action of `ℤ₂ = {1, -1}` on `S^∞` (`Cech.infiniteSphere_neg_one_smul`).
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval

namespace TopComb

universe u v w

/-! ### The join with an action on one factor -/

/-- **The join `X * K` of a `G`-space `X` with a space `K` on which `G` acts trivially**, with the
Milnor topology. -/
def LeftJoin (X : Type u) (K : Type w) : Type (max u w) := MilnorJoinPair X K

namespace LeftJoin

variable {X : Type u} {K : Type w}

instance [TopologicalSpace X] [TopologicalSpace K] : TopologicalSpace (LeftJoin X K) :=
  inferInstanceAs (TopologicalSpace (MilnorJoinPair X K))

instance [TopologicalSpace X] [TopologicalSpace K] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace.MetrizableSpace K] : TopologicalSpace.MetrizableSpace (LeftJoin X K) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (MilnorJoinPair X K))

/-- The point `((1 - t) x, t y)` of `X * K`; `x` is needed only for `t < 1`, `y` only for
`t > 0`. -/
def mk (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : 0 < 1 - t → X) (y : 0 < t → K) : LeftJoin X K :=
  MilnorJoinPair.pair t h0 h1 x y

/-- The coordinate `t` of `((1 - t) x, t y)`. -/
def weight (z : LeftJoin X K) : ℝ := IndexedMilnorJoin.weight z true

/-- The coordinate `x` of `((1 - t) x, t y)`, for `t < 1`. -/
def fst (z : LeftJoin X K) (h : 0 < 1 - z.weight) : X := MilnorJoinPair.fst z h

/-- The coordinate `y` of `((1 - t) x, t y)`, for `t > 0`. -/
def snd (z : LeftJoin X K) (h : 0 < z.weight) : K := MilnorJoinPair.snd z h

theorem weight_nonneg (z : LeftJoin X K) : 0 ≤ z.weight := IndexedMilnorJoin.nonneg z true

theorem weight_le_one (z : LeftJoin X K) : z.weight ≤ 1 := IndexedMilnorJoin.weight_le_one z true

@[simp] theorem weight_mk (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : 0 < 1 - t → X) (y : 0 < t → K) :
    (mk t h0 h1 x y).weight = t := rfl

@[simp] theorem fst_mk (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : 0 < 1 - t → X) (y : 0 < t → K)
    (h) : (mk t h0 h1 x y).fst h = x h := rfl

@[simp] theorem snd_mk (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : 0 < 1 - t → X) (y : 0 < t → K)
    (h) : (mk t h0 h1 x y).snd h = y h := rfl

theorem ext {z z' : LeftJoin X K} (hw : z.weight = z'.weight) (hx : ∀ h h', z.fst h = z'.fst h')
    (hy : ∀ h h', z.snd h = z'.snd h') : z = z' :=
  MilnorJoinPair.ext' hw hx hy

section Topology

variable [TopologicalSpace X] [TopologicalSpace K]

theorem continuous_weight : Continuous (weight : LeftJoin X K → ℝ) :=
  IndexedMilnorJoin.continuous_weight true

/-- **The set `t = 0` of the join `X * K` is `X`**, by `((1 - t) x, t y) ↦ x`. -/
def zeroHomeomorph : X ≃ₜ {z : LeftJoin X K | z.weight = 0} where
  toFun x := ⟨mk 0 le_rfl zero_le_one (fun _ => x) fun h => absurd h (lt_irrefl _), rfl⟩
  invFun z := z.1.fst (by rw [z.2, sub_zero]; exact one_pos)
  left_inv _ := rfl
  right_inv z := Subtype.ext <| ext (Eq.symm z.2) (fun _ _ => rfl)
    fun h _ => absurd h (lt_irrefl _)
  continuous_toFun := by
    refine Continuous.subtype_mk (MilnorJoinPair.continuous_pair continuous_const
      continuous_subtype_val ?_) _
    have : IsEmpty {_x : X // (0 : ℝ) < 0} := ⟨fun x => lt_irrefl _ x.2⟩
    exact continuous_of_const fun x => isEmptyElim x
  continuous_invFun := by
    refine MilnorJoinPair.continuous_fst.comp
      (f := fun z : {z : LeftJoin X K | z.weight = 0} =>
        (⟨z.1, sub_pos.2 (z.2.trans_lt one_pos)⟩ :
          {z : MilnorJoinPair X K // 0 < 1 - z.weight true})) ?_
    exact continuous_subtype_val.subtype_mk _

/-- **The set `t = 1` of the join `X * K` is `K`**, by `((1 - t) x, t y) ↦ y`. -/
def oneHomeomorph : K ≃ₜ {z : LeftJoin X K | z.weight = 1} where
  toFun y := ⟨mk 1 zero_le_one le_rfl (fun h => absurd h (by simp)) fun _ => y, rfl⟩
  invFun z := z.1.snd (by rw [z.2]; exact one_pos)
  left_inv _ := rfl
  right_inv z := Subtype.ext <| ext (Eq.symm z.2) (fun h _ => absurd h (by simp))
    fun _ _ => rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (MilnorJoinPair.continuous_pair continuous_const ?_
      continuous_subtype_val) _
    have : IsEmpty {_y : K // (0 : ℝ) < 1 - 1} := ⟨fun y => absurd y.2 (by simp)⟩
    exact continuous_of_const fun y => isEmptyElim y
  continuous_invFun := by
    refine MilnorJoinPair.continuous_snd.comp
      (f := fun z : {z : LeftJoin X K | z.weight = 1} =>
        (⟨z.1, one_pos.trans_eq (Eq.symm z.2)⟩ :
          {z : MilnorJoinPair X K // 0 < z.weight true})) ?_
    exact continuous_subtype_val.subtype_mk _

@[simp] theorem weight_oneHomeomorph (y : K) :
    (oneHomeomorph (X := X) y : LeftJoin X K).weight = 1 := rfl

@[simp] theorem snd_oneHomeomorph (y : K) (h) :
    (oneHomeomorph (X := X) y : LeftJoin X K).snd h = y := rfl

/-- **The join with a contractible space is contractible.** -/
instance contractibleSpace [ContractibleSpace X] : ContractibleSpace (LeftJoin X K) :=
  MilnorJoinPair.contractibleSpace

/-- **`(X * K) × T ≃ T`** for contractible `X`, by the projection. -/
def prodHomotopyEquiv [ContractibleSpace X] (T : Type v) [TopologicalSpace T] :
    ContinuousMap.HomotopyEquiv (LeftJoin X K × T) T :=
  ((ContractibleSpace.hequiv (LeftJoin X K) PUnit.{1}).some.prodCongr
    (ContinuousMap.HomotopyEquiv.refl T)).trans (Homeomorph.punitProd T).toHomotopyEquiv

end Topology

section Finitistic

variable {X : Type u} {K : Type u} [TopologicalSpace X] [TopologicalSpace K]

/-- **`X * K` is not finitistic if `X` is not**: `X` is the closed subspace `t = 0`. -/
theorem not_finitistic (hX : ¬ Cech.Finitistic X) : ¬ Cech.Finitistic (LeftJoin X K) := fun h =>
  hX ((h.subtype_of_isClosed (isClosed_singleton.preimage continuous_weight)).of_homeomorph
    zeroHomeomorph.symm)

/-- **`(X * K) × T` is not finitistic if `X` is not**, for nonempty `T`. -/
theorem not_finitistic_prod (hX : ¬ Cech.Finitistic X) (T : Type u) [TopologicalSpace T]
    [T1Space T] [Nonempty T] : ¬ Cech.Finitistic (LeftJoin X K × T) := fun h => by
  obtain ⟨t⟩ := ‹Nonempty T›
  refine not_finitistic (K := K) hX ((h.subtype_of_isClosed
    ((isClosed_singleton (x := t)).preimage continuous_snd)).of_homeomorph
      (Homeomorph.mk ⟨fun z => z.1.1, fun z => ⟨(z, t), rfl⟩, ?_, fun _ => rfl⟩
        (continuous_fst.comp continuous_subtype_val)
        ((continuous_id.prodMk continuous_const).subtype_mk _)))
  rintro ⟨⟨z, s⟩, hs⟩
  exact Subtype.ext (Prod.ext rfl (Eq.symm hs))

end Finitistic

/-! ### The action -/

section Action

variable {G : Type*} [Group G] [MulAction G X]

/-- `G` acts on `X * K` by `g ((1 - t) x, t y) = ((1 - t) g x, t y)`. -/
instance : MulAction G (LeftJoin X K) where
  smul g z := MilnorJoinPair.map (g • ·) id z
  one_smul _ := ext rfl (fun _ _ => one_smul G _) fun _ _ => rfl
  mul_smul g g' _ := ext rfl (fun _ _ => mul_smul g g' _) fun _ _ => rfl

@[simp] theorem weight_smul (g : G) (z : LeftJoin X K) : (g • z).weight = z.weight := rfl

theorem fst_smul (g : G) (z : LeftJoin X K) (h : 0 < 1 - (g • z).weight) :
    (g • z).fst h = g • z.fst h := rfl

theorem snd_smul (g : G) (z : LeftJoin X K) (h : 0 < (g • z).weight) :
    (g • z).snd h = z.snd h := rfl

instance [TopologicalSpace X] [TopologicalSpace K] [ContinuousConstSMul G X] :
    ContinuousConstSMul G (LeftJoin X K) :=
  ⟨fun g => MilnorJoinPair.continuous_map (continuous_const_smul g) continuous_id⟩

/-- **The fixed points of `X * K`**, when `X` has none: the points with `t = 1`. -/
theorem mem_fixedPoints_iff (hX : fixedPoints G X = ∅) (z : LeftJoin X K) :
    z ∈ fixedPoints G (LeftJoin X K) ↔ z.weight = 1 := by
  constructor
  · intro hz
    by_contra h
    have h' : 0 < 1 - z.weight := sub_pos.2 (lt_of_le_of_ne z.weight_le_one h)
    have : z.fst h' ∈ fixedPoints G X := fun g => by
      have key : ∀ (z' : LeftJoin X K) (_ : z' = z) (a : 0 < 1 - z'.weight),
          z'.fst a = z.fst h' := by
        rintro _ rfl a
        rfl
      exact key (g • z) (hz g) h'
    rw [hX] at this
    exact this
  · intro h g
    exact ext rfl (fun _ h' => absurd h' (by rw [h, sub_self]; exact lt_irrefl _))
      fun _ _ => rfl

variable [TopologicalSpace X] [TopologicalSpace K]

/-- **The fixed set of `X * K` is `K`**, for a `G`-space `X` without fixed points; the point `y`
of `K` is the point `(0 x, 1 y)` of `X * K`. -/
def fixedHomeomorph (hX : fixedPoints G X = ∅) : K ≃ₜ fixedPoints G (LeftJoin X K) :=
  oneHomeomorph.trans (Homeomorph.setCongr (Set.ext fun z => (mem_fixedPoints_iff hX z).symm))

@[simp] theorem weight_fixedHomeomorph (hX : fixedPoints G X = ∅) (y : K) :
    (fixedHomeomorph hX y : LeftJoin X K).weight = 1 := rfl

@[simp] theorem snd_fixedHomeomorph (hX : fixedPoints G X = ∅) (y : K) (h) :
    (fixedHomeomorph hX y : LeftJoin X K).snd h = y := rfl

variable [ContinuousConstSMul G X]

/-- The map `(X * K)/G → (X/G) * K` induced by `((1 - t) x, t y) ↦ ((1 - t) [x], t y)`. -/
def orbitMap : orbitRel.Quotient G (LeftJoin X K) → LeftJoin (orbitRel.Quotient G X) K :=
  Quotient.lift (MilnorJoinPair.map (Quotient.mk (orbitRel G X)) id) fun z z' h => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
    exact ext rfl (fun _ _ => Quotient.sound (orbitRel_apply.2 (mem_orbit _ g))) fun _ _ => rfl

omit [TopologicalSpace X] [TopologicalSpace K] [ContinuousConstSMul G X] in
theorem orbitMap_injective :
    Injective (orbitMap : orbitRel.Quotient G (LeftJoin X K) → _) := by
  intro q q' h
  induction q using Quotient.inductionOn with | h z => ?_
  induction q' using Quotient.inductionOn with | h z' => ?_
  have hw : z.weight = z'.weight := congrArg (weight (X := orbitRel.Quotient G X)) h
  have key : ∀ (p p' : LeftJoin (orbitRel.Quotient G X) K) (_ : p = p') (a a'),
      p.fst a = p'.fst a' := by
    rintro p _ rfl a a'
    rfl
  have key' : ∀ (p p' : LeftJoin (orbitRel.Quotient G X) K) (_ : p = p') (a a'),
      p.snd a = p'.snd a' := by
    rintro p _ rfl a a'
    rfl
  have hy : ∀ a a', z.snd a = z'.snd a' := key' _ _ h
  by_cases ht : 0 < 1 - z.weight
  · obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1
      (Quotient.exact (key _ _ h ht (hw ▸ ht))))
    exact Quotient.sound (orbitRel_apply.2 ⟨g, ext hw.symm (fun _ _ => hg)
      fun a a' => (hy a' a).symm⟩)
  · exact congrArg _ (ext hw (fun a => absurd a ht) hy)

/-- **The orbit space of `X * K` is `(X/G) * K`**, by `[((1 - t) x, t y)] ↦ ((1 - t) [x], t y)`. -/
def orbitHomeomorph :
    orbitRel.Quotient G (LeftJoin X K) ≃ₜ LeftJoin (orbitRel.Quotient G X) K :=
  have hs : Surjective (MilnorJoinPair.map (Quotient.mk (orbitRel G X)) (id : K → K)) :=
    MilnorJoinPair.map_surjective Quotient.mk_surjective surjective_id
  have ho : IsOpenMap (MilnorJoinPair.map (Quotient.mk (orbitRel G X)) (id : K → K)) :=
    MilnorJoinPair.isOpenMap_map (isOpenMap_quotient_mk'_mul (Γ := G)) IsOpenMap.id
      Quotient.mk_surjective surjective_id
  (Equiv.ofBijective orbitMap ⟨orbitMap_injective, fun z => by
    obtain ⟨w, hw⟩ := hs z
    exact ⟨Quotient.mk _ w, hw⟩⟩).toHomeomorphOfContinuousOpen
    ((MilnorJoinPair.continuous_map continuous_quotient_mk' continuous_id).quotient_lift _)
    fun U hU => by
      have : orbitMap '' U = MilnorJoinPair.map (Quotient.mk (orbitRel G X)) (id : K → K) ''
          (Quotient.mk (orbitRel G (LeftJoin X K)) ⁻¹' U) := by
        ext z
        constructor
        · rintro ⟨q, hq, rfl⟩
          induction q using Quotient.inductionOn with | h w => exact ⟨w, hq, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨_, hw, rfl⟩
      change IsOpen (orbitMap '' U)
      rw [this]
      exact ho _ (hU.preimage continuous_quotient_mk')

theorem weight_orbitHomeomorph (z : LeftJoin X K) :
    (orbitHomeomorph (Quotient.mk (orbitRel G (LeftJoin X K)) z)).weight = z.weight := rfl

theorem fst_orbitHomeomorph (z : LeftJoin X K) (h : 0 < 1 - z.weight) :
    (orbitHomeomorph (Quotient.mk (orbitRel G (LeftJoin X K)) z)).fst h =
      Quotient.mk _ (z.fst h) := rfl

theorem snd_orbitHomeomorph (z : LeftJoin X K) (h : 0 < z.weight) :
    (orbitHomeomorph (Quotient.mk (orbitRel G (LeftJoin X K)) z)).snd h = z.snd h := rfl

end Action

end LeftJoin

/-! ### Čech cohomology spheres up to homotopy -/

/-- **Integral Čech cohomology spheres are invariant under homotopy equivalences** of paracompact
Hausdorff spaces. -/
theorem Cech.IsIntCohomologySphere.of_homotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {n : ℕ} (h : IsIntCohomologySphere Y n) :
    IsIntCohomologySphere X n := fun i =>
  ⟨(cohomologyIsoOfHomotopyEquiv .rel intCoeff.{u} i e).toLinearEquiv.symm.trans (h i).some⟩

/-- **A space of two points is an integral Čech cohomology `0`-sphere.** -/
theorem Cech.isIntCohomologySphere_zero {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] {x₀ x₁ : X} (hne : x₀ ≠ x₁) (hX : ∀ x, x = x₀ ∨ x = x₁) :
    IsIntCohomologySphere X 0 := by
  have hdisj : ({x₀} : Set X) ∩ {x₁} = ∅ := by
    rw [singleton_inter_eq_empty]
    exact hne
  have hcov : ({x₀} : Set X) ∪ {x₁} = univ := eq_univ_of_forall hX
  intro i
  have e := disjointUnionEquiv isClosed_empty (isClosed_singleton (x := x₀))
    (isClosed_singleton (x := x₁)) hcov intCoeff.{u} hdisj i
  cases i with
  | zero =>
    exact ⟨e.trans (((cohomologySingletonZeroEquiv x₀).prodCongr
      (cohomologySingletonZeroEquiv x₁)).trans (LinearEquiv.finTwoArrow ℤ ℤ).symm)⟩
  | succ i =>
    have h0 := subsingleton_cohomology_singleton intCoeff.{u} x₀ i
    have h1 := subsingleton_cohomology_singleton intCoeff.{u} x₁ i
    have : Subsingleton (cohomology PUnit.{1} X ∅ intCoeff.{u} (i + 1)) :=
      ⟨fun a b => e.injective (Prod.ext (h0.elim _ _) (h1.elim _ _))⟩
    have : Subsingleton
        (Fin ((if i + 1 = 0 then 1 else 0) + (if i + 1 = 0 then 1 else 0)) → ℤ) := by
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_zero]
      infer_instance
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- **The unit sphere of `ℝⁿ⁺¹` is an integral Čech cohomology `n`-sphere**, for every `n ≥ 0`. -/
theorem Cech.isIntCohomologySphere_euclideanSphere (n : ℕ) :
    IsIntCohomologySphere (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hv : ‖v‖ = 1 := by simp [v]
    have hv0 : v ≠ -v := fun h => by
      have h1 : v 0 = -v 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) h
      have h2 : v 0 = 1 := by simp [v]
      linarith
    refine isIntCohomologySphere_zero (x₀ := ⟨v, by simpa using hv⟩)
      (x₁ := ⟨-v, by simpa using hv⟩) (fun h => hv0 (congrArg Subtype.val h)) ?_
    rintro ⟨x, hx⟩
    have hx1 : ‖x‖ = 1 := by simpa using hx
    have hxv : x = x 0 • v := by
      ext i
      rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0]
      simp [v]
    have h2 : |x 0| = 1 := by
      rw [hxv, norm_smul, hv, mul_one, Real.norm_eq_abs] at hx1
      exact hx1
    rcases (abs_eq zero_le_one).1 h2 with h | h
    · exact .inl (Subtype.ext (hxv.trans (by rw [h, one_smul])))
    · exact .inr (Subtype.ext (hxv.trans (by rw [h, neg_one_smul])))
  · exact isIntCohomologySphere_sphere hn.ne' (by simp)

namespace LeftJoin

/-- **`(X * K) × Sⁿ` is an integral Čech cohomology `n`-sphere** for a contractible metrizable
space `X` and a metrizable space `K`. -/
theorem isIntCohomologySphere_prod {X K : Type} [TopologicalSpace X] [TopologicalSpace K]
    [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace K]
    [ContractibleSpace X] (n : ℕ) :
    Cech.IsIntCohomologySphere
      (LeftJoin X K × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n := by
  let _ := TopologicalSpace.metrizableSpaceMetric (LeftJoin X K)
  exact .of_homotopyEquiv (prodHomotopyEquiv _) (Cech.isIntCohomologySphere_euclideanSphere n)

/-- **The fixed set of `(z, v) ↦ (g z, v)` on `(X * K) × T` is `K × T`**, if `g` has no fixed
points on `X`; the point `(y, v)` of `K × T` is the point `((0 x, 1 y), v)`. -/
def prodFixedHomeomorph {X : Type u} {K : Type w} {T : Type v} [TopologicalSpace X]
    [TopologicalSpace K] [TopologicalSpace T] {G : Type*} [Group G] [MulAction G X] {g : G}
    (hg : ∀ x : X, g • x ≠ x) :
    K × T ≃ₜ {p : LeftJoin X K × T | Prod.map (g • ·) id p = p} :=
  have h : ∀ z : LeftJoin X K, z.weight = 1 ↔ g • z = z := fun z => by
    have hX : fixedPoints (Subgroup.zpowers g) X = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x hx => hg x (hx ⟨g, Subgroup.mem_zpowers g⟩)
    refine (mem_fixedPoints_iff hX z).symm.trans ⟨fun hz => hz ⟨g, Subgroup.mem_zpowers g⟩, ?_⟩
    rintro hz ⟨c, hc⟩
    have : c ∈ stabilizer G z := (Subgroup.zpowers_le.2 (mem_stabilizer_iff.2 hz)) hc
    exact mem_stabilizer_iff.1 this
  { toFun := fun p => ⟨((oneHomeomorph (X := X) p.1).1, p.2),
      Prod.ext ((h (oneHomeomorph (X := X) p.1).1).1 (oneHomeomorph p.1).2) rfl⟩
    invFun := fun p => (oneHomeomorph.symm ⟨p.1.1, (h _).2 (congrArg Prod.fst p.2)⟩, p.1.2)
    left_inv := fun p => Prod.ext (oneHomeomorph.symm_apply_apply p.1) rfl
    right_inv := fun p => Subtype.ext (Prod.ext
      (congrArg Subtype.val (oneHomeomorph.apply_symm_apply
        (⟨p.1.1, (h _).2 (congrArg Prod.fst p.2)⟩ : {z : LeftJoin X K | z.weight = 1}))) rfl)
    continuous_toFun := ((continuous_subtype_val.comp
      (oneHomeomorph.continuous.comp continuous_fst)).prodMk continuous_snd).subtype_mk _
    continuous_invFun := (oneHomeomorph.symm.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
        (continuous_snd.comp continuous_subtype_val) }

end LeftJoin

/-! ### The antipodal action on `S^∞` -/

namespace Cech

/-- **The antipodal action** of `ℤ₂ = {1, -1}` on the infinite sphere `S^∞`: `-1` acts by
`x ↦ -x`. -/
instance : MulAction ℤˣ infiniteSphere :=
  involutionAction infiniteSphereNeg infiniteSphereNeg_involutive

theorem infiniteSphere_neg_one_smul (x : infiniteSphere) :
    ((-1 : ℤˣ) • x : infiniteSphere) = infiniteSphereNeg x :=
  involutionAction_neg_one_smul _ infiniteSphereNeg_involutive x

instance : ContinuousConstSMul ℤˣ infiniteSphere :=
  continuousConstSMul_involutionAction _ infiniteSphereNeg_involutive continuous_infiniteSphereNeg

/-- The antipodal action on `S^∞` has no fixed points. -/
theorem fixedPoints_infiniteSphere : fixedPoints ℤˣ infiniteSphere = ∅ :=
  eq_empty_iff_forall_notMem.2 fun x hx =>
    infiniteSphereNeg_ne x ((infiniteSphere_neg_one_smul x).symm.trans (hx (-1)))

/-- The antipodal action on `S^∞` is free. -/
theorem eq_one_of_smul_infiniteSphere_eq {c : ℤˣ} {x : infiniteSphere} (h : c • x = x) :
    c = 1 := by
  rcases Int.units_eq_one_or c with rfl | rfl
  · rfl
  · exact absurd ((infiniteSphere_neg_one_smul x).symm.trans h) (infiniteSphereNeg_ne x)

end Cech

end TopComb
