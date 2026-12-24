module

public import TopComb.TransformationGroups.UnitaryOverDiskChernCircle

/-!
# Čech cohomology of a circle bundle over `S²` with a given clutching function

Used for Example V.5.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 252: "`H²(W^T; ℤ) ≈ ℤ_k`, `k = |c₁(σ)|`".

Let `X` be a compact Hausdorff space that is the union of two solid tori `E₊`, `E₋ : D² × S¹ → X`
meeting exactly in `E₋(S¹ × S¹)`, with `E₋(z, t) = E₊(z, t φ(z))` for `|z| = 1`
(`TopComb.SolidTori X φ`), for instance the principal `S¹`-bundle over `S²` with clutching function
`φ`. The Mayer–Vietoris sequence of `X = E₊ ∪ E₋` gives

* `TopComb.SolidTori.nonempty_cohomologyTwoEquiv`: `Ȟ²(X; ℤ) ≅ ℤ/|deg φ|`;
* `TopComb.SolidTori.cohomologyThreeEquiv`: `Ȟ³(X; ℤ) ≅ ℤ`;
* `TopComb.SolidTori.natAbs_eq_one`: if `X` is an integral Čech cohomology sphere, then
  `deg φ = ±1`, and the dimension of the sphere is `3`.
-/

@[expose] public section

noncomputable section

open Set Metric Topology TopComb.Cech

namespace TopComb

/-! ### The Mayer–Vietoris sequence with integral coefficients -/

section MayerVietoris

variable {X : Type} [TopologicalSpace X] {C₁ C₂ : Set X}

/-- The inclusion `C₁ ∩ C₂ → C₁`. -/
def interFst (C₁ C₂ : Set X) : C(↥(C₁ ∩ C₂), C₁) :=
  ⟨inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩

/-- The inclusion `C₁ ∩ C₂ → C₂`. -/
def interSnd (C₁ C₂ : Set X) : C(↥(C₁ ∩ C₂), C₂) :=
  ⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩

variable [CompactSpace X] [T2Space X]

/-- The connecting map `δ : Ȟⁱ(C₁ ∩ C₂; ℤ) → Ȟⁱ⁺¹(X; ℤ)` of a closed covering `X = C₁ ∪ C₂`. -/
def mvDelta (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hcov : C₁ ∪ C₂ = univ) (i : ℕ) :
    IntCohomology ↥(C₁ ∩ C₂) i →+ IntCohomology X (i + 1) :=
  (mvConnecting isClosed_empty hC₁ hC₂ hcov intCoeff.{0} i).hom.toAddMonoidHom

theorem mvDelta_eq_zero_iff (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hcov : C₁ ∪ C₂ = univ)
    (i : ℕ) (x : IntCohomology ↥(C₁ ∩ C₂) i) : mvDelta hC₁ hC₂ hcov i x = 0 ↔
      ∃ (a : IntCohomology C₁ i) (b : IntCohomology C₂ i),
        x = intPull (interFst C₁ C₂) i a - intPull (interSnd C₁ C₂) i b := by
  refine (exact_mvFromProd_mvConnecting isClosed_empty hC₁ hC₂ hcov intCoeff.{0} i x).trans ?_
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    refine ⟨a, b, ?_⟩
    rw [← h, sub_eq_add_neg]
    rfl
  · rintro ⟨a, b, h⟩
    refine ⟨(a, b), ?_⟩
    rw [h, sub_eq_add_neg]
    rfl

theorem surjective_mvDelta (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hcov : C₁ ∪ C₂ = univ)
    (i : ℕ) (h₁ : Subsingleton (IntCohomology C₁ (i + 1)))
    (h₂ : Subsingleton (IntCohomology C₂ (i + 1))) :
    Function.Surjective (mvDelta hC₁ hC₂ hcov i) := fun c =>
  (exact_mvConnecting_mvToProd isClosed_empty hC₁ hC₂ hcov intCoeff.{0} i c).1
    (Prod.ext (h₁.elim _ _) (h₂.elim _ _))

end MayerVietoris

/-! ### The solid torus -/

section SolidTorus

/-- The core circle `0 × S¹` of the solid torus. -/
def solidTorusCore : C(Circle, DiskTwo × Circle) :=
  ⟨fun t => (⟨0, by simp⟩, t), continuous_const.prodMk continuous_id⟩

/-- The solid torus `D² × S¹` contracts to its core. -/
theorem homotopic_solidTorusCore :
    (ContinuousMap.id (DiskTwo × Circle)).Homotopic
      (solidTorusCore.comp ContinuousMap.snd) := by
  refine ⟨{
    toFun := fun p => (⟨(1 - (p.1 : ℝ)) • (p.2.1 : ℂ), Cech.smul_mem_disk p.1 p.2.1⟩, p.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun p => ?_
    map_one_left := fun p => ?_ }⟩
  · exact Prod.ext (Subtype.ext (by simp)) rfl
  · exact Prod.ext (Subtype.ext (by simp [solidTorusCore])) rfl

/-- **`Ȟⁱ(D² × S¹; ℤ) ≅ Ȟⁱ(S¹; ℤ)`** by the projection `D² × S¹ → S¹`. -/
def solidTorusEquiv (i : ℕ) : IntCohomology Circle i ≃+ IntCohomology (DiskTwo × Circle) i where
  toFun := intPull ContinuousMap.snd i
  invFun := intPull solidTorusCore i
  left_inv x := by
    rw [← intPull_comp]
    exact intPull_id i x
  right_inv x := by
    rw [← intPull_comp, ← intPull_eq_of_homotopic homotopic_solidTorusCore, intPull_id]
  map_add' := map_add _

theorem exists_eq_intPull_snd (x : IntCohomology (DiskTwo × Circle) 1) :
    ∃ a : ℤ, x = a • intPull ContinuousMap.snd 1 circleClass := by
  obtain ⟨y, rfl⟩ := (solidTorusEquiv 1).surjective x
  refine ⟨circleOneEquiv y, ?_⟩
  conv_lhs => rw [eq_smul_circleClass y, map_zsmul]
  rfl

instance (i : ℕ) : Subsingleton (IntCohomology (DiskTwo × Circle) (i + 2)) :=
  (solidTorusEquiv (i + 2)).symm.toEquiv.subsingleton

end SolidTorus

/-! ### The union of two solid tori -/

/-- **A space glued from two solid tori** along `(z, t) ↦ (z, t φ(z))`: a principal `S¹`-bundle over
`S²` with clutching function `φ` has this form. -/
structure SolidTori (X : Type) [TopologicalSpace X] (φ : C(Circle, Circle)) where
  /-- The solid torus over the upper hemisphere. -/
  up : C(DiskTwo × Circle, X)
  /-- The solid torus over the lower hemisphere. -/
  down : C(DiskTwo × Circle, X)
  injective_up : Function.Injective up
  injective_down : Function.Injective down
  cover : range up ∪ range down = univ
  glue : ∀ z t, down (circleToDisk z, t) = up (circleToDisk z, t * φ z)
  inter : ∀ p q, up p = down q → ∃ z, q.1 = circleToDisk z

namespace SolidTori

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {φ : C(Circle, Circle)}
  (T : SolidTori X φ)

/-- The torus `S¹ × S¹` in `D² × S¹`, in the coordinates of the upper solid torus. -/
def boundaryUp (φ : C(Circle, Circle)) : C(Circle × Circle, DiskTwo × Circle) :=
  ⟨fun p => (circleToDisk p.1, p.2 * φ p.1), (circleToDisk.continuous.comp continuous_fst).prodMk
    (continuous_snd.mul (φ.continuous.comp continuous_fst))⟩

/-- The torus `S¹ × S¹` in `D² × S¹`. -/
def boundaryDown : C(Circle × Circle, DiskTwo × Circle) :=
  ⟨fun p => (circleToDisk p.1, p.2), (circleToDisk.continuous.comp continuous_fst).prodMk
    continuous_snd⟩

omit [CompactSpace X] in
theorem isClosedEmbedding_up : IsClosedEmbedding T.up :=
  T.up.continuous.isClosedEmbedding T.injective_up

omit [CompactSpace X] in
theorem isClosedEmbedding_down : IsClosedEmbedding T.down :=
  T.down.continuous.isClosedEmbedding T.injective_down

/-- The upper solid torus as a subspace. -/
def homeoUp : DiskTwo × Circle ≃ₜ range T.up := T.isClosedEmbedding_up.isEmbedding.toHomeomorph

/-- The lower solid torus as a subspace. -/
def homeoDown : DiskTwo × Circle ≃ₜ range T.down :=
  T.isClosedEmbedding_down.isEmbedding.toHomeomorph

/-- The torus in which the two solid tori meet. -/
def torusMap : C(Circle × Circle, ↥(range T.up ∩ range T.down)) :=
  ⟨fun p => ⟨T.down (boundaryDown p), ⟨boundaryUp φ p, (T.glue p.1 p.2).symm⟩, _, rfl⟩,
    (T.down.continuous.comp boundaryDown.continuous).subtype_mk _⟩

omit [CompactSpace X] [T2Space X] in
theorem bijective_torusMap : Function.Bijective T.torusMap := by
  constructor
  · intro p q h
    have h' : boundaryDown p = boundaryDown q := T.injective_down (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg (fun r : DiskTwo × Circle => (r.1 : ℂ)) h'))
      (congrArg (fun r : DiskTwo × Circle => r.2) h')
  · rintro ⟨x, ⟨p, hp⟩, ⟨w, t⟩, rfl⟩
    obtain ⟨z, rfl⟩ := T.inter p (w, t) hp
    exact ⟨(z, t), rfl⟩

/-- **The two solid tori meet in a torus.** -/
def torusHomeo : Circle × Circle ≃ₜ ↥(range T.up ∩ range T.down) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ T.bijective_torusMap)
    T.torusMap.continuous

/-- The connecting map `Ȟⁱ(S¹ × S¹; ℤ) → Ȟⁱ⁺¹(X; ℤ)`. -/
def delta (i : ℕ) : IntCohomology (Circle × Circle) i →+ IntCohomology X (i + 1) :=
  (mvDelta T.isClosedEmbedding_up.isClosed_range T.isClosedEmbedding_down.isClosed_range
    T.cover i).comp (intCohomologyEquiv T.torusHomeo i).toAddMonoidHom

theorem delta_eq_zero_iff (i : ℕ) (x : IntCohomology (Circle × Circle) i) : T.delta i x = 0 ↔
    ∃ a b : IntCohomology (DiskTwo × Circle) i,
      x = intPull (boundaryUp φ) i a - intPull boundaryDown i b := by
  have h₁ : (T.homeoUp : C(DiskTwo × Circle, range T.up)).comp (boundaryUp φ) =
      (interFst (range T.up) (range T.down)).comp T.torusHomeo :=
    ContinuousMap.ext fun p => Subtype.ext (T.glue p.1 p.2).symm
  have h₂ : (T.homeoDown : C(DiskTwo × Circle, range T.down)).comp boundaryDown =
      (interSnd (range T.up) (range T.down)).comp T.torusHomeo := rfl
  refine (mvDelta_eq_zero_iff _ _ T.cover i _).trans ?_
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨intPull (T.homeoUp : C(DiskTwo × Circle, range T.up)) i a,
      intPull (T.homeoDown : C(DiskTwo × Circle, range T.down)) i b, ?_⟩
    rw [← intPull_comp, ← intPull_comp, h₁, h₂, intPull_comp, intPull_comp, ← map_sub, ← h]
    exact ((intCohomologyEquiv T.torusHomeo i).symm_apply_apply x).symm
  · rintro ⟨a, b, rfl⟩
    refine ⟨intCohomologyEquiv T.homeoUp i a, intCohomologyEquiv T.homeoDown i b, ?_⟩
    apply (intCohomologyEquiv T.torusHomeo i).symm.injective
    refine ((intCohomologyEquiv T.torusHomeo i).symm_apply_apply _).trans ?_
    rw [intCohomologyEquiv_symm_apply, map_sub, ← intPull_comp, ← intPull_comp, ← h₁, ← h₂,
      intPull_comp, intPull_comp, intPull_intCohomologyEquiv, intPull_intCohomologyEquiv]

theorem surjective_delta (i : ℕ) : Function.Surjective (T.delta (i + 1)) :=
  (surjective_mvDelta _ _ T.cover (i + 1)
    (intCohomologyEquiv T.homeoUp (i + 2)).symm.toEquiv.subsingleton
    (intCohomologyEquiv T.homeoDown (i + 2)).symm.toEquiv.subsingleton).comp
    (intCohomologyEquiv T.torusHomeo (i + 1)).surjective

/-- **`Ȟ³(X; ℤ) ≅ ℤ`.** -/
def cohomologyThreeEquiv : IntCohomology X 3 ≃+ ℤ :=
  (AddEquiv.ofBijective (T.delta 2) ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨a, b, rfl⟩ := (T.delta_eq_zero_iff 2 x).1 hx
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, map_zero, map_zero, sub_zero],
    T.surjective_delta 1⟩).symm.trans torusTwoEquiv

theorem torusLoops_boundaryUp : torusLoops (intPull (boundaryUp φ) 1
    (intPull ContinuousMap.snd 1 circleClass)) = (φ.circleDegree, 1) := by
  have h₁ : (ContinuousMap.snd : C(DiskTwo × Circle, Circle)).comp ((boundaryUp φ).comp
      torusFst) = φ := ContinuousMap.ext fun z => one_mul (φ z)
  have h₂ : (ContinuousMap.snd : C(DiskTwo × Circle, Circle)).comp ((boundaryUp φ).comp
      torusSnd) = (.id Circle) * (.const _ (φ 1)) := rfl
  rw [torusLoops_apply, ← intPull_comp, ← intPull_comp, ← intPull_comp, ← intPull_comp, h₁, h₂,
    circleOneEquiv_intPull, intPull_mul_circleClass, intPull_id, intPull_const, add_zero,
    circleOneEquiv_circleClass]

theorem torusLoops_boundaryDown : torusLoops (intPull boundaryDown 1
    (intPull ContinuousMap.snd 1 circleClass)) = (0, 1) := by
  have h₁ : (ContinuousMap.snd : C(DiskTwo × Circle, Circle)).comp (boundaryDown.comp
      torusFst) = .const _ 1 := rfl
  have h₂ : (ContinuousMap.snd : C(DiskTwo × Circle, Circle)).comp (boundaryDown.comp
      torusSnd) = .id _ := rfl
  rw [torusLoops_apply, ← intPull_comp, ← intPull_comp, ← intPull_comp, ← intPull_comp, h₁, h₂,
    intPull_const,
    intPull_id, map_zero, circleOneEquiv_circleClass]

/-- The kernel of `δ : Ȟ¹(S¹ × S¹; ℤ) = ℤ² → Ȟ²(X; ℤ)` is generated by `(deg φ, 1)` and
`(0, 1)`. -/
theorem delta_one_eq_zero_iff (x : IntCohomology (Circle × Circle) 1) :
    T.delta 1 x = 0 ↔ φ.circleDegree ∣ (torusLoops x).1 := by
  rw [delta_eq_zero_iff]
  constructor
  · rintro ⟨a, b, rfl⟩
    obtain ⟨a, rfl⟩ := exists_eq_intPull_snd a
    obtain ⟨b, rfl⟩ := exists_eq_intPull_snd b
    rw [map_sub, map_zsmul, map_zsmul, map_zsmul, map_zsmul, torusLoops_boundaryUp,
      torusLoops_boundaryDown]
    exact ⟨a, by simp [mul_comm]⟩
  · rintro ⟨a, ha⟩
    refine ⟨a • intPull ContinuousMap.snd 1 circleClass,
      (a - (torusLoops x).2) • intPull ContinuousMap.snd 1 circleClass, ?_⟩
    apply torusLoops.injective
    rw [map_sub, map_zsmul, map_zsmul, map_zsmul, map_zsmul, torusLoops_boundaryUp,
      torusLoops_boundaryDown]
    ext
    · simp [ha, mul_comm]
    · simp

include T in
/-- **`Ȟ²(X; ℤ) ≅ ℤ/|deg φ|`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 252). -/
theorem nonempty_cohomologyTwoEquiv :
    Nonempty (IntCohomology X 2 ≃+ ZMod φ.circleDegree.natAbs) := by
  let ψ : IntCohomology (Circle × Circle) 1 →+ ZMod φ.circleDegree.natAbs :=
    (Int.castAddHom (ZMod φ.circleDegree.natAbs)).comp
      ((AddMonoidHom.fst ℤ ℤ).comp torusLoops.toAddMonoidHom)
  have hψ : Function.Surjective ψ := fun c => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective c
    refine ⟨torusLoops.symm (n, 0), ?_⟩
    change (((torusLoops (torusLoops.symm (n, 0))).1 : ℤ) : ZMod φ.circleDegree.natAbs) = _
    rw [AddEquiv.apply_symm_apply]
  have hker : (T.delta 1).ker = ψ.ker := by
    ext x
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, T.delta_one_eq_zero_iff]
    change _ ↔ (((torusLoops x).1 : ℤ) : ZMod φ.circleDegree.natAbs) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd]
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective _ (T.surjective_delta 0)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ))⟩

include T in
/-- **An integral Čech cohomology sphere glued from two solid tori has `deg φ = ±1`**, and its
dimension is `3` (Bredon, *Introduction to Compact Transformation Groups*, p. 252). -/
theorem natAbs_eq_one {r : ℕ} (h : IsIntCohomologySphere X r) :
    r = 3 ∧ φ.circleDegree.natAbs = 1 := by
  have hr : r = 3 := by
    by_contra hr
    have : Subsingleton (IntCohomology X 3) := h.subsingleton three_ne_zero (Ne.symm hr)
    have := T.cohomologyThreeEquiv.symm.toEquiv.subsingleton
    exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)
  subst hr
  refine ⟨rfl, ?_⟩
  have h₂ : Subsingleton (IntCohomology X 2) := h.subsingleton two_ne_zero (by norm_num)
  obtain ⟨e⟩ := T.nonempty_cohomologyTwoEquiv
  have h₃ : Subsingleton (ZMod φ.circleDegree.natAbs) := e.symm.toEquiv.subsingleton
  exact ZMod.subsingleton_iff.1 h₃

end SolidTori

end TopComb
