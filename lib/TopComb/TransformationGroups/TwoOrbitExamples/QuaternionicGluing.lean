module

public import TopComb.TransformationGroups.TwoOrbitExamples.CechSphereDegree
public import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicDisk
public import TopComb.TransformationGroups.UnitaryOverDiskChernGluing

/-!
# Cohomology spheres among the `S³`-bundles over `S⁴`

Used for the quaternionic case of Example V.5.2 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 252. Let `X` be a compact Hausdorff space that is
the union of two copies `E₊, E₋ : D⁴ × S³ → X` that meet exactly in `E₋(S³ × S³)`, with
`E₋(z, q) = E₊(z, q φ(z))` for `|z| = 1` (`TopComb.SolidQuatTori X φ`), for instance the principal
`S³`-bundle over `S⁴` with clutching function `φ`.

* `TopComb.SolidQuatTori.natAbs_eq_one`: if `X` is an integral Čech cohomology `r`-sphere, `r ≠ 4`,
  then `deg φ = ±1`, by the Mayer–Vietoris sequence of `X = E₊ ∪ E₋`.
-/

@[expose] public section

noncomputable section

open Set Metric Topology TopComb.Cech Quaternion

namespace TopComb

/-- The core sphere `0 × S³` of `D⁴ × S³`. -/
def quatTorusCore : C(QuatSphere, QuatBall × QuatSphere) :=
  ⟨fun q => (⟨0, by simp⟩, q), continuous_const.prodMk continuous_id⟩

/-- `D⁴ × S³` contracts to its core. -/
theorem homotopic_quatTorusCore :
    (ContinuousMap.id (QuatBall × QuatSphere)).Homotopic
      (quatTorusCore.comp ContinuousMap.snd) := by
  have hmem (t : unitInterval) (z : QuatBall) :
      (1 - (t : ℝ)) • (z : ℍ[ℝ]) ∈ closedBall (0 : ℍ[ℝ]) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [t.2.2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.1])).trans
      (mem_closedBall_zero_iff.1 z.2)
  refine ⟨{
    toFun := fun p => (⟨(1 - (p.1 : ℝ)) • (p.2.1 : ℍ[ℝ]), hmem p.1 p.2.1⟩, p.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun p => ?_
    map_one_left := fun p => ?_ }⟩
  · exact Prod.ext (Subtype.ext (by simp)) rfl
  · exact Prod.ext (Subtype.ext (by simp [quatTorusCore])) rfl

/-- **The classes of `D⁴ × S³` come from `S³`.** -/
theorem exists_eq_intPull_quatSnd (i : ℕ) (x : IntCohomology (QuatBall × QuatSphere) i) :
    ∃ y : IntCohomology QuatSphere i, x = intPull ContinuousMap.snd i y :=
  ⟨intPull quatTorusCore i x, by
    rw [← intPull_comp, ← intPull_eq_of_homotopic homotopic_quatTorusCore, intPull_id]⟩

/-- **A space glued from two copies of `D⁴ × S³`** along `(z, q) ↦ (z, q φ(z))`: a principal
`S³`-bundle over `S⁴` with clutching function `φ` has this form. -/
structure SolidQuatTori (X : Type) [TopologicalSpace X] (φ : C(QuatSphere, QuatSphere)) where
  /-- The part over the upper hemisphere. -/
  up : C(QuatBall × QuatSphere, X)
  /-- The part over the lower hemisphere. -/
  down : C(QuatBall × QuatSphere, X)
  injective_up : Function.Injective up
  injective_down : Function.Injective down
  cover : range up ∪ range down = univ
  glue : ∀ z q, down (quatToBall z, q) = up (quatToBall z, q * φ z)
  inter : ∀ a b, up a = down b → ∃ z, b.1 = quatToBall z

namespace SolidQuatTori

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {φ : C(QuatSphere, QuatSphere)} (T : SolidQuatTori X φ)

/-- The product `S³ × S³` in `D⁴ × S³`, in the coordinates of the upper part. -/
def boundaryUp (φ : C(QuatSphere, QuatSphere)) :
    C(QuatSphere × QuatSphere, QuatBall × QuatSphere) :=
  ⟨fun p => (quatToBall p.1, p.2 * φ p.1), (quatToBall.continuous.comp continuous_fst).prodMk
    (continuous_snd.mul (φ.continuous.comp continuous_fst))⟩

/-- The product `S³ × S³` in `D⁴ × S³`. -/
def boundaryDown : C(QuatSphere × QuatSphere, QuatBall × QuatSphere) :=
  ⟨fun p => (quatToBall p.1, p.2), (quatToBall.continuous.comp continuous_fst).prodMk
    continuous_snd⟩

omit [CompactSpace X] in
theorem isClosedEmbedding_up : IsClosedEmbedding T.up :=
  T.up.continuous.isClosedEmbedding T.injective_up

omit [CompactSpace X] in
theorem isClosedEmbedding_down : IsClosedEmbedding T.down :=
  T.down.continuous.isClosedEmbedding T.injective_down

/-- The map from `S³ × S³` to the intersection of the two parts. -/
def interMap : C(QuatSphere × QuatSphere, ↥(range T.up ∩ range T.down)) :=
  ⟨fun p => ⟨T.down (boundaryDown p), ⟨boundaryUp φ p, (T.glue p.1 p.2).symm⟩, _, rfl⟩,
    (T.down.continuous.comp boundaryDown.continuous).subtype_mk _⟩

omit [CompactSpace X] [T2Space X] in
theorem bijective_interMap : Function.Bijective T.interMap := by
  constructor
  · intro p q h
    have h' : boundaryDown p = boundaryDown q := T.injective_down (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg (fun r : QuatBall × QuatSphere => (r.1 : ℍ[ℝ])) h'))
      (congrArg (fun r : QuatBall × QuatSphere => r.2) h')
  · rintro ⟨x, ⟨p, hp⟩, ⟨w, t⟩, rfl⟩
    obtain ⟨z, rfl⟩ := T.inter p (w, t) hp
    exact ⟨(z, t), rfl⟩

/-- **The two parts meet in `S³ × S³`.** -/
def interHomeo : QuatSphere × QuatSphere ≃ₜ ↥(range T.up ∩ range T.down) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ T.bijective_interMap)
    T.interMap.continuous

include T in
/-- **The Mayer–Vietoris sequence**: if `Ȟⁱ⁺¹(X; ℤ) = 0`, every class of `Ȟⁱ(S³ × S³; ℤ)` is a
difference of classes that are restricted from the two parts. -/
theorem exists_eq_sub (i : ℕ) [Subsingleton (IntCohomology X (i + 1))]
    (x : IntCohomology (QuatSphere × QuatSphere) i) :
    ∃ a b : IntCohomology QuatSphere i,
      x = intPull (boundaryUp φ) i (intPull ContinuousMap.snd i a) -
        intPull boundaryDown i (intPull ContinuousMap.snd i b) := by
  let eU : QuatBall × QuatSphere ≃ₜ range T.up := T.isClosedEmbedding_up.isEmbedding.toHomeomorph
  let eD : QuatBall × QuatSphere ≃ₜ range T.down :=
    T.isClosedEmbedding_down.isEmbedding.toHomeomorph
  have h₁ : (eU : C(QuatBall × QuatSphere, range T.up)).comp (boundaryUp φ) =
      (interFst (range T.up) (range T.down)).comp T.interHomeo :=
    ContinuousMap.ext fun p => Subtype.ext (T.glue p.1 p.2).symm
  have h₂ : (eD : C(QuatBall × QuatSphere, range T.down)).comp boundaryDown =
      (interSnd (range T.up) (range T.down)).comp T.interHomeo := rfl
  obtain ⟨a, b, h⟩ := (mvDelta_eq_zero_iff T.isClosedEmbedding_up.isClosed_range
    T.isClosedEmbedding_down.isClosed_range T.cover i
      (intCohomologyEquiv T.interHomeo i x)).1 (Subsingleton.elim _ _)
  obtain ⟨a', ha⟩ := exists_eq_intPull_quatSnd i
    (intPull (eU : C(QuatBall × QuatSphere, range T.up)) i a)
  obtain ⟨b', hb⟩ := exists_eq_intPull_quatSnd i
    (intPull (eD : C(QuatBall × QuatSphere, range T.down)) i b)
  refine ⟨a', b', ?_⟩
  rw [← ha, ← hb, ← intPull_comp, ← intPull_comp, h₁, h₂, intPull_comp, intPull_comp, ← map_sub,
    ← h, intPull_intCohomologyEquiv]

include T in
/-- **An integral Čech cohomology `r`-sphere, `r ≠ 4`, that is glued from two copies of `D⁴ × S³`
has `deg φ = ±1`** (Bredon, *Introduction to Compact Transformation Groups*, p. 252). -/
theorem natAbs_eq_one {r : ℕ} (h : IsIntCohomologySphere X r) (hr : r ≠ 4) :
    φ.sphereDegree.natAbs = 1 := by
  have h₄ : Subsingleton (IntCohomology X (3 + 1)) := h.subsingleton four_ne_zero (Ne.symm hr)
  refine natAbs_sphereDegree_eq_one (n := 1) Quaternion.finrank_eq_four fun x => ?_
  obtain ⟨a, b, hab⟩ := T.exists_eq_sub 3 (intPull ContinuousMap.fst 3 x)
  refine ⟨a, ?_⟩
  let ι : C(QuatSphere, QuatSphere × QuatSphere) :=
    ⟨fun q => (q, 1), continuous_id.prodMk continuous_const⟩
  have e₀ : (ContinuousMap.fst : C(QuatSphere × QuatSphere, QuatSphere)).comp ι = .id _ := rfl
  have e₁ : (ContinuousMap.snd : C(QuatBall × QuatSphere, QuatSphere)).comp
      ((boundaryUp φ).comp ι) = φ := ContinuousMap.ext fun q => one_mul (φ q)
  have e₂ : (ContinuousMap.snd : C(QuatBall × QuatSphere, QuatSphere)).comp
      (boundaryDown.comp ι) = .const _ 1 := rfl
  have h1 := congrArg (intPull ι 3) hab
  rw [map_sub, ← intPull_comp, ← intPull_comp, ← intPull_comp, ← intPull_comp, ← intPull_comp, e₀,
    e₁, e₂, intPull_id, intPull_const, sub_zero] at h1
  exact h1.symm

end SolidQuatTori

end TopComb
