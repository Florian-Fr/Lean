module

public import TopComb.MomentAngleRing.SetGrading
public import TopComb.PolyhedralProducts.FaceRingCohomology

/-!
# The grading of the cohomology ring by sets of coordinates

Let `P` be a subspace of a finite product of spaces `X i`, `i ∈ ι`, with base points `a i`. Suppose
that `P` is closed under the maps that replace one coordinate `x i` by `a i`. Polyhedral products
`(X, A)^K` with `a i ∈ A i` have this property. The maps are commuting idempotents, so they induce
commuting idempotent endomorphisms of the cohomology ring of `P`, and the ring is the direct sum of
submodules `cohomologyPart R hP J` for the subsets `J` of `ι`: the classes that vanish on
`{x i = a i}` for `i ∈ J` and do not depend on the coordinates outside `J`. For moment-angle
complexes this is the multigrading of the cohomology ring (V. M. Buchstaber and T. E. Panov;
I. V. Baskakov).

## Main definitions and statements

* `TopComb.MomentAngleRing.ResetClosed a P`: the condition on `P`.
* `TopComb.MomentAngleRing.cohomologyPart R hP J`: the part of the cohomology ring for `J`.
* `TopComb.MomentAngleRing.isInternal_cohomologyPart`: **the cohomology ring is the direct sum of
  the parts**, for all commutative rings of coefficients.
* `TopComb.MomentAngleRing.mul_mem_cohomologyPart`: the product of the parts for `I` and `J` lies
  in the part for `I ∪ J`.
* `TopComb.MomentAngleRing.coordinateSection a P J`: the points of `P` with the coordinates `a i`
  for `i ∉ J`, as a subspace of the product over `J`; `TopComb.MomentAngleRing.cohomologyPartEquiv`:
  the part for `J` is the part of the cohomology of this space for the set of all its coordinates.
* `TopComb.MomentAngleRing.pull_mul_pull_eq`: products of classes of the parts for `I` and `J` are
  restrictions of cross products along `P_{I ∪ J} ⊆ P_I × P_J`.

## References

* I. V. Baskakov, *Cohomology of K-powers of spaces and the combinatorics of simplicial divisions*,
  2002.
* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 4.
* A. Bahri, M. Bendersky, F. R. Cohen, S. Gitler, *Cup-products for the polyhedral product functor*,
  2012.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopComb.PolyhedralProducts

namespace TopComb.MomentAngleRing

variable {ι : Type} [DecidableEq ι] {X : ι → Type}

/-! ### Resetting coordinates -/

/-- The set `P` is closed under the maps that replace a coordinate `x i` by `a i`. -/
def ResetClosed (a : ∀ i, X i) (P : Set (∀ i, X i)) : Prop :=
  ∀ x ∈ P, ∀ i, Function.update x i (a i) ∈ P

/-- Polyhedral products are closed under resetting coordinates to points `a i ∈ A i`. -/
theorem resetClosed_polyhedralProduct (K : PreAbstractSimplicialComplex ι) {A : ∀ i, Set (X i)}
    {a : ∀ i, X i} (ha : ∀ i, a i ∈ A i) : ResetClosed a (polyhedralProduct K A) := by
  rintro x ⟨σ, hσ, h⟩ i
  refine ⟨σ, hσ, fun j hj => ?_⟩
  rcases eq_or_ne j i with rfl | hne
  · rw [Function.update_self]
    exact ha j
  · rw [Function.update_of_ne hne]
    exact h j hj

variable {a : ∀ i, X i} {P Q : Set (∀ i, X i)}

theorem ResetClosed.inter (hP : ResetClosed a P) (hQ : ResetClosed a Q) : ResetClosed a (P ∩ Q) :=
  fun x hx i => ⟨hP x hx.1 i, hQ x hx.2 i⟩

/-- Finitely many coordinates can be reset at the same time. -/
theorem ResetClosed.piecewise_mem (hP : ResetClosed a P) (T : Finset ι) {x : ∀ i, X i}
    (hx : x ∈ P) : T.piecewise a x ∈ P := by
  induction T using Finset.induction_on with
  | empty => rwa [Finset.piecewise_empty]
  | insert i T _ ih =>
    rw [Finset.piecewise_insert]
    exact hP _ ih i

section Topology

variable [∀ i, TopologicalSpace (X i)]

theorem continuous_piecewise_val (a : ∀ i, X i) (P : Set (∀ i, X i)) (T : Finset ι) :
    Continuous fun x : P => T.piecewise a x.1 := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ T
  · simp only [h, Finset.piecewise_eq_of_mem]
    exact continuous_const
  · simp only [h, not_false_eq_true, Finset.piecewise_eq_of_notMem]
    exact (continuous_apply i).comp continuous_subtype_val

/-- The self-map of `P` that replaces the coordinates `x i`, `i ∈ T`, by `a i`. -/
def resetOn (hP : ResetClosed a P) (T : Finset ι) : C(P, P) :=
  ⟨fun x => ⟨T.piecewise a x.1, hP.piecewise_mem T x.2⟩,
    (continuous_piecewise_val a P T).subtype_mk _⟩

@[simp]
theorem resetOn_val (hP : ResetClosed a P) (T : Finset ι) (x : P) :
    (resetOn hP T x).1 = T.piecewise a x.1 := rfl

theorem resetOn_empty (hP : ResetClosed a P) : resetOn hP ∅ = .id P :=
  ContinuousMap.ext fun x => Subtype.ext (Finset.piecewise_empty a x.1)

theorem resetOn_comp (hP : ResetClosed a P) (S T : Finset ι) :
    (resetOn hP S).comp (resetOn hP T) = resetOn hP (S ∪ T) := by
  refine ContinuousMap.ext fun x => Subtype.ext (funext fun i => ?_)
  change S.piecewise a (T.piecewise a x.1) i = (S ∪ T).piecewise a x.1 i
  by_cases h₁ : i ∈ S <;> by_cases h₂ : i ∈ T <;> simp [Finset.piecewise, h₁, h₂]

/-! ### The parts of the cohomology ring -/

variable (R : Type) [CommRing R]

/-- The endomorphism of the cohomology ring induced by the map that resets the coordinate `i`. -/
def resetPull (hP : ResetClosed a P) (i : ι) : Module.End R (CohomologyRing R (TopCat.of P)) :=
  (ringPull R (resetOn hP {i})).toLinearMap

theorem resetPull_apply (hP : ResetClosed a P) (i : ι) (z : CohomologyRing R (TopCat.of P)) :
    resetPull R hP i z = ringPull R (resetOn hP {i}) z := rfl

theorem resetPull_mul_resetPull (hP : ResetClosed a P) (i j : ι) :
    resetPull R hP i * resetPull R hP j = (ringPull R (resetOn hP {i, j})).toLinearMap := by
  refine LinearMap.ext fun z => ?_
  refine (ringPull_comp R _ _ z).symm.trans ?_
  rw [resetOn_comp, Finset.union_comm]
  rfl

/-- **The part of the cohomology ring for a set `J` of coordinates**: the classes that vanish if a
coordinate `x i` with `i ∈ J` is replaced by the base point, and do not change if a coordinate
`x i` with `i ∉ J` is replaced by the base point. -/
def cohomologyPart (hP : ResetClosed a P) (J : Finset ι) :
    Submodule R (CohomologyRing R (TopCat.of P)) := setPart (resetPull R hP) J

variable {R} {hP : ResetClosed a P} {I J : Finset ι} {y z : CohomologyRing R (TopCat.of P)}

theorem mem_cohomologyPart : z ∈ cohomologyPart R hP J ↔
    (∀ i ∈ J, ringPull R (resetOn hP {i}) z = 0) ∧
      ∀ i ∉ J, ringPull R (resetOn hP {i}) z = z := Iff.rfl

variable (R hP) in
/-- **The multigrading.** The cohomology ring of `P` is the direct sum of the parts for the sets of
coordinates, with coefficients in any commutative ring. -/
theorem isInternal_cohomologyPart [Fintype ι] :
    DirectSum.IsInternal (cohomologyPart R hP) :=
  isInternal_setPart (fun i => by rw [resetPull_mul_resetPull, Finset.pair_eq_singleton]; rfl)
    fun i j => by
      change _ * _ = _ * _
      rw [resetPull_mul_resetPull, resetPull_mul_resetPull, Finset.pair_comm]

/-- The parts are compatible with the grading by degrees. -/
theorem mem_cohomologyPart_iff_forall_degree : z ∈ cohomologyPart R hP J ↔
    ∀ n, cohomologyOf n (z n) ∈ cohomologyPart R hP J := by
  have h (i : ι) (n : ℕ) : ringPull R (resetOn hP {i}) (cohomologyOf n (z n)) =
      cohomologyOf n (ringPull R (resetOn hP {i}) z n) :=
    (cohomologyRingMap_of _ n (z n)).trans
      (congrArg (cohomologyOf n) (cohomologyRingMap_apply (TopCat.ofHom (resetOn hP {i})) z n).symm)
  have h₀ (w : CohomologyRing R (TopCat.of P)) : w = 0 ↔ ∀ n, w n = 0 := DFinsupp.ext_iff
  have hof (n : ℕ) : Function.Injective
      (cohomologyOf (K := R) (X := TopCat.of P) n) := DirectSum.of_injective n
  simp only [mem_cohomologyPart, h]
  constructor
  · rintro ⟨h₁, h₂⟩ n
    exact ⟨fun i hi => by rw [h₁ i hi]; exact map_zero _, fun i hi => by rw [h₂ i hi]⟩
  · intro h'
    refine ⟨fun i hi => (h₀ _).mpr fun n => ?_, fun i hi => DFinsupp.ext fun n => ?_⟩
    · exact (map_eq_zero_iff _ (hof n)).mp ((h' n).1 i hi)
    · exact hof n ((h' n).2 i hi)

theorem one_mem_cohomologyPart : (1 : CohomologyRing R (TopCat.of P)) ∈ cohomologyPart R hP ∅ :=
  ⟨fun i hi => absurd hi (Finset.notMem_empty i), fun _ _ => map_one (ringPull R _)⟩

/-- **The product of classes of the parts for `I` and `J` lies in the part for `I ∪ J`.** -/
theorem mul_mem_cohomologyPart (hy : y ∈ cohomologyPart R hP I) (hz : z ∈ cohomologyPart R hP J) :
    y * z ∈ cohomologyPart R hP (I ∪ J) := by
  rw [mem_cohomologyPart] at *
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [map_mul]
    rcases Finset.mem_union.mp hi with h | h
    · rw [hy.1 i h, zero_mul]
    · rw [hz.1 i h, mul_zero]
  · rw [Finset.mem_union, not_or] at hi
    rw [map_mul, hy.2 i hi.1, hz.2 i hi.2]

/-- Resetting coordinates outside `J` does not change the classes of the part for `J`. -/
theorem ringPull_resetOn_of_mem (hz : z ∈ cohomologyPart R hP J) {T : Finset ι}
    (hT : Disjoint T J) : ringPull R (resetOn hP T) z = z := by
  rw [mem_cohomologyPart] at hz
  induction T using Finset.induction_on with
  | empty => rw [resetOn_empty, ringPull_id]
  | insert i T _ ih =>
    rw [Finset.disjoint_insert_left] at hT
    rw [Finset.insert_eq, ← resetOn_comp, ringPull_comp, hz.2 i hT.1]
    exact ih hT.2

/-- A map that commutes with the maps that reset coordinates respects the parts. -/
theorem ringPull_mem_cohomologyPart {hQ : ResetClosed a Q} (f : C(Q, P))
    (hf : ∀ i, (resetOn hP {i}).comp f = f.comp (resetOn hQ {i}))
    (hz : z ∈ cohomologyPart R hP J) : ringPull R f z ∈ cohomologyPart R hQ J := by
  rw [mem_cohomologyPart] at hz
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · refine (ringPull_comp R _ _ z).symm.trans ?_
    rw [← hf, ringPull_comp, hz.1 i hi, map_zero]
  · refine (ringPull_comp R _ _ z).symm.trans ?_
    rw [← hf, ringPull_comp, hz.2 i hi]

/-! ### Sections by coordinate subspaces -/

variable (a P) in
/-- The points `y` of the product over the set `J` that give a point of `P`, if the coordinates
outside `J` are filled with the base points. -/
def coordinateSection (J : Finset ι) : Set (∀ i : J, X i) :=
  {y | (fun i => if h : i ∈ J then y ⟨i, h⟩ else a i) ∈ P}

omit [∀ i, TopologicalSpace (X i)] in
theorem resetClosed_coordinateSection (hP : ResetClosed a P) (J : Finset ι) :
    ResetClosed (fun i : J => a i) (coordinateSection a P J) := by
  intro y hy i
  change _ ∈ P
  convert hP _ hy i.1 using 1
  funext j
  by_cases hj : j ∈ J
  · rcases eq_or_ne j i.1 with rfl | hne
    · simp [Function.update_self]
    · have : (⟨j, hj⟩ : J) ≠ i := fun h => hne (congrArg Subtype.val h)
      simp [hj, Function.update_of_ne this, Function.update_of_ne hne]
  · have hne : j ≠ i.1 := fun h => hj (h ▸ i.2)
    simp [hj, Function.update_of_ne hne]

variable (a P) in
/-- The inclusion of the section for the set `J`. -/
def sectionInclusion (J : Finset ι) : C(coordinateSection a P J, P) :=
  ⟨fun y => ⟨fun i => if h : i ∈ J then y.1 ⟨i, h⟩ else a i, y.2⟩,
    (continuous_pi fun i => by
      by_cases h : i ∈ J
      · simp only [h, dite_true]
        exact (continuous_apply _).comp continuous_subtype_val
      · simp only [h, dite_false]
        exact continuous_const).subtype_mk _⟩

variable [Fintype ι]

omit [∀ i, TopologicalSpace (X i)] in
theorem restrict_mem_coordinateSection (hP : ResetClosed a P) {x : ∀ i, X i} (hx : x ∈ P)
    (J : Finset ι) :
    (fun i : J => x i) ∈ coordinateSection a P J := by
  change _ ∈ P
  convert hP.piecewise_mem Jᶜ hx using 1
  funext i
  by_cases h : i ∈ J <;> simp [Finset.piecewise, h]

variable (hP) in
/-- The projection of `P` to the section for the set `J`. -/
def sectionProjection (J : Finset ι) : C(P, coordinateSection a P J) :=
  ⟨fun x => ⟨fun i => x.1 i, restrict_mem_coordinateSection hP x.2 J⟩,
    (continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val).subtype_mk _⟩

theorem sectionProjection_comp_sectionInclusion (hP : ResetClosed a P) (J : Finset ι) :
    (sectionProjection hP J).comp (sectionInclusion a P J) = .id _ :=
  ContinuousMap.ext fun _ => Subtype.ext (funext fun i => dite_eq_left i.2)

theorem sectionInclusion_comp_sectionProjection (hP : ResetClosed a P) (J : Finset ι) :
    (sectionInclusion a P J).comp (sectionProjection hP J) = resetOn hP Jᶜ :=
  ContinuousMap.ext fun x => Subtype.ext (funext fun i => by
    change (if h : i ∈ J then x.1 i else a i) = Jᶜ.piecewise a x.1 i
    by_cases h : i ∈ J <;> simp [Finset.piecewise, h])

omit [Fintype ι] in
theorem resetOn_comp_sectionInclusion (i : J) :
    (resetOn hP {i.1}).comp (sectionInclusion a P J) =
      (sectionInclusion a P J).comp (resetOn (resetClosed_coordinateSection hP J) {i}) := by
  refine ContinuousMap.ext fun y => Subtype.ext (funext fun j => ?_)
  change Finset.piecewise {i.1} a (fun i => if h : i ∈ J then y.1 ⟨i, h⟩ else a i) j =
    if h : j ∈ J then Finset.piecewise {i} (fun i : J => a i) y.1 ⟨j, h⟩ else a j
  by_cases h : j ∈ J <;> by_cases h' : j = i.1 <;>
    simp [Finset.piecewise, h, h', Subtype.ext_iff]

theorem sectionProjection_comp_resetOn (i : J) :
    (sectionProjection hP J).comp (resetOn hP {i.1}) =
      (resetOn (resetClosed_coordinateSection hP J) {i}).comp (sectionProjection hP J) := by
  refine ContinuousMap.ext fun x => Subtype.ext (funext fun j => ?_)
  change Finset.piecewise {i.1} a x.1 j.1 =
    Finset.piecewise {i} (fun i : J => a i) (fun i : J => x.1 i) j
  by_cases h' : j = i <;> simp [Finset.piecewise, h']

theorem sectionProjection_comp_resetOn_of_notMem {i : ι} (hi : i ∉ J) :
    (sectionProjection hP J).comp (resetOn hP {i}) = sectionProjection hP J := by
  refine ContinuousMap.ext fun x => Subtype.ext (funext fun j => ?_)
  change Finset.piecewise {i} a x.1 j.1 = x.1 j.1
  exact Finset.piecewise_eq_of_notMem _ _ _ fun h => hi (Finset.mem_singleton.mp h ▸ j.2)

omit [Fintype ι] in
theorem ringPull_sectionInclusion_mem (hz : z ∈ cohomologyPart R hP J) :
    ringPull R (sectionInclusion a P J) z ∈
      cohomologyPart R (resetClosed_coordinateSection hP J) Finset.univ := by
  rw [mem_cohomologyPart] at hz
  refine ⟨fun i _ => ?_, fun i hi => absurd (Finset.mem_univ i) hi⟩
  refine (ringPull_comp R _ _ z).symm.trans ?_
  rw [← resetOn_comp_sectionInclusion (hP := hP), ringPull_comp, hz.1 i.1 i.2, map_zero]

theorem ringPull_sectionProjection_mem {z : CohomologyRing R (TopCat.of (coordinateSection a P J))}
    (hz : z ∈ cohomologyPart R (resetClosed_coordinateSection hP J) Finset.univ) :
    ringPull R (sectionProjection hP J) z ∈ cohomologyPart R hP J := by
  rw [mem_cohomologyPart] at hz
  refine ⟨fun i hi => (ringPull_comp R _ _ z).symm.trans ?_,
    fun i hi => (ringPull_comp R _ _ z).symm.trans ?_⟩
  · rw [sectionProjection_comp_resetOn ⟨i, hi⟩, ringPull_comp, hz.1 ⟨i, hi⟩ (Finset.mem_univ _),
      map_zero]
  · rw [sectionProjection_comp_resetOn_of_notMem hi]

variable (R hP) in
/-- **The part for `J` is the part of the cohomology of the section `P_J` for the set of all
coordinates.** The isomorphism is the restriction to the section. -/
def cohomologyPartEquiv (J : Finset ι) : cohomologyPart R hP J ≃ₗ[R]
    cohomologyPart R (resetClosed_coordinateSection hP J) Finset.univ :=
  LinearEquiv.ofLinearMap
    ((ringPull R (sectionInclusion a P J)).toLinearMap.restrict
      fun _ hz => ringPull_sectionInclusion_mem hz)
    ((ringPull R (sectionProjection hP J)).toLinearMap.restrict
      fun _ hz => ringPull_sectionProjection_mem hz)
    (LinearMap.ext fun z => Subtype.ext ((ringPull_comp R _ _ z.1).symm.trans (by
      rw [sectionProjection_comp_sectionInclusion, ringPull_id]; rfl)))
    (LinearMap.ext fun z => Subtype.ext ((ringPull_comp R _ _ z.1).symm.trans (by
      rw [sectionInclusion_comp_sectionProjection]
      exact ringPull_resetOn_of_mem z.2 (Finset.disjoint_left.mpr fun i hi =>
        Finset.mem_compl.mp hi))))

theorem cohomologyPartEquiv_apply (z : cohomologyPart R hP J) :
    (cohomologyPartEquiv R hP J z).1 = ringPull R (sectionInclusion a P J) z.1 := rfl

theorem cohomologyPartEquiv_symm_apply
    (z : cohomologyPart R (resetClosed_coordinateSection hP J) Finset.univ) :
    ((cohomologyPartEquiv R hP J).symm z).1 = ringPull R (sectionProjection hP J) z.1 := rfl

/-! ### Products of the parts -/

variable (hP) in
/-- The projections of the section `P_{I ∪ J}` to `P_I` and `P_J`. -/
def sectionToProd (I J : Finset ι) : C(coordinateSection a P (I ∪ J),
    coordinateSection a P I × coordinateSection a P J) :=
  ((sectionProjection hP I).comp (sectionInclusion a P (I ∪ J))).prodMk
    ((sectionProjection hP J).comp (sectionInclusion a P (I ∪ J)))

/-- **The product of the parts for `I` and `J`** is the restriction of the cross product along the
map `P_{I ∪ J} → P_I × P_J`. For moment-angle complexes and disjoint sets `I` and `J` this map is
the inclusion of the moment-angle complex of `K_{I ∪ J}` into the one of the join `K_I * K_J`. -/
theorem pull_mul_pull_eq (y : CohomologyRing R (TopCat.of (coordinateSection a P I)))
    (z : CohomologyRing R (TopCat.of (coordinateSection a P J))) :
    ringPull R (sectionProjection hP I) y * ringPull R (sectionProjection hP J) z =
      ringPull R (sectionProjection hP (I ∪ J)) (ringPull R (sectionToProd hP I J)
        (ringPull R ContinuousMap.fst y * ringPull R ContinuousMap.snd z)) := by
  rw [map_mul, map_mul, ← ringPull_comp, ← ringPull_comp, ← ringPull_comp, ← ringPull_comp]
  refine congrArg₂ (fun f g => ringPull R f y * ringPull R g z) ?_ ?_
  · refine ContinuousMap.ext fun x => Subtype.ext (funext fun i => ?_)
    change x.1 i.1 = if h : i.1 ∈ I ∪ J then x.1 i.1 else a i.1
    rw [dite_eq_left (Finset.mem_union_left J i.2)]
  · refine ContinuousMap.ext fun x => Subtype.ext (funext fun i => ?_)
    change x.1 i.1 = if h : i.1 ∈ I ∪ J then x.1 i.1 else a i.1
    rw [dite_eq_left (Finset.mem_union_right I i.2)]

end Topology

end TopComb.MomentAngleRing
