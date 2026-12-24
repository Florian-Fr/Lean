module

public import TopComb.TransformationGroups.HomogeneousExamples.LorentzGroup
public import TopComb.TransformationGroups.HomogeneousExamples.SigmaCompact
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.OrthogonalGroup
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Hyperbolic space as a homogeneous space, and the components of `O(n, 1)`

T. tom Dieck, *Transformation Groups*, I(2.13). With the notation of `LorentzGroup.lean`:

* the group `O(n, 1)` acts transitively on the quadric `M = {q = -1}`, which has two components, one
  of them the sheet `Q` (`TopComb.connectedComponent_lorentzQuadric`,
  `TopComb.card_connectedComponents_lorentzQuadric`);
* `SO(n, 1)⁺` acts transitively on `Q` with isotropy group `SO(n)`, and `Q ≅ SO(n, 1)⁺/SO(n)` as
  `SO(n, 1)⁺`-spaces (`TopComb.lorentzSheetEquivariantHomeomorph`);
* `SO(n, 1)⁺` is the component of the identity of `O(n, 1)`
  (`TopComb.connectedComponent_one_lorentzGroup`), and for `n ≥ 1` the group `O(n, 1)` has four
  components and `SO(n, 1)` has two (`TopComb.card_connectedComponents_lorentzGroup`,
  `TopComb.card_connectedComponents_specialLorentzGroup`).
-/

@[expose] public section

noncomputable section

open Matrix MulAction Set Topology TauCeti

namespace TopComb

section Components

variable {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D] {f : X → D}

/-- If the fibres of a continuous map to a discrete space are connected, then they are the
components. -/
theorem connectedComponent_eq_preimage_singleton (hf : Continuous f)
    (h : ∀ x, IsPreconnected (f ⁻¹' {f x})) (x : X) : connectedComponent x = f ⁻¹' {f x} :=
  ((isClopen_discrete _).preimage hf).connectedComponent_subset rfl |>.antisymm
    ((h x).subset_connectedComponent rfl)

/-- If the fibres of a continuous map of `X` onto a discrete space `D` are connected, then `X` has
as many components as `D` has points. -/
theorem card_connectedComponents_eq_card (hf : Continuous f)
    (h : ∀ x, IsPreconnected (f ⁻¹' {f x})) (hs : Function.Surjective f) :
    Nat.card (ConnectedComponents X) = Nat.card D := by
  refine Nat.card_congr (Equiv.ofBijective hf.connectedComponentsLift ⟨?_, fun d => ?_⟩)
  · intro a b hab
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    rw [hf.connectedComponentsLift_apply_coe, hf.connectedComponentsLift_apply_coe] at hab
    rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_preimage_singleton hf h,
      connectedComponent_eq_preimage_singleton hf h, hab]
  · obtain ⟨x, rfl⟩ := hs d
    exact ⟨x, hf.connectedComponentsLift_apply_coe x⟩

end Components

variable {n : ℕ}

/-! ### Topology of the quadric and of the groups -/

/-- The form `q` is continuous. -/
theorem continuous_lorentzSq : Continuous (lorentzSq : (Fin n ⊕ Unit → ℝ) → ℝ) := by
  unfold lorentzSq
  fun_prop

/-- The sheet `Q` is closed in `ℝⁿ⁺¹`. -/
theorem isClosed_lorentzSheet : IsClosed (lorentzSheet n) :=
  (isClosed_eq continuous_lorentzSq continuous_const).inter
    (isClosed_le continuous_const (continuous_apply _))

instance : LocallyCompactSpace (lorentzSheet n) :=
  isClosed_lorentzSheet.locallyCompactSpace

/-- The matrix entries are continuous functions on `GL(n + 1, ℝ)`. -/
theorem continuous_generalLinearGroup_apply (i j : Fin n ⊕ Unit) :
    Continuous fun A : GL (Fin n ⊕ Unit) ℝ => A.1 i j :=
  Units.continuous_val.matrix_elem i j

/-- The group `O(n, 1)` is closed in `GL(n + 1, ℝ)`. -/
theorem isClosed_lorentzGroup : IsClosed (lorentzGroup n : Set (GL (Fin n ⊕ Unit) ℝ)) := by
  have h : (lorentzGroup n : Set (GL (Fin n ⊕ Unit) ℝ)) =
      ⋂ x, {A | lorentzSq (A.1 *ᵥ x) = lorentzSq x} := by
    ext A
    simp only [mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun x => isClosed_eq
    (continuous_lorentzSq.comp (Units.continuous_val.matrix_mulVec continuous_const))
    continuous_const

/-- The last diagonal entry of a matrix in `O(n, 1)` is not zero. -/
theorem lorentzGroup_time_ne_zero {A : GL (Fin n ⊕ Unit) ℝ} (hA : A ∈ lorentzGroup n) :
    A.1 (.inr ()) (.inr ()) ≠ 0 := by
  have h := time_ne_zero (mulVec_mem_lorentzQuadric hA lorentzBasePoint_mem_quadric)
  rwa [mulVec_lorentzBasePoint] at h

/-- The group `SO(n, 1)⁺` is closed in `GL(n + 1, ℝ)`. -/
theorem isClosed_properLorentzGroup :
    IsClosed (properLorentzGroup n : Set (GL (Fin n ⊕ Unit) ℝ)) := by
  have h : (properLorentzGroup n : Set (GL (Fin n ⊕ Unit) ℝ)) =
      (lorentzGroup n : Set (GL (Fin n ⊕ Unit) ℝ)) ∩
        ({A | A.1.det = 1} ∩ {A | 0 ≤ A.1 (.inr ()) (.inr ())}) := by
    ext A
    rw [SetLike.mem_coe, mem_properLorentzGroup_iff]
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.le⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.lt_of_ne (lorentzGroup_time_ne_zero h.1).symm⟩⟩
  rw [h]
  exact isClosed_lorentzGroup.inter
    ((isClosed_eq Units.continuous_val.matrix_det continuous_const).inter
      (isClosed_le continuous_const (continuous_generalLinearGroup_apply _ _)))

instance : SigmaCompactSpace (properLorentzGroup n) :=
  haveI : SigmaCompactSpace (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :=
    inferInstanceAs (SigmaCompactSpace (Fin n ⊕ Unit → Fin n ⊕ Unit → ℝ))
  isClosed_properLorentzGroup.sigmaCompactSpace

/-! ### The actions -/

/-- The action `(A, x) ↦ A x` of `O(n, 1)` on the quadric `M`. -/
instance lorentzQuadricMulAction : MulAction (lorentzGroup n) (lorentzQuadric n) where
  smul A x := ⟨A.1.1 *ᵥ x.1, mulVec_mem_lorentzQuadric A.2 x.2⟩
  one_smul x := Subtype.ext (one_mulVec x.1)
  mul_smul A B x := Subtype.ext (mulVec_mulVec x.1 A.1.1 B.1.1).symm

/-- The action of `O(n, 1)` on the quadric is the matrix product. -/
theorem coe_lorentzQuadric_smul (A : lorentzGroup n) (x : lorentzQuadric n) :
    (A • x).1 = A.1.1 *ᵥ x.1 :=
  rfl

/-- The action `(A, x) ↦ A x` of `SO(n, 1)⁺` on the sheet `Q`. -/
instance lorentzSheetMulAction : MulAction (properLorentzGroup n) (lorentzSheet n) where
  smul A x := ⟨A.1.1 *ᵥ x.1, (mem_orthochronousGroup_iff A.2.2.1).1 A.2.2 x.1 x.2⟩
  one_smul x := Subtype.ext (one_mulVec x.1)
  mul_smul A B x := Subtype.ext (mulVec_mulVec x.1 A.1.1 B.1.1).symm

/-- The action of `SO(n, 1)⁺` on the sheet `Q` is the matrix product. -/
theorem coe_lorentzSheet_smul (A : properLorentzGroup n) (x : lorentzSheet n) :
    (A • x).1 = A.1.1 *ᵥ x.1 :=
  rfl

instance : ContinuousSMul (lorentzGroup n) (lorentzQuadric n) :=
  ⟨((Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)).matrix_mulVec
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

instance : ContinuousSMul (properLorentzGroup n) (lorentzSheet n) :=
  ⟨((Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)).matrix_mulVec
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- The group `SO(n, 1)⁺` acts transitively on the sheet `Q`. -/
instance isPretransitive_lorentzSheet : IsPretransitive (properLorentzGroup n) (lorentzSheet n) :=
  .of_orbit (x₀ := ⟨lorentzBasePoint n, lorentzBasePoint_mem_sheet⟩) fun x =>
    ⟨⟨lorentzBoost x.2, lorentzBoost_mem x.2⟩, Subtype.ext (lorentzBoost_mulVec x.2)⟩

/-- The matrix `-1` lies in `O(n, 1)`. -/
theorem neg_one_mem_lorentzGroup : (-1 : GL (Fin n ⊕ Unit) ℝ) ∈ lorentzGroup n := by
  intro x
  rw [Units.val_neg, Units.val_one, neg_mulVec, one_mulVec]
  simp [lorentzSq]

/-- The group `O(n, 1)` acts transitively on the quadric `M`. -/
instance isPretransitive_lorentzQuadric : IsPretransitive (lorentzGroup n) (lorentzQuadric n) :=
  .of_orbit (x₀ := ⟨lorentzBasePoint n, lorentzBasePoint_mem_quadric⟩) fun x => by
    rcases (time_ne_zero x.2).lt_or_gt with h | h
    · have hx : -x.1 ∈ lorentzSheet n := by
        refine mem_lorentzSheet_iff.2 ⟨?_, by simpa using h⟩
        have h1 : lorentzSq x.1 = -1 := x.2
        change lorentzSq (-x.1) = -1
        rw [← h1]
        simp [lorentzSq]
      refine ⟨⟨-1 * lorentzBoost hx, mul_mem neg_one_mem_lorentzGroup
        (mem_properLorentzGroup_iff.1 (lorentzBoost_mem hx)).1⟩, Subtype.ext ?_⟩
      rw [coe_lorentzQuadric_smul]
      change (-1 * lorentzBoost hx).1 *ᵥ lorentzBasePoint n = x.1
      rw [Units.val_mul, ← mulVec_mulVec, lorentzBoost_mulVec, Units.val_neg, Units.val_one,
        neg_mulVec, one_mulVec, neg_neg]
    · have hx : x.1 ∈ lorentzSheet n := mem_lorentzSheet_iff.2 ⟨x.2, h⟩
      exact ⟨⟨lorentzBoost hx, (mem_properLorentzGroup_iff.1 (lorentzBoost_mem hx)).1⟩,
        Subtype.ext (lorentzBoost_mulVec hx)⟩

/-! ### The isotropy group -/

variable (n) in
/-- The homomorphism `B ↦ B ⊕ 1` from `SO(n)` to `GL(n + 1, ℝ)`. -/
def rotationToGL : specialOrthogonalGroup (Fin n) ℝ →* GL (Fin n ⊕ Unit) ℝ :=
  MonoidHom.toHomUnits
    { toFun B := fromBlocks B.1 0 0 1
      map_one' := fromBlocks_one
      map_mul' B C := by simp [fromBlocks_multiply] }

/-- The matrix `B ⊕ 1`. -/
theorem coe_rotationToGL (B : specialOrthogonalGroup (Fin n) ℝ) :
    (rotationToGL n B).1 = fromBlocks B.1 0 0 1 :=
  rfl

/-- For `B ∈ SO(n)`, the matrix `B ⊕ 1` lies in `SO(n, 1)⁺`. -/
theorem rotationToGL_mem (B : specialOrthogonalGroup (Fin n) ℝ) :
    rotationToGL n B ∈ properLorentzGroup n := by
  refine mem_properLorentzGroup_iff.2 ⟨fun x => ?_, ?_, ?_⟩
  · have hB := (mem_specialOrthogonalGroup_iff.1 B.2).1
    have h1 : B.1ᵀ * B.1 = 1 := (mem_orthogonalGroup_iff' _ _).1 hB
    have h2 : (B.1 *ᵥ (x ∘ Sum.inl)) ⬝ᵥ (B.1 *ᵥ (x ∘ Sum.inl)) =
        (x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl) := by
      rw [dotProduct_mulVec, vecMul_mulVec, h1, vecMul_one]
    rw [coe_rotationToGL, fromBlocks_mulVec]
    simp only [dotProduct, ← sq, Function.comp_apply] at h2
    simp [lorentzSq, h2]
  · rw [coe_rotationToGL, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact (mem_specialOrthogonalGroup_iff.1 B.2).2
  · simp [coe_rotationToGL]

variable (n) in
/-- The homomorphism `B ↦ B ⊕ 1` from `SO(n)` to `SO(n, 1)⁺`. -/
def rotationToLorentz : specialOrthogonalGroup (Fin n) ℝ →* properLorentzGroup n :=
  (rotationToGL n).codRestrict _ rotationToGL_mem

/-- The homomorphism `B ↦ B ⊕ 1` is continuous. -/
theorem continuous_rotationToLorentz : Continuous (rotationToLorentz n) := by
  have h : Continuous fun B : specialOrthogonalGroup (Fin n) ℝ => (rotationToGL n B).1 :=
    continuous_subtype_val.matrix_fromBlocks continuous_const continuous_const continuous_const
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨h, ?_⟩) _
  have h' : (fun B => (↑(rotationToGL n B)⁻¹ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)) =
      fun B => (rotationToGL n B⁻¹).1 := by
    funext B
    rw [map_inv]
  exact h' ▸ h.comp continuous_inv

/-- The homomorphism `B ↦ B ⊕ 1` is injective. -/
theorem rotationToLorentz_injective : Function.Injective (rotationToLorentz n) := by
  intro B C h
  have h' : fromBlocks B.1 0 0 (1 : Matrix Unit Unit ℝ) = fromBlocks C.1 0 0 1 :=
    congrArg (fun A => A.1.1) h
  exact Subtype.ext (fromBlocks_inj.1 h').1

variable (n) in
/-- The group `SO(n)` is isomorphic, as a topological group, to the group of the matrices `B ⊕ 1`
in `SO(n, 1)⁺`. -/
def rotationEquivRange : specialOrthogonalGroup (Fin n) ℝ ≃ₜ* (rotationToLorentz n).range :=
  ContinuousMonoidHom.equivRangeOfIsEmbedding ⟨rotationToLorentz n, continuous_rotationToLorentz⟩
    (continuous_rotationToLorentz.isClosedEmbedding rotationToLorentz_injective).isEmbedding

/-- The isotropy group of `(0, …, 0, 1) ∈ Q` in `SO(n, 1)⁺` consists of the matrices `B ⊕ 1` with
`B ∈ SO(n)`. -/
theorem stabilizer_lorentzBasePoint :
    stabilizer (properLorentzGroup n)
        (⟨lorentzBasePoint n, lorentzBasePoint_mem_sheet⟩ : lorentzSheet n) =
      (rotationToLorentz n).range := by
  ext A
  rw [mem_stabilizer_iff, Subtype.ext_iff, coe_lorentzSheet_smul]
  constructor
  · intro h
    obtain ⟨hA, hdet, -⟩ := mem_properLorentzGroup_iff.1 A.2
    have hc : ∀ i, A.1.1 i (.inr ()) = lorentzBasePoint n i := fun i => by
      rw [← mulVec_lorentzBasePoint A.1.1, h]
    have hr : ∀ i : Fin n, A.1.1 (.inr ()) (.inl i) = 0 := fun i => by
      have h1 := lorentzForm_mulVec hA (Pi.single (.inl i) 1) (lorentzBasePoint n)
      rw [h, lorentzForm_basePoint, lorentzForm_basePoint] at h1
      simpa using h1
    have hb : A.1.1 = fromBlocks A.1.1.toBlocks₁₁ 0 0 1 := by
      conv_lhs => rw [← fromBlocks_toBlocks A.1.1]
      congr 1
      · ext i j
        simpa [lorentzBasePoint, toBlocks₁₂] using hc (.inl i)
      · ext i j
        exact hr j
      · ext i j
        simpa [lorentzBasePoint, toBlocks₂₂] using hc (.inr ())
    have ho : A.1.1.toBlocks₁₁ ∈ specialOrthogonalGroup (Fin n) ℝ := by
      refine mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' _ _).2 ?_, ?_⟩
      · ext i j
        have h1 := lorentzForm_mulVec hA (Pi.single (.inl i) 1) (Pi.single (.inl j) 1)
        simp only [lorentzForm, mulVec_single_one, col_apply, hr] at h1
        rw [Matrix.mul_apply, Matrix.one_apply]
        simpa [Pi.single_apply, eq_comm, toBlocks₁₁] using h1
      · rw [hb, det_fromBlocks_zero₂₁, det_one, mul_one] at hdet
        exact hdet
    exact ⟨⟨_, ho⟩, Subtype.ext (Units.ext hb.symm)⟩
  · rintro ⟨B, rfl⟩
    change fromBlocks B.1 0 0 1 *ᵥ lorentzBasePoint n = lorentzBasePoint n
    ext i
    rw [mulVec_lorentzBasePoint]
    rcases i with i | i <;> simp [lorentzBasePoint]

/-- **Hyperbolic space as a homogeneous space** (tom Dieck, *Transformation Groups*, I(2.13)): the
map `A SO(n) ↦ A (0, …, 0, 1)` is an isomorphism `SO(n, 1)⁺/SO(n) ≅ Q` of `SO(n, 1)⁺`-spaces. -/
def lorentzSheetEquivariantHomeomorph (n : ℕ) :
    EquivariantHomeomorph (properLorentzGroup n)
      (properLorentzGroup n ⧸ (rotationToLorentz n).range) (lorentzSheet n) :=
  homogeneousSpaceEquivariantHomeomorphOfSigmaCompact _ _ stabilizer_lorentzBasePoint

/-- The isomorphism `SO(n, 1)⁺/SO(n) ≅ Q` sends the coset of `A` to `A (0, …, 0, 1)`. -/
theorem lorentzSheetEquivariantHomeomorph_mk (A : properLorentzGroup n) :
    lorentzSheetEquivariantHomeomorph n (A : properLorentzGroup n ⧸ (rotationToLorentz n).range) =
      A • ⟨lorentzBasePoint n, lorentzBasePoint_mem_sheet⟩ :=
  homogeneousSpaceEquivariantHomeomorphOfSigmaCompact_mk _ _ _ A

/-! ### Components -/

/-- The sheet `Q` is connected. -/
instance connectedSpace_lorentzSheet : ConnectedSpace (lorentzSheet n) := by
  have h (x : Fin n → ℝ) : 0 ≤ 1 + ∑ i, x i ^ 2 := by positivity
  let f : (Fin n → ℝ) → lorentzSheet n := fun x =>
    ⟨Sum.elim x fun _ => √(1 + ∑ i, x i ^ 2), by
      constructor
      · simp [lorentzSq, Real.sq_sqrt (h x)]
      · exact Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    rcases k with i | i
    · exact continuous_apply i
    · exact Continuous.sqrt (by fun_prop)
  refine Function.Surjective.connectedSpace (f := f) (fun y => ⟨fun i => y.1 (.inl i), ?_⟩) hf
  refine Subtype.ext (funext fun k => ?_)
  rcases k with i | ⟨⟩
  · rfl
  · change √(1 + ∑ i, y.1 (.inl i) ^ 2) = y.1 (.inr ())
    rw [← time_sq_of_mem_lorentzQuadric y.2.1]
    exact Real.sqrt_sq (zero_le_one.trans y.2.2)

/-- The function on the quadric which records the sign of the last coordinate. -/
def lorentzQuadricSign (x : lorentzQuadric n) : Bool := decide (0 < x.1 (.inr ()))

/-- The sign of the last coordinate is a continuous function on the quadric. -/
theorem continuous_lorentzQuadricSign : Continuous (lorentzQuadricSign (n := n)) := by
  have hc : Continuous fun x : lorentzQuadric n => x.1 (.inr ()) :=
    (continuous_apply _).comp continuous_subtype_val
  rw [continuous_bool_rng true]
  refine ⟨?_, ?_⟩
  · convert isClosed_le (f := fun _ => (0 : ℝ)) continuous_const hc using 1
    ext x
    simp only [lorentzQuadricSign, mem_preimage, mem_singleton_iff, decide_eq_true_eq,
      mem_ofPred_eq]
    exact ⟨le_of_lt, fun h => h.lt_of_ne (time_ne_zero x.2).symm⟩
  · convert isOpen_lt (f := fun _ => (0 : ℝ)) continuous_const hc using 1
    ext x
    simp [lorentzQuadricSign]

/-- The two subsets of the quadric where the last coordinate has a given sign are connected. -/
theorem isPreconnected_lorentzQuadricSign (x : lorentzQuadric n) :
    IsPreconnected (lorentzQuadricSign (n := n) ⁻¹' {lorentzQuadricSign x}) := by
  have hneg : ∀ y ∈ lorentzQuadric n, -y ∈ lorentzQuadric n := fun y hy => by
    have h1 : lorentzSq y = -1 := hy
    change lorentzSq (-y) = -1
    rw [← h1]
    simp [lorentzSq]
  let i : lorentzSheet n → lorentzQuadric n := fun y => ⟨y.1, y.2.1⟩
  let j : lorentzSheet n → lorentzQuadric n := fun y => ⟨-y.1, hneg _ y.2.1⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hj : Continuous j := continuous_subtype_val.neg.subtype_mk _
  by_cases hx : 0 < x.1 (.inr ())
  · convert isPreconnected_range hi using 1
    ext y
    simp only [lorentzQuadricSign, mem_preimage, mem_singleton_iff, decide_eq_decide, hx, iff_true]
    exact ⟨fun h => ⟨⟨y.1, mem_lorentzSheet_iff.2 ⟨y.2, h⟩⟩, rfl⟩, by
      rintro ⟨z, rfl⟩
      exact (mem_lorentzSheet_iff.1 z.2).2⟩
  · convert isPreconnected_range hj using 1
    ext y
    simp only [lorentzQuadricSign, mem_preimage, mem_singleton_iff, decide_eq_decide, hx, iff_false]
    constructor
    · intro h
      have h1 := (not_lt.1 h).lt_of_ne (time_ne_zero y.2)
      exact ⟨⟨-y.1, mem_lorentzSheet_iff.2 ⟨hneg _ y.2, by simpa using h1⟩⟩,
        Subtype.ext (neg_neg y.1)⟩
    · rintro ⟨z, rfl⟩
      have := (mem_lorentzSheet_iff.1 z.2).2
      simpa [j] using this.le

/-- The sheet `Q` is the component of `(0, …, 0, 1)` in the quadric `M`. -/
theorem connectedComponent_lorentzQuadric :
    connectedComponent (⟨lorentzBasePoint n, lorentzBasePoint_mem_quadric⟩ : lorentzQuadric n) =
      {x | x.1 ∈ lorentzSheet n} := by
  rw [connectedComponent_eq_preimage_singleton continuous_lorentzQuadricSign
    isPreconnected_lorentzQuadricSign]
  ext x
  simp [lorentzQuadricSign, lorentzBasePoint, mem_lorentzSheet_iff]

/-- The quadric `M` has two components. -/
theorem card_connectedComponents_lorentzQuadric :
    Nat.card (ConnectedComponents (lorentzQuadric n)) = 2 := by
  rw [card_connectedComponents_eq_card continuous_lorentzQuadricSign
    isPreconnected_lorentzQuadricSign]
  · simp
  · have h : -lorentzBasePoint n ∈ lorentzQuadric n := by
      simp [lorentzQuadric, lorentzSq, lorentzBasePoint]
    rintro (_ | _)
    · exact ⟨⟨_, h⟩, by simp [lorentzQuadricSign, lorentzBasePoint]⟩
    · exact ⟨⟨_, lorentzBasePoint_mem_quadric⟩, by simp [lorentzQuadricSign, lorentzBasePoint]⟩

/-- The group `SO(n, 1)⁺` is connected. -/
instance connectedSpace_properLorentzGroup : ConnectedSpace (properLorentzGroup n) :=
  haveI : ConnectedSpace (rotationToLorentz n).range :=
    (rotationEquivRange n).toHomeomorph.surjective.connectedSpace
      (rotationEquivRange n).toHomeomorph.continuous
  haveI : ConnectedSpace (properLorentzGroup n ⧸ (rotationToLorentz n).range) :=
    (lorentzSheetEquivariantHomeomorph n).toHomeomorph.symm.surjective.connectedSpace
      (lorentzSheetEquivariantHomeomorph n).toHomeomorph.symm.continuous
  Subgroup.connectedSpace_of_quotient (rotationToLorentz n).range

/-- The determinant of a matrix in `O(n, 1)` is `1` or `-1`. -/
theorem lorentzGroup_det_eq {A : GL (Fin n ⊕ Unit) ℝ} (hA : A ∈ lorentzGroup n) :
    A.1.det = 1 ∨ A.1.det = -1 := by
  let J : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := diagonal (Sum.elim 1 fun _ => -1)
  have hJ (x y : Fin n ⊕ Unit → ℝ) : x ⬝ᵥ (J *ᵥ y) = lorentzForm x y := by
    simp [J, mulVec_diagonal, dotProduct, Fintype.sum_sum_type, lorentzForm, sub_eq_add_neg]
  have h : A.1ᵀ * J * A.1 = J := by
    refine ext_iff_mulVec.2 fun y => ?_
    refine dotProduct_eq _ _ fun x => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm _ x, dotProduct_comm _ x, hJ,
      dotProduct_mulVec, vecMul_transpose, hJ, lorentzForm_mulVec hA]
  have hd := congrArg det h
  rw [det_mul, det_mul, det_transpose] at hd
  have h0 : J.det ≠ 0 := by
    simp [J, det_diagonal]
  have h1 : A.1.det * A.1.det = 1 := by
    apply mul_right_cancel₀ h0
    linear_combination hd
  exact mul_self_eq_one_iff.1 h1

/-- The function on `O(n, 1)` which records whether the determinant and the last diagonal entry are
positive. -/
def lorentzGroupSign (A : lorentzGroup n) : Bool × Bool :=
  (decide (A.1.1.det = 1), decide (0 < A.1.1 (.inr ()) (.inr ())))

/-- The signs of the determinant and of the last diagonal entry are continuous on `O(n, 1)`. -/
theorem continuous_lorentzGroupSign : Continuous (lorentzGroupSign (n := n)) := by
  have hv : Continuous fun A : lorentzGroup n => A.1.1 :=
    Units.continuous_val.comp continuous_subtype_val
  have hd : Continuous fun A : lorentzGroup n => A.1.1.det := hv.matrix_det
  have ht : Continuous fun A : lorentzGroup n => A.1.1 (.inr ()) (.inr ()) := hv.matrix_elem _ _
  refine Continuous.prodMk ?_ ?_
  · rw [continuous_bool_rng true]
    refine ⟨?_, ?_⟩
    · convert isClosed_eq (g := fun _ => (1 : ℝ)) hd continuous_const using 1
      ext A
      simp
    · convert isOpen_lt (f := fun _ => (0 : ℝ)) continuous_const hd using 1
      ext A
      rcases lorentzGroup_det_eq A.2 with h | h <;> norm_num [h]
  · rw [continuous_bool_rng true]
    refine ⟨?_, ?_⟩
    · convert isClosed_le (f := fun _ => (0 : ℝ)) continuous_const ht using 1
      ext A
      simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
      exact ⟨le_of_lt, fun h => h.lt_of_ne (lorentzGroup_time_ne_zero A.2).symm⟩
    · convert isOpen_lt (f := fun _ => (0 : ℝ)) continuous_const ht using 1
      ext A
      simp

/-- If two matrices of `O(n, 1)` have the same signs, then they differ by a factor in
`SO(n, 1)⁺`. -/
theorem inv_mul_mem_properLorentzGroup {A B : lorentzGroup n}
    (h : lorentzGroupSign A = lorentzGroupSign B) : A.1⁻¹ * B.1 ∈ properLorentzGroup n := by
  simp only [lorentzGroupSign, Prod.mk.injEq, decide_eq_decide] at h
  refine mem_properLorentzGroup_iff.2 ⟨mul_mem (inv_mem A.2) B.2, ?_, ?_⟩
  · have hAB : A.1.1.det = B.1.1.det := by
      rcases lorentzGroup_det_eq A.2 with h1 | h1
      · rw [h1, h.1.1 h1]
      · rcases lorentzGroup_det_eq B.2 with h2 | h2
        · rw [h.1.2 h2, h2]
        · rw [h1, h2]
    have hi : (A.1⁻¹).1.det * A.1.1.det = 1 := by
      rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    rw [Units.val_mul, det_mul, ← hAB, hi]
  · refine (inv_mul_time_pos_iff A.2 B.2).2 ?_
    rcases (lorentzGroup_time_ne_zero A.2).lt_or_gt with h1 | h1
    · exact mul_pos_of_neg_of_neg ((not_lt.1 fun h2 => h1.not_gt (h.2.2 h2)).lt_of_ne
        (lorentzGroup_time_ne_zero B.2)) h1
    · exact mul_pos (h.2.1 h1) h1

/-- Let `H` be a group between `SO(n, 1)⁺` and `O(n, 1)`. The subsets of `H` where the determinant
and the last diagonal entry have given signs are connected. -/
theorem isPreconnected_lorentzGroupSign (H : Subgroup (GL (Fin n ⊕ Unit) ℝ))
    (h1 : properLorentzGroup n ≤ H) (h2 : H ≤ lorentzGroup n) (A : H) :
    IsPreconnected ((fun B : H => lorentzGroupSign ⟨B.1, h2 B.2⟩) ⁻¹'
      {lorentzGroupSign ⟨A.1, h2 A.2⟩}) := by
  let j : properLorentzGroup n → H := fun C => A * ⟨C.1, h1 C.2⟩
  have hj : Continuous j := continuous_const.mul (continuous_subtype_val.subtype_mk _)
  convert isPreconnected_range hj using 1
  ext B
  constructor
  · intro h
    exact ⟨⟨_, inv_mul_mem_properLorentzGroup (Eq.symm h)⟩, Subtype.ext (mul_inv_cancel_left _ _)⟩
  · rintro ⟨C, rfl⟩
    obtain ⟨hC, hdet, ht⟩ := mem_properLorentzGroup_iff.1 C.2
    have hd : (A.1 * C.1).1.det = A.1.1.det := by
      rw [Units.val_mul, det_mul, hdet, mul_one]
    have hs := inv_mul_time_pos_iff (h2 A.2) (mul_mem (h2 A.2) hC)
    rw [inv_mul_cancel_left] at hs
    have hs' := hs.1 ht
    simp only [mem_preimage, mem_singleton_iff, lorentzGroupSign, Prod.mk.injEq, decide_eq_decide]
    change ((A.1 * C.1).1.det = 1 ↔ _) ∧ (0 < (A.1 * C.1).1 (.inr ()) (.inr ()) ↔ _)
    rw [hd]
    exact ⟨Iff.rfl, fun h => pos_of_mul_pos_right hs' h.le, fun h => pos_of_mul_pos_left hs' h.le⟩

/-- The group `SO(n, 1)⁺` is the component of the identity of `O(n, 1)`. -/
theorem connectedComponent_one_lorentzGroup :
    connectedComponent (1 : lorentzGroup n) = {A | A.1 ∈ properLorentzGroup n} := by
  rw [connectedComponent_eq_preimage_singleton continuous_lorentzGroupSign
    (isPreconnected_lorentzGroupSign _ (inf_le_left.trans inf_le_left) le_rfl)]
  ext A
  simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, mem_properLorentzGroup_iff, A.2,
    true_and]
  simp [lorentzGroupSign]

/-- For `i ≤ n`, the `i`-th coordinate vector is a vector on which `q` takes the value `1`. -/
theorem lorentzSq_single (i : Fin n) : lorentzSq (Pi.single (.inl i) 1 : Fin n ⊕ Unit → ℝ) = 1 := by
  simp [lorentzSq, Pi.single_apply]

/-- The reflection with respect to a coordinate vector of `ℝⁿ` fixes `(0, …, 0, 1)`. -/
theorem lorentzReflection_single_time (i : Fin n) :
    (lorentzReflection (Pi.single (.inl i) 1) (by rw [lorentzSq_single]; exact one_ne_zero)).1
      (.inr ()) (.inr ()) = 1 := by
  rw [coe_lorentzReflection, ← mulVec_lorentzBasePoint (lorentzReflectionMatrix _),
    lorentzReflectionMatrix_mulVec]
  simp [lorentzBasePoint]

/-- The reflection with respect to `(0, …, 0, 1)` has last diagonal entry `-1`. -/
theorem lorentzReflection_basePoint_time :
    (lorentzReflection (lorentzBasePoint n) lorentzSq_basePoint_ne_zero).1
      (.inr ()) (.inr ()) = -1 := by
  have h : lorentzSq (lorentzBasePoint n) = -1 := lorentzBasePoint_mem_quadric
  rw [coe_lorentzReflection, ← mulVec_lorentzBasePoint (lorentzReflectionMatrix _),
    lorentzReflectionMatrix_mulVec,
    lorentzForm_self, h]
  simp [lorentzBasePoint]
  norm_num

/-- For `n ≥ 1` the group `O(n, 1)` has four components. -/
theorem card_connectedComponents_lorentzGroup [NeZero n] :
    Nat.card (ConnectedComponents (lorentzGroup n)) = 4 := by
  rw [card_connectedComponents_eq_card continuous_lorentzGroupSign
    (isPreconnected_lorentzGroupSign _ (inf_le_left.trans inf_le_left) le_rfl)]
  · simp
  · have hs : lorentzSq (Pi.single (.inl 0) 1 : Fin n ⊕ Unit → ℝ) ≠ 0 := by
      rw [lorentzSq_single]
      exact one_ne_zero
    let R : lorentzGroup n := ⟨_, lorentzReflection_mem _ hs⟩
    let S : lorentzGroup n := ⟨_, lorentzReflection_mem _ lorentzSq_basePoint_ne_zero⟩
    have hR : R.1.1.det = -1 := det_lorentzReflectionMatrix hs
    have hS : S.1.1.det = -1 := det_lorentzReflectionMatrix lorentzSq_basePoint_ne_zero
    have hRt : R.1.1 (.inr ()) (.inr ()) = 1 := lorentzReflection_single_time 0
    have hSt : S.1.1 (.inr ()) (.inr ()) = -1 := lorentzReflection_basePoint_time
    have hRS := inv_mul_time_pos_iff R.2 S.2
    have hRSd : (R⁻¹ * S).1.1.det = 1 := by
      have hi : (R.1⁻¹).1.det * R.1.1.det = 1 := by
        rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
      change (R.1⁻¹ * S.1).1.det = 1
      rw [Units.val_mul, det_mul, hS, ← hR, hi]
    rw [hRt, hSt] at hRS
    rintro ⟨_ | _, _ | _⟩
    · exact ⟨S, by simp only [lorentzGroupSign, hS, hSt]; norm_num⟩
    · exact ⟨R, by simp only [lorentzGroupSign, hR, hRt]; norm_num⟩
    · refine ⟨R⁻¹ * S, ?_⟩
      simp only [lorentzGroupSign, hRSd]
      refine Prod.ext (by simp) (decide_eq_false fun h => ?_)
      have := hRS.1 h
      norm_num at this
    · exact ⟨1, by simp [lorentzGroupSign]⟩

/-- For `n ≥ 1` the group `SO(n, 1)` has two components. -/
theorem card_connectedComponents_specialLorentzGroup [NeZero n] :
    Nat.card (ConnectedComponents (specialLorentzGroup n)) = 2 := by
  have hle : specialLorentzGroup n ≤ lorentzGroup n := inf_le_left
  let g : specialLorentzGroup n → lorentzGroup n := fun A => ⟨A.1, hle A.2⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  have hdet : ∀ A : specialLorentzGroup n, (lorentzGroupSign (g A)).1 = true := fun A =>
    decide_eq_true (mem_specialLorentzGroup_iff.1 A.2).2
  rw [card_connectedComponents_eq_card (f := fun A => (lorentzGroupSign (g A)).2)
    (continuous_snd.comp (continuous_lorentzGroupSign.comp hg))]
  · simp
  · intro A
    convert isPreconnected_lorentzGroupSign _ inf_le_left hle A using 1
    ext B
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h => Prod.ext ((hdet B).trans (hdet A).symm) h, fun h => congrArg Prod.snd h⟩
  · have hs : lorentzSq (Pi.single (.inl 0) 1 : Fin n ⊕ Unit → ℝ) ≠ 0 := by
      rw [lorentzSq_single]
      exact one_ne_zero
    have hR := lorentzReflection_mem _ hs
    have hS := lorentzReflection_mem _ (lorentzSq_basePoint_ne_zero (n := n))
    have hRS := inv_mul_time_pos_iff hR hS
    rw [lorentzReflection_single_time, lorentzReflection_basePoint_time] at hRS
    have hd : ((lorentzReflection _ hs)⁻¹ *
        lorentzReflection _ (lorentzSq_basePoint_ne_zero (n := n))).1.det = 1 := by
      have hi : ((lorentzReflection _ hs)⁻¹).1.det * (lorentzReflection _ hs).1.det = 1 := by
        rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
      rw [coe_lorentzReflection _ hs, det_lorentzReflectionMatrix hs] at hi
      rw [Units.val_mul, det_mul, coe_lorentzReflection _ lorentzSq_basePoint_ne_zero,
        det_lorentzReflectionMatrix lorentzSq_basePoint_ne_zero, hi]
    rintro (_ | _)
    · refine ⟨⟨_, mem_specialLorentzGroup_iff.2 ⟨mul_mem (inv_mem hR) hS, hd⟩⟩,
        decide_eq_false fun h => ?_⟩
      have := hRS.1 h
      norm_num at this
    · exact ⟨1, by simp [lorentzGroupSign, g]⟩

end TopComb
