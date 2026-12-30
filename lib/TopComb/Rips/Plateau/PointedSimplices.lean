module

public import TopComb.Index.OddCover
public import TopComb.Rips.Plateau.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The height of the space of inscribed regular simplices in odd dimensions

Let `F_m` be the space of regular `(m+1)`-simplices inscribed in `S^m`, with the involution
`P ↦ -P`, and let `m` be odd. The space of pairs `(P, p)` with a vertex `p` of `P` is the
homogeneous space of `SO(m+1)` for the stabilizer of a pair `(P₀, v₀)`. The projection
`(P, p) ↦ P` is an equivariant covering of `F_m` with `m + 2` sheets, and `(P, p) ↦ p` is an odd map
to `S^m`. Since `m + 2` is odd, the transfer gives `ω(F_m)^{m+1} = 0`:

* `heightLE_simplexSpace_of_odd`: **the Stiefel–Whitney height of `F_m` is at most `m` if `m` is
  odd.**

For `m = 1, 3, 7` this is the upper bound for `swh(F_m)` in Proposition 5.2 of S. Lim, F. Mémoli,
Q. Wang, *The First Plateau for the Vietoris–Rips Coindex of Spheres*, arXiv:2612.10355. The proof
there uses a Sylow 2-subgroup of the stabilizer of the pair `{P₀, -P₀}`.
-/

@[expose] public section

noncomputable section

open TopComb.Discontinuity TopComb.AlexandrovSpaces Topology

namespace TopComb.Rips.Plateau

open Examples CriticalSphere CriticalSphere.RegularFrame

variable {m : ℕ}

theorem support_referenceUniformLaw [DecidableEq (AngSphere (SphereAmbient m))] :
    (referenceUniformLaw m).1.1.weights.support = Finset.univ.image (reference m).vertex := by
  have h : (referenceUniformLaw m).1.1.weights.support = referenceSimplex m :=
    support_regularUniformLawOfFace _ _ _ _
  rw [h]
  ext x
  simp only [referenceSimplex, Finset.mem_image, Finset.mem_univ, true_and]
  rfl

theorem rotatePoint_alternatingRotation (σ : alternatingGroup (Vertices m)) (i : Vertices m) :
    rotatePoint (alternatingRotation m σ) ((reference m).vertex i) =
      (reference m).vertex (σ.1 i) := by
  apply AngSphere.ext
  rw [coe_rotatePoint]
  change Matrix.toEuclideanLin (frameMatrix (reference m) (reference m) σ)
    ((reference m).ambient i) = (reference m).ambient (σ.1 i)
  rw [toEuclideanLin_frameMatrix, frameMap_vertex]

/-- The rotations that preserve the reference simplex and its vertex `v₀`. -/
def vertexRotationGroup (m : ℕ) : Subgroup (Rotation m) where
  carrier := {g | rotateLaw g (referenceUniformLaw m) = referenceUniformLaw m ∧
    rotatePoint g ((reference m).vertex 0) = (reference m).vertex 0}
  one_mem' := ⟨rotateLaw_one _, rotatePoint_one _⟩
  mul_mem' {a b} ha hb := ⟨by rw [rotateLaw_mul, hb.1, ha.1], by
    rw [rotatePoint_mul, hb.2, ha.2]⟩
  inv_mem' {a} ha := ⟨by
    conv_lhs => rw [← ha.1, ← rotateLaw_mul, inv_mul_cancel, rotateLaw_one], by
    conv_lhs => rw [← ha.2, ← rotatePoint_mul, inv_mul_cancel, rotatePoint_one]⟩

theorem mem_vertexRotationGroup {g : Rotation m} : g ∈ vertexRotationGroup m ↔
    rotateLaw g (referenceUniformLaw m) = referenceUniformLaw m ∧
      rotatePoint g ((reference m).vertex 0) = (reference m).vertex 0 := Iff.rfl

theorem vertexRotationGroup_le : vertexRotationGroup m ≤ simplexRotationGroup m :=
  fun g hg => (mem_simplexRotationGroup_iff g).2 hg.1

theorem finite_vertexRotationGroup (m : ℕ) : (vertexRotationGroup m : Set (Rotation m)).Finite :=
  (Set.finite_range (alternatingRotation m)).subset vertexRotationGroup_le

/-- The space of inscribed regular simplices with a distinguished vertex, as a homogeneous space
of `SO(m+1)`. -/
abbrev PointedSimplexSpace (m : ℕ) := Rotation m ⧸ vertexRotationGroup m

instance : CompactSpace (PointedSimplexSpace m) :=
  have := compactSpace_rotation m
  inferInstanceAs (CompactSpace (Quotient _))

instance : T2Space (PointedSimplexSpace m) :=
  have : IsClosed (vertexRotationGroup m : Set (Rotation m)) :=
    (finite_vertexRotationGroup m).isClosed
  inferInstance

/-- The projection `(P, p) ↦ P`. -/
def simplexOfPointed (m : ℕ) : C(PointedSimplexSpace m, SimplexSpace m) :=
  ⟨Quotient.lift (fun g => rotateLaw g (referenceUniformLaw m)) fun a b h =>
    (rotationOrbit_eq_iff a b).2 (vertexRotationGroup_le (QuotientGroup.leftRel_apply.1 h)),
    continuous_quot_lift _ (continuous_rotateLaw_fixed _)⟩

/-- The projection `(P, p) ↦ p`. -/
def vertexOfPointed (m : ℕ) : C(PointedSimplexSpace m, AngSphere (SphereAmbient m)) :=
  ⟨Quotient.lift (fun g => rotatePoint g ((reference m).vertex 0)) fun a b h => by
    have h1 := (QuotientGroup.leftRel_apply.1 h).2
    have h2 := congrArg (rotatePoint a) h1
    rw [← rotatePoint_mul, mul_inv_cancel_left] at h2
    exact h2.symm,
    continuous_quot_lift _ (continuous_rotatePoint_fixed _)⟩

@[simp] theorem simplexOfPointed_mk (g : Rotation m) :
    simplexOfPointed m (QuotientGroup.mk g) = rotateLaw g (referenceUniformLaw m) := rfl

@[simp] theorem vertexOfPointed_mk (g : Rotation m) :
    vertexOfPointed m (QuotientGroup.mk g) = rotatePoint g ((reference m).vertex 0) := rfl

theorem isLocalHomeomorph_mk_of_finite {Γ : Subgroup (Rotation m)}
    (hΓ : (Γ : Set (Rotation m)).Finite) :
    IsLocalHomeomorph (QuotientGroup.mk : Rotation m → Rotation m ⧸ Γ) :=
  (Γ.isQuotientCoveringMap hΓ.isDiscrete).isCoveringMap.isLocalHomeomorph

theorem isLocalHomeomorph_simplexOfPointed : IsLocalHomeomorph (simplexOfPointed m) :=
  isLocalHomeomorph_of_comp_surjective (f := QuotientGroup.mk)
    ((simplexModuliHomeomorph m).isLocalHomeomorph.comp
      (isLocalHomeomorph_mk_of_finite (Γ := simplexRotationGroup m)
        (Set.finite_range (alternatingRotation m))))
    (isLocalHomeomorph_mk_of_finite (finite_vertexRotationGroup m)) QuotientGroup.mk_surjective

/-- For `m ≥ 1` the points over a simplex are its vertices. -/
def fiberSimplexOfPointedEquiv (hm : 1 ≤ m) (P : SimplexSpace m) :
    simplexOfPointed m ⁻¹' {P} ≃ P.1.1.weights.support :=
  Equiv.ofBijective (fun z => ⟨vertexOfPointed m z.1, by
    classical
    obtain ⟨z, hz⟩ := z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    have hz' : rotateLaw g (referenceUniformLaw m) = P := hz
    change rotatePoint g ((reference m).vertex 0) ∈ P.1.1.weights.support
    rw [← hz', support_rotateLaw, support_referenceUniformLaw]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩) <| by
    classical
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      have h1 : rotatePoint a ((reference m).vertex 0) = rotatePoint b ((reference m).vertex 0) :=
        congrArg Subtype.val h
      have h2 : rotateLaw a (referenceUniformLaw m) = rotateLaw b (referenceUniformLaw m) :=
        (show _ = P from ha).trans (show _ = P from hb).symm
      refine Subtype.ext (QuotientGroup.eq.2 (mem_vertexRotationGroup.2
        ⟨(mem_simplexRotationGroup_iff _).1 ((rotationOrbit_eq_iff a b).1 h2), ?_⟩))
      rw [rotatePoint_mul, ← h1, ← rotatePoint_mul, inv_mul_cancel, rotatePoint_one]
    · rintro ⟨p, hp⟩
      obtain ⟨g, hg⟩ := rotateLaw_reference_surjective m P
      change rotateLaw g (referenceUniformLaw m) = P at hg
      subst hg
      rw [support_rotateLaw, support_referenceUniformLaw, Finset.image_image] at hp
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hp
      obtain ⟨σ, hσ⟩ : ∃ σ : alternatingGroup (Vertices m), σ.1 0 = i := by
        by_cases h0 : i = 0
        · exact ⟨1, h0.symm⟩
        obtain ⟨j, hj⟩ : ∃ j : Vertices m, j ∉ ({0, i} : Finset (Vertices m)) := by
          by_contra! h
          have h1 := Finset.card_le_card (fun j _ => h j : (Finset.univ : Finset _) ⊆ {0, i})
          have h2 := Finset.card_le_two (a := (0 : Vertices m)) (b := i)
          rw [Finset.card_univ, Fintype.card_fin] at h1
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        refine ⟨⟨Equiv.swap 0 j * Equiv.swap 0 i, ?_⟩, ?_⟩
        · rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
            Equiv.Perm.sign_swap (Ne.symm hj.1), Equiv.Perm.sign_swap (Ne.symm h0)]
          rfl
        · change Equiv.swap 0 j (Equiv.swap 0 i 0) = i
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h0 (Ne.symm hj.2)]
      refine ⟨⟨QuotientGroup.mk (g * alternatingRotation m σ), ?_⟩, Subtype.ext ?_⟩
      · change rotateLaw _ _ = rotateLaw g _
        rw [rotateLaw_mul, (mem_simplexRotationGroup_iff _).1 ⟨σ, rfl⟩]
      · change rotatePoint _ _ = p
        rw [rotatePoint_mul, rotatePoint_alternatingRotation, hσ]
        exact hi

/-- For `m ≥ 1` the projection `(P, p) ↦ P` has `m + 2` points in each fibre. -/
theorem card_fiber_simplexOfPointed (hm : 1 ≤ m) (P : SimplexSpace m) :
    Nat.card (simplexOfPointed m ⁻¹' {P}) = m + 2 := by
  rw [Nat.card_congr (fiberSimplexOfPointedEquiv hm P), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  exact (mem_regularVertexSets_iff.1 (isRegularSphereSimplex_support P)).1

/-! ### The antipodal map in odd dimensions -/

/-- For odd `m` the matrix `-1` is a rotation of `ℝ^{m+1}`. -/
def negRotation (hm : Odd m) : Rotation m :=
  ⟨-1, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp, by
    rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin, (hm.add_one).neg_one_pow, one_mul]⟩⟩

theorem negRotation_mul_self (hm : Odd m) : negRotation hm * negRotation hm = 1 :=
  Subtype.ext (by change (-1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * -1 = 1; simp)

theorem rotatePoint_negRotation (hm : Odd m) (x : AngSphere (SphereAmbient m)) :
    rotatePoint (negRotation hm) x = -x := by
  apply AngSphere.ext
  rw [coe_rotatePoint]
  change Matrix.toEuclideanLin (-1) (x : SphereAmbient m) = -(x : SphereAmbient m)
  rw [map_neg, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  rfl

theorem rotateLaw_negRotation (hm : Odd m) (P : SimplexSpace m) :
    rotateLaw (negRotation hm) P = (-1 : ℤˣ) • P := by
  classical
  apply zeroMean_eq_of_support_eq
  rw [support_rotateLaw, support_smul_zeroMeanLaws]
  exact Finset.image_congr fun x _ => by
    rw [rotatePoint_negRotation]
    exact (neg_one_units_smul x).symm

/-- **The Stiefel–Whitney height of `F_m` is at most `m` for odd `m`**: `ω(F_m)^{m+1} = 0`. For
`m = 1, 3, 7` this is the upper bound for `swh(F_m)` in Proposition 5.2 of arXiv:2612.10355. -/
theorem heightLE_simplexSpace_of_odd (hm : Odd m) : Z2.HeightLE (SimplexSpace m) m := by
  let τ : PointedSimplexSpace m → PointedSimplexSpace m := fun z => negRotation hm • z
  have hτ : Function.Involutive τ := fun z => by
    change negRotation hm • negRotation hm • z = z
    rw [smul_smul, negRotation_mul_self, one_smul]
  have hv : ∀ z, vertexOfPointed m (τ z) = -vertexOfPointed m z := fun z => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    change rotatePoint (negRotation hm * g) _ = -rotatePoint g _
    rw [rotatePoint_mul, rotatePoint_negRotation]
  have hs : ∀ z, simplexOfPointed m (τ z) = (-1 : ℤˣ) • simplexOfPointed m z := fun z => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    change rotateLaw (negRotation hm * g) _ = _
    rw [rotateLaw_mul, rotateLaw_negRotation]
    rfl
  have hf : ∀ z, τ z ≠ z := fun z h => by
    have h1 := hv z
    rw [h, ← neg_one_units_smul] at h1
    exact Z2.neg_one_smul_ne _ h1.symm
  let := Z2.ofInvolution τ hτ
  have := Z2.continuousConstSMul_ofInvolution hτ (continuous_const_smul (negRotation hm))
  have := Z2.isCancelSMul_ofInvolution hτ hf
  have := isCancelSMul_simplexSpace (m := m) hm.pos
  let f : EquivariantMap ℤˣ (PointedSimplexSpace m) (SimplexSpace m) :=
    { toContinuousMap := simplexOfPointed m
      map_smul' g z := by
        rcases Int.units_eq_one_or g with rfl | rfl
        · simp only [one_smul]
        · exact (congrArg _ (Z2.ofInvolution_neg_one_smul hτ z)).trans (hs z) }
  have h : Z2.IndexLE (PointedSimplexSpace m) m := (Z2.indexLE_ofInvolution_iff hτ).2
    ⟨⟨fun z => (vertexOfPointed m z : SphereAmbient m),
      (AngSphere.homeomorph.continuous.subtype_val).comp (vertexOfPointed m).continuous⟩,
      fun z => AngSphere.coe_norm _, fun z =>
        congrArg (fun x : AngSphere (SphereAmbient m) => (x : SphereAmbient m)) (hv z)⟩
  exact h.heightLE.of_odd_cover f isLocalHomeomorph_simplexOfPointed (d := m + 2)
    (by obtain ⟨k, rfl⟩ := hm; exact ⟨k + 1, by ring⟩) (card_fiber_simplexOfPointed hm.pos)

end TopComb.Rips.Plateau
