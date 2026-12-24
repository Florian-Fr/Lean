module

public import TopComb.Dimension.OrbitSpace
public import TopComb.TransformationGroups.OrbitEmbedding
public import TopComb.CompactLie.LieBridge
import TopComb.Dimension.FreeActionGenus
import TopComb.Dimension.PaperLib
import TopComb.Index.Genus

/-!
# Embedding a space with involution in a representation of `ℤ₂`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Exercise
II.6 (p. 113): a separable metric space `X` of dimension `n` with an action of `ℤ₂` embeds
equivariantly in `ℝ³ⁿ⁺²`, where `ℤ₂` acts by `-1` on the first `n + 1` coordinates and trivially
on the last `2n + 1`. Here `ℤ₂` is the group `ℤˣ = {1, -1}`.

* `exists_odd_map_zero_iff_fixed`: a metrizable space `X` of dimension at most `n` with an action
  of `ℤ₂` has a map `φ : X → ℝⁿ⁺¹` with `φ(-x) = -φ(x)` whose zeros are the fixed points. The free
  part `X ∖ F` is covered by sets `V_i`, `-V_i`, `i = 0, …, n`, with `V_i` open and
  `V_i ∩ -V_i = ∅` (`GroupGenus.genusLE_succ_of_coveringDimLE`), and
  `φ_i(x) = d(x, X ∖ V_i) - d(-x, X ∖ V_i)`;
* `involutionRepresentation n`: the representation of `ℤ₂` on `ℝ³ⁿ⁺²`;
* `exists_equivariant_isEmbedding_involutionRepresentation`: the embedding `x ↦ (φ(x), ψ[x])`,
  where `ψ : X/ℤ₂ → ℝ²ⁿ⁺¹` is an embedding (`exists_isEmbedding_orbitRel_quotient`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace Metric

namespace TopComb

/-! ### Odd maps with prescribed zeros -/

section OddMap

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [MulAction ℤˣ X]
  [ContinuousConstSMul ℤˣ X]

/-- **An odd map whose zeros are the fixed points.** Let `ℤ₂ = {1, -1}` act on a metrizable space
`X` of dimension at most `n`. There is a map `φ : X → ℝⁿ⁺¹` with `φ(-x) = -φ(x)` and
`φ(x) = 0` exactly for the fixed points `x`. -/
theorem exists_odd_map_zero_iff_fixed {n : ℕ} (hX : HasCoveringDimLE X n) :
    ∃ φ : X → Fin (n + 1) → ℝ, Continuous φ ∧ (∀ x, φ ((-1 : ℤˣ) • x) = -φ x) ∧
      ∀ x, φ x = 0 ↔ x ∈ fixedPoints ℤˣ X := by
  let _ := metrizableSpaceMetric X
  -- the free part of `X`
  let U : SubMulAction ℤˣ X :=
    { carrier := {x | (-1 : ℤˣ) • x ≠ x}
      smul_mem' := fun c x hx => by
        rcases Int.units_eq_one_or c with rfl | rfl
        · rwa [one_smul]
        · exact fun h => hx (smul_left_cancel (-1 : ℤˣ) h) }
  have hUo : IsOpen (U : Set X) :=
    isOpen_ne_fun (continuous_const_smul (-1 : ℤˣ)) continuous_id
  have hfix : ∀ x, x ∈ fixedPoints ℤˣ X ↔ x ∉ U := fun x => by
    refine ⟨fun h h' => h' (h (-1)), fun h c => ?_⟩
    rcases Int.units_eq_one_or c with rfl | rfl
    · exact one_smul _ x
    · exact not_not.1 h
  have hfree : IsFreeAction ℤˣ U := by
    intro c x hcx
    rcases Int.units_eq_one_or c with rfl | rfl
    · rfl
    · exact absurd (congrArg Subtype.val hcx) x.2
  have : ContinuousConstSMul ℤˣ U :=
    ⟨fun c => ((continuous_const_smul c).comp continuous_subtype_val).subtype_mk _⟩
  have hdim : CoveringDimLE U n :=
    coveringDimLE_iff_hasCoveringDimLE.2 (IsEmbedding.subtypeVal.hasCoveringDimLE hX)
  obtain ⟨V, hVo, hVd, hVc⟩ :=
    GroupGenus.genusLE_z2_iff.1 (GroupGenus.genusLE_succ_of_coveringDimLE hfree hdim)
  -- the complements of the sets `V i` in `X`
  let C : Fin (n + 1) → Set X := fun i => (Subtype.val '' V i)ᶜ
  have hC : ∀ i, IsClosed (C i) := fun i =>
    (hUo.isOpenMap_subtype_val _ (hVo i)).isClosed_compl
  have hneg : ∀ x : X, (-1 : ℤˣ) • (-1 : ℤˣ) • x = x := fun x => by
    rw [smul_smul, neg_one_mul, neg_neg, one_smul]
  have hVC : ∀ i (x : U), x ∈ V i → (-1 : ℤˣ) • (x : X) ∈ C i := by
    rintro i x hx ⟨y, hy, hyx⟩
    have : y = (-1 : ℤˣ) • x := Subtype.ext hyx
    exact hVd i x hx (this ▸ hy)
  have hpos : ∀ i (x : U), x ∈ V i →
      infDist ((-1 : ℤˣ) • (x : X)) (C i) = 0 ∧ 0 < infDist (x : X) (C i) := fun i x hx =>
    ⟨infDist_zero_of_mem (hVC i x hx),
      ((hC i).notMem_iff_infDist_pos ⟨_, hVC i x hx⟩).1 fun h => h ⟨x, hx, rfl⟩⟩
  refine ⟨fun x i => infDist x (C i) - infDist ((-1 : ℤˣ) • x) (C i),
    continuous_pi fun i => (continuous_infDist_pt _).sub
      ((continuous_infDist_pt _).comp (continuous_const_smul _)), fun x => funext fun i => ?_,
    fun x => ?_⟩
  · simp only [hneg, Pi.neg_apply, neg_sub]
  · rw [hfix]
    constructor
    · intro h hx
      obtain ⟨i, hi | hi⟩ := hVc ⟨x, hx⟩
      · obtain ⟨h1, h2⟩ := hpos i _ hi
        have := congrFun h i
        simp only [Pi.zero_apply] at this
        linarith
      · obtain ⟨h1, h2⟩ := hpos i _ hi
        rw [show (((-1 : ℤˣ) • (⟨x, hx⟩ : U) : U) : X) = (-1 : ℤˣ) • x from rfl] at h1 h2
        rw [hneg] at h1
        have := congrFun h i
        simp only [Pi.zero_apply] at this
        linarith
    · intro hx
      funext i
      have h1 : (-1 : ℤˣ) • x = x := not_not.1 hx
      simp only [h1, sub_self, Pi.zero_apply]

end OddMap

/-! ### The representation and the embedding -/

/-- **The representation of `ℤ₂ = {1, -1}` on `ℝ³ⁿ⁺²`** which is `-1` on the first `n + 1`
coordinates and `1` on the last `2n + 1` coordinates. -/
def involutionRepresentation (n : ℕ) :
    Representation ℝ ℤˣ (EuclideanSpace ℝ (Fin (3 * n + 2))) where
  toFun c :=
    { toFun := fun v => WithLp.toLp 2 fun i =>
        if (i : ℕ) < n + 1 then ((c : ℤ) : ℝ) * v i else v i
      map_add' := fun v w => by
        ext i
        change (if (i : ℕ) < n + 1 then ((c : ℤ) : ℝ) * (v i + w i) else v i + w i) =
          (if (i : ℕ) < n + 1 then ((c : ℤ) : ℝ) * v i else v i) +
            if (i : ℕ) < n + 1 then ((c : ℤ) : ℝ) * w i else w i
        split_ifs <;> ring
      map_smul' := fun a v => by
        ext i
        change (if (i : ℕ) < n + 1 then ((c : ℤ) : ℝ) * (a * v i) else a * v i) =
          a * if (i : ℕ) < n + 1 then ((c : ℤ) : ℝ) * v i else v i
        split_ifs <;> ring }
  map_one' := by
    ext v i
    simp
  map_mul' c d := by
    ext v i
    change (if (i : ℕ) < n + 1 then (((c * d : ℤˣ) : ℤ) : ℝ) * v i else v i) =
      if (i : ℕ) < n + 1 then ((c : ℤ) : ℝ) * (if (i : ℕ) < n + 1 then ((d : ℤ) : ℝ) * v i else v i)
      else if (i : ℕ) < n + 1 then ((d : ℤ) : ℝ) * v i else v i
    split_ifs
    · push_cast
      ring
    · rfl

theorem involutionRepresentation_apply (n : ℕ) (c : ℤˣ) (v : EuclideanSpace ℝ (Fin (3 * n + 2)))
    (i : Fin (3 * n + 2)) :
    involutionRepresentation n c v i =
      if (i : ℕ) < n + 1 then ((c : ℤ) : ℝ) * v i else v i :=
  rfl

/-- **Equivariant embeddings of spaces with involution** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise II.6 (p. 113)). A separable metrizable space `X` of dimension at
most `n` with an action of `ℤ₂` embeds equivariantly in `ℝ³ⁿ⁺²` with the representation of `ℤ₂`
which is `-1` on the first `n + 1` coordinates and `1` on the last `2n + 1`. -/
theorem exists_equivariant_isEmbedding_involutionRepresentation {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X] {n : ℕ}
    (hX : HasCoveringDimLE X n) :
    ∃ f : X → EuclideanSpace ℝ (Fin (3 * n + 2)), IsEmbedding f ∧
      ∀ (c : ℤˣ) (x : X), f (c • x) = involutionRepresentation n c (f x) := by
  have : ContinuousSMul ℤˣ X :=
    ⟨continuous_prod_of_discrete_left.2 fun c => continuous_const_smul c⟩
  obtain ⟨φ, hφc, hφn, hφ0⟩ := exists_odd_map_zero_iff_fixed hX
  have hG : TopologicalGroup.IsFiniteDimRealLieGroup ℤˣ :=
    isFiniteDimRealLieGroup_iff_exists_orthogonal.2 (hasNoSmallSubgroups_iff_exists_orthogonal.1
      ⟨{1}, (isOpen_discrete _).mem_nhds rfl, fun H hH => (Subgroup.eq_bot_iff_forall H).2 hH⟩)
  obtain ⟨ψ, hψ⟩ := exists_isEmbedding_orbitRel_quotient (G := ℤˣ) (X := X)
    hG (Set.toFinite _).countable hX
  let f : X → EuclideanSpace ℝ (Fin (3 * n + 2)) := fun x => WithLp.toLp 2 fun i =>
    if h : (i : ℕ) < n + 1 then φ x ⟨i, h⟩ else ψ (Quotient.mk _ x) ⟨i - (n + 1), by omega⟩
  have hf1 : ∀ x (i : Fin (n + 1)), f x ⟨i, by omega⟩ = φ x i := fun x i => dite_eq_left i.2
  have hf2 : ∀ x (j : Fin (2 * n + 1)), f x ⟨j + (n + 1), by omega⟩ = ψ (Quotient.mk _ x) j :=
    fun x j => (dite_eq_right (not_lt.2 (Nat.le_add_left _ _))).trans (by simp)
  have hfc : Continuous f := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    by_cases h : (i : ℕ) < n + 1
    · simp only [h, ↓reduceDIte]
      exact (continuous_apply _).comp hφc
    · simp only [h, ↓reduceDIte]
      exact (EuclideanSpace.proj _).continuous.comp (hψ.continuous.comp continuous_quotient_mk')
  have hfe : ∀ (c : ℤˣ) (x : X), f (c • x) = involutionRepresentation n c (f x) := fun c x => by
    ext i
    rw [involutionRepresentation_apply]
    by_cases h : (i : ℕ) < n + 1
    · rw [ite_eq_left h]
      refine (hf1 (c • x) ⟨i, h⟩).trans (Eq.trans ?_ (congrArg _ (hf1 x ⟨i, h⟩).symm))
      rcases Int.units_eq_one_or c with rfl | rfl
      · simp
      · simp [hφn]
    · rw [ite_eq_right h]
      have hq : (Quotient.mk (orbitRel ℤˣ X) (c • x)) = Quotient.mk (orbitRel ℤˣ X) x :=
        Quotient.sound (orbitRel_apply.2 (mem_orbit x c))
      simp only [f, h, ↓reduceDIte, hq]
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 : φ x = φ y := funext fun i => by rw [← hf1, ← hf1, hxy]
    have h2 : (Quotient.mk (orbitRel ℤˣ X) x) = Quotient.mk (orbitRel ℤˣ X) y :=
      hψ.injective (by ext j; rw [← hf2, ← hf2, hxy])
    obtain ⟨c, hc⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h2))
    rcases Int.units_eq_one_or c with rfl | rfl
    · rw [← hc, one_smul]
    · have h3 : φ y = 0 := by
        rw [← hc, hφn] at h1
        funext i
        have := congrFun h1 i
        simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
        linarith
      rw [← hc]
      exact (hφ0 y).1 h3 (-1)
  refine ⟨f, ?_, hfe⟩
  let act : MulAction ℤˣ (EuclideanSpace ℝ (Fin (3 * n + 2))) :=
    { smul := fun c v => involutionRepresentation n c v
      one_smul := fun v => by
        change involutionRepresentation n 1 v = v
        rw [map_one]
        rfl
      mul_smul := fun c d v => by
        change involutionRepresentation n (c * d) v =
          involutionRepresentation n c (involutionRepresentation n d v)
        rw [map_mul]
        rfl }
  have hact : @ContinuousSMul ℤˣ (EuclideanSpace ℝ (Fin (3 * n + 2))) act.toSMul _ _ :=
    @ContinuousSMul.mk _ _ act.toSMul _ _ (continuous_prod_of_discrete_left.2 fun c =>
      (involutionRepresentation n c).continuous_of_finiteDimensional)
  let p : EuclideanSpace ℝ (Fin (3 * n + 2)) → EuclideanSpace ℝ (Fin (2 * n + 1)) := fun v =>
    WithLp.toLp 2 fun j => v ⟨j + (n + 1), by omega⟩
  have hp : Continuous p := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => (EuclideanSpace.proj _).continuous)
  have hpG : ∀ (c : ℤˣ) v, p (involutionRepresentation n c v) = p v := fun c v => by
    ext j
    exact (involutionRepresentation_apply n c v _).trans 
      (ite_eq_right (not_lt.2 (Nat.le_add_left _ _)))
  exact isEmbedding_of_comp_eq_comp_orbitRel_mk (G := ℤˣ) (Y := EuclideanSpace ℝ (Fin (3 * n + 2)))
    hfc hfe hinj hp hpG hψ fun x => by ext j; exact hf2 x j

end TopComb
