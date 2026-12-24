module

public import TopComb.BorelCech.CircleExamples.TangentRotationExample
public import TopComb.Cech.ClosedUnionPair

/-!
# The products of top degree in the cohomology of the fixed set

Bredon, *Introduction to Compact Transformation Groups*, Section VII.10, p. 425: the products
`Ȟ³ × Ȟ¹² → Ȟ¹⁵` and `Ȟ⁵ × Ȟ¹⁰ → Ȟ¹⁵` of the rational cohomology of the fixed set `F` of the circle
action on `S³ × S⁵ × S⁹` are nonzero (`Cech.RotatedProduct.ringCup_fixedPoints_ne_zero`).

`F` is the intersection of two closed halves of `X = S⁸ × (S³ × S⁵)`, each homotopy equivalent to
`S³ × S⁵`, and the connecting map `Ȟ^q(F) → Ȟ^q⁺¹(X)` of the Mayer–Vietoris sequence is linear over
`Ȟ^*(X)` (`Cech.ringCup_restrict_ne_zero`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Metric Module MulAction TopComb.KTheory

namespace TopComb.Cech

/-- **Products in the intersection of two closed sets.** Let `X = C₁ ∪ C₂` with closed sets such
that `Ȟ^q(C₁) = Ȟ^q(C₂) = 0`, and let `u ∈ Ȟᵖ(X)` be a class with `x ∪ u ≠ 0` for every nonzero
`x ∈ Ȟ^q⁺¹(X)`. Then `z ∪ u|_{C₁ ∩ C₂} ≠ 0` for every nonzero `z ∈ Ȟ^q(C₁ ∩ C₂)`. -/
theorem ringCup_restrict_ne_zero {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {C₁ C₂ : Set X} (h₁ : IsClosed C₁) (h₂ : IsClosed C₂)
    (hU : C₂ ∪ C₁ = univ) {p q m : ℕ} [Subsingleton (CohomologyGroup R C₁ q)]
    [Subsingleton (CohomologyGroup R C₂ q)] {u : CohomologyGroup R X p} (h : q + p = m)
    (hu : ∀ x : CohomologyGroup R X (q + 1), x ≠ 0 →
      ringCup (by omega : q + 1 + p = m + 1) x u ≠ 0)
    {z : CohomologyGroup R (Subtype.val ⁻¹' C₂ : Set C₁) q} (hz : z ≠ 0) :
    ringCup h z (groupMap (R := R) (continuous_subtype_val.comp continuous_subtype_val) p u) ≠
      0 := by
  let M := Smith.fieldCoeff.{0, 0} R
  have hD : IsClosed (Subtype.val ⁻¹' C₂ : Set C₁) := h₂.preimage continuous_subtype_val
  have h0 := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) (X := X) rfl .rel M
  -- excision
  let ρ (k : ℕ) := (cohomologyMap (G := PUnit.{1}) .rel M k
    (continuous_subtype_val : Continuous (Subtype.val : C₁ → X)) (punit_equivariant _)
      (subset_refl (Subtype.val ⁻¹' C₂))).hom
  have hr : C₂ ∪ range (Subtype.val : C₁ → X) = univ := by rw [Subtype.range_coe, hU]
  have hinj (k : ℕ) : Function.Injective (ρ k) := (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨y, rfl⟩ := (exact_closedUnion₁ h₁.isClosedEmbedding_subtypeVal h₂ hr rfl M k x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  have hδ : (closedConnecting _ M q hD).hom z ≠ 0 := fun h => by
    obtain ⟨y, rfl⟩ := (exact_closedPair₂ _ M q hD z).1 h
    exact hz ((congrArg _ (Subsingleton.elim (α := CohomologyGroup R C₁ q) y 0)).trans
      (map_zero _))
  obtain ⟨y, hy⟩ : ∃ y, ρ (q + 1) y = (closedConnecting _ M q hD).hom z :=
    (exact_closedUnion₂ h₁.isClosedEmbedding_subtypeVal h₂ hr rfl M _ _).1 (Subsingleton.elim _ _)
  have hι : (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset C₂) M (q + 1)).hom y ≠ 0 :=
      fun h => by
    obtain ⟨w, rfl⟩ := (exact_closedPair₃ C₂ M q h₂ y).1 h
    refine hδ (hy.symm.trans ?_)
    rw [Subsingleton.elim (α := CohomologyGroup R C₂ q) w 0, map_zero, map_zero]
  let μ := Smith.smulPairing R M
  have key : cup μ (subset_union_left (t := ∅)) (by omega : q + 1 + p = m + 1) y u ≠ 0 := by
    intro h
    have h₃ := cohomologyMapOfSubset_cup μ (subset_union_left (t := ∅)) (empty_subset (∅ ∪ ∅))
      (empty_subset C₂) (empty_subset ∅) (empty_subset C₂) (by omega : q + 1 + p = m + 1) y u
    rw [h, map_zero, cohomologyMapOfSubset_refl] at h₃
    exact hu _ hι h₃.symm
  intro h₀
  refine key (hinj _ ?_)
  have h₄ := cohomologyMap_cup (continuous_subtype_val : Continuous (Subtype.val : C₁ → X))
    (punit_equivariant _) μ (subset_union_left (s := C₂) (t := ∅))
    (subset_union_left (s := Subtype.val ⁻¹' C₂) (t := ∅)) (subset_refl _) (empty_subset _)
    (subset_refl _) (by omega : q + 1 + p = m + 1) y u
  have h₅ := closedConnecting_cup_restriction _ hD (M₃ := M) (μ := μ) h (by omega) z
    (groupMap (R := R) (continuous_subtype_val (p := (· ∈ C₁))) p u)
  have h₆ := groupMap_groupMap (R := R) (continuous_subtype_val (p := (· ∈ Subtype.val ⁻¹' C₂)))
    (continuous_subtype_val (p := (· ∈ C₁))) (continuous_subtype_val.comp continuous_subtype_val)
    (fun _ => rfl) u
  refine h₄.trans ((congrArg (fun x => cup μ _ _ x _) hy).trans (h₅.symm.trans ?_))
  refine (congrArg (fun x => (closedConnecting _ M m hD).hom (ringCup h z x)) h₆).trans ?_
  rw [h₀, map_zero, map_zero]

/-- In a vector space of rank `1` every vector is a multiple of a given nonzero vector. -/
theorem exists_eq_smul_of_rank_eq_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h : Module.rank K V = 1) {x : V} (hx : x ≠ 0) (y : V) : ∃ c : K, y = c • x :=
  ((finrank_eq_one_iff_of_ne_zero' x hx).1 (rank_eq_one_iff_finrank_eq_one.1 h) y).imp
    fun _ => Eq.symm

theorem subsingleton_rat {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {i : ℕ}
    (h : Subsingleton (CohomologyGroup ℤ Y i)) : Subsingleton (CohomologyGroup ℚ Y i) :=
  (rank_zero_iff (R := ℚ)).1 ((rank_rat_eq_rank_int Y ∅ i).trans (rank_subsingleton' _ _))

theorem rank_rat_eq_one {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {i : ℕ}
    (h : Nonempty (CohomologyGroup ℤ Y i ≃ₗ[ℤ] ℤ)) : Module.rank ℚ (CohomologyGroup ℚ Y i) = 1 :=
  (rank_rat_eq_rank_int Y ∅ i).trans (h.some.rank_eq.trans (rank_self ℤ))

theorem crossClass_ne_zero_of_rank {K : Type} [Field K] {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] {i j : ℕ} (hs : Function.Injective (crossMap K Y (∅ : Set Z)))
    (hY : Module.rank K (CohomologyGroup K Y i) = 1)
    (hZ : Module.rank K (CohomologyGroup K Z j) = 1) {u : CohomologyGroup K Y i} (hu : u ≠ 0)
    {v : CohomologyGroup K Z j} (hv : v ≠ 0) : crossClass (rfl : i + j = i + j) u v ≠ 0 := by
  obtain ⟨φ⟩ := nonempty_linearEquiv_iff_rank_eq.2 (hY.trans (rank_self K).symm)
  obtain ⟨ψ⟩ := nonempty_linearEquiv_iff_rank_eq.2 (hZ.trans (rank_self K).symm)
  exact fun h => (eq_zero_of_smul_crossClass hs φ ψ ((one_smul K _).trans h)).elim one_ne_zero
    (not_or.2 ⟨hu, hv⟩)

local notation "𝕊" n => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

open SphereThreeFive OrthogonalSphereBundle

/-- There are rational classes `s`, `u`, `v` of `S⁸ × (S³ × S⁵)` of the degrees `8`, `3`, `5` with
`s u v ≠ 0`; `u` and `v` come from `S³ × S⁵`. -/
theorem exists_crossClass_ne_zero : ∃ (s : CohomologyGroup ℚ (𝕊 8) 8)
    (u : CohomologyGroup ℚ ((𝕊 3) × 𝕊 5) 3) (v : CohomologyGroup ℚ ((𝕊 3) × 𝕊 5) 5),
      crossClass (rfl : 8 + 8 = 16) s (ringCup (rfl : 3 + 5 = 8) u v) ≠ 0 := by
  have h (n : ℕ) : Module.rank ℚ (CohomologyGroup ℚ (𝕊 (n + 1)) (n + 1)) = 1 :=
    rank_rat_eq_one ((isRoundSphere_self (n + 1)).nonempty_topEquiv n.succ_ne_zero)
  have key := fun n => finrank_eq_one_iff'.1 (rank_eq_one_iff_finrank_eq_one.1 (h n))
  obtain ⟨⟨s, hs, -⟩, ⟨a, ha, -⟩, b, hb, -⟩ := And.intro (key 7) (And.intro (key 2) (key 4))
  exact ⟨s, _, _, crossClass_ne_zero_of_rank (bijective_crossMap_sphere ℚ 9 isClosed_empty).1 (h 7)
    (rank_rat_eq_one (nonempty_equiv_threeFive (by norm_num))) hs (crossClass_ne_zero_of_rank
      (bijective_crossMap_sphere ℚ 4 isClosed_empty).1 (h 2) (h 4) ha hb)⟩

/-- If `s v u ≠ 0` for classes `s` of `S⁸` and `v`, `u` of `S³ × S⁵` of the degrees `j`, `p`, then
`x ∪ u ≠ 0` for every nonzero rational class `x` of degree `8 + j`. -/
theorem ringCup_snd_ne_zero {j p k : ℕ} (hk : 8 + j = k) (hj : j = 3 ∨ j = 5) (hjp : j + p = 8)
    {s : CohomologyGroup ℚ (𝕊 8) 8} {v : CohomologyGroup ℚ ((𝕊 3) × 𝕊 5) j}
    {u : CohomologyGroup ℚ ((𝕊 3) × 𝕊 5) p} (h : crossClass rfl s (ringCup hjp v u) ≠ 0)
    (x : CohomologyGroup ℚ ((𝕊 8) × ((𝕊 3) × 𝕊 5)) k) (hx : x ≠ 0) {m : ℕ} (hm : k + p = m) :
    ringCup hm x (groupMap (R := ℚ) continuous_snd p u) ≠ 0 := fun h₀ => h <| by
  subst hk
  obtain rfl : m = 16 := by omega
  obtain ⟨c, hc⟩ := exists_eq_smul_of_rank_eq_one (rank_rat_eq_one (nonempty_equiv_eight
    (by omega))) hx (crossClass rfl s v)
  refine (congrArg _ (groupMap_cup continuous_snd hjp v u)).trans ?_
  refine (ringCup_assoc rfl hm hjp rfl _ _ _).symm.trans ?_
  refine (congrArg (fun y => ringCup hm y _) hc).trans ?_
  rw [map_smul, LinearMap.smul_apply, h₀, smul_zero]

theorem subsingleton_half (f : C((𝕊 3) × 𝕊 5, 𝕊 8)) {i : ℕ} (h₀ : i ≠ 0) (h₃ : i ≠ 3) (h₅ : i ≠ 5)
    (h₈ : i ≠ 8) : Subsingleton (CohomologyGroup ℚ (half f) i) :=
  have := subsingleton_threeFive h₀ h₃ h₅ h₈
  subsingleton_rat (Function.LeftInverse.injective (groupMap_halfProj f)).subsingleton

namespace RotatedProduct

/-- The fixed set as the intersection of the two halves. -/
def halvesHomeomorph (f : C((𝕊 3) × 𝕊 5, 𝕊 8)) : ↥(Subtype.val ⁻¹' half (opposite f) :
    Set (half f)) ≃ₜ fixedPoints Circle (RotatedProduct f) :=
  Homeomorph.trans (Y := OrthogonalSphereBundle f)
    { toFun p := ⟨p.1.1, (OrthogonalSphereBundle.mem_inter_iff f _).1 ⟨p.1.2, p.2⟩⟩
      invFun p := have h := (OrthogonalSphereBundle.mem_inter_iff f _).2 p.2; ⟨⟨p.1, h.1⟩, h.2⟩
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    (fixedHomeomorph f).symm

variable {f : C((𝕊 3) × 𝕊 5, 𝕊 8)} (hf : Function.Bijective (groupMap (R := ℤ) f.continuous 8))

include hf

theorem ringCup_fixedPoints_ne_zero_aux {j p q : ℕ} (hq : 8 + j = q + 1) (hj : j = 3 ∨ j = 5)
    (hjp : j + p = 8) {s : CohomologyGroup ℚ (𝕊 8) 8} {v : CohomologyGroup ℚ ((𝕊 3) × 𝕊 5) j}
    {u : CohomologyGroup ℚ ((𝕊 3) × 𝕊 5) p} (h : crossClass rfl s (ringCup hjp v u) ≠ 0) {m : ℕ}
    (hm : q + p = m) {a : CohomologyGroup ℚ (fixedPoints Circle (RotatedProduct f)) q}
    {b : CohomologyGroup ℚ (fixedPoints Circle (RotatedProduct f)) p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ringCup hm a b ≠ 0 := fun h₀ => by
  let e := halvesHomeomorph f
  have he := fun i => bijective_groupMap_homeomorph (R := ℚ) e i
  have h₁ := fun g => subsingleton_half g (i := q) (by omega) (by omega) (by omega) (by omega)
  have key := ringCup_restrict_ne_zero (isClosed_half f) (isClosed_half (opposite f))
    ((union_comm _ _).trans (half_union f)) hm
    (fun x hx => ringCup_snd_ne_zero hq hj hjp h x hx _)
    ((map_ne_zero_iff (groupMap (R := ℚ) e.continuous q) (he q).1).2 ha)
  have hr := (rank_fixedPoints hf p).trans (ite_eq_left (by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega))
  obtain ⟨w, hw⟩ := (he p).2 (groupMap (R := ℚ) (continuous_subtype_val.comp
    continuous_subtype_val) p (groupMap (R := ℚ) continuous_snd p u))
  obtain ⟨c, rfl⟩ := exists_eq_smul_of_rank_eq_one hr hb w
  refine key ((congrArg _ hw.symm).trans ((groupMap_cup e.continuous hm a _).symm.trans ?_))
  rw [map_smul, h₀, smul_zero, map_zero]

/-- **The products of top degree in the cohomology of the fixed set** (Bredon, *Introduction to
Compact Transformation Groups*, p. 425): the product of two nonzero rational classes of positive
degrees `i`, `j` with `i + j = 15` is not zero. By `rank_fixedPoints` the pairs of degrees with
nonzero classes are `(3, 12)`, `(5, 10)`, `(10, 5)`, `(12, 3)`. -/
theorem ringCup_fixedPoints_ne_zero {i j : ℕ} (h : i + j = 15) (hi : i ≠ 0) (hj : j ≠ 0)
    {a : CohomologyGroup ℚ (fixedPoints Circle (RotatedProduct f)) i}
    {b : CohomologyGroup ℚ (fixedPoints Circle (RotatedProduct f)) j} (ha : a ≠ 0) (hb : b ≠ 0) :
    ringCup h a b ≠ 0 := by
  obtain ⟨s, u, v, hs⟩ := exists_crossClass_ne_zero
  have hs' : crossClass rfl s (ringCup (rfl : 5 + 3 = 8) v u) ≠ 0 := fun h₀ => hs <| by
    rw [ringCup_comm rfl (rfl : 5 + 3 = 8), crossClass, map_smul, map_smul]
    exact (congrArg _ h₀).trans (smul_zero _)
  wlog hij : j ≤ i generalizing i j
  · rw [ringCup_comm h ((add_comm _ _).trans h)]
    exact smul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (this _ hj hi hb ha (by omega))
  have h₁ : i ∈ ({0, 3, 5, 10, 12, 15} : Finset ℕ) := by
    by_contra h₁
    exact ha ((subsingleton_fixedPoints hf h₁).elim _ _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁
  obtain rfl | rfl : i = 10 ∨ i = 12 := by omega
  · obtain rfl : j = 5 := by omega
    exact ringCup_fixedPoints_ne_zero_aux hf (q := 10) (j := 3) rfl (Or.inl rfl) rfl hs h ha hb
  · obtain rfl : j = 3 := by omega
    exact ringCup_fixedPoints_ne_zero_aux hf (q := 12) (j := 5) rfl (Or.inr rfl) rfl hs' h ha hb

end RotatedProduct

end TopComb.Cech
