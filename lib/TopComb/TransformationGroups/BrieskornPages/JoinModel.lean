module

public import TopComb.TransformationGroups.BrieskornPages.BrieskornPage
public import TopComb.BorelCech.CircleExamples.RationalSphereProducts

/-!
# The product of the two generators for the join `S^{2m+1} = S^m * S^m`

Let `V = ℝ^{m+1}`, `m ≥ 1`, and `T = V × V ∖ {0}`. For `0 < ε ≤ 1` the closed sets
`P = {ε |v₂| ≤ |v₁|}` and `Q = {ε |v₁| ≤ |v₂|}` cover `T`, and `v₁ ≠ 0` on `P`, `v₂ ≠ 0` on `Q`.
There are classes `x ∈ Ȟᵐ(P; ℚ)`, `y ∈ Ȟᵐ(Q; ℚ)` with `x ⋆ y ≠ 0` in `Ȟ²ᵐ⁺¹(T; ℚ)`
(`TopComb.JoinModel.exists_starProduct_ne_zero`): the pullbacks of a generator of `Ȟᵐ(Sᵐ; ℚ)` under
the directions of `v₁` and `v₂`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Module Metric
open scoped unitInterval TensorProduct

namespace TopComb

namespace JoinModel

variable (m : ℕ)

/-- The space `ℝ^{m+1}`. -/
abbrev V : Type := EuclideanSpace ℝ (Fin (m + 1))

/-- The unit sphere of `ℝ^{m+1}`. -/
abbrev S : Type := sphere (0 : V m) 1

/-- The pairs `(v₁, v₂) ≠ 0`. -/
abbrev T : Type := {p : V m × V m // p ≠ 0}

/-- `ε |v₂| ≤ |v₁|`. -/
def P (ε : ℝ) : Set (T m) := {p | ε * ‖p.1.2‖ ≤ ‖p.1.1‖}

/-- `ε |v₁| ≤ |v₂|`. -/
def Q (ε : ℝ) : Set (T m) := {p | ε * ‖p.1.1‖ ≤ ‖p.1.2‖}

variable {m}

theorem isClosed_P (ε : ℝ) : IsClosed (P m ε) := isClosed_le (by fun_prop) (by fun_prop)

theorem isClosed_Q (ε : ℝ) : IsClosed (Q m ε) := isClosed_le (by fun_prop) (by fun_prop)

theorem fst_ne_zero {ε : ℝ} (hε : 0 < ε) {p : T m} (hp : p ∈ P m ε) : p.1.1 ≠ 0 := fun h => by
  have h₁ : ε * ‖p.1.2‖ ≤ ‖p.1.1‖ := hp
  rw [h, norm_zero] at h₁
  have h₂ : ‖p.1.2‖ = 0 := le_antisymm (by nlinarith [norm_nonneg p.1.2]) (norm_nonneg _)
  exact p.2 (Prod.ext h (norm_eq_zero.1 h₂))

theorem snd_ne_zero {ε : ℝ} (hε : 0 < ε) {p : T m} (hp : p ∈ Q m ε) : p.1.2 ≠ 0 := fun h => by
  have h₁ : ε * ‖p.1.1‖ ≤ ‖p.1.2‖ := hp
  rw [h, norm_zero] at h₁
  have h₂ : ‖p.1.1‖ = 0 := le_antisymm (by nlinarith [norm_nonneg p.1.1]) (norm_nonneg _)
  exact p.2 (Prod.ext (norm_eq_zero.1 h₂) h)

theorem union_eq_univ {ε : ℝ} (hε : ε ≤ 1) : P m ε ∪ Q m ε = univ := by
  refine eq_univ_of_forall fun p => ?_
  rcases le_total ‖p.1.2‖ ‖p.1.1‖ with h | h
  · exact Or.inl ((mul_le_of_le_one_left (norm_nonneg _) hε).trans h)
  · exact Or.inr ((mul_le_of_le_one_left (norm_nonneg _) hε).trans h)

theorem norm_dir {v : V m} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ sphere (0 : V m) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- **The direction of `v₁`** on `P`. -/
def dirP {ε : ℝ} (hε : 0 < ε) : C(↥(P m ε), S m) where
  toFun p := ⟨‖p.1.1.1‖⁻¹ • p.1.1.1, norm_dir (fst_ne_zero hε p.2)⟩
  continuous_toFun := by
    have h : Continuous fun p : ↥(P m ε) => p.1.1.1 := by fun_prop
    exact ((h.norm.inv₀ fun p => norm_ne_zero_iff.2 (fst_ne_zero hε p.2)).smul h).subtype_mk _

/-- **The direction of `v₂`** on `Q`. -/
def dirQ {ε : ℝ} (hε : 0 < ε) : C(↥(Q m ε), S m) where
  toFun p := ⟨‖p.1.1.2‖⁻¹ • p.1.1.2, norm_dir (snd_ne_zero hε p.2)⟩
  continuous_toFun := by
    have h : Continuous fun p : ↥(Q m ε) => p.1.1.2 := by fun_prop
    exact ((h.norm.inv₀ fun p => norm_ne_zero_iff.2 (snd_ne_zero hε p.2)).smul h).subtype_mk _

/-- The inclusion `Sᵐ → P`, `s ↦ (s, 0)`. -/
def inclP {ε : ℝ} : C(S m, ↥(P m ε)) where
  toFun s := ⟨⟨(s.1, 0), fun h => ne_zero_of_mem_unit_sphere s (congrArg Prod.fst h)⟩, by
    change ε * ‖(0 : V m)‖ ≤ ‖s.1‖
    rw [norm_zero, mul_zero]
    exact norm_nonneg _⟩
  continuous_toFun := by fun_prop

/-- **`P` is contracted to `Sᵐ`**: `(v₁, v₂) ↦ (v₁/|v₁|, 0)`. -/
def homotopyP {ε : ℝ} (hε : 0 < ε) :
    (ContinuousMap.id ↥(P m ε)).Homotopy (inclP.comp (dirP hε)) where
  toFun p := ⟨⟨((1 - (p.1 : ℝ) + p.1 * ‖p.2.1.1.1‖⁻¹) • p.2.1.1.1, (1 - (p.1 : ℝ) +
      p.1 * ‖p.2.1.1.1‖⁻¹) • ((1 - (p.1 : ℝ)) • p.2.1.1.2)), by
      have hn : 0 < ‖p.2.1.1.1‖ := norm_pos_iff.2 (fst_ne_zero hε p.2.2)
      have hc : 0 < 1 - (p.1 : ℝ) + p.1 * ‖p.2.1.1.1‖⁻¹ := by
        rcases p.1.2.2.lt_or_eq with h | h
        · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg p.1.2.1 (inv_pos.2 hn).le)
        · rw [h, sub_self, zero_add, one_mul]
          exact inv_pos.2 hn
      exact fun h => (smul_ne_zero hc.ne' (fst_ne_zero hε p.2.2)) (congrArg Prod.fst h)⟩, by
      change ε * ‖_ • (_ • p.2.1.1.2)‖ ≤ ‖_ • p.2.1.1.1‖
      rw [norm_smul, norm_smul, norm_smul, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h₁ : ε * ‖p.2.1.1.2‖ ≤ ‖p.2.1.1.1‖ := p.2.2
      have h₂ : ‖(1 - (p.1 : ℝ))‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)]
        linarith [p.1.2.1]
      rw [mul_left_comm]
      exact (mul_le_of_le_one_left (mul_nonneg hε.le (norm_nonneg _)) h₂).trans h₁⟩
  continuous_toFun := by
    have h : Continuous fun p : I × ↥(P m ε) => ‖p.2.1.1.1‖⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p => norm_ne_zero_iff.2 (fst_ne_zero hε p.2.2)
    fun_prop
  map_zero_left p := by
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · change (1 - ((0 : I) : ℝ) + ((0 : I) : ℝ) * _) • p.1.1.1 = p.1.1.1
      rw [Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_smul]
    · change (1 - ((0 : I) : ℝ) + ((0 : I) : ℝ) * _) • ((1 - ((0 : I) : ℝ)) • p.1.1.2) = p.1.1.2
      rw [Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_smul, one_smul]
  map_one_left p := by
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · change (1 - ((1 : I) : ℝ) + ((1 : I) : ℝ) * ‖p.1.1.1‖⁻¹) • p.1.1.1 = ‖p.1.1.1‖⁻¹ • p.1.1.1
      rw [Set.Icc.coe_one, sub_self, zero_add, one_mul]
    · change _ • ((1 - ((1 : I) : ℝ)) • p.1.1.2) = 0
      rw [Set.Icc.coe_one, sub_self, zero_smul, smul_zero]

/-- The exchange of `v₁` and `v₂`. -/
def swapQ (ε : ℝ) : ↥(Q m ε) ≃ₜ ↥(P m ε) where
  toFun p := ⟨⟨p.1.1.swap, fun h => p.1.2 (Prod.swap_injective h)⟩, p.2⟩
  invFun p := ⟨⟨p.1.1.swap, fun h => p.1.2 (Prod.swap_injective h)⟩, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The rational cohomology of `Sᵐ`** vanishes in the degrees `i ≠ 0, m`. -/
theorem subsingleton_cohomology_sphere (hm : m ≠ 0) {i : ℕ} (hi : i ≠ 0) (him : i ≠ m) :
    Subsingleton (Cech.cohomology PUnit.{1} (S m) ∅ (Smith.fieldCoeff.{0, 0} ℚ) i) := by
  have h := Cech.isIntCohomologySphere_sphere (E := V m) hm (by simp)
  refine (rank_zero_iff (R := ℚ)).1 ((Cech.rank_rat_eq_rank_int _ ∅ i).trans
    ((h i).some.rank_eq.trans ?_))
  rw [rank_fin_fun, ite_eq_right hi, ite_eq_right him, Nat.add_zero, Nat.cast_zero]

theorem subsingleton_cohomology_P (hm : m ≠ 0) {ε : ℝ} (hε : 0 < ε) {i : ℕ} (hi : i ≠ 0)
    (him : i ≠ m) : Subsingleton (Cech.cohomology PUnit.{1} ↥(P m ε) (Subtype.val ⁻¹' ∅)
      (Smith.fieldCoeff.{0, 0} ℚ) i) := by
  have := subsingleton_cohomology_sphere hm hi him
  refine (Cech.bijective_cohomologyMap_of_homotopyInverse (Smith.fieldCoeff.{0, 0} ℚ) i
    (inclP (m := m) (ε := ε)) (dirP hε) (homotopyP hε) (fun s => Subtype.ext ?_)
    (A := ∅) rfl preimage_empty (empty_subset _)).1.subsingleton
  change ‖s.1‖⁻¹ • s.1 = s.1
  rw [norm_eq_of_mem_sphere s, inv_one, one_smul]

theorem subsingleton_cohomology_Q (hm : m ≠ 0) {ε : ℝ} (hε : 0 < ε) {i : ℕ} (hi : i ≠ 0)
    (him : i ≠ m) : Subsingleton (Cech.cohomology PUnit.{1} ↥(Q m ε) (Subtype.val ⁻¹' ∅)
      (Smith.fieldCoeff.{0, 0} ℚ) i) := by
  have := subsingleton_cohomology_P hm hε hi him
  exact (Cech.cohomologyIsoOfHomeomorph .rel (Smith.fieldCoeff.{0, 0} ℚ) i (swapQ (m := m) ε)
    (A := Subtype.val ⁻¹' ∅) (B := Subtype.val ⁻¹' ∅) rfl).toLinearEquiv.symm.toEquiv.subsingleton

/-- **The connecting map is injective** on `Ȟ²ᵐ(P ∩ Q; ℚ)`. -/
theorem injective_connecting (hm : m ≠ 0) {ε : ℝ} (hε : 0 < ε) : Function.Injective
    (Cech.unionConnecting isClosed_empty (isClosed_P (m := m) ε) (isClosed_Q ε)
      (Smith.fieldCoeff.{0, 0} ℚ) (m + m)).hom := by
  have h₁ := subsingleton_cohomology_P (m := m) hm hε (i := m + m) (by omega) (by omega)
  have h₂ := subsingleton_cohomology_Q (m := m) hm hε (i := m + m) (by omega) (by omega)
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨y, rfl⟩ := (Cech.exact_prodToInter_unionConnecting isClosed_empty (isClosed_P ε)
    (isClosed_Q ε) (Smith.fieldCoeff.{0, 0} ℚ) (m + m) z).1 hz
  rw [Subsingleton.elim y 0, map_zero]

/-- **A class of `Ȟᵐ(Sᵐ; ℚ)` with `pr₁^* s ∪ pr₂^* s ≠ 0`** on `Sᵐ × Sᵐ`. -/
theorem exists_cross_ne_zero (hm : m ≠ 0) :
    ∃ s : Cech.cohomology PUnit.{1} (S m) ∅ (Smith.fieldCoeff.{0, 0} ℚ) m,
      Cech.cup (Smith.smulPairing ℚ (Smith.fieldCoeff.{0, 0} ℚ)) (empty_subset _) rfl
        ((Cech.cohomologyMap .rel _ m (continuous_fst : Continuous (Prod.fst : S m × S m → S m))
          (fun _ _ => rfl) (empty_subset _)).hom s)
        ((Cech.cohomologyMap .rel _ m (continuous_snd : Continuous (Prod.snd : S m × S m → S m))
          (fun _ _ => rfl) (empty_subset _)).hom s) ≠
        (0 : Cech.cohomology PUnit.{1} (S m × S m) ∅ (Smith.fieldCoeff.{0, 0} ℚ) (m + m)) := by
  obtain ⟨s, hs, -⟩ := Cech.hasSphereBasis_rat_sphere hm
  obtain ⟨b, hb⟩ := Cech.exists_basis_eq hs
  have hb1 : b 1 = DirectSum.of (Cech.CohomologyGroup ℚ (S m)) m s := by rw [hb]; rfl
  refine ⟨s, fun h0 => ?_⟩
  have h₁ := Cech.crossMap_tmul (k := ℚ) (b 1) (b 1)
  rw [hb1, Cech.cohomologyRingMap_of, Cech.cohomologyRingMap_of, Cech.of_mul_of_eq rfl] at h₁
  have h₂ : Cech.crossMap ℚ (S m) (∅ : Set (S m)) (b 1 ⊗ₜ b 1) = 0 := by
    rw [hb1, h₁]
    refine Eq.trans (congrArg _ h0) (map_zero _)
  have h₃ := (map_eq_zero_iff _
    (Cech.bijective_crossMap_sphere ℚ (X := S m) (m + 1) isClosed_empty).1).1 h₂
  have h₄ := DFunLike.congr_fun (congrArg (b.tensorProduct b).repr h₃) (1, 1)
  rw [Basis.tensorProduct_repr_tmul_apply, Basis.repr_self, Finsupp.single_eq_same,
    map_zero] at h₄
  simp at h₄

/-- **Two classes with `x ⋆ y ≠ 0`** in `Ȟ²ᵐ⁺¹(P ∪ Q; ℚ)`. -/
theorem exists_starProduct_ne_zero (hm : m ≠ 0) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ x y, Cech.starProduct ℚ (isClosed_P (m := m) ε) (isClosed_Q ε) m m x y ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_cross_ne_zero (m := m) hm
  let x := (Cech.cohomologyMap .rel (Smith.fieldCoeff.{0, 0} ℚ) m (dirP (m := m) hε).continuous
    (Cech.punit_equivariant _) (A := Subtype.val ⁻¹' ∅) (B := ∅) (fun _ hx => hx)).hom s
  let y := (Cech.cohomologyMap .rel (Smith.fieldCoeff.{0, 0} ℚ) m (dirQ (m := m) hε).continuous
    (Cech.punit_equivariant _) (A := Subtype.val ⁻¹' ∅) (B := ∅) (fun _ hx => hx)).hom s
  refine ⟨x, y, fun h0 => hs ?_⟩
  rw [Cech.starProduct_apply] at h0
  have h₁ := (map_eq_zero_iff _ (injective_connecting hm hε)).1 h0
  -- the inclusion of `Sᵐ × Sᵐ`
  let j : C(S m × S m, ↥(P m ε ∩ Q m ε)) :=
    ⟨fun p => ⟨⟨(p.1.1, p.2.1), fun h =>
      ne_zero_of_mem_unit_sphere p.1 (congrArg Prod.fst h)⟩, by
        change ε * ‖p.2.1‖ ≤ ‖p.1.1‖ ∧ ε * ‖p.1.1‖ ≤ ‖p.2.1‖
        rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one]
        exact ⟨hε₁, hε₁⟩⟩, by fun_prop⟩
  have h₂ := congrArg (Cech.cohomologyMap .rel (Smith.fieldCoeff.{0, 0} ℚ) (m + m) j.continuous
    (Cech.punit_equivariant _) (A := ∅) (B := Subtype.val ⁻¹' ∅) (empty_subset _)).hom h₁
  rw [map_zero, Cech.cohomologyMap_cup j.continuous (Cech.punit_equivariant _) _ _
    (empty_subset _) (empty_subset _) (empty_subset _)] at h₂
  have hx : (Cech.cohomologyMap .rel (Smith.fieldCoeff.{0, 0} ℚ) m j.continuous
      (Cech.punit_equivariant _) (A := ∅) (B := Subtype.val ⁻¹' ∅) (empty_subset _)).hom
        ((Cech.subsetRestrict ∅ _ m inter_subset_left).hom x) = (Cech.cohomologyMap .rel
          (Smith.fieldCoeff.{0, 0} ℚ) m (continuous_fst : Continuous
            (Prod.fst : S m × S m → S m)) (fun _ _ => rfl) (empty_subset _)).hom s := by
    refine (congrArg _ (Cech.cohomologyMap_apply_comp (B := ∅) (B₁ := Subtype.val ⁻¹' ∅)
      (B' := Subtype.val ⁻¹' ∅) (continuous_inclusion inter_subset_left) (dirP hε).continuous
      ((dirP hε).continuous.comp (continuous_inclusion inter_subset_left)) (fun _ => rfl)
      (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) s)).trans ?_
    refine Cech.cohomologyMap_apply_comp _ _ continuous_fst (fun p => Subtype.ext ?_) _ _ _ s
    change ‖p.1.1‖⁻¹ • p.1.1 = p.1.1
    rw [norm_eq_of_mem_sphere, inv_one, one_smul]
  have hy : (Cech.cohomologyMap .rel (Smith.fieldCoeff.{0, 0} ℚ) m j.continuous
      (Cech.punit_equivariant _) (A := ∅) (B := Subtype.val ⁻¹' ∅) (empty_subset _)).hom
        ((Cech.subsetRestrict ∅ _ m inter_subset_right).hom y) = (Cech.cohomologyMap .rel
          (Smith.fieldCoeff.{0, 0} ℚ) m (continuous_snd : Continuous
            (Prod.snd : S m × S m → S m)) (fun _ _ => rfl) (empty_subset _)).hom s := by
    refine (congrArg _ (Cech.cohomologyMap_apply_comp (B := ∅) (B₁ := Subtype.val ⁻¹' ∅)
      (B' := Subtype.val ⁻¹' ∅) (continuous_inclusion inter_subset_right) (dirQ hε).continuous
      ((dirQ hε).continuous.comp (continuous_inclusion inter_subset_right)) (fun _ => rfl)
      (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) s)).trans ?_
    refine Cech.cohomologyMap_apply_comp _ _ continuous_snd (fun p => Subtype.ext ?_) _ _ _ s
    change ‖p.2.1‖⁻¹ • p.2.1 = p.2.1
    rw [norm_eq_of_mem_sphere, inv_one, one_smul]
  rw [hx, hy] at h₂
  exact h₂

end JoinModel

end TopComb
