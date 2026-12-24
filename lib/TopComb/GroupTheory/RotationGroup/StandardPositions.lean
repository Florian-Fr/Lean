module

public import TopComb.GroupTheory.RotationGroup.AxisPosition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Orbits of finite rotation groups in normal position

Let `H` be a group of rotations such that the stabilizer of the last basis vector `e₃` is the
standard cyclic group of order `m`. After a rotation about the last coordinate axis the orbit of
`e₃` contains a regular `m`-gon with a vertex in the half plane with cylindrical angle zero. We also
bound the order of the group of rotations which preserve a set of `n` unit vectors.
-/

@[expose] public section

noncomputable section

open Matrix MulAction Real
open scoped Pointwise

namespace TopComb.RotationGroup

/-- The vertices of a regular `m`-gon in the horizontal plane of height `c`, with cylindrical radius
`s`. -/
def polygon (m : ℕ) (s c : ℝ) : Set (Fin 3 → ℝ) :=
  Set.range fun k : ℤ => cyl s c (k * (2 * π / m))

lemma cyl_zero_mem_polygon (m : ℕ) (s c : ℝ) : cyl s c 0 ∈ polygon m s c :=
  ⟨0, by change cyl _ _ _ = _; rw [Int.cast_zero, zero_mul]⟩

lemma apply_two_of_mem_polygon {m : ℕ} {s c : ℝ} {v : Fin 3 → ℝ} (h : v ∈ polygon m s c) :
    v 2 = c := by
  obtain ⟨k, rfl⟩ := h
  rfl

lemma e₃_cross_cyl_ne_zero {s : ℝ} (hs : 0 < s) (c : ℝ) : e₃ ⨯₃ cyl s c 0 ≠ 0 := fun h => by
  have := congrFun h 1
  simp [cross_apply, e₃, cyl] at this
  exact hs.ne' this

lemma ncard_polygon {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    (polygon m s c).ncard = m := by
  have h1 : polygon m s c = Set.range fun A : cyclicRotations m => A.1.1 *ᵥ cyl s c 0 := by
    ext v
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨_, mem_cyclicRotations.mpr ⟨k, rfl⟩⟩, ?_⟩
      change (rotation _).1 *ᵥ _ = cyl _ _ _
      rw [rotation_mulVec_cyl, add_zero]
    · rintro ⟨⟨A, hA⟩, rfl⟩
      obtain ⟨k, rfl⟩ := mem_cyclicRotations.mp hA
      exact ⟨k, by change cyl _ _ _ = (rotation _).1 *ᵥ _; rw [rotation_mulVec_cyl, add_zero]⟩
  rw [h1, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ, card_cyclicRotations hm]
  intro A B h
  have h2 (C : cyclicRotations m) : C.1.1 *ᵥ e₃ = e₃ := cyclicRotations_le_axisRotations m C.2
  refine Subtype.ext (inv_mul_eq_one.mp (eq_one_of_fixed (A := B.1⁻¹ * A.1) ?_ ?_
    (e₃_cross_cyl_ne_zero hs c))).symm
  · rw [mul_mulVec, inv_mulVec_eq_iff, h2, h2]
  · rw [mul_mulVec, inv_mulVec_eq_iff]
    exact h

lemma finite_polygon {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    (polygon m s c).Finite :=
  Set.finite_of_ncard_ne_zero (by rw [ncard_polygon hm hs]; exact hm.ne')

section Conjugation

variable {H : Subgroup SO3} {m : ℕ}

lemma axisOrbit_conj_rotation (θ : ℝ) :
    axisOrbit (MulAut.conj (rotation θ) • H) = (fun v => (rotation θ).1 *ᵥ v) '' axisOrbit H := by
  ext v
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨_, ⟨_, mem_conj_smul.mp hA, rfl⟩, ?_⟩
    change (rotation θ).1 *ᵥ ((rotation θ)⁻¹ * A * rotation θ).1 *ᵥ e₃ = A.1 *ᵥ e₃
    rw [← mul_mulVec, mul_assoc, mul_inv_cancel_left, mul_mulVec, rotation_mulVec_e₃]
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    refine ⟨rotation θ * A * (rotation θ)⁻¹, mem_conj_smul.mpr ?_, ?_⟩
    · rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
      exact hA
    · change (rotation θ * A * (rotation θ)⁻¹).1 *ᵥ e₃ = (rotation θ).1 *ᵥ A.1 *ᵥ e₃
      rw [mul_mulVec, mul_mulVec, ← rotation_neg, rotation_mulVec_e₃]

lemma conj_rotation_inf (θ : ℝ) (h : H ⊓ axisRotations = cyclicRotations m) :
    (MulAut.conj (rotation θ) • H : Subgroup SO3) ⊓ axisRotations = cyclicRotations m := by
  have key {A : SO3} (hA : A ∈ axisRotations) : (rotation θ)⁻¹ * A * rotation θ = A := by
    obtain ⟨η, rfl⟩ := mem_axisRotations_iff.mp hA
    rw [← rotation_neg, ← rotation_add, ← rotation_add]
    congr 1
    ring
  ext A
  rw [← h, Subgroup.mem_inf, Subgroup.mem_inf]
  refine and_congr_left fun hA => ?_
  rw [mem_conj_smul, key hA]

/-- After a rotation about the last coordinate axis, a given element of the orbit of the last basis
vector lies in the half plane with cylindrical angle `0`. -/
lemma exists_conj_cyl (h : H ⊓ axisRotations = cyclicRotations m) {w : Fin 3 → ℝ}
    (hw : w ∈ axisOrbit H) (h1 : w ≠ e₃) (h2 : w ≠ -e₃) :
    ∃ θ s, 0 < s ∧ s ^ 2 + (w 2) ^ 2 = 1 ∧
      cyl s (w 2) 0 ∈ axisOrbit (MulAut.conj (rotation θ) • H) ∧
      polygon m s (w 2) ⊆ axisOrbit (MulAut.conj (rotation θ) • H) := by
  obtain ⟨s, θ, hs, hθ⟩ := exists_cyl w
  have h3 := dotProduct_self_of_mem_axisOrbit hw
  rw [hθ, cyl_dotProduct_self] at h3
  have hs0 : s ≠ 0 := by
    rintro rfl
    have h4 : (w 2 - 1) * (w 2 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h4 with h5 | h5
    · refine h1 ?_
      rw [hθ, sub_eq_zero.mp h5]
      ext i
      fin_cases i <;> simp [cyl, e₃]
    · refine h2 ?_
      rw [hθ, eq_neg_of_add_eq_zero_left h5]
      ext i
      fin_cases i <;> simp [cyl, e₃]
  have h0 : cyl s (w 2) 0 ∈ axisOrbit (MulAut.conj (rotation (-θ)) • H) := by
    rw [axisOrbit_conj_rotation]
    refine ⟨w, hw, ?_⟩
    change (rotation (-θ)).1 *ᵥ w = _
    rw [hθ, rotation_mulVec_cyl, neg_add_cancel]
    rfl
  refine ⟨-θ, s, lt_of_le_of_ne hs hs0.symm, h3, h0, ?_⟩
  rintro _ ⟨k, rfl⟩
  have h4 : rotation (k * (2 * π / m)) ∈ (MulAut.conj (rotation (-θ)) • H : Subgroup SO3) :=
    ((conj_rotation_inf (-θ) h).ge (mem_cyclicRotations.mpr ⟨k, rfl⟩)).1
  have h5 := mulVec_mem_axisOrbit h4 h0
  rw [rotation_mulVec_cyl, add_zero] at h5
  exact h5

lemma neg_mem_axisOrbit (h : -e₃ ∈ axisOrbit H) {v : Fin 3 → ℝ} (hv : v ∈ axisOrbit H) :
    -v ∈ axisOrbit H := by
  obtain ⟨A, hA, rfl⟩ := hv
  change -(A.1 *ᵥ e₃) ∈ _
  rw [← mulVec_neg]
  exact mulVec_mem_axisOrbit hA h

lemma neg_e₃_mem_conj (θ : ℝ) (h : -e₃ ∈ axisOrbit H) :
    -e₃ ∈ axisOrbit (MulAut.conj (rotation θ) • H) := by
  rw [axisOrbit_conj_rotation]
  exact ⟨_, h, by change (rotation θ).1 *ᵥ (-e₃) = _; rw [mulVec_neg, rotation_mulVec_e₃]⟩

lemma finite_conj [Finite H] (g : SO3) : Finite (MulAut.conj g • H : Subgroup SO3) :=
  Finite.of_equiv _ (Subgroup.equivSMul (MulAut.conj g) H).toEquiv

/-- An element of the orbit of the last basis vector different from `e₃` and `-e₃` exists if the
orbit has more than two elements. -/
lemma exists_mem_axisOrbit (h : 2 < (axisOrbit H).ncard) :
    ∃ w ∈ axisOrbit H, w ≠ e₃ ∧ w ≠ -e₃ := by
  by_contra! hne
  have h1 : axisOrbit H ⊆ {e₃, -e₃} := fun w hw => by
    by_cases h3 : w = e₃
    · exact Or.inl h3
    · exact Or.inr (hne w hw h3)
  have h4 := (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_singleton] at h4
  lia

end Conjugation

section Counting

variable {V : Set (Fin 3 → ℝ)} {a b : Fin 3 → ℝ}

/-- The group of rotations which preserve a set of `n` unit vectors has order at most
`n (n - 1)`. -/
lemma card_setRotations_le_offDiag (hV : V.Finite) (h1 : ∀ v ∈ V, v ⬝ᵥ v = 1) (ha : a ∈ V)
    (hb : b ∈ V) (hab : a ⨯₃ b ≠ 0) (hne : a ⬝ᵥ b ≠ 1) :
    Nat.card (setRotations V) ≤ V.ncard * V.ncard - V.ncard := by
  classical
  refine (card_setRotations_le hV ha hb hab).2.trans ?_
  rw [Set.ncard_eq_toFinset_card V hV, ← Finset.offDiag_card, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun p hp => ?_) (Finset.finite_toSet _)
  rw [Finset.mem_coe, Finset.mem_offDiag, hV.mem_toFinset, hV.mem_toFinset]
  refine ⟨hp.1.1, hp.1.2, fun h => hne ?_⟩
  rw [← hp.2, ← h, h1 _ hp.1.1]

/-- If a set of `n` unit vectors contains with each vector its opposite, then the group of rotations
which preserve it has order at most `n (n - 2)`, and at most half of this number if two linearly
independent elements of the set are not orthogonal. -/
lemma card_setRotations_le_of_neg (hV : V.Finite) (h1 : ∀ v ∈ V, v ⬝ᵥ v = 1)
    (h2 : ∀ v ∈ V, -v ∈ V) (ha : a ∈ V) (hb : b ∈ V) (hab : a ⨯₃ b ≠ 0) (hne : a ⬝ᵥ b ≠ 1)
    (hne' : a ⬝ᵥ b ≠ -1) :
    Nat.card (setRotations V) + 2 * V.ncard ≤ V.ncard * V.ncard ∧
      (a ⬝ᵥ b ≠ 0 → 2 * Nat.card (setRotations V) + 2 * V.ncard ≤ V.ncard * V.ncard) := by
  classical
  have hle := (card_setRotations_le hV ha hb hab).2
  let F := hV.toFinset
  let P (r : ℝ) : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := (F ×ˢ F).filter fun p => p.1 ⬝ᵥ p.2 = r
  have hF {v : Fin 3 → ℝ} : v ∈ F ↔ v ∈ V := hV.mem_toFinset
  have hP {r : ℝ} {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)} :
      p ∈ P r ↔ (p.1 ∈ V ∧ p.2 ∈ V) ∧ p.1 ⬝ᵥ p.2 = r := by
    rw [Finset.mem_filter, Finset.mem_product, hF, hF]
  have hcard : {p ∈ V ×ˢ V | p.1 ⬝ᵥ p.2 = a ⬝ᵥ b}.ncard = (P (a ⬝ᵥ b)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    rw [Finset.mem_coe, hP]
    rfl
  rw [hcard] at hle
  have hn : V.ncard = F.card := Set.ncard_eq_toFinset_card V hV
  have hinj (r : ℝ) : (P r).card ≤ (P (-r)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1, -p.2)) (fun p hp => ?_) ?_
    · rw [Finset.mem_coe, hP] at hp ⊢
      exact ⟨⟨hp.1.1, h2 _ hp.1.2⟩, by rw [dotProduct_neg, hp.2]⟩
    · intro p _ q _ h'
      have h : (p.1, -p.2) = (q.1, -q.2) := h'
      exact Prod.ext (Prod.mk.inj h).1 (neg_injective (Prod.mk.inj h).2)
  have hdiag : F.card ≤ (P 1).card :=
    Finset.card_le_card_of_injOn (fun v => (v, v))
      (fun v hv => hP.mpr ⟨⟨hF.mp hv, hF.mp hv⟩, h1 v (hF.mp hv)⟩)
      fun v _ w _ h => congrArg Prod.fst h
  have hdis {r t : ℝ} (hrt : r ≠ t) : Disjoint (P r) (P t) :=
    Finset.disjoint_filter.mpr fun p _ hp hq => hrt (hp.symm.trans hq)
  have hd1 : Disjoint (P 1) (P (-1)) := hdis (by norm_num)
  have hd2 : Disjoint (P 1 ∪ P (-1)) (P (a ⬝ᵥ b)) :=
    Finset.disjoint_union_left.mpr ⟨hdis hne.symm, hdis hne'.symm⟩
  have hsub (r : ℝ) : P r ⊆ F ×ˢ F := Finset.filter_subset _ _
  have hdiag' := hdiag.trans (hinj 1)
  constructor
  · have h3 := Finset.card_le_card
      (Finset.union_subset (Finset.union_subset (hsub 1) (hsub (-1))) (hsub (a ⬝ᵥ b)))
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_product] at h3
    lia
  · intro h0
    have hd3 : Disjoint (P 1 ∪ P (-1) ∪ P (a ⬝ᵥ b)) (P (-(a ⬝ᵥ b))) := by
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨hdis fun h => hne' (by linarith), hdis fun h => hne (by linarith)⟩, hdis fun h => h0 ?_⟩
      linarith
    have h3 := Finset.card_le_card (Finset.union_subset
      (Finset.union_subset (Finset.union_subset (hsub 1) (hsub (-1))) (hsub (a ⬝ᵥ b)))
      (hsub (-(a ⬝ᵥ b))))
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, Finset.card_product] at h3
    have := hinj (a ⬝ᵥ b)
    lia

end Counting

end TopComb.RotationGroup
