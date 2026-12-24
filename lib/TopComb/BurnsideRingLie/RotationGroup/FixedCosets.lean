module

public import TopComb.GroupTheory.RotationGroup.StandardSubgroups
public import TopComb.BurnsideRingLie.GhostBasis
public import TopComb.BurnsideRingLie.RotationGroup.FiniteWeylGroups

/-!
# Fixed points of dihedral groups on homogeneous spaces of `SO(3)`

The number of the points of `(G/H)^K` for `G = SO(3)`, finite subgroups `H` and dihedral groups `K`.

* `card_fixedCosets_eq_relIndex`: if all subgroups of `H` which are conjugate to `K` in `G` are
  conjugate in `H`, then `|(G/H)^K| = |NK : NK ∩ H|` for `K ≤ H`;
* `HasPoleType.card_fixedCosets_dihedral`: `|(G/H)^K| = 2` for `K = D_n`, `n ≥ 3`, if the
  stabilizers of the poles in exactly one orbit of poles of `H` have an order divisible by `n`, and
  if this order is `n`;
* `card_fixedCosets_dihedral_two_mul`: `|(G/H)^{D₂}| |H| = 4 p(H)`, where `p(H)` is the number of
  the ordered pairs of different commuting elements of order two of `H`.
-/

@[expose] public section

noncomputable section

open Matrix MulAction Real Set
open scoped Pointwise

namespace TopComb

/-- Suppose that `g₀⁻¹ K g₀ ≤ H`, and that for every `g` with `g⁻¹ K g ≤ H` there is `h ∈ H` with
`g h g₀⁻¹ ∈ NK`. Then `(G/H)^K` is one orbit of `NK`, and it has `|NK : NK ∩ g₀ H g₀⁻¹|` points. -/
theorem card_fixedCosets_eq_relIndex {G : Type*} [Group G] {H K : Subgroup G} (g₀ : G)
    (h₀ : ∀ k ∈ K, g₀⁻¹ * k * g₀ ∈ H)
    (h : ∀ g, (∀ k ∈ K, g⁻¹ * k * g ∈ H) →
      ∃ x ∈ H, g * x * g₀⁻¹ ∈ Subgroup.normalizer (K : Set G)) :
    Nat.card (fixedSubMulAction K (G ⧸ H)) =
      (MulAut.conj g₀ • H).relIndex (Subgroup.normalizer (K : Set G)) := by
  let N := Subgroup.normalizer (K : Set G)
  have hmem {x : G} : x ∈ MulAut.conj g₀ • H ↔ g₀⁻¹ * x * g₀ ∈ H := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, inv_inv]
  let f : N ⧸ (MulAut.conj g₀ • H).subgroupOf N → fixedSubMulAction K (G ⧸ H) := fun q =>
    Quotient.liftOn' q (fun n => ⟨((n.1 * g₀ : G) : G ⧸ H), by
      rw [mem_fixedSubMulAction_mk_iff]
      intro k hk
      have h1 : n.1⁻¹ * k * n.1 ∈ K := by
        have := (Subgroup.mem_normalizer_iff.mp (inv_mem n.2) k).mp hk
        rwa [inv_inv] at this
      have h2 := h₀ _ h1
      have h3 : (n.1 * g₀)⁻¹ * k * (n.1 * g₀) = g₀⁻¹ * (n.1⁻¹ * k * n.1) * g₀ := by group
      rwa [h3]⟩) fun a b hab => Subtype.ext (QuotientGroup.eq.mpr (by
        have h1 := hmem.mp (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab))
        have h2 : (a.1 * g₀)⁻¹ * (b.1 * g₀) = g₀⁻¹ * (a⁻¹ * b).1 * g₀ := by
          rw [Subgroup.coe_mul, Subgroup.coe_inv]
          group
        rwa [h2]))
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun p q => ?_, fun q => ?_⟩)).symm
  · induction p using QuotientGroup.induction_on with | H a => ?_
    induction q using QuotientGroup.induction_on with | H b => ?_
    intro hab
    refine QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (hmem.mpr ?_))
    have h1 := QuotientGroup.eq.mp (congrArg Subtype.val hab)
    have h2 : (a.1 * g₀)⁻¹ * (b.1 * g₀) = g₀⁻¹ * (a⁻¹ * b).1 * g₀ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rwa [h2] at h1
  · obtain ⟨q, hq⟩ := q
    induction q using QuotientGroup.induction_on with | H g => ?_
    obtain ⟨x, hx, hN⟩ := h g ((mem_fixedSubMulAction_mk_iff g).mp hq)
    refine ⟨QuotientGroup.mk ⟨_, hN⟩, Subtype.ext (QuotientGroup.eq.mpr ?_)⟩
    have h1 : (g * x * g₀⁻¹ * g₀)⁻¹ * g = x⁻¹ := by group
    change (g * x * g₀⁻¹ * g₀)⁻¹ * g ∈ H
    rw [h1]
    exact inv_mem hx

namespace RotationGroup

variable {H : Subgroup SO3}

/-! ### Dihedral groups `D_n` with `n ≥ 3` -/

/-- The unit vector `e₃`. -/
def unitE₃ : UnitVector := ⟨e₃, e₃_dotProduct_self⟩

/-- The rotations about the last coordinate axis in `g H g⁻¹` correspond to the stabilizer of
`g⁻¹ e₃` in `H`. -/
lemma card_conj_inf_axisRotations (g : SO3) :
    Nat.card ((MulAut.conj g • H : Subgroup SO3) ⊓ axisRotations : Subgroup SO3) =
      Nat.card (stabilizer H (g⁻¹ • unitE₃)) := by
  have key {A : SO3} : A • g⁻¹ • unitE₃ = g⁻¹ • unitE₃ ↔ g * A * g⁻¹ ∈ axisRotations := by
    rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, smul_unitVector_eq_iff]
    exact Iff.rfl
  refine Nat.card_congr
    { toFun := fun A => ⟨⟨g⁻¹ * A.1 * g, mem_conj_smul.mp A.2.1⟩, key.mpr ?_⟩
      invFun := fun A => ⟨g * A.1.1 * g⁻¹, mem_conj_smul.mpr ?_, key.mp A.2⟩
      left_inv := fun A => Subtype.ext ?_
      right_inv := fun A => Subtype.ext (Subtype.ext ?_) }
  · rw [show g * (g⁻¹ * A.1 * g) * g⁻¹ = A.1 by group]
    exact A.2.2
  · rw [show g⁻¹ * (g * A.1.1 * g⁻¹) * g = A.1.1 by group]
    exact A.1.2
  · change g * (g⁻¹ * A.1 * g) * g⁻¹ = A.1
    group
  · change g⁻¹ * (g * A.1.1 * g⁻¹) * g = A.1.1
    group

lemma card_inf_axisSymmetries (K : Subgroup SO3) :
    Nat.card (K ⊓ axisSymmetries : Subgroup SO3) =
      Nat.card (K ⊓ axisRotations : Subgroup SO3) *
        axisRotations.relIndex (K ⊓ axisSymmetries) := by
  have h1 : K ⊓ axisRotations = axisRotations ⊓ (K ⊓ axisSymmetries) := by
    rw [inf_left_comm, inf_eq_left.mpr axisRotations_le_axisSymmetries]
  have h := Subgroup.relIndex_mul_relIndex ⊥ (K ⊓ axisRotations) (K ⊓ axisSymmetries) bot_le
    (inf_le_inf_left K axisRotations_le_axisSymmetries)
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at h
  rw [← h]
  congr 1
  rw [h1, Subgroup.inf_relIndex_right]

lemma relIndex_inf_le_two (K : Subgroup SO3) :
    axisRotations.relIndex (K ⊓ axisSymmetries) ≤ 2 := by
  have h : axisRotations.relIndex axisSymmetries = 2 :=
    WeylSubgroup.relIndex_axisRotations
  rw [← h]
  exact Subgroup.relIndex_le_of_le_right inf_le_right (by rw [h]; norm_num)

/-- A conjugate of `H` which contains `D_n` has the pole `e₃`, and the order of its stabilizer is
divisible by `n`. -/
lemma dvd_card_stabilizer {n : ℕ} (hn : 2 ≤ n) {g : SO3}
    (h : dihedralRotations n ≤ MulAut.conj g • H) :
    n ∣ Nat.card (stabilizer H (g⁻¹ • unitE₃)) ∧ ∃ v : Pole H, v.1 = g⁻¹ • unitE₃ := by
  have hC : cyclicRotations n ≤ (MulAut.conj g • H : Subgroup SO3) ⊓ axisRotations :=
    le_inf ((cyclicRotations_le_dihedralRotations n).trans h) (cyclicRotations_le_axisRotations n)
  refine ⟨?_, ⟨g⁻¹ • unitE₃, g⁻¹ * rotation (2 * π / n) * g,
    mem_conj_smul.mp (hC (Subgroup.mem_zpowers _)).1, ?_, ?_⟩, rfl⟩
  · rw [← card_conj_inf_axisRotations, ← card_cyclicRotations (by lia : 0 < n)]
    exact Subgroup.card_dvd_of_le hC
  · intro h1
    have h2 : rotation (2 * π / n) = 1 := by
      have h3 : rotation (2 * π / n) = g * (g⁻¹ * rotation (2 * π / n) * g) * g⁻¹ := by group
      rw [h3, h1, mul_one, mul_inv_cancel]
    have h4 := orderOf_rotation (by lia : 0 < n)
    rw [h2, orderOf_one] at h4
    lia
  · rw [smul_smul, mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_smul]
    congr 1
    exact smul_unitVector_eq_iff.mpr (rotation_mulVec_e₃ _)

section Dihedral

variable [Finite H] {a b c : ℕ} (hp : HasPoleType H a b c) (i : Fin 3)
  (hi : ∀ j, ![a, b, c] i ∣ ![a, b, c] j → j = i) (h3 : 3 ≤ ![a, b, c] i)

include hp hi h3

/-- A group with one orbit of poles whose stabilizers have the order `n` contains a conjugate of
`D_n`, if no other stabilizers have an order divisible by `n`. -/
lemma HasPoleType.exists_dihedral_le :
    ∃ g : SO3, dihedralRotations (![a, b, c] i) ≤ MulAut.conj g • H := by
  obtain ⟨k, hk, A, hA, hA'⟩ := hp.exists_conj i fun j hj => hi j (dvd_of_eq hj.symm)
  let K : Subgroup SO3 := MulAut.conj k • H
  let M : Subgroup SO3 := K ⊓ axisSymmetries
  have hM : M ⊓ axisRotations = cyclicRotations (![a, b, c] i) := by
    rw [← hk, inf_assoc, inf_eq_right.mpr axisRotations_le_axisSymmetries]
  have hidx : axisRotations.relIndex M = 2 := by
    have h1 := relIndex_inf_le_two K
    have h2 : axisRotations.relIndex M ≠ 1 := fun h => by
      have h4 : A.1 *ᵥ e₃ = e₃ := Subgroup.relIndex_eq_one.mp h ⟨hA, Or.inr hA'⟩
      have h5 : A.1 *ᵥ e₃ = -e₃ := hA'
      exact e₃_ne_zero (self_eq_neg.mp (h4.symm.trans h5))
    have h4 : axisRotations.relIndex M ≠ 0 := by
      have : Finite K := finite_conj k
      have : Finite M := Finite.Set.subset (K : Set SO3) inter_subset_left
      exact Subgroup.index_ne_zero_of_finite
    change axisRotations.relIndex M ≤ 2 at h1
    lia
  have hc : Nat.card M = 2 * ![a, b, c] i := by
    rw [card_inf_axisSymmetries, hk, card_cyclicRotations (by lia), hidx, mul_comm]
  obtain ⟨g, hg⟩ := exists_conj_eq_dihedralRotations (by lia) hM hc
  refine ⟨g * k, ?_⟩
  rw [← hg, ← conj_smul_conj_smul]
  exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr inf_le_left

/-- If a conjugate `g H g⁻¹` contains `D_n`, then `D_n = g H g⁻¹ ∩ O(2)`. -/
lemma HasPoleType.eq_inf_axisSymmetries {g : SO3}
    (h : dihedralRotations (![a, b, c] i) ≤ MulAut.conj g • H) :
    dihedralRotations (![a, b, c] i) = (MulAut.conj g • H : Subgroup SO3) ⊓ axisSymmetries ∧
      ∃ v : Pole H, v.1 = g⁻¹ • unitE₃ ∧ Nat.card (stabilizer H v) = ![a, b, c] i := by
  obtain ⟨h1, v, hv⟩ := dvd_card_stabilizer (by lia) h
  obtain ⟨j, hj⟩ := hp.exists_index v
  have h2 : Nat.card (stabilizer H v) = Nat.card (stabilizer H (g⁻¹ • unitE₃)) := by
    rw [← hv, card_stabilizer_coe]
  rw [← h2, hj] at h1
  obtain rfl := hi j h1
  refine ⟨?_, v, hv, hj⟩
  have : Finite (MulAut.conj g • H : Subgroup SO3) := finite_conj g
  have : Finite ((MulAut.conj g • H : Subgroup SO3) ⊓ axisSymmetries : Subgroup SO3) :=
    Finite.Set.subset ((MulAut.conj g • H : Subgroup SO3) : Set SO3) inter_subset_left
  refine Subgroup.eq_of_le_of_card_ge (le_inf h (dihedralRotations_le_axisSymmetries _)) ?_
  rw [card_inf_axisSymmetries, card_conj_inf_axisRotations, ← h2, hj,
    card_dihedralRotations (by lia), mul_comm]
  exact Nat.mul_le_mul_right _ (relIndex_inf_le_two _)

/-- **Fixed points of `D_n`**: suppose that the stabilizers of the poles in exactly one orbit of
poles of the finite rotation group `H` have an order divisible by `n ≥ 3`, and that this order is
`n`. Then `(SO(3)/H)^{D_n}` has two points. -/
theorem HasPoleType.card_fixedCosets_dihedral :
    Nat.card (fixedSubMulAction (dihedralRotations (![a, b, c] i)) (SO3 ⧸ H)) = 2 := by
  obtain ⟨g₀, h₀⟩ := hp.exists_dihedral_le i hi h3
  obtain ⟨h1, v₀, hv₀, hc₀⟩ := hp.eq_inf_axisSymmetries i hi h3 h₀
  rw [card_fixedCosets_eq_relIndex g₀ (fun k hk => mem_conj_smul.mp (h₀ hk)) fun g hg => ?_]
  · have h2 : Subgroup.normalizer (dihedralRotations (![a, b, c] i) : Set SO3) =
        dihedralRotations (2 * ![a, b, c] i) := normalizer_dihedralRotations h3
    have h4 : dihedralRotations (![a, b, c] i) ≤ dihedralRotations (2 * ![a, b, c] i) := by
      rw [← h2]
      exact Subgroup.le_normalizer
    have h5 : (MulAut.conj g₀ • H) ⊓ dihedralRotations (2 * ![a, b, c] i) =
        dihedralRotations (![a, b, c] i) :=
      le_antisymm ((inf_le_inf_left _ (dihedralRotations_le_axisSymmetries _)).trans h1.ge)
        (le_inf h₀ h4)
    rw [h2, ← Subgroup.inf_relIndex_right, h5]
    exact WeylSubgroup.relIndex_of_card h4 (m := 2 * ![a, b, c] i) (by lia)
      (card_dihedralRotations (by lia)) (by rw [card_dihedralRotations (by lia), mul_comm])
  · have hg' : dihedralRotations (![a, b, c] i) ≤ MulAut.conj g • H := fun k hk =>
      mem_conj_smul.mpr (hg k hk)
    obtain ⟨-, v, hv, hc⟩ := hp.eq_inf_axisSymmetries i hi h3 hg'
    obtain ⟨x, hx⟩ := hp.exists_smul_eq i (fun j hj => hi j (dvd_of_eq hj.symm)) hc₀ hc
    have h2 : x.1 • g₀⁻¹ • unitE₃ = g⁻¹ • unitE₃ := by
      rw [← hv₀, ← hv, ← hx]
      rfl
    have hm : g * x.1 * g₀⁻¹ ∈ axisSymmetries := by
      refine axisRotations_le_axisSymmetries (mem_axisRotations.mpr ?_)
      have h5 : (g * x.1 * g₀⁻¹) • unitE₃ = unitE₃ := by
        rw [mul_smul, mul_smul, h2, smul_inv_smul]
      exact smul_unitVector_eq_iff.mp h5
    refine ⟨x.1, x.2, ?_⟩
    -- conjugation by the inverse of `g x g₀⁻¹` maps `D_n` into `g₀ H g₀⁻¹ ∩ O(2) = D_n`
    have h4 : MulAut.conj (g * x.1 * g₀⁻¹)⁻¹ • dihedralRotations (![a, b, c] i) =
        dihedralRotations (![a, b, c] i) := by
      have := finite_dihedralRotations (by lia : 0 < ![a, b, c] i)
      refine Subgroup.eq_of_le_of_card_ge ?_ (card_conj_smul _ _).ge
      conv_rhs => rw [h1]
      intro A hA
      rw [mem_conj_smul, inv_inv] at hA
      refine ⟨mem_conj_smul.mpr ?_, ?_⟩
      · have h5 := mem_conj_smul.mp (hg' hA)
        have h6 : g₀⁻¹ * A * g₀ = x.1⁻¹ * (g⁻¹ * (g * x.1 * g₀⁻¹ * A * (g * x.1 * g₀⁻¹)⁻¹) * g) *
            x.1 := by group
        rw [h6]
        exact mul_mem (mul_mem (H.inv_mem x.2) h5) x.2
      · have h5 := dihedralRotations_le_axisSymmetries _ hA
        have h6 : A = (g * x.1 * g₀⁻¹)⁻¹ * (g * x.1 * g₀⁻¹ * A * (g * x.1 * g₀⁻¹)⁻¹) *
            (g * x.1 * g₀⁻¹) := by group
        rw [h6]
        exact mul_mem (mul_mem (axisSymmetries.inv_mem hm) h5) hm
    rw [← inv_inv (g * x.1 * g₀⁻¹)]
    refine (Subgroup.normalizer _).inv_mem (Subgroup.mem_normalizer_iff.mpr fun A => ?_)
    constructor
    · intro hA
      rw [← h4]
      exact Subgroup.smul_mem_pointwise_smul _ (MulAut.conj _) _ hA
    · intro hA
      rw [← h4] at hA
      have h5 := mem_conj_smul.mp hA
      have h6 : A = (g * x.1 * g₀⁻¹)⁻¹⁻¹ * ((g * x.1 * g₀⁻¹)⁻¹ * A * (g * x.1 * g₀⁻¹)⁻¹⁻¹) *
          (g * x.1 * g₀⁻¹)⁻¹ := by group
      rwa [h6]

end Dihedral

/-! ### The dihedral group `D₂` -/

/-- The ordered pairs of different commuting elements of order two of a group. -/
def InvolutionPair (K : Type*) [Group K] : Type _ :=
  {p : K × K // (p.1 ≠ 1 ∧ p.1 * p.1 = 1) ∧ (p.2 ≠ 1 ∧ p.2 * p.2 = 1) ∧ p.1 ≠ p.2 ∧
    p.1 * p.2 = p.2 * p.1}

instance (K : Type*) [Group K] [Fintype K] [DecidableEq K] : Fintype (InvolutionPair K) :=
  inferInstanceAs (Fintype {p : K × K // (p.1 ≠ 1 ∧ p.1 * p.1 = 1) ∧
    (p.2 ≠ 1 ∧ p.2 * p.2 = 1) ∧ p.1 ≠ p.2 ∧ p.1 * p.2 = p.2 * p.1})

/-- Isomorphic groups have the same number of pairs of different commuting elements of order two. -/
lemma card_involutionPair_congr {K L : Type*} [Group K] [Group L] (e : K ≃* L) :
    Nat.card (InvolutionPair K) = Nat.card (InvolutionPair L) := by
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodCongr e.toEquiv e.toEquiv) fun p => ?_)
  change _ ↔ (e p.1 ≠ 1 ∧ e p.1 * e p.1 = 1) ∧ (e p.2 ≠ 1 ∧ e p.2 * e p.2 = 1) ∧ e p.1 ≠ e p.2 ∧
    e p.1 * e p.2 = e p.2 * e p.1
  simp only [← map_mul, ne_eq, EmbeddingLike.map_eq_one_iff, EmbeddingLike.apply_eq_iff_eq]

set_option maxRecDepth 10000 in
lemma card_involutionPair_perm_four : Nat.card (InvolutionPair (Equiv.Perm (Fin 4))) = 24 := by
  rw [Nat.card_eq_fintype_card]
  decide

set_option maxRecDepth 10000 in
lemma card_involutionPair_alternatingGroup_four :
    Nat.card (InvolutionPair (alternatingGroup (Fin 4))) = 6 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma card_involutionPair_dihedralGroup_four :
    Nat.card (InvolutionPair (DihedralGroup 4)) = 12 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- A rotation which commutes with the generators of `D₂` belongs to `D₂`. -/
lemma mem_dihedralRotations_two_of_commute {A : SO3} (h1 : A * rotation π = rotation π * A)
    (h2 : A * flip = flip * A) : A ∈ dihedralRotations 2 := by
  have h3 : A ∈ axisSymmetries := mem_axisSymmetries_of_conj (rotation_mulVec_e₃ π)
    rotation_pi_ne_one (by rw [h1, mul_inv_cancel_right]; exact rotation_mulVec_e₃ π)
  have key {θ : ℝ} (h : rotation θ * flip = flip * rotation θ) :
      rotation θ = 1 ∨ rotation θ = rotation π := by
    rw [flip_mul_rotation, mul_left_inj, rotation_neg, eq_inv_iff_mul_eq_one] at h
    by_cases h4 : rotation θ = 1
    · exact Or.inl h4
    · exact Or.inr (eq_rotation_pi (mem_axisRotations_iff.mpr ⟨θ, rfl⟩) h4 h)
  rw [mem_dihedralRotations_two]
  obtain ⟨θ, rfl | rfl⟩ := mem_axisSymmetries_iff.mp h3
  · rcases key h2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rw [← mul_assoc flip] at h2
    rcases key (mul_right_cancel h2) with h | h
    · exact Or.inr (Or.inr (Or.inl (by rw [h, one_mul])))
    · exact Or.inr (Or.inr (Or.inr (by rw [h])))

/-- If all fibres of `f : α → β` are parametrized by `γ`, then `|α| = |β| |γ|`. -/
lemma card_eq_mul_of_fibres {α β γ : Type*} (f : α → β)
    (h : ∀ b, ∃ e : γ → α, Function.Injective e ∧ ∀ a, f a = b ↔ ∃ x, e x = a) :
    Nat.card α = Nat.card β * Nat.card γ := by
  choose e he h using h
  have hf (b : β) : {a // f a = b} ≃ γ :=
    (Equiv.ofBijective (fun x => ⟨e b x, (h b _).mpr ⟨x, rfl⟩⟩)
      ⟨fun x y hxy => he b (congrArg Subtype.val hxy), fun ⟨a, ha⟩ =>
        ((h b a).mp ha).imp fun _ => Subtype.ext⟩).symm
  rw [← Nat.card_prod]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight hf).trans (Equiv.sigmaEquivProd β γ)))

lemma conj_mem_of_dihedralRotations_two {g : SO3} (h1 : g⁻¹ * rotation π * g ∈ H)
    (h2 : g⁻¹ * flip * g ∈ H) : ∀ k ∈ dihedralRotations 2, g⁻¹ * k * g ∈ H := by
  intro k hk
  rcases mem_dihedralRotations_two.mp hk with rfl | rfl | rfl | rfl
  · rw [mul_one, inv_mul_cancel]
    exact one_mem H
  · exact h1
  · exact h2
  · have h3 : g⁻¹ * (rotation π * flip) * g = g⁻¹ * rotation π * g * (g⁻¹ * flip * g) := by group
    rw [h3]
    exact mul_mem h1 h2

lemma rotation_pi_mul_flip : rotation π * flip = flip * rotation π := by
  rw [flip_mul_rotation, rotation_neg, inv_eq_of_mul_eq_one_right rotation_pi_mul_self]

lemma rotation_pi_ne_flip : rotation π ≠ flip := fun h =>
  flip_notMem_axisRotations (mem_axisRotations_iff.mpr ⟨π, h.symm⟩)

/-- **Fixed points of `D₂`**: `|(SO(3)/H)^{D₂}| |H| = 4 p(H)` for the number `p(H)` of the ordered
pairs of different commuting elements of order two of `H`. -/
theorem card_fixedCosets_dihedral_two_mul (H : Subgroup SO3) :
    Nat.card (fixedSubMulAction (dihedralRotations 2) (SO3 ⧸ H)) * Nat.card H =
      Nat.card (InvolutionPair H) * 4 := by
  let S := {g : SO3 // ∀ k ∈ dihedralRotations 2, g⁻¹ * k * g ∈ H}
  have hc : Nat.card (dihedralRotations 2) = 4 := card_dihedralRotations two_pos
  have hR := rotation_pi_mem_dihedralRotations_two
  have hF := flip_mem_dihedralRotations 2
  let f₁ : S → fixedSubMulAction (dihedralRotations 2) (SO3 ⧸ H) := fun g =>
    ⟨(g.1 : SO3 ⧸ H), (mem_fixedSubMulAction_mk_iff g.1).mpr g.2⟩
  have h1 : Nat.card S =
      Nat.card (fixedSubMulAction (dihedralRotations 2) (SO3 ⧸ H)) * Nat.card H := by
    refine card_eq_mul_of_fibres f₁ fun ⟨q, hq⟩ => ?_
    induction q using QuotientGroup.induction_on with | H g => ?_
    have hg := (mem_fixedSubMulAction_mk_iff g).mp hq
    refine ⟨fun x => ⟨g * x.1, fun k hk => ?_⟩, fun x y hxy => ?_, fun a => ⟨fun h => ?_, ?_⟩⟩
    · have h2 : (g * x.1)⁻¹ * k * (g * x.1) = x.1⁻¹ * (g⁻¹ * k * g) * x.1 := by group
      rw [h2]
      exact mul_mem (mul_mem (H.inv_mem x.2) (hg k hk)) x.2
    · exact Subtype.ext (mul_left_cancel (congrArg Subtype.val hxy))
    · have h2 := QuotientGroup.eq.mp (congrArg Subtype.val h).symm
      exact ⟨⟨_, h2⟩, Subtype.ext (mul_inv_cancel_left g a.1)⟩
    · rintro ⟨x, rfl⟩
      refine Subtype.ext (QuotientGroup.eq.mpr ?_)
      have h2 : (g * x.1)⁻¹ * g = x.1⁻¹ := by group
      change (g * x.1)⁻¹ * g ∈ H
      rw [h2]
      exact H.inv_mem x.2
  have hconj (g : SO3) {A : SO3} (h : A * A = 1) : g⁻¹ * A * g * (g⁻¹ * A * g) = 1 := by
    have h2 := conj_mul_conj_self (g := g⁻¹) h
    rwa [inv_inv] at h2
  have hconj' (g : SO3) {A : SO3} (h : A ≠ 1) : g⁻¹ * A * g ≠ 1 := fun h1 => h (by
    have h2 : A = g * (g⁻¹ * A * g) * g⁻¹ := by group
    rw [h2, h1, mul_one, mul_inv_cancel])
  let f₂ : S → InvolutionPair H := fun g =>
    ⟨(⟨g.1⁻¹ * rotation π * g.1, g.2 _ hR⟩, ⟨g.1⁻¹ * flip * g.1, g.2 _ hF⟩),
      ⟨fun h => hconj' g.1 rotation_pi_ne_one (congrArg Subtype.val h),
        Subtype.ext (hconj g.1 rotation_pi_mul_self)⟩,
      ⟨fun h => hconj' g.1 flip_ne_one (congrArg Subtype.val h),
        Subtype.ext (hconj g.1 flip_mul_self)⟩,
      fun h => rotation_pi_ne_flip (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h))),
      Subtype.ext (by
        change g.1⁻¹ * rotation π * g.1 * (g.1⁻¹ * flip * g.1) =
          g.1⁻¹ * flip * g.1 * (g.1⁻¹ * rotation π * g.1)
        have h3 : g.1⁻¹ * rotation π * g.1 * (g.1⁻¹ * flip * g.1) =
          g.1⁻¹ * (rotation π * flip) * g.1 := by group
        rw [h3, rotation_pi_mul_flip]
        group)⟩
  have h2 : Nat.card S = Nat.card (InvolutionPair H) * Nat.card (dihedralRotations 2) := by
    refine card_eq_mul_of_fibres f₂ fun ⟨⟨a, b⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hab, hcomm⟩ => ?_
    obtain ⟨g, hga, hgb⟩ := exists_conj_of_commute (A := a.1) (B := b.1)
      (fun h => ha1 (Subtype.ext h)) (congrArg Subtype.val ha2) (fun h => hb1 (Subtype.ext h))
      (congrArg Subtype.val hb2) (fun h => hab (Subtype.ext h)) (congrArg Subtype.val hcomm)
    have hga' : g⁻¹ * rotation π * g = a.1 := by rw [← hga]; group
    have hgb' : g⁻¹ * flip * g = b.1 := by rw [← hgb]; group
    have key {A k : SO3} (hk : A * k = k * A) : (A * g)⁻¹ * k * (A * g) = g⁻¹ * k * g := by
      have h3 : (A * g)⁻¹ * k * (A * g) = g⁻¹ * A⁻¹ * (k * A) * g := by group
      rw [h3, ← hk]
      group
    have hcD {A : SO3} (hA : A ∈ dihedralRotations 2) :
        A * rotation π = rotation π * A ∧ A * flip = flip * A := by
      have h4 {k : SO3} (hk : k ∈ dihedralRotations 2) : A * k = k * A := by
        have h5 := mul_self_of_mem_dihedralRotations_two (mul_mem hA hk)
        have h6 := mul_self_of_mem_dihedralRotations_two hA
        have h7 := mul_self_of_mem_dihedralRotations_two hk
        rw [← inv_eq_of_mul_eq_one_right h5, _root_.mul_inv_rev, inv_eq_of_mul_eq_one_right h6,
          inv_eq_of_mul_eq_one_right h7]
      exact ⟨h4 hR, h4 hF⟩
    refine ⟨fun A => ⟨A.1 * g, conj_mem_of_dihedralRotations_two ?_ ?_⟩, fun x y hxy => ?_,
      fun s => ⟨fun h => ?_, ?_⟩⟩
    · rw [key (hcD A.2).1, hga']
      exact a.2
    · rw [key (hcD A.2).2, hgb']
      exact b.2
    · exact Subtype.ext (mul_right_cancel (congrArg Subtype.val hxy))
    · have h3 : s.1⁻¹ * rotation π * s.1 = g⁻¹ * rotation π * g :=
        (congrArg (fun p : InvolutionPair H => p.1.1.1) h).trans hga'.symm
      have h4 : s.1⁻¹ * flip * s.1 = g⁻¹ * flip * g :=
        (congrArg (fun p : InvolutionPair H => p.1.2.1) h).trans hgb'.symm
      have h5 {k : SO3} (hk : s.1⁻¹ * k * s.1 = g⁻¹ * k * g) :
          s.1 * g⁻¹ * k = k * (s.1 * g⁻¹) := by
        have h6 : s.1 * g⁻¹ * k = s.1 * (g⁻¹ * k * g) * g⁻¹ := by group
        rw [h6, ← hk]
        group
      exact ⟨⟨s.1 * g⁻¹, mem_dihedralRotations_two_of_commute (h5 h3) (h5 h4)⟩,
        Subtype.ext (inv_mul_cancel_right s.1 g)⟩
    · rintro ⟨A, rfl⟩
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      · exact (key (hcD A.2).1).trans hga'
      · exact (key (hcD A.2).2).trans hgb'
  rw [← h1, h2, hc]

end RotationGroup

end TopComb
