module

public import TopComb.GroupTheory.RotationGroup.StandardSubgroups
public import TopComb.BurnsideRingLie.OrthogonalGroupTwo

/-!
# The closed subgroups of `SO(3)` of finite index in their normalizers

The conjugacy classes of the closed subgroups `H` of `SO(3)` with finite `NH/H` form the space
`φ(SO(3))`. They are the classes of `SO(3)`, `SO(2)`, `O(2)`, the icosahedral, the octahedral and
the tetrahedral group and the dihedral groups `D_n` with `n ≥ 2`.

* `WeylSubgroup`: the names of these groups, `WeylSubgroup.cls`: their classes;
* `WeylSubgroup.bijective_cls`: every element of `φ(SO(3))` is the class of exactly one group of the
  list;
* `WeylSubgroup.card_normalizerQuotient`: the orders of the groups `NH/H`;
* `WeylSubgroup.tendsto_cls_dihedral`: the classes of `D_n` converge to the class of `O(2)`.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology
open scoped Pointwise

namespace TopComb.RotationGroup

/-- `SO(3)` is a compact Lie group. -/
instance fact_isFiniteDimRealLieGroup_SO3 :
    Fact (TopologicalGroup.IsFiniteDimRealLieGroup SO3) := ⟨isFiniteDimRealLieGroup_SO3⟩

/-- The names of the closed subgroups `H` of `SO(3)` with finite `NH/H`. -/
inductive WeylSubgroup : Type
  /-- `SO(3)` -/
  | all
  /-- `SO(2)`, the rotations about the last coordinate axis -/
  | circle
  /-- `O(2)`, the rotations which preserve the last coordinate axis -/
  | circleNormalizer
  /-- the icosahedral group -/
  | icosahedral
  /-- the octahedral group -/
  | octahedral
  /-- the tetrahedral group -/
  | tetrahedral
  /-- the dihedral group `D_n` of order `2n`, `n ≥ 2` -/
  | dihedral (n : ℕ) (hn : 2 ≤ n)

namespace WeylSubgroup

/-- The corresponding name in the list of all closed subgroups. -/
def toStandard : WeylSubgroup → StandardSubgroup
  | .all => .all
  | .circle => .circle
  | .circleNormalizer => .circleNormalizer
  | .icosahedral => .icosahedral
  | .octahedral => .octahedral
  | .tetrahedral => .tetrahedral
  | .dihedral n hn => .dihedral n hn

lemma toStandard_injective : Function.Injective toStandard := by
  intro s t h
  cases s <;> cases t <;> first | rfl | cases h
  rfl

/-- The subgroup of `SO(3)` with a given name, as a point of the space of closed subgroups. -/
def space (t : WeylSubgroup) : SubgroupSpace SO3 :=
  .mk t.toStandard.toSubgroup t.toStandard.isClosed_toSubgroup

/-- The normalizer of a group of the list is conjugate to a group of the list; this is its name:
`N SO(2) = O(2)`, `N T = O`, `N D₂ = O`, `N D_n = D_{2n}` for `n ≥ 3`, and the other groups are
their own normalizers. -/
def normalizer : WeylSubgroup → WeylSubgroup
  | .all => .all
  | .circle => .circleNormalizer
  | .circleNormalizer => .circleNormalizer
  | .icosahedral => .icosahedral
  | .octahedral => .octahedral
  | .tetrahedral => .octahedral
  | .dihedral n hn => if n = 2 then .octahedral else .dihedral (2 * n) (by lia)

/-- The order of `NH/H`: it is `1` for `SO(3)`, `O(2)` and the icosahedral and octahedral group, `6`
for `D₂`, and `2` for the other groups. -/
def weylOrder : WeylSubgroup → ℕ
  | .all | .circleNormalizer | .icosahedral | .octahedral => 1
  | .circle | .tetrahedral => 2
  | .dihedral n _ => if n = 2 then 6 else 2

/-- The normalizer of a group of the list is conjugate to the group `normalizer`. -/
theorem exists_conj_normalizer (t : WeylSubgroup) :
    ∃ g : SO3, MulAut.conj g • Subgroup.normalizer (t.space.toSubgroup : Set SO3) =
      t.normalizer.space.toSubgroup := by
  have key {H K : Subgroup SO3} (h : Subgroup.normalizer (H : Set SO3) = K) :
      ∃ g : SO3, MulAut.conj g • Subgroup.normalizer (H : Set SO3) = K :=
    ⟨1, by rw [map_one, one_smul, h]⟩
  rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩
  · exact key (Subgroup.normalizer_eq_top (⊤ : Subgroup SO3))
  · exact key normalizer_axisRotations
  · exact key normalizer_axisSymmetries
  · exact key normalizer_icosahedral
  · exact key normalizer_octahedral
  · obtain ⟨g, -, hg⟩ := exists_conj_normalizer_tetrahedral
    exact ⟨g, (normalizer_conj_smul g _).symm.trans hg⟩
  · refine key ?_
    by_cases h : n = 2
    · subst h
      exact normalizer_dihedralRotations_two
    · rw [normalizer, ite_eq_right h]
      exact normalizer_dihedralRotations (by lia)

/-- `O(2)` consists of the rotations about the last coordinate axis and of the products of these
with a half turn. -/
lemma relIndex_axisRotations : axisRotations.relIndex axisSymmetries = 2 := by
  have hF : flip ∈ axisSymmetries :=
    dihedralRotations_le_axisSymmetries 3 (flip_mem_dihedralRotations 3)
  refine Subgroup.index_eq_two_iff.mpr ⟨⟨flip, hF⟩, fun A => ?_⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
  obtain ⟨θ, h | h⟩ := mem_axisSymmetries_iff.mp A.2
  · rw [h]
    have h1 : rotation θ ∈ axisRotations := mem_axisRotations_iff.mpr ⟨θ, rfl⟩
    exact Or.inr ⟨h1, fun h2 => flip_notMem_axisRotations
      (((Subgroup.mul_mem_cancel_left _ h1).mp h2))⟩
  · have h1 : rotation θ ∈ axisRotations := mem_axisRotations_iff.mpr ⟨θ, rfl⟩
    rw [h, mul_assoc, flip_mul_self, mul_one]
    exact Or.inl ⟨h1, fun h2 => flip_notMem_axisRotations
      (((Subgroup.mul_mem_cancel_left _ h1).mp h2))⟩

lemma relIndex_of_card {H K : Subgroup SO3} (hHK : H ≤ K) {m n : ℕ} (hm : 0 < m)
    (hH : Nat.card H = m) (hK : Nat.card K = m * n) : H.relIndex K = n := by
  have h := Subgroup.relIndex_mul_relIndex ⊥ H K bot_le hHK
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, hH, hK] at h
  exact Nat.eq_of_mul_eq_mul_left hm h

/-- The orders of the groups `NH/H`. -/
theorem card_normalizerQuotient (t : WeylSubgroup) :
    Nat.card (NormalizerQuotient t.space.toSubgroup) = t.weylOrder := by
  change t.space.toSubgroup.relIndex (Subgroup.normalizer (t.space.toSubgroup : Set SO3)) = _
  have hle : t.space.toSubgroup ≤ Subgroup.normalizer (t.space.toSubgroup : Set SO3) :=
    Subgroup.le_normalizer
  have key {H K : Subgroup SO3} (hK : Subgroup.normalizer (H : Set SO3) = K) {n : ℕ}
      (h : H.relIndex K = n) : H.relIndex (Subgroup.normalizer (H : Set SO3)) = n := by rw [hK, h]
  rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩
  · exact key (Subgroup.normalizer_eq_top (⊤ : Subgroup SO3)) (Subgroup.relIndex_self _)
  · exact key normalizer_axisRotations relIndex_axisRotations
  · exact key normalizer_axisSymmetries (Subgroup.relIndex_self _)
  · exact key normalizer_icosahedral (Subgroup.relIndex_self _)
  · exact key normalizer_octahedral (Subgroup.relIndex_self _)
  · refine relIndex_of_card hle (by norm_num) card_tetrahedralRotations ?_
    obtain ⟨g, hg⟩ := exists_conj_normalizer .tetrahedral
    rw [← card_conj_smul g, hg]
    exact card_octahedralRotations
  · have hc : Nat.card (dihedralRotations n) = 2 * n := card_dihedralRotations (by lia)
    by_cases h : n = 2
    · subst h
      refine relIndex_of_card hle (by norm_num) hc ?_
      refine (congrArg (fun K : Subgroup SO3 => Nat.card K) normalizer_dihedralRotations_two).trans
        card_octahedralRotations
    · rw [weylOrder, ite_eq_right h]
      refine relIndex_of_card hle (by lia) hc ?_
      refine (congrArg (fun K : Subgroup SO3 => Nat.card K)
        (normalizer_dihedralRotations (by lia))).trans ?_
      rw [card_dihedralRotations (by lia), mul_comm]

lemma finite_normalizerQuotient (t : WeylSubgroup) :
    Finite (NormalizerQuotient t.space.toSubgroup) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [card_normalizerQuotient]
  rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩
  iterate 6 exact Nat.succ_ne_zero _
  rw [weylOrder]
  split_ifs <;> norm_num

/-- The class in `φ(SO(3))` of a group of the list. -/
def cls (t : WeylSubgroup) : finiteWeylClasses SO3 :=
  ⟨.mk t.space, mk_mem_finiteWeylClasses_iff.mpr t.finite_normalizerQuotient⟩

/-- Two closed subgroups of `SO(3)` have the same class if and only if they are conjugate. -/
lemma mk_eq_mk_of_conj {H K : SubgroupSpace SO3} {g : SO3}
    (h : MulAut.conj g • H.toSubgroup = K.toSubgroup) :
    SubgroupClassSpace.mk H = SubgroupClassSpace.mk K :=
  (SubgroupClassSpace.mk_eq_mk_iff.mpr ⟨g, SubgroupSpace.toSubgroup_injective h⟩).symm

/-- **The space `φ(SO(3))`**: every closed subgroup `H` of `SO(3)` with finite `NH/H` is conjugate
to exactly one of `SO(3)`, `SO(2)`, `O(2)`, the icosahedral, octahedral and tetrahedral group and
`D_n`, `n ≥ 2`. -/
theorem exists_conj_eq_space {H : SubgroupSpace SO3}
    (hH : Finite (NormalizerQuotient H.toSubgroup)) :
    ∃ (t : WeylSubgroup) (g : SO3), MulAut.conj g • H.toSubgroup = t.space.toSubgroup := by
  obtain ⟨t, g, hg⟩ := exists_standardSubgroup H.isClosed_toSubgroup
  rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩ | ⟨n, hn⟩
  · exact ⟨.all, g, hg⟩
  · exact ⟨.circle, g, hg⟩
  · exact ⟨.circleNormalizer, g, hg⟩
  · exact ⟨.icosahedral, g, hg⟩
  · exact ⟨.octahedral, g, hg⟩
  · exact ⟨.tetrahedral, g, hg⟩
  · exact ⟨.dihedral n hn, g, hg⟩
  · have h1 := mk_mem_finiteWeylClasses_iff.mpr hH
    rw [mk_eq_mk_of_conj (K := .mk _ (StandardSubgroup.cyclic n hn).isClosed_toSubgroup) hg,
      mk_mem_finiteWeylClasses_iff] at h1
    have h2 := infinite_normalizer_quotient_cyclicRotations (n := n) (by lia)
    exact (not_finite_iff_infinite.mpr h2 h1).elim

/-- **The space `φ(SO(3))`** consists of the classes of the groups of the list, and different groups
of the list have different classes. -/
theorem bijective_cls : Function.Bijective cls := by
  constructor
  · intro s t h
    obtain ⟨g, hg⟩ := SubgroupClassSpace.mk_eq_mk_iff.mp (congrArg Subtype.val h)
    exact toStandard_injective (StandardSubgroup.eq_of_conj (g := g) (k := 1)
      (H := t.space.toSubgroup) (K := t.space.toSubgroup)
      (congrArg SubgroupSpace.toSubgroup hg) (by rw [map_one, one_smul]; rfl) (MulEquiv.refl _))
  · rintro ⟨c, hc⟩
    induction c using SubgroupClassSpace.ind with | h H => ?_
    obtain ⟨t, g, hg⟩ := exists_conj_eq_space (mk_mem_finiteWeylClasses_iff.mp hc)
    exact ⟨t, Subtype.ext (mk_eq_mk_of_conj hg).symm⟩

/-! ### The groups `D_n` for large `n` -/

/-- **`D_n` converges to `O(2)`** in the space of closed subgroups of `SO(3)`. -/
theorem tendsto_dihedralRotations {n : ℕ → ℕ} (hn : ∀ i, 2 ≤ n i) (h : Tendsto n atTop atTop) :
    Tendsto (fun i => (WeylSubgroup.dihedral (n i) (hn i)).space) atTop
      (𝓝 WeylSubgroup.circleNormalizer.space) := by
  rw [SubgroupSpace.tendsto_iff_inter_nonempty]
  refine ⟨fun A hA N hN => ?_, fun U hU => Eventually.of_forall fun i B hB =>
    ⟨1, mem_of_mem_nhds hU, B, dihedralRotations_le_axisSymmetries (n i) hB, one_mul B⟩⟩
  have key (θ : ℝ) : Tendsto (fun i => rotation (⌊θ * n i / (2 * π)⌋ * (2 * π / n i))) atTop
      (𝓝 (rotation θ)) := by
    refine (continuous_rotation.tendsto θ).comp ?_
    have h1 : Tendsto (fun i => 2 * π / (n i : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp h)
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h1)
    have hi : (0 : ℝ) < n i := by exact_mod_cast two_pos.trans_le (hn i)
    have hp : 0 < 2 * π / n i := div_pos two_pi_pos hi
    have h2 := Int.floor_le (θ * n i / (2 * π))
    have h3 := Int.lt_floor_add_one (θ * n i / (2 * π))
    have h4 : θ = θ * n i / (2 * π) * (2 * π / n i) := by field_simp
    rw [Real.dist_eq, abs_le]
    constructor <;> nlinarith
  obtain ⟨θ, h1 | h1⟩ := mem_axisSymmetries_iff.mp hA
  · rw [h1] at hN
    filter_upwards [key θ hN] with i hi
    exact ⟨_, rotation_mem_dihedralRotations (n i) _, hi⟩
  · rw [h1] at hN
    filter_upwards [((key θ).mul_const flip) hN] with i hi
    exact ⟨_, mul_mem (rotation_mem_dihedralRotations (n i) _) (flip_mem_dihedralRotations (n i)),
      hi⟩

/-- **The classes of the groups `D_n` converge to the class of `O(2)`** in `φ(SO(3))`. -/
theorem tendsto_cls_dihedral {n : ℕ → ℕ} (hn : ∀ i, 2 ≤ n i) (h : Tendsto n atTop atTop) :
    Tendsto (fun i => cls (.dihedral (n i) (hn i))) atTop (𝓝 (cls .circleNormalizer)) :=
  tendsto_subtype_rng.mpr
    ((SubgroupClassSpace.continuous_mk.tendsto _).comp (tendsto_dihedralRotations hn h))

end WeylSubgroup

end TopComb.RotationGroup
