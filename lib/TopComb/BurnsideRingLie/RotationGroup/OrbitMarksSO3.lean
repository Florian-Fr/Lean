module

public import TopComb.BurnsideRingLie.RotationGroup.FixedCosets
public import TopComb.BurnsideRingLie.RotationGroup.CongruencesSO3
public import TopComb.GroupTheory.RotationGroup.RealFixedDimensions

/-!
# Marks of homogeneous spaces of `SO(3)`

The Euler characteristics `χ((G/H)^K)` for `G = SO(3)`, the groups `H = I, T, O, O(2), D₃, D₄, D₅`
and all closed subgroups `K` with finite `NK/K`. The groups `I`, `O`, `T` are the icosahedral, the
octahedral and the tetrahedral group.

* `marksIcosahedral`, `marksOctahedral`, `marksTetrahedral`, `marksCircleNormalizer`,
  `marksDihedral`: the tables of these numbers;
* `mark_orbit_icosahedral`, `mark_orbit_octahedral`, `mark_orbit_tetrahedral`,
  `mark_orbit_circleNormalizer`, `mark_orbit_dihedral`: the marks are the numbers of the tables.
-/

@[expose] public section

noncomputable section

open Matrix MulAction Real Set
open scoped Pointwise

namespace TopComb.RotationGroup

open WeylSubgroup LieBurnsideRing

variable {H K : SubgroupSpace SO3}

/-! ### General rules -/

/-- If `(G/H)^K` is finite and not empty, then the mark is the number of its points. -/
lemma mark_orbit_eq_of_card {m : ℕ} (hm : m ≠ 0)
    (h : Nat.card (fixedSubMulAction K.toSubgroup (SO3 ⧸ H.toSubgroup)) = m) :
    mark K (orbit H) = m := by
  have : IsClosed (H.toSubgroup : Set SO3) := H.isClosed
  have : Finite (fixedSubMulAction K.toSubgroup (SO3 ⧸ H.toSubgroup)) :=
    Nat.finite_of_card_ne_zero (h ▸ hm)
  rw [mark_orbit, fixedEulerChar_eq_card, h]

/-- The mark is `0` if no conjugate of `K` is contained in `H`. -/
lemma mark_orbit_eq_zero (h : ∀ g : SO3, ¬ MulAut.conj g • K.toSubgroup ≤ H.toSubgroup) :
    mark K (orbit H) = 0 := by
  rw [mark_orbit]
  by_contra h1
  obtain ⟨g, hg⟩ := SubgroupClassSpace.toOrbitType_mk_le_mk_iff.mp
    (le_of_fixedEulerChar_quotient_ne_zero h1)
  exact h g hg

/-- The mark is `0` if the order of `K` does not divide the order of `H`. -/
lemma mark_orbit_eq_zero_of_not_dvd (h : ¬ Nat.card K.toSubgroup ∣ Nat.card H.toSubgroup) :
    mark K (orbit H) = 0 :=
  mark_orbit_eq_zero fun g hg => h (by
    rw [← card_conj_smul g K.toSubgroup]
    exact Subgroup.card_dvd_of_le hg)

/-- The mark is `0` if all squares commute in `H`, but not in `K`. -/
lemma mark_orbit_eq_zero_of_squaresCommute (hH : SquaresCommute H.toSubgroup)
    (hK : ¬ SquaresCommute K.toSubgroup) : mark K (orbit H) = 0 :=
  mark_orbit_eq_zero fun _ hg => hK (squaresCommute_conj_iff.mp (hH.mono hg))

/-- The mark at `D_n` is `0` if `n` divides the order of no stabilizer of a pole of `H`. -/
lemma mark_dihedral_orbit_eq_zero {a b c : ℕ}
    (h : HasPoleType H.toSubgroup a b c) {n : ℕ} (hn : 2 ≤ n) (hi : ∀ i, ¬ n ∣ ![a, b, c] i) :
    mark (WeylSubgroup.dihedral n hn).space (orbit H) = 0 := by
  refine mark_orbit_eq_zero fun g hg => ?_
  have h1 : dihedralRotations n ≤ MulAut.conj g⁻¹ • H.toSubgroup := by
    rw [map_inv, Subgroup.subset_pointwise_smul_iff, inv_inv]
    exact hg
  obtain ⟨h2, v, hv⟩ := dvd_card_stabilizer hn h1
  obtain ⟨i, h3⟩ := h.exists_index v
  rw [← hv, card_stabilizer_coe, h3] at h2
  exact hi i h2

/-- The marks at conjugate subgroups agree. -/
lemma mark_eq_of_conj {K' : SubgroupSpace SO3} {g : SO3}
    (h : MulAut.conj g • K.toSubgroup = K'.toSubgroup) (x : LieBurnsideRing SO3) :
    mark K x = mark K' x :=
  congrArg x.1 (mk_eq_mk_of_conj h)

/-- The homogeneous spaces of conjugate subgroups define the same element. -/
lemma orbit_eq_of_conj {H' : SubgroupSpace SO3} {g : SO3}
    (h : MulAut.conj g • H.toSubgroup = H'.toSubgroup) : orbit H = orbit H' := by
  rw [← LieBurnsideRing.orbit_smul g H]
  exact congrArg orbit (SubgroupSpace.toSubgroup_injective h)

/-- The congruences for the marks of an element of `A(SO(3))` at `D₂`, `D₄` and the tetrahedral
group. -/
lemma mark_congruences (x : LieBurnsideRing SO3) :
    mark WeylSubgroup.tetrahedral.space x ≡ mark WeylSubgroup.octahedral.space x [ZMOD 2] ∧
      mark (WeylSubgroup.dihedral 2 le_rfl).space x + 2 * mark WeylSubgroup.tetrahedral.space x +
        3 * mark (WeylSubgroup.dihedral 4 (by norm_num)).space x ≡ 0 [ZMOD 6] := by
  obtain ⟨-, h1, -, h2⟩ := (mem_range_ghost_SO3_iff (ghost SO3 x)).mp ⟨x, rfl⟩
  exact ⟨h1, h2⟩

/-- A conjugate of the tetrahedral group contains `D₂`. -/
lemma exists_dihedralRotations_two_le_conj :
    ∃ g : SO3, dihedralRotations 2 ≤ MulAut.conj g • tetrahedralRotations := by
  let K : Subgroup SO3 := setRotations goldenVertices ⊓ octahedralRotations
  have hK : Nat.card K = 12 := card_goldenVertices_inf_octahedral
  have hfin := finite_of_natCard_eq (by norm_num) hK
  have hKs : ¬ SquaresCommute K := not_squaresCommute_of_cyclicPermutation
    ⟨cyclicPermutation_mem, cyclicPermutation_mem_octahedral⟩
    ⟨rotation_pi_mem, dihedralRotations_two_le_octahedral rotation_pi_mem_dihedralRotations_two⟩
  obtain ⟨g, hg⟩ := exists_conj_eq_of_not_squaresCommute not_squaresCommute_tetrahedral hKs
    (card_tetrahedralRotations.trans hK.symm)
  exact ⟨g, hg ▸ le_inf dihedralRotations_two_le_goldenVertices dihedralRotations_two_le_octahedral⟩

/-- `χ((G/H)^T) ≤ |(G/H)^{D₂}|` for the tetrahedral group `T` if the set on the right-hand side is
finite and not empty. -/
lemma mark_tetrahedral_orbit_bound {m : ℕ} (hm : m ≠ 0)
    (h : Nat.card (fixedSubMulAction (dihedralRotations 2) (SO3 ⧸ H.toSubgroup)) = m) :
    0 ≤ mark WeylSubgroup.tetrahedral.space (orbit H) ∧
      mark WeylSubgroup.tetrahedral.space (orbit H) ≤ m := by
  obtain ⟨g, hg⟩ := exists_dihedralRotations_two_le_conj
  let T : SubgroupSpace SO3 := g • WeylSubgroup.tetrahedral.space
  have hT : mark WeylSubgroup.tetrahedral.space (orbit H) = mark T (orbit H) :=
    mark_eq_of_conj (g := g) rfl _
  have : IsClosed (H.toSubgroup : Set SO3) := H.isClosed
  have hf : Finite (fixedSubMulAction (dihedralRotations 2) (SO3 ⧸ H.toSubgroup)) :=
    Nat.finite_of_card_ne_zero (h ▸ hm)
  let f : fixedSubMulAction T.toSubgroup (SO3 ⧸ H.toSubgroup) →
      fixedSubMulAction (dihedralRotations 2) (SO3 ⧸ H.toSubgroup) :=
    fun q => ⟨q.1, fun k hk => q.2 k (hg hk)⟩
  have hinj : Function.Injective f := fun p q hpq =>
    Subtype.ext (congrArg (fun r : fixedSubMulAction (dihedralRotations 2) _ => r.1) hpq)
  have : Finite (fixedSubMulAction T.toSubgroup (SO3 ⧸ H.toSubgroup)) :=
    Finite.of_injective f hinj
  rw [hT, mark_orbit, fixedEulerChar_eq_card]
  refine ⟨Int.natCast_nonneg _, ?_⟩
  rw [← h]
  exact_mod_cast Nat.card_le_card_of_injective f hinj

/-- The number of the fixed points of `D₂` for a finite group `H`, from the number of pairs of
different commuting elements of order two of `H`. -/
lemma card_fixed_of_card_involutionPair {H : Subgroup SO3} {L : Type*} [Group L] (e : H ≃* L)
    {l p m : ℕ} (hl : l ≠ 0) (hL : Nat.card L = l) (hp : Nat.card (InvolutionPair L) = p)
    (h : m * l = p * 4) :
    Nat.card (fixedSubMulAction (dihedralRotations 2) (SO3 ⧸ H)) = m := by
  have h1 := card_fixedCosets_dihedral_two_mul H
  rw [Nat.card_congr e.toEquiv, hL, card_involutionPair_congr e, hp, ← h] at h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl) h1

/-! ### The icosahedral group -/

/-- Two subgroups of a finite group `I` whose order is the largest power of `p` dividing `|I|` are
conjugate in `I`. -/
lemma exists_conj_eq_of_card_sylow {G : Type*} [Group G] {I P Q : Subgroup G} [Finite I] {p : ℕ}
    [Fact p.Prime] (hP : P ≤ I) (hQ : Q ≤ I)
    (hcP : Nat.card P = p ^ (Nat.card I).factorization p)
    (hcQ : Nat.card Q = p ^ (Nat.card I).factorization p) :
    ∃ x ∈ I, MulAut.conj x • P = Q := by
  let P' : Sylow p I := Sylow.ofCard (P.subgroupOf I)
    ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP).toEquiv).trans hcP)
  let Q' : Sylow p I := Sylow.ofCard (Q.subgroupOf I)
    ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ).toEquiv).trans hcQ)
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq I P' Q'
  have h1 : MulAut.conj x • P.subgroupOf I = Q.subgroupOf I :=
    congrArg (fun S : Sylow p I => (S : Subgroup I)) hx
  refine ⟨x.1, x.2, ?_⟩
  have h2 := congrArg (Subgroup.map I.subtype) h1
  rw [Subgroup.map_subgroupOf_eq_of_le hQ] at h2
  rw [← h2]
  conv_lhs => rw [← Subgroup.map_subgroupOf_eq_of_le hP]
  change ((P.subgroupOf I).map I.subtype).map (MulAut.conj x.1).toMonoidHom =
    ((P.subgroupOf I).map (MulAut.conj x).toMonoidHom).map I.subtype
  rw [Subgroup.map_map, Subgroup.map_map]
  rfl

/-- An element which conjugates a subgroup to itself belongs to the normalizer. -/
lemma mem_normalizer_of_conj_smul_eq {G : Type*} [Group G] {K : Subgroup G} {g : G}
    (h : MulAut.conj g • K = K) : g ∈ Subgroup.normalizer (K : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  have h1 : MulAut.conj g • x ∈ MulAut.conj g • K ↔ x ∈ K := Subgroup.smul_mem_pointwise_smul_iff
  rw [h] at h1
  exact h1.symm

/-- In the group of the rotations which preserve the vertices of a regular icosahedron all
subgroups which are conjugate to `D₂` are conjugate, and `(G/I)^{D₂}` has two points. -/
lemma card_fixed_goldenVertices :
    Nat.card (fixedSubMulAction (dihedralRotations 2) (SO3 ⧸ setRotations goldenVertices)) = 2 := by
  let I := setRotations goldenVertices
  have hD : Nat.card (dihedralRotations 2) = 4 := card_dihedralRotations two_pos
  have hle := dihedralRotations_two_le_goldenVertices
  have h60 : (2 : ℕ) ^ (Nat.card I).factorization 2 = 4 := by
    rw [card_setRotations_goldenVertices, show 60 = 2 ^ 2 * 15 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization_pow Nat.prime_two]
    rw [Finsupp.add_apply, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    norm_num
  rw [card_fixedCosets_eq_relIndex (1 : SO3) (fun k hk => by
    rw [inv_one, one_mul, mul_one]
    exact hle hk) fun g hg => ?_]
  · rw [map_one, one_smul, normalizer_dihedralRotations_two, ← Subgroup.inf_relIndex_right]
    exact WeylSubgroup.relIndex_of_card inf_le_right (by norm_num)
      card_goldenVertices_inf_octahedral card_octahedralRotations
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hle' : MulAut.conj g⁻¹ • dihedralRotations 2 ≤ I := fun A hA => by
      have h1 := hg _ (mem_conj_smul.mp hA)
      rwa [inv_inv, show g⁻¹ * (g * A * g⁻¹) * g = A by group] at h1
    obtain ⟨x, hx, h1⟩ := exists_conj_eq_of_card_sylow hle hle' (hD.trans h60.symm)
      ((card_conj_smul _ _).trans (hD.trans h60.symm))
    refine ⟨x, hx, mem_normalizer_of_conj_smul_eq ?_⟩
    rw [inv_one, mul_one, ← conj_smul_conj_smul, h1, conj_smul_conj_smul, mul_inv_cancel, map_one,
      one_smul]

/-- `|(G/I)^{D₂}| = 2` for the icosahedral group `I`. -/
lemma mark_dihedral_two_orbit_icosahedral :
    mark (WeylSubgroup.dihedral 2 le_rfl).space (orbit WeylSubgroup.icosahedral.space) = 2 := by
  obtain ⟨g, hg⟩ := exists_conj_goldenVertices
  have : Finite (setRotations goldenVertices) := finite_setRotations_goldenVertices
  rw [← orbit_eq_of_conj (H := .mk _ (isClosed_of_finite (setRotations goldenVertices))) hg]
  exact mark_orbit_eq_of_card two_ne_zero card_fixed_goldenVertices

/-- The marks of `G/I` for the icosahedral group `I`: they are `1` at `I`, `2` at `T`, `D₂`, `D₃`,
`D₅`, and `0` at the other groups. -/
def marksIcosahedral : WeylSubgroup → ℤ
  | .icosahedral => 1
  | .tetrahedral => 2
  | .dihedral n _ => if n = 2 ∨ n = 3 ∨ n = 5 then 2 else 0
  | _ => 0

/-- `χ((G/H)^H) = |NH/H|` for the groups of the list. -/
lemma mark_orbit_space_self (t : WeylSubgroup) : mark t.space (orbit t.space) = t.weylOrder := by
  have := t.finite_normalizerQuotient
  rw [mark_orbit, fixedEulerChar_quotient_self isFiniteDimRealLieGroup_SO3,
    t.card_normalizerQuotient]

/-- The mark is `0` if the order of the group does not divide the order of the stabilizer, where
the order of the infinite groups is `0`. -/
lemma mark_orbit_eq_zero_of_order {s t : WeylSubgroup}
    (h : ¬ s.toStandard.order ∣ t.toStandard.order) : mark s.space (orbit t.space) = 0 :=
  mark_orbit_eq_zero_of_not_dvd (by
    rw [← s.toStandard.card_toSubgroup, ← t.toStandard.card_toSubgroup] at h
    exact h)

private lemma eq_of_dvd_prime {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (h : n ∣ p) : n = p :=
  ((Nat.dvd_prime hp).mp h).resolve_left (by lia)

/-- **The marks of `G/I`.** -/
theorem mark_orbit_icosahedral (t : WeylSubgroup) :
    mark t.space (orbit WeylSubgroup.icosahedral.space) = marksIcosahedral t := by
  have h4 : mark (WeylSubgroup.dihedral 4 (by norm_num)).space
      (orbit WeylSubgroup.icosahedral.space) = 0 :=
    mark_dihedral_orbit_eq_zero (H := WeylSubgroup.icosahedral.space) hasPoleType_icosahedral _
      (by decide)
  rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩
  · exact mark_orbit_eq_zero_of_order (by decide)
  · exact mark_orbit_eq_zero_of_order (by decide)
  · exact mark_orbit_eq_zero_of_order (by decide)
  · exact mark_orbit_space_self .icosahedral
  · exact mark_orbit_eq_zero_of_order (by decide)
  · -- the mark is congruent to `2` modulo `6`, and it is at most `2`
    obtain ⟨h1, h2⟩ := mark_congruences (orbit WeylSubgroup.icosahedral.space)
    have h3 : mark WeylSubgroup.octahedral.space (orbit WeylSubgroup.icosahedral.space) = 0 :=
      mark_orbit_eq_zero_of_order (by decide)
    obtain ⟨g, hg⟩ := exists_conj_goldenVertices
    have : Finite (setRotations goldenVertices) := finite_setRotations_goldenVertices
    have h5 := mark_tetrahedral_orbit_bound
      (H := .mk _ (isClosed_of_finite (setRotations goldenVertices))) two_ne_zero
      card_fixed_goldenVertices
    rw [orbit_eq_of_conj (H' := WeylSubgroup.icosahedral.space) hg] at h5
    rw [mark_dihedral_two_orbit_icosahedral, h4, Int.modEq_zero_iff_dvd] at h2
    rw [h3, Int.modEq_zero_iff_dvd] at h1
    change _ = (2 : ℤ)
    push_cast at h5
    lia
  · change _ = if _ then _ else _
    split_ifs with h
    · rcases h with rfl | rfl | rfl
      · exact mark_dihedral_two_orbit_icosahedral
      · exact mark_orbit_eq_of_card two_ne_zero
          (hasPoleType_icosahedral.card_fixedCosets_dihedral 1 (by decide) (by decide))
      · exact mark_orbit_eq_of_card two_ne_zero
          (hasPoleType_icosahedral.card_fixedCosets_dihedral 2 (by decide) (by decide))
    · refine mark_dihedral_orbit_eq_zero (H := WeylSubgroup.icosahedral.space)
        hasPoleType_icosahedral hn fun i hi => h ?_
      fin_cases i
      · exact Or.inl (eq_of_dvd_prime hn Nat.prime_two hi)
      · exact Or.inr (Or.inl (eq_of_dvd_prime hn Nat.prime_three hi))
      · exact Or.inr (Or.inr (eq_of_dvd_prime hn Nat.prime_five hi))

/-! ### The tetrahedral group -/

/-- The marks of `G/T` for the tetrahedral group `T`: they are `2` at `T` and at `D₂`, and `0` at
the other groups. -/
def marksTetrahedral : WeylSubgroup → ℤ
  | .tetrahedral => 2
  | .dihedral n _ => if n = 2 then 2 else 0
  | _ => 0

private lemma alternatingGroup_four_ne :
    ∀ r s : alternatingGroup (Fin 4), s * s = 1 ∧ r * r * r = 1 ∧ s * r = r⁻¹ * s → r = 1 := by
  decide

/-- The tetrahedral group has the stabilizers of the orders `2, 3, 3`. -/
theorem hasPoleType_tetrahedral : HasPoleType tetrahedralRotations 2 3 3 := by
  rcases poleType_of_not_squaresCommute not_squaresCommute_tetrahedral with h | h | h
  · exact h.2
  · exact absurd (h.1.symm.trans card_tetrahedralRotations) (by norm_num)
  · exact absurd (h.1.symm.trans card_tetrahedralRotations) (by norm_num)

/-- No conjugate of `D₃` is contained in the tetrahedral group. -/
lemma not_conj_dihedral_three_le (g : SO3) :
    ¬ MulAut.conj g • dihedralRotations 3 ≤ tetrahedralRotations := by
  intro h
  obtain ⟨e⟩ := nonempty_tetrahedral_mulEquiv
  have hmem {A : SO3} (hA : A ∈ dihedralRotations 3) : MulAut.conj g A ∈ tetrahedralRotations :=
    h (Subgroup.smul_mem_pointwise_smul _ _ _ hA)
  have hF := flip_mem_dihedralRotations 3
  have hr : rotation (2 * π / (3 : ℕ)) ∈ dihedralRotations 3 :=
    cyclicRotations_le_dihedralRotations 3 (Subgroup.mem_zpowers _)
  have ho := orderOf_rotation (n := 3) (by norm_num)
  let r : tetrahedralRotations := ⟨_, hmem hr⟩
  let s : tetrahedralRotations := ⟨_, hmem hF⟩
  have hs : s * s = 1 := Subtype.ext (by
    change MulAut.conj g flip * MulAut.conj g flip = 1
    rw [← map_mul, flip_mul_self, map_one])
  have hr3 : r * r * r = 1 := Subtype.ext (by
    change MulAut.conj g _ * MulAut.conj g _ * MulAut.conj g _ = 1
    rw [← map_mul, ← map_mul, ← pow_two, ← pow_succ,
      orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ho), map_one])
  have hsr : s * r = r⁻¹ * s := Subtype.ext (by
    change MulAut.conj g flip * MulAut.conj g _ = (MulAut.conj g _)⁻¹ * MulAut.conj g flip
    rw [← map_inv, ← map_mul, ← map_mul, flip_mul_rotation, rotation_neg])
  have h1 := alternatingGroup_four_ne (e r) (e s) ⟨by rw [← map_mul, hs, map_one],
    by rw [← map_mul, ← map_mul, hr3, map_one], by rw [← map_mul, hsr, map_mul, map_inv]⟩
  have h2 : MulAut.conj g (rotation (2 * π / (3 : ℕ))) = 1 :=
    congrArg Subtype.val (e.injective (h1.trans (map_one e).symm))
  rw [EmbeddingLike.map_eq_one_iff] at h2
  rw [h2, orderOf_one] at ho
  norm_num at ho

/-- **The marks of `G/T`.** -/
theorem mark_orbit_tetrahedral (t : WeylSubgroup) :
    mark t.space (orbit WeylSubgroup.tetrahedral.space) = marksTetrahedral t := by
  rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩
  · exact mark_orbit_eq_zero_of_order (by decide)
  · exact mark_orbit_eq_zero_of_order (by decide)
  · exact mark_orbit_eq_zero_of_order (by decide)
  · exact mark_orbit_eq_zero_of_order (by decide)
  · exact mark_orbit_eq_zero_of_order (by decide)
  · exact mark_orbit_space_self .tetrahedral
  · change _ = if _ then _ else _
    split_ifs with h
    · subst h
      obtain ⟨e⟩ := nonempty_tetrahedral_mulEquiv
      exact mark_orbit_eq_of_card two_ne_zero (card_fixed_of_card_involutionPair e (by norm_num)
        natCard_alternatingGroup_four card_involutionPair_alternatingGroup_four rfl)
    · by_cases h3 : n = 3
      · subst h3
        exact mark_orbit_eq_zero not_conj_dihedral_three_le
      · refine mark_dihedral_orbit_eq_zero (H := WeylSubgroup.tetrahedral.space)
          hasPoleType_tetrahedral hn fun i hi => ?_
        fin_cases i
        · exact h (eq_of_dvd_prime hn Nat.prime_two hi)
        · exact h3 (eq_of_dvd_prime hn Nat.prime_three hi)
        · exact h3 (eq_of_dvd_prime hn Nat.prime_three hi)

/-! ### The octahedral group -/

/-- The marks of `G/O` for the octahedral group `O`: they are `1` at `O` and `T`, `4` at `D₂`, `2`
at `D₃` and `D₄`, and `0` at the other groups. -/
def marksOctahedral : WeylSubgroup → ℤ
  | .octahedral => 1
  | .tetrahedral => 1
  | .dihedral n _ => if n = 2 then 4 else if n = 3 ∨ n = 4 then 2 else 0
  | _ => 0

/-- **The marks of `G/O`.** -/
theorem mark_orbit_octahedral (t : WeylSubgroup) :
    mark t.space (orbit WeylSubgroup.octahedral.space) = marksOctahedral t := by
  obtain ⟨e⟩ := nonempty_octahedral_mulEquiv
  have h2' := card_fixed_of_card_involutionPair (m := 4) e (by norm_num) natCard_perm_four
    card_involutionPair_perm_four rfl
  have h2 : mark (WeylSubgroup.dihedral 2 le_rfl).space (orbit WeylSubgroup.octahedral.space) = 4 :=
    mark_orbit_eq_of_card (by norm_num) h2'
  have h4 : mark (WeylSubgroup.dihedral 4 (by norm_num)).space
      (orbit WeylSubgroup.octahedral.space) = 2 :=
    mark_orbit_eq_of_card two_ne_zero
      (hasPoleType_octahedral.card_fixedCosets_dihedral 2 (by decide) (by decide))
  rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩
  · exact mark_orbit_eq_zero_of_order (by decide)
  · exact mark_orbit_eq_zero_of_order (by decide)
  · exact mark_orbit_eq_zero_of_order (by decide)
  · exact mark_orbit_eq_zero_of_order (by decide)
  · exact mark_orbit_space_self .octahedral
  · -- the mark is congruent to `1` modulo `6`, and it is at most `4`
    obtain ⟨h5, h6⟩ := mark_congruences (orbit WeylSubgroup.octahedral.space)
    have h7 : mark WeylSubgroup.octahedral.space (orbit WeylSubgroup.octahedral.space) = 1 :=
      mark_orbit_space_self .octahedral
    have h8 := mark_tetrahedral_orbit_bound (H := WeylSubgroup.octahedral.space) four_ne_zero h2'
    rw [h2, h4, Int.modEq_zero_iff_dvd] at h6
    rw [h7, modEq_two_iff] at h5
    change _ = (1 : ℤ)
    push_cast at h8
    lia
  · change _ = if _ then _ else if _ then _ else _
    split_ifs with h h'
    · subst h
      exact h2
    · rcases h' with rfl | rfl
      · exact mark_orbit_eq_of_card two_ne_zero
          (hasPoleType_octahedral.card_fixedCosets_dihedral 1 (by decide) (by decide))
      · exact h4
    · refine mark_dihedral_orbit_eq_zero (H := WeylSubgroup.octahedral.space)
        hasPoleType_octahedral hn fun i hi => ?_
      fin_cases i
      · exact h (eq_of_dvd_prime hn Nat.prime_two hi)
      · exact h' (Or.inl (eq_of_dvd_prime hn Nat.prime_three hi))
      · have h9 : n ∣ 4 := hi
        have h10 := Nat.le_of_dvd (by norm_num) h9
        interval_cases n <;> lia

/-! ### The groups `D₃`, `D₄` and `D₅` -/

/-- The marks of `G/D_m` for `m = 3, 4, 5`: they are `2` at `D_m`, `6` at `D₂` for `m = 4`, and `0`
at the other groups. -/
def marksDihedral (m : ℕ) : WeylSubgroup → ℤ
  | .dihedral n _ => if n = m then 2 else if n = 2 ∧ m = 4 then 6 else 0
  | _ => 0

/-- **The marks of `G/D_m`** for `m = 3, 4, 5`. -/
theorem mark_orbit_dihedral {m : ℕ} (hm : 2 ≤ m) (h : m = 3 ∨ m = 4 ∨ m = 5) (t : WeylSubgroup) :
    mark t.space (orbit (WeylSubgroup.dihedral m hm).space) = marksDihedral m t := by
  have hinf : ¬ 0 ∣ 2 * m := by lia
  have hsq := squaresCommute_dihedralRotations m
  rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩
  · exact mark_orbit_eq_zero_of_order hinf
  · exact mark_orbit_eq_zero_of_order hinf
  · exact mark_orbit_eq_zero_of_order hinf
  · exact mark_orbit_eq_zero_of_squaresCommute hsq not_squaresCommute_icosahedral
  · exact mark_orbit_eq_zero_of_squaresCommute hsq not_squaresCommute_octahedral
  · exact mark_orbit_eq_zero_of_squaresCommute hsq not_squaresCommute_tetrahedral
  · change _ = if _ then _ else if _ then _ else _
    split_ifs with h1 h2
    · subst h1
      refine (mark_orbit_space_self (.dihedral n hn)).trans ?_
      rw [weylOrder, ite_eq_right (by lia)]
      rfl
    · obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨e⟩ := nonempty_dihedralRotations_mulEquiv (n := 4) (by norm_num)
      exact mark_orbit_eq_of_card (m := 6) (by norm_num)
        (card_fixed_of_card_involutionPair e (l := 8) (by norm_num) DihedralGroup.nat_card
          card_involutionPair_dihedralGroup_four rfl)
    · refine mark_orbit_eq_zero_of_order fun h3 => ?_
      have h4 : n ∣ m := Nat.dvd_of_mul_dvd_mul_left two_pos h3
      have h5 := Nat.le_of_dvd (by lia) h4
      rcases h with rfl | rfl | rfl <;> interval_cases n <;> lia

/-! ### The group `O(2)` -/

/-- The marks of `G/O(2)`: they are `1` at `SO(2)`, `O(2)` and `D_n` for `n ≥ 3`, `3` at `D₂`, and
`0` at the other groups. -/
def marksCircleNormalizer : WeylSubgroup → ℤ
  | .circle => 1
  | .circleNormalizer => 1
  | .dihedral n _ => if n = 2 then 3 else 1
  | _ => 0

/-- If a subgroup of `O(2)` contains a rotation about the last coordinate axis whose square is not
the identity, then it has exactly one fixed point on `G/O(2)`. -/
lemma card_fixed_axisSymmetries {K : Subgroup SO3} (hK : K ≤ axisSymmetries) {A : SO3}
    (hA : A ∈ K) (hA' : A ∈ axisRotations) (h : A * A ≠ 1) :
    Nat.card (fixedSubMulAction K (SO3 ⧸ axisSymmetries)) = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨((1 : SO3) : SO3 ⧸ axisSymmetries), (mem_fixedSubMulAction_mk_iff 1).mpr fun k hk => by
    rw [inv_one, one_mul, mul_one]
    exact hK hk⟩, fun ⟨q, hq⟩ => Subtype.ext ?_⟩
  induction q using QuotientGroup.induction_on with | H g => ?_
  have h1 := (mem_fixedSubMulAction_mk_iff g).mp hq A hA
  have h2 : g⁻¹ * A * g ∈ axisRotations := mem_axisRotations_of_sq_ne_one h1 fun h2 => h (by
    have h3 : A * A = g * (g⁻¹ * A * g * (g⁻¹ * A * g)) * g⁻¹ := by group
    rw [h3, h2, mul_one, mul_inv_cancel])
  refine QuotientGroup.eq.mpr ?_
  rw [mul_one]
  refine mem_axisSymmetries_of_conj hA' (fun h3 => h (by rw [h3, one_mul])) ?_
  rwa [inv_inv]

/-- The rotation which moves the last coordinate axis to the last, the first and the second axis. -/
private lemma cyclicPermutation_pow_mulVec (i : Fin 3) :
    (cyclicPermutation ^ (i : ℕ)).1 *ᵥ e₃ = ![e₃, ![1, 0, 0], ![0, 1, 0]] i := by
  fin_cases i
  · exact one_mulVec _
  · change (cyclicPermutation ^ 1).1 *ᵥ e₃ = _
    rw [pow_one, cyclicPermutation_mulVec]
    rfl
  · change (cyclicPermutation ^ 2).1 *ᵥ e₃ = _
    rw [pow_two, mul_mulVec, cyclicPermutation_mulVec, cyclicPermutation_mulVec]
    rfl

/-- A unit vector which is fixed up to the sign by the generators of `D₂` lies on a coordinate
axis. -/
private lemma eq_axis_of_fixed {v : Fin 3 → ℝ}
    (h1 : (rotation π).1 *ᵥ v = v ∨ (rotation π).1 *ᵥ v = -v)
    (h2 : flip.1 *ᵥ v = v ∨ flip.1 *ᵥ v = -v) (hv : v ⬝ᵥ v = 1) :
    ∃ i : Fin 3, v = ![e₃, ![1, 0, 0], ![0, 1, 0]] i ∨ v = -![e₃, ![1, 0, 0], ![0, 1, 0]] i := by
  have ext3 {u w : Fin 3 → ℝ} (h0 : u 0 = w 0) (h1 : u 1 = w 1) (h2 : u 2 = w 2) : u = w := by
    ext i
    fin_cases i
    exacts [h0, h1, h2]
  have h3 : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
    rw [← hv, dotProduct, Fin.sum_univ_three]
  have h4 : (v 0 = 0 ∧ v 1 = 0) ∨ v 2 = 0 := by
    rw [rotation_pi_mulVec] at h1
    refine h1.imp (fun h => ⟨neg_eq_self.mp (congrFun h 0), neg_eq_self.mp (congrFun h 1)⟩)
      fun h => self_eq_neg.mp (congrFun h 2)
  have h5 : v 0 = 0 ∨ v 1 = 0 := by
    rw [flip_mulVec] at h2
    exact (h2.imp (fun h => neg_eq_self.mp (congrFun h 1))
      fun h => self_eq_neg.mp (congrFun h 0)).symm
  rcases h4 with ⟨h0, h1⟩ | h2'
  · rw [h0, h1, mul_zero, zero_add, zero_add] at h3
    refine ⟨0, (mul_self_eq_one_iff.mp h3).imp (fun h => ext3 h0 h1 h) fun h =>
      ext3 (h0.trans neg_zero.symm) (h1.trans neg_zero.symm) h⟩
  · rcases h5 with h0 | h1'
    · rw [h0, h2', mul_zero, zero_add, add_zero] at h3
      refine ⟨2, (mul_self_eq_one_iff.mp h3).imp (fun h => ext3 h0 h h2') fun h =>
        ext3 (h0.trans neg_zero.symm) h (h2'.trans neg_zero.symm)⟩
    · rw [h1', h2', mul_zero, add_zero, add_zero] at h3
      refine ⟨1, (mul_self_eq_one_iff.mp h3).imp (fun h => ext3 h h1' h2') fun h =>
        ext3 h (h1'.trans neg_zero.symm) (h2'.trans neg_zero.symm)⟩

/-- `D₂` has three fixed points on `G/O(2)`, the coordinate axes. -/
lemma card_fixed_dihedral_two_axisSymmetries :
    Nat.card (fixedSubMulAction (dihedralRotations 2) (SO3 ⧸ axisSymmetries)) = 3 := by
  have hc : cyclicPermutation ∈ Subgroup.normalizer (dihedralRotations 2 : Set SO3) := by
    rw [normalizer_dihedralRotations_two]
    exact cyclicPermutation_mem_octahedral
  have hle := dihedralRotations_le_axisSymmetries 2
  let f : Fin 3 → fixedSubMulAction (dihedralRotations 2) (SO3 ⧸ axisSymmetries) := fun i =>
    ⟨((cyclicPermutation ^ (i : ℕ) : SO3) : SO3 ⧸ axisSymmetries),
      (mem_fixedSubMulAction_mk_iff _).mpr fun k hk => hle (by
        have h1 := (Subgroup.normalizer _).inv_mem (pow_mem hc (i : ℕ))
        have h2 := (Subgroup.mem_normalizer_iff.mp h1 k).mp hk
        rwa [inv_inv] at h2)⟩
  have hO {g h : SO3} : (g : SO3 ⧸ axisSymmetries) = h ↔
      h.1 *ᵥ e₃ = g.1 *ᵥ e₃ ∨ h.1 *ᵥ e₃ = -(g.1 *ᵥ e₃) := by
    rw [QuotientGroup.eq, mem_axisSymmetries, mul_mulVec, inv_mulVec_eq_iff, inv_mulVec_eq_iff,
      mulVec_neg]
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have h1 := hO.mp (congrArg Subtype.val hij)
      rw [cyclicPermutation_pow_mulVec, cyclicPermutation_pow_mulVec] at h1
      have h2 := h1.imp (fun h => And.intro (congrFun h 0) (congrFun h 1))
        fun h => And.intro (congrFun h 0) (congrFun h 1)
      fin_cases i <;> fin_cases j <;> first | rfl | simp [e₃] at h2
    · rintro ⟨q, hq⟩
      induction q using QuotientGroup.induction_on with | H g => ?_
      have h1 := (mem_fixedSubMulAction_mk_iff g).mp hq
      have key {A : SO3} (hA : A ∈ dihedralRotations 2) :
          A.1 *ᵥ (g.1 *ᵥ e₃) = g.1 *ᵥ e₃ ∨ A.1 *ᵥ (g.1 *ᵥ e₃) = -(g.1 *ᵥ e₃) := by
        have h2 := mem_axisSymmetries.mp (h1 A hA)
        rw [mul_mulVec, mul_mulVec, inv_mulVec_eq_iff, inv_mulVec_eq_iff, mulVec_neg] at h2
        exact h2
      have h3 := key rotation_pi_mem_dihedralRotations_two
      have h4 := key (flip_mem_dihedralRotations 2)
      have hv : (g.1 *ᵥ e₃) ⬝ᵥ (g.1 *ᵥ e₃) = 1 := by
        rw [dotProduct_mulVec_mulVec, e₃_dotProduct_self]
      obtain ⟨i, hi⟩ := eq_axis_of_fixed h3 h4 hv
      refine ⟨i, Subtype.ext (hO.mpr ?_)⟩
      rwa [cyclicPermutation_pow_mulVec]
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (Nat.card_fin 3)

/-- **The marks of `G/O(2)`.** -/
theorem mark_orbit_circleNormalizer (t : WeylSubgroup) :
    mark t.space (orbit WeylSubgroup.circleNormalizer.space) = marksCircleNormalizer t := by
  have hA (n : ℕ) : rotation (2 * π / n) ∈ axisRotations := mem_axisRotations_iff.mpr ⟨_, rfl⟩
  have hsq := squaresCommute_axisSymmetries
  rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩
  · exact mark_orbit_eq_zero_of_squaresCommute hsq not_squaresCommute_top
  · exact mark_orbit_eq_of_card one_ne_zero
      (card_fixed_axisSymmetries axisRotations_le_axisSymmetries (hA 3) (hA 3)
        (rotation_mul_self_ne_one le_rfl))
  · exact mark_orbit_space_self .circleNormalizer
  · exact mark_orbit_eq_zero_of_squaresCommute hsq not_squaresCommute_icosahedral
  · exact mark_orbit_eq_zero_of_squaresCommute hsq not_squaresCommute_octahedral
  · exact mark_orbit_eq_zero_of_squaresCommute hsq not_squaresCommute_tetrahedral
  · change _ = if _ then _ else _
    split_ifs with h
    · subst h
      exact mark_orbit_eq_of_card three_ne_zero card_fixed_dihedral_two_axisSymmetries
    · exact mark_orbit_eq_of_card one_ne_zero (card_fixed_axisSymmetries
        (dihedralRotations_le_axisSymmetries n)
        (cyclicRotations_le_dihedralRotations n (Subgroup.mem_zpowers _)) (hA n)
        (rotation_mul_self_ne_one (by lia)))

end TopComb.RotationGroup
