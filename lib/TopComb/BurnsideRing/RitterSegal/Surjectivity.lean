module

public import TopComb.BurnsideRing.RitterSegal.CyclotomicBounds
public import TopComb.BurnsideRing.RitterSegal.InducedClasses
public import TopComb.BurnsideRing.RitterSegal.PermutationDifferences
public import TopComb.BurnsideRingLie.Characters.CyclicCharacters
public import TopComb.GroupTheory.AdamsBasis
public import TopComb.GroupTheory.NormalPlaneDegree
public import TauCeti.RepresentationTheory.CharacterTable.Determined

/-!
# Rational representations of `p`-groups (Ritter, Segal)

For a finite `p`-group `G` the homomorphism `χ_G : A(G) → R(G; ℚ)`, `[S] ↦ ℚ[S]`, is surjective:
every rational representation is an integral linear combination of permutation representations in
the representation ring (J. Ritter, *Ein Induktionssatz für rationale Charaktere von nilpotenten
Gruppen*, J. reine angew. Math. 254 (1972); G. Segal, *Permutation representations of finite
`p`-groups*, Quart. J. Math. Oxford 23 (1972); T. tom Dieck, *Transformation Groups*, IV (2.9)).
Here `R(G; ℚ)` is the Grothendieck ring of the finite-dimensional rational representations.

The proof is an induction on `|G|`, and it suffices to consider an irreducible representation `V`.

* If `V` is not faithful, it is inflated from a proper quotient.
* If `V` is faithful and `G` has a normal subgroup `ℤ/p × ℤ/p`, then `V` is induced from a proper
  subgroup.
* If `G` has no such normal subgroup, then `G` is cyclic, or `p = 2` and `G` is dihedral, quaternion
  or semidihedral. For cyclic groups see `BurnsideRing.linearization_rat_surjective`. In the other
  cases let `V` be faithful, and let `z` be the central involution, which acts as `-1` on `V`. If
  there is an involution `c ≠ z`, then `[V] = [ℚ[G/⟨c⟩]] - [ℚ[G/⟨c, z⟩]]`, and otherwise
  `[V] = [ℚ[G]] - [ℚ[G/⟨z⟩]]`. The bounds for `dim V` which are needed here are proved in
  `CyclotomicBounds`.

`RitterSegal.exists_equiv_permutation` states the theorem in terms of representations: for every
finite-dimensional rational representation `V` of `G` there are finite `G`-sets `S` and `T` with
`V ⊕ ℚ[S] ≅ ℚ[T]`.
-/

@[expose] public section

noncomputable section

open Subgroup TauCeti CategoryTheory Module TopComb.NormalPlane TopComb.BorelSmith

universe u

namespace TopComb.RitterSegal

variable {G : Type u} [Group G] [Finite G]

omit [Finite G] in
/-- In a cyclic group of order `2ᵐ⁺¹` with generator `a` the involution is `a ^ 2ᵐ`. -/
theorem pow_eq_of_orderOf_eq_two {a z : G} {m : ℕ} (ha : orderOf a = 2 ^ (m + 1))
    (hz : z ∈ zpowers a) (ho : orderOf z = 2) : a ^ 2 ^ m = z := by
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 hz
  have h1 : a ^ (i * 2) = 1 := by
    rw [zpow_mul]
    exact_mod_cast ho ▸ pow_orderOf_eq_one (a ^ i)
  have h2 : ((2 ^ m : ℕ) : ℤ) ∣ i := by
    have h3 := orderOf_dvd_iff_zpow_eq_one.2 h1
    rw [ha, pow_succ, Nat.cast_mul] at h3
    exact Int.dvd_of_mul_dvd_mul_right two_ne_zero h3
  obtain ⟨j, rfl⟩ := h2
  have hw : (a ^ 2 ^ m) ^ (2 : ℤ) = 1 := by
    have h3 : (a ^ 2 ^ m) ^ 2 = 1 := by rw [← pow_mul, ← pow_succ, ← ha, pow_orderOf_eq_one]
    exact_mod_cast h3
  rw [zpow_mul, zpow_natCast] at ho ⊢
  rcases Int.even_or_odd' j with ⟨l, rfl | rfl⟩
  · rw [zpow_mul, hw, one_zpow, orderOf_one] at ho
    exact absurd ho (by decide)
  · rw [zpow_add, zpow_mul, hw, one_zpow, one_mul, zpow_one]

variable {V : FDRep ℚ G} [Simple V]

/-- **The case of a second involution.** Let `G` be a noncyclic 2-group without normal subgroup
`ℤ/2 × ℤ/2`, `z` a central involution and `c ≠ z` another involution. If `V` is a faithful
irreducible rational representation, then `[V] = [ℚ[G/⟨c⟩]] - [ℚ[G/⟨c, z⟩]]`. -/
theorem of_eq_linearization_sub_involution (hG : IsPGroup 2 G) (hn : ¬ HasNormalPlane 2 G)
    (hnc : ¬ IsCyclic G) (hV : Function.Injective V.ρ) {z c : G} (hz : z ∈ center G)
    (ho : orderOf z = 2) (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1) (hcz : c ≠ z) :
    (SplitK0.of V : repRing ℚ G) = BurnsideRing.linearization ℚ G
      (BurnsideRing.classOf (G ⧸ zpowers c) -
        BurnsideRing.classOf (G ⧸ (zpowers c ⊔ zpowers z))) := by
  have := (FDRep.isIrreducible_of_simple V).nontrivial
  have := Fintype.ofFinite G
  have hzV : V.ρ z = -1 := central_involution_action V hV hz ho
  have hcC (x : G) (hx : x ∈ zpowers c) : x = 1 ∨ x = c := by
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 hx
    have hc2' : c ^ (2 : ℤ) = 1 := by exact_mod_cast hc2
    rcases Int.even_or_odd' i with ⟨l, rfl | rfl⟩
    · exact .inl (by rw [zpow_mul, hc2', one_zpow])
    · exact .inr (by rw [zpow_add, zpow_mul, hc2', one_zpow, one_mul, zpow_one])
  -- a nonzero vector which is fixed by `c`
  obtain ⟨w, hw⟩ : ∃ w : V, V.ρ c w + w ≠ 0 := by
    by_contra! h
    exact hcz (hV (LinearMap.ext fun w => by
      rw [hzV, eq_neg_of_add_eq_zero_left (h w)]
      rfl))
  have hcw : V.ρ c (V.ρ c w + w) = V.ρ c w + w := by
    rw [map_add, ← mul_apply_eq_comp, ← map_mul, ← sq, hc2, map_one, one_apply_eq_self, add_comm]
  -- the bound for the dimension
  obtain ⟨A, _, _, hzA, hi, -⟩ := cyclic_half hG hn hnc hz ho
  obtain ⟨a, rfl⟩ := A.isCyclic_iff_exists_zpowers_eq.1 inferInstance
  obtain ⟨m, hm⟩ := hG.exists_orderOf_eq_pow a
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [pow_zero, orderOf_eq_one_iff] at hm
    rw [hm, zpowers_one_eq_bot, mem_bot] at hzA
    rw [hzA, orderOf_one] at ho
    exact absurd ho (by decide)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hT : V.ρ a ^ 2 ^ m = -1 := by
    rw [← map_pow, pow_eq_of_orderOf_eq_two hm hzA ho, hzV]
  have hd := le_finrank_of_pow_eq_neg_one hT
  refine of_eq_linearization_sub V hz ho hzV (fun h => ?_) hw (fun x hx => ?_) ?_
  · rcases hcC z h with h | h
    · rw [h, orderOf_one] at ho
      exact absurd ho (by decide)
    · exact hcz h.symm
  · rcases hcC x hx with rfl | rfl
    · rw [map_one, one_apply_eq_self]
    · exact hcw
  · rw [Nat.card_zpowers, orderOf_eq_prime hc2 hc1, ← (zpowers a).index_mul_card, hi,
      Nat.card_zpowers, hm, pow_succ]
    omega

/-- **The quaternion case.** Let `G` be a group of order `4 n`, `n` a power of two, with elements
`a` and `x` such that `aⁿ = x² = z` is a central involution and `x a = a⁻¹ x`. If `V` is an
irreducible rational representation on which `z` acts as `-1`, then `[V] = [ℚ[G]] - [ℚ[G/⟨z⟩]]`. -/
theorem of_eq_linearization_sub_quaternion {z a x : G} {m : ℕ} (hz : z ∈ center G)
    (ho : orderOf z = 2) (hzV : V.ρ z = -1) (hG : Nat.card G = 4 * 2 ^ m) (ha : a ^ 2 ^ m = z)
    (hx : x * x = z) (hxa : x * a = a ^ (2 * 2 ^ m - 1) * x) :
    (SplitK0.of V : repRing ℚ G) = BurnsideRing.linearization ℚ G
      (BurnsideRing.classOf (G ⧸ (⊥ : Subgroup G)) -
        BurnsideRing.classOf (G ⧸ ((⊥ : Subgroup G) ⊔ zpowers z))) := by
  have := (FDRep.isIrreducible_of_simple V).nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hd := two_mul_le_finrank_of_pow_eq_neg_one (T := V.ρ a) (S := V.ρ x) (m := m)
    (by rw [← map_pow, ha, hzV]) (by rw [← map_mul, hx, hzV])
    (by rw [← map_mul, hxa, map_mul, map_pow])
  refine of_eq_linearization_sub V hz ho hzV (fun h => ?_) hv (fun x hx => ?_) ?_
  · rw [mem_bot.1 h, orderOf_one] at ho
    exact absurd ho (by decide)
  · rw [mem_bot.1 hx, map_one, one_apply_eq_self]
  · rw [hG, card_bot]
    omega

omit [Finite G] in
/-- A dihedral or semidihedral 2-group contains an involution `c` different from a given element
`z`. -/
theorem exists_involution_ne (h : (∃ k : ℕ, Nonempty (DihedralGroup (4 * 2 ^ k) ≃* G)) ∨
    IsSemidihedral G) (z : G) : ∃ c : G, c ^ 2 = 1 ∧ c ≠ 1 ∧ c ≠ z := by
  -- it suffices to find two involutions
  suffices h : ∃ c d : G, c ^ 2 = 1 ∧ c ≠ 1 ∧ d ^ 2 = 1 ∧ d ≠ 1 ∧ c ≠ d by
    obtain ⟨c, d, hc, hc1, hd, hd1, hcd⟩ := h
    by_cases hz : c = z
    · exact ⟨d, hd, hd1, fun h => hcd (hz.trans h.symm)⟩
    · exact ⟨c, hc, hc1, hz⟩
  rcases h with ⟨k, ⟨e⟩⟩ | ⟨k, a, x, -, ha, hx, hxx, -⟩
  · have : Fact (1 < 4 * 2 ^ k) := ⟨by have := Nat.one_le_two_pow (n := k); omega⟩
    refine ⟨e (.sr 0), e (.sr 1), ?_, ?_, ?_, ?_, ?_⟩
    · rw [← map_pow, sq, DihedralGroup.sr_mul_self, map_one]
    · rw [Ne, map_eq_one_iff e e.injective, DihedralGroup.one_def]
      exact fun h => by cases h
    · rw [← map_pow, sq, DihedralGroup.sr_mul_self, map_one]
    · rw [Ne, map_eq_one_iff e e.injective, DihedralGroup.one_def]
      exact fun h => by cases h
    · exact fun h => zero_ne_one (DihedralGroup.sr.inj (e.injective h))
  · refine ⟨x, a ^ (2 * 2 ^ (k + 1)), hxx, fun h => hx (h ▸ one_mem _), ?_, fun h => ?_, fun h =>
      hx (h ▸ npow_mem_zpowers a _)⟩
    · rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, ha]
      exact ⟨1, by ring⟩
    · have h1 := Nat.le_of_dvd (by positivity) (ha ▸ orderOf_dvd_of_pow_eq_one h)
      have := Nat.one_le_two_pow (n := k + 1)
      omega

/-- For a noncyclic 2-group without normal subgroup `ℤ/2 × ℤ/2` the classes of the faithful
irreducible rational representations are differences of permutation representations. -/
theorem mem_range_of_faithful (hG : IsPGroup 2 G) (hn : ¬ HasNormalPlane 2 G)
    (hnc : ¬ IsCyclic G) (hV : Function.Injective V.ρ) :
    (SplitK0.of V : repRing ℚ G) ∈ (BurnsideRing.linearization ℚ G).range := by
  have : Nontrivial G := (subsingleton_or_nontrivial G).resolve_left
    fun h => hnc (by have := h; exact isCyclic_of_subsingleton)
  have := Fintype.ofFinite G
  obtain ⟨z, hz, ho⟩ := central_element hG
  by_cases h : ∃ c : G, c ^ 2 = 1 ∧ c ≠ 1 ∧ c ≠ z
  · obtain ⟨c, hc2, hc1, hcz⟩ := h
    exact ⟨_, (of_eq_linearization_sub_involution hG hn hnc hV hz ho hc2 hc1 hcz).symm⟩
  obtain ⟨k, ⟨e⟩⟩ : ∃ k : ℕ, Nonempty (QuaternionGroup (2 * 2 ^ k) ≃* G) := by
    rcases (classification_two hG hn).resolve_left hnc with hd | hq | hs
    · exact absurd (exists_involution_ne (.inl hd) z) h
    · exact hq
    · exact absurd (exists_involution_ne (.inr hs) z) h
  rw [← pow_succ'] at e
  have hxz : e (.xa 0) * e (.xa 0) = z := by
    by_contra hne
    refine h ⟨_, ?_, fun h1 => ?_, hne⟩
    · rw [← sq, ← pow_mul, ← map_pow, QuaternionGroup.xa_pow_four, map_one]
    · rw [← sq, ← map_pow, map_eq_one_iff e e.injective] at h1
      have h2 := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one h1)
      rw [QuaternionGroup.orderOf_xa] at h2
      omega
  refine ⟨_, (of_eq_linearization_sub_quaternion (m := k + 1) (a := e (.a 1)) (x := e (.xa 0)) hz ho
    (central_involution_action V hV hz ho) ?_ ?_ hxz ?_).symm⟩
  · rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
  · rw [← hxz, ← map_pow, ← map_mul, ← sq, QuaternionGroup.xa_sq, QuaternionGroup.a_one_pow]
  · rw [← map_pow, ← map_mul, ← map_mul, QuaternionGroup.a_one_pow, QuaternionGroup.xa_mul_a,
      QuaternionGroup.a_mul_xa]
    refine congrArg (fun i => e (.xa i)) ?_
    rw [Nat.cast_sub (Nat.mul_pos two_pos (by positivity)), ZMod.natCast_self]
    simp

omit [Finite G] [Simple V] in
/-- A representation is inflated from the quotient by its kernel. -/
theorem of_eq_repRingRes_ker [Finite G] (V : FDRep ℚ G) :
    (SplitK0.of V : repRing ℚ G) = repRingRes ℚ (QuotientGroup.mk' V.ρ.ker)
      (SplitK0.of (FDRep.of (QuotientGroup.lift V.ρ.ker V.ρ le_rfl :
        Representation ℚ (G ⧸ V.ρ.ker) V))) := by
  refine repRingCharacter_injective (funext fun g => ?_)
  rw [repRingCharacter_repRingRes_apply, repRingCharacter_of, repRingCharacter_of,
    FDRep.character_of]
  rfl

end TopComb.RitterSegal

namespace TopComb.BurnsideRing

open RitterSegal

/-- **The theorem of Ritter and Segal** (tom Dieck, *Transformation Groups*, IV (2.9)). For a finite
`p`-group `G` the homomorphism `χ_G : A(G) → R(G; ℚ)`, `[S] ↦ ℚ[S]`, is surjective. -/
theorem linearization_rat_surjective_of_isPGroup {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [Finite G] (hG : IsPGroup p G) : Function.Surjective (linearization ℚ G) := by
  induction hN : Nat.card G using Nat.strong_induction_on generalizing G with | _ N ih => ?_
  subst hN
  have := Fintype.ofFinite G
  have hsimple (V : FDRep ℚ G) [Simple V] : SplitK0.of V ∈ (linearization ℚ G).range := by
    by_cases hV : Function.Injective V.ρ
    · by_cases hn : HasNormalPlane p G
      · obtain ⟨N, _, ⟨e⟩⟩ := hn
        obtain ⟨L, -, hl, -, ⟨i⟩, -⟩ := faithful_induced_plane V hV e
        have hy := repRingInd_mem_range ℚ (normalizer (L.val : Set G))
          (y := SplitK0.of (fixedRep V L.val))
          (ih _ (lt_of_le_of_ne (card_le_card_group _) fun h => hl (eq_top_of_card_eq _ h))
            (hG.to_subgroup _) rfl _)
        rwa [repRingInd_of, SplitK0.of_congr i] at hy
      · rcases classification hG hn with hc | ⟨rfl, h⟩
        · exact linearization_rat_surjective _
        · by_cases hc : IsCyclic G
          · exact linearization_rat_surjective _
          · exact mem_range_of_faithful hG hn hc hV
    · rw [of_eq_repRingRes_ker V]
      refine repRingRes_mem_range ℚ _ (ih _ ?_ (hG.to_quotient _) rfl _)
      have hker : V.ρ.ker ≠ ⊥ := fun h => hV ((MonoidHom.ker_eq_bot_iff V.ρ).1 h)
      rw [card_eq_card_quotient_mul_card_subgroup V.ρ.ker]
      exact lt_mul_of_one_lt_right Nat.card_pos ((one_lt_card_iff_ne_bot _).2 hker)
  have hall (V : FDRep ℚ G) : SplitK0.of V ∈ (linearization ℚ G).range :=
    Adams.simple_induction (· ∈ (linearization ℚ G).range) (zero_mem _)
      (fun i => by
        obtain ⟨V, hV, hi⟩ := Adams.exists_simple i
        exact hi ▸ hsimple V) (fun _ _ => add_mem) V
  intro y
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub y
  exact sub_mem (hall V) (hall W)

end TopComb.BurnsideRing

namespace TopComb

/-- **The theorem of Ritter and Segal for representations.** For a finite-dimensional rational
representation `V` of a finite `p`-group `G` there are finite `G`-sets `S` and `T` such that
`V ⊕ ℚ[S]` and `ℚ[T]` are isomorphic. -/
theorem RitterSegal.exists_equiv_permutation {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [Finite G] (hG : IsPGroup p G) {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρ : Representation ℚ G V) :
    ∃ (S T : Type u) (_ : MulAction G S) (_ : MulAction G T) (_ : Finite S) (_ : Finite T),
      Nonempty ((ρ.prod (Representation.ofMulAction ℚ G S)).Equiv
        (Representation.ofMulAction ℚ G T)) := by
  obtain ⟨x, hx⟩ := BurnsideRing.linearization_rat_surjective_of_isPGroup hG
    (SplitK0.of (FDRep.of ρ))
  rw [BurnsideRing.eq_classOf_sub_classOf x, map_sub, BurnsideRing.linearization_classOf,
    BurnsideRing.linearization_classOf, sub_eq_iff_eq_add] at hx
  let T := BurnsideRing.realization (G := G) fun o => (BurnsideRing.coeff x o).toNat
  let S := BurnsideRing.realization (G := G) fun o => (-BurnsideRing.coeff x o).toNat
  have fT : Module.Finite ℚ (MonoidAlgebra ℚ T) := .of_basis (MonoidAlgebra.basis T ℚ)
  have fS : Module.Finite ℚ (MonoidAlgebra ℚ S) := .of_basis (MonoidAlgebra.basis S ℚ)
  refine ⟨S, T, inferInstance, inferInstance, inferInstance, inferInstance,
    Representation.nonempty_equiv_of_character_eq _ _ (funext fun g => ?_)⟩
  have h := congrFun (congrArg (repRingCharacter ℚ G) hx) g
  rw [map_add, Pi.add_apply, repRingCharacter_of, FDRep.character_of,
    BurnsideRing.character_permutationClass, BurnsideRing.character_permutationClass,
    BurnsideRing.fixedPointsSet_zpowers, BurnsideRing.fixedPointsSet_zpowers] at h
  rw [Representation.char_prod, char_ofMulAction, char_ofMulAction]
  exact h.symm

end TopComb
