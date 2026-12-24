module

public import TopComb.BurnsideRing.TornehaveUnits.CentralPlane
public import TopComb.BurnsideRing.TornehaveUnits.NormalPlaneUnits
public import TopComb.GroupTheory.AdamsBasis
public import TopComb.GroupTheory.DihedralTest
public import TopComb.GroupTheory.NormalPlaneExceptional

/-!
# The units of the Burnside ring of a finite 2-group (Tornehave)

For a finite 2-group `G` the homomorphism `ν : R(G; ℝ) → A(G)ˣ`, `[V] ↦ e(V) = 1 - [S(V)]`, is
surjective (`BurnsideRing.unitHom_surjective_of_isPGroup`). The theorem is due to J. Tornehave; see
T. tom Dieck, *Transformation Groups*, IV (2.11), p. 243, where it is stated without proof.
Equivalently, for each unit `x` of `A(G)` there is a real representation `V` with
`φ_H(x) = (-1)^(dim V^H)` for all subgroups `H`
(`TornehaveUnits.isRealized_of_hasSignMarks`).

The proof is an induction on `|G|`. Groups with a normal subgroup `ℤ/2 × ℤ/2` are considered in
`CentralPlane` and `NormalPlaneUnits`. This file contains the case without such a subgroup
(`TornehaveUnits.isRealized_of_no_plane`) and the theorem.

In that case let `z` be a central involution and `x` a unit with `φ_H(x) = 1` for all `H ∋ z`. There
is a cyclic subgroup `A ∋ z` which is `G` or has index 2. The other subgroups `H ≠ 1` are generated
by an involution `c ∉ A`. Let `r` be the number of such `c` with `φ_{⟨c⟩}(x) = -1`. The congruence
`∑_g φ_{⟨g⟩}(x) ≡ 0 mod |G|` reads `φ_1(x) - 1 ≡ 2r mod |G|`. It follows that `r = 0`, or that
`r = |A|` and `φ_1(x) = 1`. If `r = 0`, then `x = 1`, or `|G| = 2`. If `r = |A|`, then all elements
outside `A` are involutions, `G` is a dihedral group, and `x = e(V)` for an irreducible real
representation `V` of dimension 2 on which `z` is not the identity.
-/

@[expose] public section

noncomputable section

open Module TauCeti CategoryTheory Subgroup TopComb.BorelSmith TopComb.NormalPlane

universe u

namespace TopComb.TornehaveUnits

open BurnsideRing

variable {G : Type u} [Group G] [Finite G]

/-- For an element `z ≠ 1` of a finite group there is an irreducible real representation on which
`z` is not the identity. -/
theorem exists_simple_notMem_ker {z : G} (hz : z ≠ 1) :
    ∃ V : FDRep ℝ G, Simple V ∧ z ∉ V.ρ.ker := by
  have := Fintype.ofFinite G
  by_contra! h
  -- all characters have the same value at `z` and at `1`
  have h1 (V : FDRep ℝ G) : repRingCharacter ℝ G (SplitK0.of V) z =
      repRingCharacter ℝ G (SplitK0.of V) 1 := by
    refine Adams.simple_induction (fun y => repRingCharacter ℝ G y z = repRingCharacter ℝ G y 1)
      (by simp) (fun i => ?_) (fun y₁ y₂ h₁ h₂ => ?_) V
    · obtain ⟨V, hV, hi⟩ := Adams.exists_simple i
      have hk : V.ρ z = V.ρ 1 := (MonoidHom.mem_ker.1 (h V hV)).trans (map_one _).symm
      rw [hi, repRingCharacter_of]
      exact congrArg (LinearMap.trace ℝ V) hk
    · rw [map_add, Pi.add_apply, Pi.add_apply, h₁, h₂]
  -- the regular representation
  have h2 : repRingCharacter ℝ G (permutationClass ℝ G) z =
      repRingCharacter ℝ G (permutationClass ℝ G) 1 := by
    obtain ⟨V, W, hVW⟩ := SplitK0.exists_eq_sub (permutationClass ℝ G : repRing ℝ G)
    rw [hVW, map_sub, Pi.sub_apply, Pi.sub_apply, h1, h1]
  rw [character_permutationClass, character_permutationClass, Nat.cast_inj] at h2
  have h3 : Nonempty (MulAction.fixedPointsSet (zpowers (1 : G)) G) :=
    ⟨1, MulAction.mem_fixedPointsSet_iff.2 fun g hg => by
      rw [zpowers_one_eq_bot, mem_bot] at hg
      rw [hg, one_smul]⟩
  have h4 : 0 < Nat.card (MulAction.fixedPointsSet (zpowers z) G) := by
    rw [h2]
    exact Nat.card_pos
  obtain ⟨⟨g, hg⟩⟩ := (Nat.card_pos_iff.1 h4).1
  exact hz (mul_eq_right.1 (MulAction.mem_fixedPointsSet_iff.1 hg z (mem_zpowers z)))

/-- A unit `x` of the Burnside ring of a group of order 2 with `φ_1(x) = -1` and `φ_G(x) = 1` comes
from a representation. -/
theorem isRealized_of_card_two (hG : Nat.card G = 2) {x : BurnsideRing G} (h1 : mark ⊥ x = -1)
    (h2 : ∀ H : Subgroup G, H ≠ ⊥ → mark H x = 1) : IsRealized x := by
  have hi : (⊥ : Subgroup G).index = 2 := by rw [index_bot, hG]
  obtain ⟨W, hW⟩ := isRealized_neg_one (G := (⊥ : Subgroup G))
  simp only [map_neg, map_one] at hW
  obtain ⟨s, hs⟩ : ∃ s, s ∉ (⊥ : Subgroup G) := by
    by_contra! h
    rw [(eq_top_iff' _).2 h, index_top] at hi
    exact absurd hi (by decide)
  refine .of_neg ⟨indFDRep W, fun K => ?_⟩
  by_cases hK : K ≤ ⊥
  · rw [finrank_repFixedSpace_ind_of_le hi hs W hK, pow_add, ← hW, ← hW, le_bot_iff.1 hK, map_neg,
      h1]
    norm_num
  · rw [finrank_repFixedSpace_ind_of_not_le hi W hK, ← hW, map_neg, h2 K fun h => hK h.le]

/-- **Dihedral groups.** Let `x` be an element of the Burnside ring of a dihedral 2-group with
`φ_1(x) = 1`, `φ_H(x) = 1` for all `H` which contain the central involution `z`, and
`φ_{⟨c⟩}(x) = -1` for all reflections `c`. Then `x = e(V)` for each irreducible real representation
`V` on which `z` is not the identity. -/
theorem isRealized_of_frame (hG : IsPGroup 2 G) {a s z : G} (D : Dihedral.Frame a s z)
    {x : BurnsideRing G} (h1 : mark ⊥ x = 1) (hz : ∀ H : Subgroup G, z ∈ H → mark H x = 1)
    (hc : ∀ c ∉ zpowers a, mark (zpowers c) x = -1) : IsRealized x := by
  have := Fintype.ofFinite G
  have hz1 : z ≠ 1 := by
    rintro rfl
    have h := D.order
    rw [orderOf_one] at h
    exact absurd h (by decide)
  obtain ⟨V, hV, hzV⟩ := exists_simple_notMem_ker hz1
  have ht (H : Subgroup G) : table V H = finrank ℝ (repFixedSpace V.ρ H) := dim_of V H
  refine ⟨V, fun H => ?_⟩
  by_cases hzH : z ∈ H
  · have h := Dihedral.table_zero_of_central D V hzV hzH
    rw [ht, Nat.cast_eq_zero] at h
    rw [h, pow_zero, hz H hzH]
  by_cases hH : H = ⊥
  · have h : repFixedSpace V.ρ (⊥ : Subgroup G) = ⊤ :=
      eq_top_iff.2 fun v _ => (mem_repFixedSpace _).2 fun g hg => by
        rw [mem_bot.1 hg, map_one, one_apply_eq_self]
    rw [hH, h, finrank_top, (Dihedral.reflection_table D hG V hzV D.ref).1, h1]
    norm_num
  · obtain ⟨g, hg, rfl⟩ := D.classify hG H hH hzH
    have h := (Dihedral.reflection_table D hG V hzV hg).2
    rw [ht, Nat.cast_eq_one] at h
    rw [h, pow_one, hc g hg]

/-- Let `A` be a cyclic subgroup of index 2 which contains the central involution `z`. If there is
an involution outside `A` and `G` has no normal subgroup `ℤ/2 × ℤ/2`, then `|A| ≠ 2`. -/
theorem card_ne_two_of_involution (hG : IsPGroup 2 G) (hn : ¬ HasNormalPlane 2 G) {z c : G}
    {A : Subgroup G} (hzZ : z ∈ center G) (ho : orderOf z = 2) (hzA : z ∈ A) (hA : A.index = 2)
    (hcA : c ∉ A) (hc : c * c = 1) : Nat.card A ≠ 2 := by
  intro h
  have h1 : zpowers z = A := eq_of_le_of_card_ge (zpowers_le.2 hzA) (by
    rw [h, Nat.card_zpowers, ho])
  refine hn (plane_of_conjugates hG hzZ ho (h1 ▸ hcA) (by rw [sq, hc]) fun g => ?_)
  rw [h1]
  simp only [mul_mem_iff_of_index_two hA, inv_mem_iff]
  tauto

/-- **Groups without normal subgroup `ℤ/2 × ℤ/2`.** Let `G` be a finite 2-group which has no normal
subgroup isomorphic to `ℤ/2 × ℤ/2`. If the units of `A(G/N)` for the normal subgroups `N ≠ 1` come
from real representations, then so do the units of `A(G)`. -/
theorem isRealized_of_no_plane (hG : IsPGroup 2 G) (hn : ¬ HasNormalPlane 2 G)
    (hN : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → ∀ y : BurnsideRing (G ⧸ N), HasSignMarks y →
      IsRealized y) {x : BurnsideRing G} (hx : HasSignMarks x) : IsRealized x := by
  classical
  have := Fintype.ofFinite G
  rcases subsingleton_or_nontrivial G with hs | hs
  · -- the trivial group
    have h (H : Subgroup G) : mark H x = mark ⊥ x := by rw [Subsingleton.elim H ⊥]
    rcases hx ⊥ with h1 | h1
    · have h2 : x = 1 := ext_mark fun H => by rw [h, h1, map_one]
      exact h2 ▸ isRealized_one
    · have h2 : x = -1 := ext_mark fun H => by rw [h, h1, map_neg, map_one]
      exact h2 ▸ isRealized_neg_one
  obtain ⟨z, hzZ, ho⟩ := central_element hG
  have hz1 : z ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at ho
    exact absurd ho (by decide)
  have hzz : z * z = 1 := by rw [← sq, ← ho, pow_orderOf_eq_one]
  have := normal_of_le_center (zpowers_le.2 hzZ)
  refine isRealized_of_mul_inflatePart (N := zpowers z)
    (hN _ (by rwa [Ne, zpowers_eq_bot])) hx fun x hx hz => ?_
  replace hz (H : Subgroup G) (h : z ∈ H) : mark H x = 1 := hz H (zpowers_le.2 h)
  -- the cyclic subgroup `A`
  obtain ⟨A, hAc, hzA, hA⟩ : ∃ A : Subgroup G, IsCyclic A ∧ z ∈ A ∧ (A = ⊤ ∨ A.index = 2) := by
    by_cases hc : IsCyclic G
    · exact ⟨⊤, inferInstance, mem_top z, .inl rfl⟩
    · obtain ⟨A, -, h1, h2, h3, -⟩ := cyclic_half hG hn hc hzZ ho
      exact ⟨A, h1, h2, .inr h3⟩
  have hprod (g h : G) (hg : g ∉ A) (hh : h ∉ A) : g * h ∈ A := by
    rcases hA with rfl | hA
    · exact mem_top _
    · exact (mul_mem_iff_of_index_two hA).2 (iff_of_false hg hh)
  have hAz (g : G) (hg : g ∈ A) (hg1 : g ≠ 1) : z ∈ zpowers g := by
    refine mem_zpowers_of_order_dvd hzA hg ?_
    rw [ho, ← Nat.card_zpowers]
    exact (hG.to_subgroup (zpowers g)).card_eq_or_dvd.resolve_left
      fun h => zpowers_ne_bot.2 hg1 (card_eq_one.1 h)
  -- the elements outside `A`
  have hout (c : G) (hc : c ∉ A) : c * c = 1 ∨ mark (zpowers c) x = 1 := by
    by_cases h : c * c = 1
    · exact .inl h
    · exact .inr (hz _ (zpowers_le.2 (mul_mem (mem_zpowers c) (mem_zpowers c))
        (hAz _ (hprod c c hc hc) h)))
  have hclass (H : Subgroup G) (hH : H ≠ ⊥) (hzH : z ∉ H) : ∃ c ∉ A, H = zpowers c := by
    have htriv (g : G) (hg : g ∈ H) (hgA : g ∈ A) : g = 1 := by
      by_contra h
      exact hzH (zpowers_le.2 hg (hAz g hgA h))
    obtain ⟨⟨c, hcH⟩, hc1⟩ := ne_bot_iff_exists_ne_one.1 hH
    have hcA : c ∉ A := fun h => hc1 (Subtype.ext (htriv c hcH h))
    refine ⟨c, hcA, le_antisymm (fun g hg => ?_) (zpowers_le.2 hcH)⟩
    by_cases hgA : g ∈ A
    · rw [htriv g hg hgA]
      exact one_mem _
    · rw [eq_inv_of_mul_eq_one_left (htriv _ (mul_mem hg hcH) (hprod g c hgA hcA))]
      exact inv_mem (mem_zpowers c)
  -- the congruence
  let S : Finset G := Finset.univ.filter fun c => c ∉ A ∧ mark (zpowers c) x = -1
  have hS (c : G) : c ∈ S ↔ c ∉ A ∧ mark (zpowers c) x = -1 := by simp [S]
  have hsum : ∑ g : G, mark (zpowers g) x = Fintype.card G - 1 + mark ⊥ x - 2 * S.card := by
    have h1 (g : G) : mark (zpowers g) x =
        1 + (if g = 1 then mark ⊥ x - 1 else 0) - (if g ∈ S then 2 else 0) := by
      by_cases hg1 : g = 1
      · have h2 : g ∉ S := fun h => ((hS g).1 h).1 (hg1 ▸ one_mem A)
        rw [ite_eq_left hg1, ite_eq_right h2, hg1, zpowers_one_eq_bot]
        ring
      · rw [ite_eq_right hg1]
        by_cases hgS : g ∈ S
        · rw [ite_eq_left hgS, ((hS g).1 hgS).2]
          norm_num
        · rw [ite_eq_right hgS]
          by_cases hgA : g ∈ A
          · rw [hz _ (hAz g hgA hg1)]
            norm_num
          · rw [(hx _).resolve_right fun h => hgS ((hS g).2 ⟨hgA, h⟩)]
            norm_num
    simp only [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' , Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      ite_eq_left (Finset.mem_univ _), nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hdvd : (Nat.card G : ℤ) ∣ mark ⊥ x - 1 - 2 * S.card := by
    have h := card_dvd_finsum_mark_zpowers x
    rw [finsum_eq_sum_of_fintype, hsum, ← Nat.card_eq_fintype_card] at h
    have h2 := dvd_sub h (dvd_refl (Nat.card G : ℤ))
    refine h2.trans (dvd_of_eq ?_)
    ring
  rcases S.eq_empty_or_nonempty with hSe | ⟨c, hcS⟩
  · -- no involution with the value `-1`
    have h1 (H : Subgroup G) (hH : H ≠ ⊥) : mark H x = 1 := by
      by_cases hzH : z ∈ H
      · exact hz H hzH
      · obtain ⟨c, hc, rfl⟩ := hclass H hH hzH
        refine (hx _).resolve_right fun h => ?_
        have h2 := (hS c).2 ⟨hc, h⟩
        rw [hSe] at h2
        exact absurd h2 (Finset.notMem_empty c)
    rcases hx ⊥ with h2 | h2
    · have h3 : x = 1 := ext_mark fun H => by
        by_cases hH : H = ⊥
        · rw [hH, h2, map_one]
        · rw [h1 H hH, map_one]
      exact h3 ▸ isRealized_one
    · refine isRealized_of_card_two ?_ h2 h1
      rw [h2, hSe, Finset.card_empty] at hdvd
      have h3 : Nat.card G ∣ 2 := by
        have h4 : (Nat.card G : ℤ) ∣ ((2 : ℕ) : ℤ) := by
          refine (dvd_neg.1 (hdvd.trans (dvd_of_eq ?_)))
          norm_num
        exact Int.natCast_dvd_natCast.1 h4
      exact ((Nat.dvd_prime Nat.prime_two).1 h3).resolve_left Finite.one_lt_card.ne'
  · -- there is an involution with the value `-1`
    have hi : A.index = 2 := hA.resolve_left fun h => ((hS c).1 hcS).1 (h ▸ mem_top c)
    have hinv (c : G) (hc : c ∈ S) : c * c = 1 := (hout c ((hS c).1 hc).1).resolve_right
      fun h => by
        rw [((hS c).1 hc).2] at h
        exact absurd h (by decide)
    have hA2 := card_ne_two_of_involution hG hn hzZ ho hzA hi ((hS c).1 hcS).1 (hinv c hcS)
    have hcardG : Nat.card G = 2 * Nat.card A := by rw [← A.index_mul_card, hi]
    have hA2' : 2 < Nat.card A := by
      have h1 := Nat.le_of_dvd Nat.card_pos (ho ▸ Subgroup.orderOf_dvd_natCard A hzA)
      omega
    let T : Finset G := Finset.univ.filter fun c => c ∉ A
    have hT (c : G) : c ∈ T ↔ c ∉ A := by simp [T]
    have hTcard : T.card = Nat.card A :=
      TauCeti.card_filter_notMem_eq_card_of_index_two hi
    have hST : S ⊆ T := fun c hc => (hT c).2 ((hS c).1 hc).1
    have hSpos : 0 < S.card := Finset.card_pos.2 ⟨c, hcS⟩
    rcases hx ⊥ with h2 | h2
    · -- the dihedral case
      have h3 : Nat.card A ∣ S.card := by
        rw [h2, hcardG] at hdvd
        have h4 : ((2 * Nat.card A : ℕ) : ℤ) ∣ ((2 * S.card : ℕ) : ℤ) := by
          refine (dvd_neg.1 (hdvd.trans (dvd_of_eq ?_)))
          push_cast
          ring
        exact Nat.dvd_of_mul_dvd_mul_left two_pos (Int.natCast_dvd_natCast.1 h4)
      have hST' : S = T :=
        Finset.eq_of_subset_of_card_le hST (hTcard ▸ Nat.le_of_dvd hSpos h3)
      have hall (g : G) (hg : g ∉ A) : g ∈ S := hST' ▸ (hT g).2 hg
      obtain ⟨a, rfl⟩ := A.isCyclic_iff_exists_zpowers_eq.1 hAc
      refine isRealized_of_frame hG (a := a) (s := c) (z := z)
        ⟨fun h => ?_, ((hS c).1 hcS).1, hzZ, ho, fun g hg => ⟨?_, ?_⟩, hprod⟩ h2 hz
        fun g hg => ((hS g).1 (hall g hg)).2
      · have h4 := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one h)
        rw [Nat.card_zpowers] at hA2'
        omega
      · rw [sq, hinv g (hall g hg)]
      · have h4 : g * a ∉ zpowers a := fun h =>
          hg ((mul_mem_cancel_right (mem_zpowers a)).1 h)
        have h5 := eq_inv_of_mul_eq_one_left (hinv _ (hall _ h4))
        rw [mul_inv_rev, ← eq_inv_of_mul_eq_one_left (hinv g (hall g hg))] at h5
        exact h5
    · -- the elements `c` and `cz` have different values
      exfalso
      have h3 (g : G) (hg : g ∈ S) : g * z ∈ T \ S := by
        have hgA := ((hS g).1 hg).1
        refine Finset.mem_sdiff.2
          ⟨(hT _).2 fun h => hgA ((mul_mem_cancel_right hzA).1 h), fun h => ?_⟩
        have h4 := mark_eq_mul_of_involutions hx ⊥ (hinv g hg) hzz (mem_center_iff.1 hzZ g)
          (by rw [normalizer_eq_top]; exact mem_top g) (center_le_normalizer _ hzZ)
        rw [bot_sup_eq, bot_sup_eq, bot_sup_eq, h2, ((hS g).1 hg).2, ((hS _).1 h).2,
          hz _ (mem_zpowers z)] at h4
        exact absurd h4 (by decide)
      have h4 : S.card ≤ (T \ S).card :=
        Finset.card_le_card_of_injOn (· * z) h3 fun g _ h _ hgh => mul_right_cancel hgh
      rw [Finset.card_sdiff_of_subset hST, hTcard] at h4
      have h5 : Nat.card A ∣ S.card + 1 := by
        rw [h2, hcardG] at hdvd
        have h6 : ((2 * Nat.card A : ℕ) : ℤ) ∣ ((2 * (S.card + 1) : ℕ) : ℤ) := by
          refine (dvd_neg.1 (hdvd.trans (dvd_of_eq ?_)))
          push_cast
          ring
        exact Nat.dvd_of_mul_dvd_mul_left two_pos (Int.natCast_dvd_natCast.1 h6)
      have h7 := Nat.le_of_dvd (Nat.succ_pos _) h5
      omega

/-- **The theorem of Tornehave** in terms of marks. Let `G` be a finite 2-group. For each element
`x` of the Burnside ring with the marks `1` and `-1` there is a finite-dimensional real
representation `V` of `G` with `φ_H(x) = (-1)^(dim V^H)` for all subgroups `H`. -/
theorem isRealized_of_hasSignMarks {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {x : BurnsideRing G} (hx : HasSignMarks x) : IsRealized x := by
  induction hc : Nat.card G using Nat.strong_induction_on generalizing G with | _ n ih => ?_
  subst hc
  have hN (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) (y : BurnsideRing (G ⧸ N))
      (hy : HasSignMarks y) : IsRealized y := by
    refine ih _ ?_ (hG.to_quotient N) hy rfl
    rw [card_eq_card_quotient_mul_card_subgroup N]
    exact lt_mul_of_one_lt_right Nat.card_pos ((one_lt_card_iff_ne_bot _).2 hN)
  have hC (C : Subgroup G) (hC : C ≠ ⊤) (y : BurnsideRing C) (hy : HasSignMarks y) :
      IsRealized y :=
    ih _ (lt_of_le_of_ne (card_le_card_group _) fun h => hC (eq_top_of_card_eq _ h))
      (hG.to_subgroup C) hy rfl
  by_cases hn : HasNormalPlane 2 G
  · obtain ⟨E, _, ⟨e⟩⟩ := hn
    by_cases hE : E ≤ center G
    · exact isRealized_of_central_plane hE e hN hx
    · exact isRealized_of_normal_plane hG e hE hN hC hx
  · exact isRealized_of_no_plane hG hn hN hx

end TopComb.TornehaveUnits

namespace TopComb.BurnsideRing

open TornehaveUnits

/-- For a finite 2-group `G` every unit of `A(G)` is `e(V) = 1 - [S(V)]` for a finite-dimensional
real representation `V` of `G`. -/
theorem exists_eq_representationUnits_of_isPGroup {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (u : (BurnsideRing G)ˣ) :
    ∃ V : FDRep ℝ G, u = representationUnits V.ρ := by
  obtain ⟨V, hV⟩ := isRealized_iff_exists_eq.1
    (isRealized_of_hasSignMarks hG (isUnit_iff_hasSignMarks.1 u.isUnit))
  exact ⟨V, Units.ext hV⟩

/-- **The theorem of Tornehave** (T. tom Dieck, *Transformation Groups*, IV (2.11), p. 243). For a
finite 2-group `G` the homomorphism `ν : R(G; ℝ) → A(G)ˣ`, `[V] ↦ e(V)`, is surjective. -/
theorem unitHom_surjective_of_isPGroup {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G) :
    Function.Surjective (unitHom G) := fun u => by
  obtain ⟨V, hV⟩ := exists_eq_representationUnits_of_isPGroup hG u.toMul
  exact ⟨SplitK0.of V, by rw [unitHom_of, ← hV, ofMul_toMul]⟩

end TopComb.BurnsideRing
