module

public import TopComb.SupersolvableGroups.Basic
public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Finite groups in which covering subgroups have prime index

Let `G` be a finite group such that `H` has prime index in `K` for all subgroups `H < K` of `G`
without a subgroup strictly between them. Then `G` is supersolvable.

## Main results

* `TopComb.covBy_map_subtype`, `TopComb.covBy_comap`: covering relations between subgroups of a
  subgroup or of a quotient of `G`, as covering relations between subgroups of `G`.
* `TopComb.sylow_normal_of_prime_index`: if all maximal subgroups of `G` have prime index and `p` is
  the largest prime number that divides the order of `G`, then the Sylow `p`-subgroup is normal.
* `TopComb.isSupersolvable_iff_prime_relIndex`: **a finite group is supersolvable if and only if `H`
  has prime index in `K` whenever `K` covers `H` in the lattice of the subgroups.**

## References

* B. Huppert, *Endliche Gruppen I*, Springer, 1967, Chapter VI, Section 9.
* K. Iwasawa, *Über die endlichen Gruppen und die Verbände ihrer Untergruppen*, J. Fac. Sci. Imp.
  Univ. Tokyo 4 (1941), 171–199.
-/

@[expose] public section

open Subgroup

namespace TopComb

variable {G H : Type*} [Group G] [Group H]

/-! ### Covering relations in subgroups and quotients -/

/-- A covering relation between subgroups of `K` is a covering relation between subgroups of `G`. -/
theorem covBy_map_subtype {K : Subgroup G} {A B : Subgroup K} (h : A ⋖ B) :
    A.map K.subtype ⋖ B.map K.subtype := by
  refine ⟨(map_lt_map_iff_of_injective K.subtype_injective).2 h.lt, fun X h₁ h₂ => ?_⟩
  have hX : (X.subgroupOf K).map K.subtype = X :=
    map_subgroupOf_eq_of_le (h₂.le.trans (map_subtype_le B))
  rw [← hX, map_lt_map_iff_of_injective K.subtype_injective] at h₁ h₂
  exact h.2 h₁ h₂

/-- A covering relation between subgroups of a quotient is a covering relation between their
preimages. -/
theorem covBy_comap {f : G →* H} (hf : Function.Surjective f) {A B : Subgroup H} (h : A ⋖ B) :
    A.comap f ⋖ B.comap f := by
  refine ⟨(comap_lt_comap_of_surjective hf).2 h.lt, fun X h₁ h₂ => ?_⟩
  have hX : (X.map f).comap f = X :=
    comap_map_eq_self ((MonoidHom.ker_le_comap f A).trans h₁.le)
  rw [← hX, comap_lt_comap_of_surjective hf] at h₁ h₂
  exact h.2 h₁ h₂

theorem relIndex_comap_of_surjective {f : G →* H} (hf : Function.Surjective f) (A B : Subgroup H) :
    (A.comap f).relIndex (B.comap f) = A.relIndex B := by
  rw [relIndex_comap, map_comap_eq_self_of_surjective hf]

/-! ### The largest prime number -/

/-- A subgroup that contains the normalizer of a Sylow `p`-subgroup has index `1` modulo `p`. -/
theorem index_modEq_one_of_normalizer_le [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    {M : Subgroup G} (hM : normalizer ((P : Subgroup G) : Set G) ≤ M) : M.index ≡ 1 [MOD p] := by
  have hPM : (P : Subgroup G) ≤ M := le_normalizer.trans hM
  have h₁ : (normalizer ((P : Subgroup G) : Set G)).index ≡ 1 [MOD p] := by
    have := card_sylow_modEq_one p G
    rwa [P.card_eq_index_normalizer] at this
  have h₂ : (normalizer ((P : Subgroup G) : Set G)).relIndex M ≡ 1 [MOD p] := by
    have := card_sylow_modEq_one p M
    rw [(P.subtype hPM).card_eq_index_normalizer] at this
    rw [relIndex, subgroupOf_normalizer_eq hPM]
    exact this
  rw [← relIndex_mul_index hM] at h₁
  have h₃ := h₂.mul_right M.index
  rw [one_mul] at h₃
  exact h₃.symm.trans h₁

/-- **The Sylow subgroup for the largest prime number.** If all maximal subgroups of the finite
group `G` have prime index, and no prime number greater than `p` divides the order of `G`, then the
Sylow `p`-subgroups of `G` are normal. -/
theorem sylow_normal_of_prime_index [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (h : ∀ M : Subgroup G, IsCoatom M → M.index.Prime)
    (hG : ∀ q, q.Prime → q ∣ Nat.card G → q ≤ p) (P : Sylow p G) : (P : Subgroup G).Normal := by
  rw [← normalizer_eq_top_iff]
  by_contra hne
  obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom
    (normalizer ((P : Subgroup G) : Set G))).resolve_left hne
  have hq := h M hM
  have hqp := hG _ hq (index_dvd_card M)
  have hmod := index_modEq_one_of_normalizer_le P hle
  rcases hqp.eq_or_lt with e | hlt
  · rw [e] at hmod
    have : 0 ≡ 1 [MOD p] := (Nat.modEq_zero_iff_dvd.2 dvd_rfl).symm.trans hmod
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 ((Nat.modEq_zero_iff_dvd).1 this.symm))
  · exact hq.one_lt.ne' (hmod.eq_of_lt_of_lt hlt hp.out.one_lt)

/-! ### Prime indices -/

/-- If all covering relations between subgroups of a finite group `G` have prime index, then `G` is
supersolvable. -/
theorem isSupersolvable_of_prime_relIndex [Finite G]
    (h : ∀ A B : Subgroup G, A ⋖ B → (A.relIndex B).Prime) : IsSupersolvable G := by
  induction hk : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ k ih =>
    subst hk
    rcases subsingleton_or_nontrivial G with hs | hnt
    · exact isSupersolvable_of_subsingleton
    have hM : ∀ M : Subgroup G, IsCoatom M → M.index.Prime := fun M hM => by
      rw [← relIndex_top_right]
      exact h M ⊤ hM.covBy_top
    have hsub : ∀ M : Subgroup G, M ≠ ⊤ → IsSupersolvable M := fun M hM => by
      refine ih _ (lt_of_le_of_ne (card_le_card_group M) fun e => hM
        ((card_eq_iff_eq_top M).1 e)) (G := M) (fun A B hAB => ?_) rfl
      rw [← relIndex_map_map_of_injective A B M.subtype_injective]
      exact h _ _ (covBy_map_subtype hAB)
    -- it is sufficient to find a normal subgroup of prime order
    suffices hA : ∃ A : Subgroup G, A.Normal ∧ (Nat.card A).Prime by
      obtain ⟨A, hA, hAp⟩ := hA
      have : Fact (Nat.card A).Prime := ⟨hAp⟩
      have : IsCyclic A := isCyclic_of_prime_card rfl
      refine isSupersolvable_of_normal A (ih _ ?_ (G := G ⧸ A) (fun B C hBC => ?_) rfl)
      · rw [← index_eq_card, ← card_mul_index A]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero index_ne_zero_of_finite) hAp.one_lt
      · have hs := QuotientGroup.mk'_surjective A
        rw [← relIndex_comap_of_surjective hs]
        exact h _ _ (covBy_comap hs hBC)
    -- the largest prime number that divides the order of `G`
    have hne : (Nat.card G).primeFactors.Nonempty :=
      Nat.nonempty_primeFactors.2 Finite.one_lt_card
    let p := (Nat.card G).primeFactors.max' hne
    have hpm := Nat.mem_primeFactors.1 ((Nat.card G).primeFactors.max'_mem hne)
    have : Fact p.Prime := ⟨hpm.1⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have hPn : (P : Subgroup G).Normal := sylow_normal_of_prime_index hM (fun q hq hd =>
      (Nat.card G).primeFactors.le_max' q (Nat.mem_primeFactors.2 ⟨hq, hd, hpm.2.2⟩)) P
    have hPne : (P : Subgroup G) ≠ ⊥ := P.ne_bot_of_dvd_card hpm.2.1
    have : Nontrivial P := (nontrivial_iff_ne_bot _).2 hPne
    -- a maximal subgroup `M` with `M ⊔ P = G`
    obtain ⟨K, hK⟩ := exists_right_complement'_of_coprime P.card_coprime_index
    obtain ⟨M, hMc, hKM⟩ := (eq_top_or_exists_le_coatom K).resolve_left fun e => hPne (by
      have := hK.disjoint
      rwa [e, disjoint_top] at this)
    have hsup : M ⊔ P = ⊤ := top_le_iff.1 (hK.sup_eq_top.ge.trans
      (sup_le le_sup_right (hKM.trans le_sup_left)))
    -- the center of `P`
    let Z : Subgroup G := (center P).map (P : Subgroup G).subtype
    have hZn : Z.Normal := inferInstance
    have hZne : Z ≠ ⊥ := fun e => by
      have := P.isPGroup.center_nontrivial
      exact (nontrivial_iff_ne_bot _).1 this
        ((map_eq_bot_iff_of_injective _ (P : Subgroup G).subtype_injective).1 e)
    have hZP : ∀ z ∈ Z, ∀ x ∈ (P : Subgroup G), x * z * x⁻¹ = z := by
      rintro _ ⟨z, hz, rfl⟩ x hx
      have := congrArg Subtype.val (mem_center_iff.1 hz ⟨x, hx⟩)
      rw [mul_inv_eq_iff_eq_mul]
      exact this
    by_cases hMZ : M ⊓ Z = ⊥
    · -- `Z` is a complement of `M`
      have hZM : ¬ Z ≤ M := fun hle => hZne (by rwa [inf_eq_right.2 hle] at hMZ)
      have htop : M ⊔ Z = ⊤ := hMc.2 _ (left_lt_sup.2 hZM)
      have hc := isComplement'_of_disjoint_and_mul_eq_univ (H := M) (K := Z)
        (disjoint_iff.2 hMZ) (by rw [← mul_normal, htop, coe_top])
      exact ⟨Z, hZn, hc.symm.index_eq_card ▸ hM M hMc⟩
    · -- a normal subgroup of `M` of prime order in the center of `P`
      have hne' : Z.subgroupOf M ≠ ⊥ := fun e => hMZ (by
        rw [inf_comm]
        exact disjoint_iff.1 (subgroupOf_eq_bot.1 e))
      obtain ⟨C, hCZ, hCn, hCp⟩ := (hsub M hMc.1).exists_normal_card_prime hne'
      refine ⟨C.map M.subtype, ⟨?_⟩, by rwa [card_map_of_injective M.subtype_injective]⟩
      rintro _ ⟨c, hc, rfl⟩ g
      obtain ⟨m, hm, x, hx, rfl⟩ := mem_sup_of_normal_right.1 (hsup ▸ mem_top g)
      have hcZ : (c : G) ∈ Z := mem_subgroupOf.1 (hCZ hc)
      have e : m * x * (c : G) * (m * x)⁻¹ = m * (x * c * x⁻¹) * m⁻¹ := by simp [mul_assoc]
      rw [coe_subtype, e, hZP _ hcZ x hx]
      exact ⟨⟨m, hm⟩ * c * ⟨m, hm⟩⁻¹, hCn.conj_mem c hc ⟨m, hm⟩, rfl⟩

/-- **Supersolvable groups and covering subgroups.** A finite group is supersolvable if and only if
`A` has prime index in `B` for all subgroups `A < B` without a subgroup strictly between them. -/
theorem isSupersolvable_iff_prime_relIndex [Finite G] :
    IsSupersolvable G ↔ ∀ A B : Subgroup G, A ⋖ B → (A.relIndex B).Prime :=
  ⟨fun h _ _ => h.prime_relIndex, isSupersolvable_of_prime_relIndex⟩

end TopComb
