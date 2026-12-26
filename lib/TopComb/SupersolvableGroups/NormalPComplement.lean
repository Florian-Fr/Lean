module

public import TopComb.SupersolvableGroups.Basic
public import Mathlib.GroupTheory.Focal
public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Transfer

/-!
# Normal `p`-complements

Let `p` be a prime number. A *normal `p`-complement* of a finite group `G` is a normal subgroup
whose order is prime to `p` and whose index is a power of `p`. It consists of the elements of `G`
whose order is prime to `p`.

## Main results

* `TopComb.HasNormalPComplement`: the definition.
* `TopComb.HasNormalPComplement.of_injective`, `TopComb.HasNormalPComplement.of_normal`: passage to
  subgroups, and from a normal subgroup of `p`-power index to the group.
* `TopComb.hasNormalPComplement_of_normalizers`: **the theorem of Frobenius**: if the normalizers of
  all nontrivial `p`-subgroups of `G` have a normal `p`-complement, then `G` has one.
* `TopComb.IsSupersolvable.hasNormalPComplement`: a finite supersolvable group has a normal
  `p`-complement if no prime number smaller than `p` divides its order.

The proof of the theorem of Frobenius follows the book of Isaacs: any two Sylow subgroups `S`, `T`
are conjugate under the centralizer of `S ∩ T`; therefore elements of a Sylow subgroup `P` that are
conjugate in `G` are conjugate in `P`, and the focal subgroup theorem gives a homomorphism from `G`
onto the abelianization of `P`.

## References

* I. M. Isaacs, *Finite Group Theory*, Amer. Math. Soc., 2008, Chapter 5.
* B. Huppert, *Endliche Gruppen I*, Springer, 1967, Chapter IV.
-/

@[expose] public section

open Subgroup
open scoped Pointwise commutatorElement

namespace TopComb

variable {G H : Type*} [Group G] [Group H] {p : ℕ}

/-- The group `G` has a **normal `p`-complement**: there is a normal subgroup whose order is not
divisible by `p` and whose index is a power of `p`. -/
def HasNormalPComplement (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ U : Subgroup G, U.Normal ∧ ¬ p ∣ Nat.card U ∧ ∃ n, U.index = p ^ n

/-- A normal subgroup of `p`-power index whose order is prime to `p` consists of the elements whose
order is not divisible by `p`. -/
theorem mem_iff_not_dvd_orderOf [hp : Fact p.Prime] {U : Subgroup G} [U.Normal]
    (hU : ¬ p ∣ Nat.card U) {n : ℕ} (hn : U.index = p ^ n) {x : G} : x ∈ U ↔ ¬ p ∣ orderOf x := by
  refine ⟨fun hx h => hU (h.trans (Subgroup.orderOf_dvd_natCard U hx)), fun hx => ?_⟩
  have h₁ : orderOf (QuotientGroup.mk' U x) ∣ p ^ n := by
    rw [← hn, index_eq_card]
    exact orderOf_dvd_natCard _
  have h₂ : orderOf (QuotientGroup.mk' U x) ∣ orderOf x := orderOf_map_dvd _ x
  have h₃ : (orderOf x).Coprime (p ^ n) :=
    ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hx).symm.pow_right n
  have h₄ := Nat.eq_one_of_dvd_coprimes h₃ h₂ h₁
  exact (QuotientGroup.eq_one_iff x).1 (orderOf_eq_one_iff.1 h₄)

/-- A group with a normal `p`-complement: subgroups, and more generally groups with an injective
homomorphism to it, have one, too. -/
theorem HasNormalPComplement.of_injective [hp : Fact p.Prime] (h : HasNormalPComplement p G)
    {f : H →* G} (hf : Function.Injective f) : HasNormalPComplement p H := by
  obtain ⟨U, hU, h₁, n, h₂⟩ := h
  refine ⟨U.comap f, hU.comap f, fun h => h₁ (h.trans (card_comap_dvd_of_injective U f hf)), ?_⟩
  have h : (U.comap f).index ∣ p ^ n := by
    rw [index_comap, ← h₂]
    exact relIndex_dvd_index_of_normal ..
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).1 h
  exact ⟨m, hm⟩

/-- If a normal subgroup `K` of `p`-power index has a normal `p`-complement, then `G` has one. -/
theorem HasNormalPComplement.of_normal [hp : Fact p.Prime] {K : Subgroup G} [K.Normal]
    (h : HasNormalPComplement p K) {m : ℕ} (hm : K.index = p ^ m) : HasNormalPComplement p G := by
  obtain ⟨U, hU, h₁, n, h₂⟩ := h
  have hmem : ∀ x : G, x ∈ U.map K.subtype ↔ x ∈ K ∧ ¬ p ∣ orderOf x := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, ?_⟩
      rw [coe_subtype, orderOf_coe]
      exact (mem_iff_not_dvd_orderOf h₁ h₂).1 hy
    · rintro ⟨hx, hx'⟩
      refine ⟨⟨x, hx⟩, (mem_iff_not_dvd_orderOf h₁ h₂).2 ?_, rfl⟩
      rwa [← orderOf_coe]
  refine ⟨U.map K.subtype, ⟨fun x hx g => ?_⟩, ?_, n + m, ?_⟩
  · rw [hmem] at hx ⊢
    refine ⟨‹K.Normal›.conj_mem x hx.1 g, ?_⟩
    have : orderOf (MulAut.conj g x) = orderOf x := MulEquiv.orderOf_eq _ x
    rw [MulAut.conj_apply] at this
    rw [this]
    exact hx.2
  · rwa [card_map_of_injective K.subtype_injective]
  · rw [index_map_subtype, h₂, hm, pow_add]

/-- If the quotient by a normal subgroup whose order is prime to `p` has a normal `p`-complement,
then `G` has one. -/
theorem HasNormalPComplement.of_quotient [hp : Fact p.Prime] {C : Subgroup G} [C.Normal]
    (hC : ¬ p ∣ Nat.card C) (h : HasNormalPComplement p (G ⧸ C)) : HasNormalPComplement p G := by
  obtain ⟨U, hU, h₁, n, h₂⟩ := h
  have hle : C ≤ U.comap (QuotientGroup.mk' C) := by
    conv_lhs => rw [← QuotientGroup.ker_mk' C]
    exact MonoidHom.ker_le_comap ..
  have hr : C.relIndex (U.comap (QuotientGroup.mk' C)) = Nat.card U := by
    have := relIndex_ker (U.comap (QuotientGroup.mk' C)) (QuotientGroup.mk' C)
    rwa [QuotientGroup.ker_mk', map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective C)]
      at this
  refine ⟨U.comap (QuotientGroup.mk' C), hU.comap _, ?_, n, ?_⟩
  · have hcard := relIndex_mul_relIndex ⊥ C _ bot_le hle
    rw [relIndex_bot_left, relIndex_bot_left, hr] at hcard
    rw [← hcard, hp.out.dvd_mul, not_or]
    exact ⟨hC, h₁⟩
  · rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective C), h₂]

/-! ### The theorem of Frobenius -/

/-- A `p`-subgroup `D` that is properly contained in the `p`-subgroup `S` is properly contained in
its normalizer in `S`. -/
theorem lt_normalizer_inf_of_lt [Finite G] [Fact p.Prime] {D S : Subgroup G} (hS : IsPGroup p S)
    (hDS : D < S) : D < normalizer (D : Set G) ⊓ S := by
  have := hS.isNilpotent
  have hlt : D.subgroupOf S < ⊤ := lt_top_iff_ne_top.2 fun h =>
    hDS.not_ge (subgroupOf_eq_top.1 h)
  obtain ⟨x, hx, hx'⟩ := IsConcreteLE.exists_of_lt
    (Group.normalizerCondition_of_isNilpotent (G := S) _ hlt)
  refine lt_of_le_of_ne (le_inf le_normalizer hDS.le) fun h => hx' ?_
  rw [mem_subgroupOf, h]
  refine ⟨mem_normalizer_iff.2 fun y => ?_, x.2⟩
  have hx₁ := mem_normalizer_iff.1 hx
  constructor
  · intro hy
    simpa [mem_subgroupOf] using (hx₁ ⟨y, hDS.le hy⟩).1 (mem_subgroupOf.2 hy)
  · intro hy
    have hyS : y ∈ S := by
      have := mul_mem (mul_mem (inv_mem x.2) (hDS.le hy)) x.2
      simpa [mul_assoc] using this
    exact mem_subgroupOf.1 ((hx₁ ⟨y, hyS⟩).2 (by simpa [mem_subgroupOf] using hy))

/-- Let `D` be a `p`-subgroup whose normalizer `N` has a normal `p`-complement, and let `A` be a
Sylow subgroup of `N`. Every element of `N` is the product of an element of the centralizer of `D`
and an element of `A`. -/
theorem exists_mem_centralizer_mul [Finite G] [hp : Fact p.Prime] {D : Subgroup G}
    (hD : IsPGroup p D) (h : HasNormalPComplement p (normalizer (D : Set G)))
    (A : Sylow p (normalizer (D : Set G))) (x : normalizer (D : Set G)) :
    ∃ u : normalizer (D : Set G), ∃ a ∈ A, (u : G) ∈ centralizer (D : Set G) ∧ x = u * a := by
  obtain ⟨U, hU, h₁, n, h₂⟩ := h
  have htop : U ⊔ (A : Subgroup (normalizer (D : Set G))) = ⊤ := by
    have e₁ : (U ⊔ A).index ∣ p ^ n := h₂ ▸ index_dvd_of_le le_sup_left
    have e₂ : (U ⊔ A).index ∣ (A : Subgroup (normalizer (D : Set G))).index :=
      index_dvd_of_le le_sup_right
    exact index_eq_one.1 (Nat.eq_one_of_dvd_coprimes
      (((Nat.Prime.coprime_iff_not_dvd hp.out).2 A.not_dvd_index).symm.pow_right n) e₂ e₁)
  obtain ⟨u, hu, a, ha, rfl⟩ := mem_sup_of_normal_left.1 (htop ▸ mem_top x)
  refine ⟨u, a, ha, mem_centralizer_iff_commutator_eq_one.2 fun d hd => ?_, rfl⟩
  let d' : normalizer (D : Set G) := ⟨d, le_normalizer hd⟩
  have hc : ⁅d', u⁆ ∈ U := by
    rw [commutatorElement_def]
    exact mul_mem (hU.conj_mem u hu d') (inv_mem hu)
  have hc' : ((⁅d', u⁆ : normalizer (D : Set G)) : G) ∈ D := by
    have := (mem_normalizer_iff.1 u.2 d⁻¹).1 (inv_mem hd)
    simpa [commutatorElement_def, mul_assoc, d'] using mul_mem hd this
  have hdvd := (mem_iff_not_dvd_orderOf h₁ h₂).1 hc
  have h1 : (⁅d', u⁆ : normalizer (D : Set G)) = 1 := by
    by_contra hne
    refine hdvd ?_
    have h₃ := hD.dvd_orderOf (g := (⟨_, hc'⟩ : D)) fun h => hne (Subtype.ext (by
      have := congrArg Subtype.val h
      exact this))
    rw [← orderOf_coe] at h₃ ⊢
    exact h₃
  simpa [d', commutatorElement_def] using congrArg Subtype.val h1

theorem mem_sylow_smul {g x : G} {P : Sylow p G} : x ∈ g • P ↔ g⁻¹ * x * g ∈ P := by
  rw [← SetLike.mem_coe, ← Sylow.coe_coe, SetLike.mem_coe, Sylow.coe_subgroup_smul,
    mem_pointwise_smul_iff_inv_smul_mem]
  simp only [← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv]
  exact Iff.rfl

/-- **Sylow subgroups `S` and `T` are conjugate under the centralizer of `S ∩ T`**, if the
normalizers of all nontrivial `p`-subgroups have normal `p`-complements. -/
theorem exists_mem_centralizer_smul_eq [Finite G] [hp : Fact p.Prime]
    (h : ∀ X : Subgroup G, IsPGroup p X → X ≠ ⊥ → HasNormalPComplement p (normalizer (X : Set G)))
    (S T : Sylow p G) :
    ∃ c ∈ centralizer (((S : Subgroup G) ⊓ T : Subgroup G) : Set G), c • S = T := by
  induction hk : Nat.card G - Nat.card ((S : Subgroup G) ⊓ T : Subgroup G) using
    Nat.strong_induction_on generalizing S T with
  | _ k ih =>
    subst hk
    set D : Subgroup G := (S : Subgroup G) ⊓ T with hDdef
    by_cases hST : S = T
    · exact ⟨1, one_mem _, by rw [one_smul, hST]⟩
    by_cases hbot : D = ⊥
    · obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S T
      refine ⟨g, ?_, hg⟩
      rw [hbot]
      exact mem_centralizer_iff.2 fun x hx => by
        rw [mem_bot.1 hx, one_mul, mul_one]
    -- pairs with a larger intersection
    have step : ∀ S' T' : Sylow p G, ∀ E : Subgroup G, D < E → E ≤ S' → E ≤ T' →
        ∃ c ∈ centralizer (D : Set G), c • S' = T' := by
      intro S' T' E hDE h₁ h₂
      have hlt : D < (S' : Subgroup G) ⊓ T' := hDE.trans_le (le_inf h₁ h₂)
      have hc₁ : Nat.card D < Nat.card ((S' : Subgroup G) ⊓ T' : Subgroup G) :=
        Set.ncard_lt_ncard hlt (Set.toFinite _)
      have hc₂ := Subgroup.card_le_card_group ((S' : Subgroup G) ⊓ T')
      obtain ⟨c, hc, hc'⟩ := ih _ (by omega) S' T' rfl
      exact ⟨c, centralizer_le (SetLike.coe_subset_coe.2 hlt.le) hc, hc'⟩
    have hDp : IsPGroup p D := S.isPGroup.to_le inf_le_left
    have hDS : D < S := lt_of_le_of_ne inf_le_left fun e => hST (Sylow.ext
      (S.maximal_isPGroup.eq_of_le T.isPGroup (inf_eq_left.1 e)))
    have hDT : D < T := lt_of_le_of_ne inf_le_right fun e => hST (Sylow.ext
      (T.maximal_isPGroup.eq_of_le S.isPGroup (inf_eq_right.1 e))).symm
    have hNS := lt_normalizer_inf_of_lt S.isPGroup hDS
    have hNT := lt_normalizer_inf_of_lt T.isPGroup hDT
    set N : Subgroup G := normalizer (D : Set G) with hN
    -- Sylow subgroups of the normalizer, and Sylow subgroups of `G` that contain them
    have hsyl : ∀ R : Sylow p G, ∃ (A : Sylow p N) (R' : Sylow p G),
        (∀ x : N, (x : G) ∈ R → x ∈ A) ∧ ∀ x ∈ A, (x : G) ∈ R' := by
      intro R
      obtain ⟨A, hA⟩ := (R.isPGroup.comap_subtype (K := N)).exists_le_sylow
      obtain ⟨R', hR'⟩ := (A.isPGroup.map N.subtype).exists_le_sylow
      exact ⟨A, R', fun x hx => hA (mem_subgroupOf.2 hx), fun x hx => hR' ⟨x, hx, rfl⟩⟩
    obtain ⟨A, S', hA, hS'⟩ := hsyl S
    obtain ⟨B, T', hB, hT'⟩ := hsyl T
    obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N A B
    obtain ⟨u, a, ha, hu, rfl⟩ := exists_mem_centralizer_mul hDp (h D hDp hbot) A n
    have hB' : ∀ x : N, x ∈ B → u⁻¹ * x * u ∈ A := by
      intro x hx
      rw [← hn, mem_sylow_smul] at hx
      have := mul_mem (mul_mem ha hx) (inv_mem ha)
      convert this using 1
      simp [mul_assoc]
    obtain ⟨c₁, hc₁, e₁⟩ := step S S' (N ⊓ S) hNS inf_le_right
      fun x hx => hS' ⟨x, hx.1⟩ (hA ⟨x, hx.1⟩ hx.2)
    obtain ⟨c₂, hc₂, e₂⟩ := step ((u : G) • S') T' (N ⊓ T) hNT
      (fun x hx => by
        have := hS' _ (hB' ⟨x, hx.1⟩ (hB ⟨x, hx.1⟩ hx.2))
        exact mem_sylow_smul.2 (by simpa using this))
      fun x hx => hT' ⟨x, hx.1⟩ (hB ⟨x, hx.1⟩ hx.2)
    obtain ⟨c₃, hc₃, e₃⟩ := step T' T (N ⊓ T) hNT
      (fun x hx => hT' ⟨x, hx.1⟩ (hB ⟨x, hx.1⟩ hx.2)) inf_le_right
    refine ⟨c₃ * (c₂ * (u * c₁)), mul_mem hc₃ (mul_mem hc₂ (mul_mem hu hc₁)), ?_⟩
    rw [mul_smul, mul_smul, mul_smul, e₁, e₂, e₃]

/-- If the normalizers of the nontrivial `p`-subgroups have normal `p`-complements, the focal
subgroup of a nontrivial Sylow subgroup `P` is the commutator subgroup of `P`. -/
theorem focalSubgroup_le_commutator_of_normalizers [Finite G] [hp : Fact p.Prime]
    (h : ∀ X : Subgroup G, IsPGroup p X → X ≠ ⊥ → HasNormalPComplement p (normalizer (X : Set G)))
    (P : Sylow p G) (hP : (P : Subgroup G) ≠ ⊥) :
    (P : Subgroup G).focalSubgroup ≤ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
  rw [focalSubgroup_def, closure_le]
  rintro g ⟨hg, x, hx, u, rfl⟩
  have hy : u * x⁻¹ * u⁻¹ ∈ (P : Subgroup G) := by
    have := mul_mem (inv_mem hx) hg
    simpa [commutatorElement_def, mul_assoc] using this
  obtain ⟨c, hc, hcP⟩ := exists_mem_centralizer_smul_eq h P (u⁻¹ • P)
  have hcx : x⁻¹ * c = c * x⁻¹ := mem_centralizer_iff.1 hc _
    (show x⁻¹ ∈ ((P : Subgroup G) ⊓ (u⁻¹ • P : Sylow p G) : Subgroup G) from
      ⟨(P : Subgroup G).inv_mem hx, mem_sylow_smul.2 (by rw [inv_inv]; exact hy)⟩)
  have hmem : u * c ∈ normalizer ((P : Subgroup G) : Set G) := by
    refine Sylow.smul_eq_iff_mem_normalizer.1 ?_
    rw [mul_smul, hcP, smul_inv_smul]
  -- a Sylow subgroup of the normalizer of `P`
  have hPN : (P : Subgroup G) ≤ normalizer ((P : Subgroup G) : Set G) := le_normalizer
  obtain ⟨v, a, ha, hv, hva⟩ := exists_mem_centralizer_mul P.isPGroup (h P P.isPGroup hP)
    (P.subtype hPN) ⟨u * c, hmem⟩⁻¹
  have ha' : (a : G) ∈ P := ha
  have hva' : u * c = (a : G)⁻¹ * (v : G)⁻¹ := by
    have := congrArg Subtype.val (congrArg (·⁻¹) hva)
    simpa using this
  have hvx : x⁻¹ * (v : G)⁻¹ = (v : G)⁻¹ * x⁻¹ :=
    mem_centralizer_iff.1 (inv_mem hv) _ (inv_mem hx)
  have key : u * x⁻¹ * u⁻¹ = (a : G)⁻¹ * x⁻¹ * a := by
    calc u * x⁻¹ * u⁻¹ = u * (x⁻¹ * c) * c⁻¹ * u⁻¹ := by simp [mul_assoc]
      _ = (u * c) * x⁻¹ * (u * c)⁻¹ := by rw [hcx]; simp [mul_assoc]
      _ = (a : G)⁻¹ * ((v : G)⁻¹ * x⁻¹) * v * a := by rw [hva']; simp [mul_assoc]
      _ = _ := by rw [← hvx]; simp [mul_assoc]
  have : ⁅x, u⁆ = ⁅x, (a : G)⁻¹⁆ := by
    calc ⁅x, u⁆ = x * (u * x⁻¹ * u⁻¹) := by simp only [commutatorElement_def, mul_assoc]
      _ = ⁅x, (a : G)⁻¹⁆ := by rw [key]; simp only [commutatorElement_def, mul_assoc, inv_inv]
  rw [this]
  exact commutator_mem_commutator hx (inv_mem ha')

/-- **The theorem of Frobenius on normal `p`-complements**: if the normalizers of all nontrivial
`p`-subgroups of the finite group `G` have a normal `p`-complement, then `G` has a normal
`p`-complement. -/
theorem hasNormalPComplement_of_normalizers [Finite G] [hp : Fact p.Prime]
    (h : ∀ X : Subgroup G, IsPGroup p X → X ≠ ⊥ →
      HasNormalPComplement p (normalizer (X : Set G))) : HasNormalPComplement p G := by
  induction hk : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ k ih =>
    subst hk
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    by_cases hP : (P : Subgroup G) = ⊥
    · have hd : ¬ p ∣ Nat.card G := fun hd => P.ne_bot_of_dvd_card hd hP
      exact ⟨⊤, inferInstance, by rwa [card_top], 0, by simp⟩
    have hnt : Nontrivial P := (nontrivial_iff_ne_bot _).2 hP
    have := P.isPGroup.isNilpotent
    -- the focal subgroup is a proper subgroup
    have hne : (P : Subgroup G).focalSubgroupOf ≠ ⊤ := by
      intro e
      have h₁ : (P : Subgroup G) ≤ ⁅(P : Subgroup G), (P : Subgroup G)⁆ :=
        (subgroupOf_eq_top.1 e).trans (focalSubgroup_le_commutator_of_normalizers h P hP)
      rw [← map_subtype_commutator] at h₁
      refine (Group.IsSolvable.commutator_lt_top_of_nontrivial P).not_ge fun x _ => ?_
      obtain ⟨y, hy, hyx⟩ := h₁ x.2
      rwa [← show y = x from Subtype.ext hyx]
    let K : Subgroup G := (P : Subgroup G).transferFocal.ker
    have hidx : K.index = Nat.card (P ⧸ (P : Subgroup G).focalSubgroupOf) := by
      rw [index_eq_card]
      exact Nat.card_congr
        (transferFocal.quotientKerMulEquivQuotientFocalSubgroupOf P).toEquiv
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.1
      (P.isPGroup.to_quotient (P : Subgroup G).focalSubgroupOf)
    have hK : Nat.card K < Nat.card G := by
      refine lt_of_le_of_ne (card_le_card_group K) fun e => hne ?_
      rw [card_eq_iff_eq_top] at e
      rw [e, index_top, ← index_eq_card] at hidx
      exact index_eq_one.1 hidx.symm
    refine (ih _ hK (G := K) (fun X hX hX' => ?_) rfl).of_normal (hidx.trans hm)
    -- normalizers in `K` embed into normalizers in `G`
    have hX₁ : X.map K.subtype ≠ ⊥ := fun e => hX' ((map_eq_bot_iff_of_injective _
      K.subtype_injective).1 e)
    have hle : ∀ x : normalizer (X : Set K),
        ((x : K) : G) ∈ normalizer ((X.map K.subtype : Subgroup G) : Set G) := by
      intro x
      rw [mem_normalizer_iff_map_conj_eq, map_map]
      have := congrArg (Subgroup.map K.subtype) (mem_normalizer_iff_map_conj_eq.1 x.2)
      rw [map_map] at this
      exact this
    let f : normalizer (X : Set K) →* normalizer ((X.map K.subtype : Subgroup G) : Set G) :=
      (K.subtype.comp (normalizer (X : Set K)).subtype).codRestrict _ hle
    refine (h _ (hX.map K.subtype) hX₁).of_injective (f := f) fun x y hxy => ?_
    have h₃ := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext h₃)

/-! ### Supersolvable groups -/

/-- Let `C` be a normal subgroup of order `p` such that `G / C` has a normal `p`-complement. If no
prime number smaller than `p` divides the order of `G`, then `G` has a normal `p`-complement. -/
theorem HasNormalPComplement.of_quotient_of_card_eq [Finite G] [hp : Fact p.Prime] {C : Subgroup G}
    [C.Normal] (hC : Nat.card C = p) (hG : ∀ q, q.Prime → q ∣ Nat.card G → p ≤ q)
    (h : HasNormalPComplement p (G ⧸ C)) : HasNormalPComplement p G := by
  obtain ⟨U, hU, h₁, n, h₂⟩ := h
  set V : Subgroup G := U.comap (QuotientGroup.mk' C) with hV
  have hVn : V.Normal := hU.comap _
  have hle : C ≤ V := by
    conv_lhs => rw [← QuotientGroup.ker_mk' C]
    exact MonoidHom.ker_le_comap ..
  have hr : C.relIndex V = Nat.card U := by
    have := relIndex_ker V (QuotientGroup.mk' C)
    rwa [QuotientGroup.ker_mk', hV,
      map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective C)] at this
  have hVi : V.index = p ^ n := by
    rw [hV, index_comap_of_surjective _ (QuotientGroup.mk'_surjective C), h₂]
  have hCV : Nat.card (C.subgroupOf V) = p := by
    rw [← hC]
    exact Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv
  let P : Sylow p V := (IsPGroup.of_card (G := C.subgroupOf V) (n := 1)
    (by rw [hCV, pow_one])).toSylow (by change ¬ p ∣ C.relIndex V; rwa [hr])
  have hPc : Nat.card P = p := hCV
  have hcyc : IsCyclic P := isCyclic_of_prime_card hPc
  have hdvd : p ∣ Nat.card V := hCV ▸ card_subgroup_dvd_card _
  have hmin : (Nat.card V).minFac = p := by
    have hne : Nat.card V ≠ 1 := fun e => hp.out.one_lt.ne' (Nat.dvd_one.1 (e ▸ hdvd))
    exact le_antisymm (Nat.minFac_le_of_dvd hp.out.two_le hdvd)
      (hG _ (Nat.minFac_prime hne) ((Nat.minFac_dvd _).trans (card_subgroup_dvd_card V)))
  have hcompl := IsCyclic.isComplement' hmin hcyc
  refine HasNormalPComplement.of_normal (K := V) ⟨_, MonoidHom.normal_ker
    (MonoidHom.transferSylow P (hcyc.normalizer_le_centralizer hmin)), ?_, 1, ?_⟩ hVi
  · have e₁ := hcompl.card_mul_card
    have e₂ := card_mul_index (C.subgroupOf V)
    rw [hCV, show (C.subgroupOf V).index = Nat.card U from hr, ← e₁, hPc, mul_comm] at e₂
    rwa [← Nat.eq_of_mul_eq_mul_right hp.out.pos e₂]
  · rw [pow_one, hcompl.symm.index_eq_card, hPc]

/-- **Supersolvable groups and the smallest prime number.** Let `G` be a finite supersolvable group
and `p` a prime number. If no prime number smaller than `p` divides the order of `G`, then `G` has a
normal `p`-complement. -/
theorem IsSupersolvable.hasNormalPComplement [Finite G] [hp : Fact p.Prime]
    (h : IsSupersolvable G) (hG : ∀ q, q.Prime → q ∣ Nat.card G → p ≤ q) :
    HasNormalPComplement p G := by
  induction hk : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ k ih =>
    subst hk
    rcases subsingleton_or_nontrivial G with hs | hnt
    · exact ⟨⊤, inferInstance, by simpa using hp.out.one_lt.ne', 0, by simp⟩
    obtain ⟨C, -, hC, hr⟩ := h.exists_normal_card_prime (M := ⊤) top_ne_bot
    have hmul := card_mul_index C
    have hQ : HasNormalPComplement p (G ⧸ C) := by
      refine ih _ ?_ (h.quotient C)
        (fun q hq hd => hG q hq (hd.trans ⟨_, (mul_comm _ _).trans hmul |>.symm⟩)) rfl
      rw [← index_eq_card, ← hmul]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero index_ne_zero_of_finite) hr.one_lt
    by_cases hpr : Nat.card C = p
    · exact hQ.of_quotient_of_card_eq hpr hG
    · exact hQ.of_quotient fun hd => hpr ((Nat.prime_dvd_prime_iff_eq hp.out hr).1 hd).symm

end TopComb
