module

public import TopComb.GroupTheory.CyclicTest
public import TopComb.GroupTheory.NormalPlaneCyclic

/-!
# Detection for real representations of cyclic two-groups

For a group of order two, each line is invariant in a faithful simple real representation.
For a larger cyclic two-group, the Borel–Smith relation on the cyclic subgroup of order
four forces evenness of the test difference. Applying the same relation to the dimension
table of the representation determines its degree.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open CategoryTheory Subgroup TauCeti

variable {G : Type*} [Group G] [Fintype G] [Nontrivial G] [IsCyclic G]

omit [IsCyclic G] [Fintype G] in
/-- A nonidentity element of a group of order two acts by negation in a faithful simple
real representation. -/
theorem faithful_card_two_neg (hc : Nat.card G = 2) (V : FDRep ℝ G) [Simple V]
    (hf : Function.Injective V.ρ) (g : G) (hg : g ≠ 1) (v : V) :
    V.ρ g v = -v := by
  obtain ⟨a, b, _, hab⟩ := Nat.card_eq_two_iff.mp hc
  have cases (t : G) : t = a ∨ t = b := by
    have h : t ∈ ({a, b} : Set G) := hab.symm ▸ Set.mem_univ t
    simpa using h
  have hgg : g * g = 1 := by rw [← sq, ← hc, pow_card_eq_one']
  have hfix : V.ρ g v + v ∈ Representation.invariants (V.ρ.comp (⊤ : Subgroup G).subtype) := by
    intro t
    change V.ρ t.val (V.ρ g v + v) = V.ρ g v + v
    have ht : t.val = 1 ∨ t.val = g := by
      have h₁ := cases 1
      have h₂ := cases g
      have h₃ := cases t.val
      grind
    rcases ht with ht | ht
    · rw [ht, map_one]; rfl
    rw [ht, map_add]
    have h : V.ρ g (V.ρ g v) = v := by
      change (V.ρ g * V.ρ g) v = v
      rw [← map_mul, hgg, map_one]
      rfl
    rw [h, add_comm]
  have hn : ¬ (⊤ : Subgroup G) ≤ V.ρ.ker := by
    rw [V.ρ.ker_eq_bot hf, le_bot_iff]
    exact top_ne_bot
  rw [fixed_normal_eq_bot V ⊤ hn, Submodule.mem_bot] at hfix
  exact eq_neg_of_add_eq_zero_left hfix

omit [IsCyclic G] [Fintype G] in
/-- The degree of a faithful simple real representation at order two. -/
theorem faithful_card_two_finrank (hc : Nat.card G = 2) (V : FDRep ℝ G) [Simple V]
    (hf : Function.Injective V.ρ) : Module.finrank ℝ V = 1 := by
  have hi := (FDRep.simple_iff_isIrreducible V).mp inferInstance
  have := hi.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let S : Subrepresentation (V.ρ : Representation ℝ G V) :=
    { toSubmodule := Submodule.span ℝ {v}
      apply_mem_toSubmodule := fun g w hw => by
        by_cases hg : g = 1
        · rw [hg, map_one]
          exact hw
        rw [faithful_card_two_neg hc V hf g hg w]
        exact Submodule.neg_mem _ hw }
  have hm : v ∈ S.toSubmodule := Submodule.mem_span_singleton_self v
  rcases eq_bot_or_eq_top S with hs | hs
  · rw [hs, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hm
    contradiction
  have he : Module.finrank ℝ S.toSubmodule = 1 := finrank_span_singleton hv
  rwa [hs, Subrepresentation.toSubmodule_top, finrank_top] at he

omit [Nontrivial G] in
/-- The order-two subgroup inside a cyclic group of order divisible by four satisfies
the congruence from the order-four relation with trivial kernel. -/
theorem even_cyclic_four_difference (hd : 4 ∣ Nat.card G) (f : Subgroup G → ℤ)
    (hf : IsBorelSmith f) (K : Subgroup G) (hK : Nat.card K = 2) :
    2 ∣ f ⊥ - f K := by
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  rw [← orderOf_eq_card_of_zpowers_eq_top hx] at hd
  let H := zpowers (x ^ (orderOf x / 4))
  have hH : Nat.card H = 4 :=
    (Nat.card_zpowers _).trans (orderOf_pow_orderOf_div (orderOf_pos x).ne' hd)
  have hle : K ≤ H :=
    IsCyclic.subgroup_le_iff_card_dvd.mpr (by rw [hK, hH]; decide)
  let N : Subgroup H := ⊥
  let π := QuotientGroup.mk' N
  have hπ : Function.Injective π := π.ker_eq_bot_iff.mp (QuotientGroup.ker_mk' N)
  have hQ : Nat.card (H ⧸ N) = 4 := by
    rw [← index_eq_card, show N = ⊥ from rfl, index_bot, hH]
  let L := (K.subgroupOf H).map π
  have hL : Nat.card L = 2 := (card_map_of_injective hπ).trans
    ((Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv).trans hK)
  have h := hf.four H N hQ (isCyclic_of_surjective π (QuotientGroup.mk'_surjective N)) L hL
  have hpre : (L.comap π).map H.subtype = K := by
    rw [show L = (K.subgroupOf H).map π from rfl, comap_map_eq_self_of_injective hπ,
      map_subgroupOf_eq_of_le hle]
  change 2 ∣ f ((⊥ : Subgroup H).map H.subtype) - f ((L.comap π).map H.subtype) at h
  rwa [Subgroup.map_bot, hpre] at h

omit [Nontrivial G] in
/-- The real degree is two in the cyclic case of order divisible by four. -/
theorem faithful_cyclic_four_finrank (hd : 4 ∣ Nat.card G) (V : FDRep ℝ G) [Simple V]
    (hf : Function.Injective V.ρ) : Module.finrank ℝ V = 2 := by
  have hd' : 2 ∣ Nat.card G := dvd_trans (by decide : 2 ∣ 4) hd
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := G) 2 (by
    rwa [← Nat.card_eq_fintype_card])
  have he := even_cyclic_four_difference hd (table V) (dim_of_mem V) (zpowers g)
    ((Nat.card_zpowers g).trans hg)
  have hne : zpowers g ≠ ⊥ := by
    intro h
    rw [← Nat.card_zpowers, h, card_bot] at hg
    contradiction
  rw [table_faithful_cyclic V hf _ hne, sub_zero, table, dim_bot] at he
  have hi := (FDRep.simple_iff_isIrreducible V).mp inferInstance
  have := Representation.IsIrreducible.finrank_pos hi
  have hb := NormalPlane.finrank_real_le_two_of_simple_cyclic V
  omega

/-- A faithful real simple on a nontrivial cyclic two-group has a degree-one test, or a
degree-two test with the evenness congruence at every subgroup of order two. -/
theorem cyclic_two_real_test (hG : IsPGroup 2 G) (V : FDRep ℝ G) [Simple V]
    (hf : Function.Injective V.ρ) :
    HasTest 2 1 V ∨ (HasTest 2 2 V ∧ ∀ (f : Subgroup G → ℤ), IsBorelSmith f →
      ∀ K : Subgroup G, Nat.card K = 2 → 2 ∣ f ⊥ - f K) := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
  match n with
  | 0 => exact ((not_subsingleton G) (Nat.card_eq_one_iff_unique.mp hn).1).elim
  | 1 => exact Or.inl (hasTest_of_cyclic hG (faithful_card_two_finrank hn) V hf)
  | m + 2 =>
    have hd : 4 ∣ Nat.card G := by rw [hn, pow_add]; exact dvd_mul_left _ _
    exact Or.inr ⟨hasTest_of_cyclic hG (faithful_cyclic_four_finrank hd) V hf,
      even_cyclic_four_difference hd⟩

end TopComb.BorelSmith
