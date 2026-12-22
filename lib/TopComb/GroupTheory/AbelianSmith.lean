module

public import TopComb.GroupTheory.RealDimensions
import TopComb.Smith.FreeActions
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# Maximal support of a Borel–Smith function

If H is maximal in the support and the group is abelian, the quotient by H is
cyclic. When its order is greater than two, the value at H is even.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti Subgroup
open scoped Classical

/-- The rank comparison in the proof of III(5.4). One integer works for all functions
on a given finite nilpotent group. -/
theorem common_multiple (G : Type*) [Group G] [Fintype G] [Group.IsNilpotent G] :
    ∃ n : ℕ, 0 < n ∧ ∀ f ∈ functions G, ∃ x : repRing ℝ G, dim ℝ G x = n • f := by
  let N := (dimensions ℝ G).submoduleOf (functions G)
  have he : Module.finrank ℤ N = Module.finrank ℤ (functions G) :=
    (Submodule.submoduleOfEquivOfLe (dimensions_le_functions (G := G))).finrank_eq.trans
      rank_dimensions_eq_rank_functions
  have := N.finiteQuotientOfFreeOfRankEq he
  refine ⟨Nat.card (functions G ⧸ N), Nat.card_pos, fun f hf => ?_⟩
  have hm : Nat.card (functions G ⧸ N) • (⟨f, hf⟩ : functions G) ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact card_nsmul_eq_zero'
  exact hm

private theorem plane_subgroup {Q : Type*} [CommGroup Q] [Finite Q] (h : ¬IsCyclic Q) :
    ∃ (p : ℕ) (_ : p.Prime) (S : Subgroup Q), Nonempty (S ≃* Plane p) := by
  obtain ⟨p, hp, S, A, hN, hA, hSA, b, hbA, hb⟩ :=
    Smith.exists_tower_of_not_isCyclic (fun a b : Q => mul_comm a b) h
  have : Fact p.Prime := ⟨hp⟩
  have hS : Nat.card S = p ^ 2 := by
    rw [A.card_eq_card_quotient_mul_card_subgroup, hA, hSA, sq]
  have hn : ¬ IsCyclic S := by
    intro hc
    apply hbA
    rw [← zpowers_le, IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, hA,
      orderOf_dvd_iff_pow_eq_one]
    exact hb
  obtain ⟨N, _, ⟨e⟩⟩ := exists_quotient_mulEquiv_zmod_prod_of_not_isCyclic
    (IsPGroup.of_card hS) hn
  let φ := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hφ : Function.Bijective φ := (Nat.bijective_iff_surjective_and_card φ).mpr
    ⟨e.surjective.comp (QuotientGroup.mk'_surjective N), hS.trans (card_plane p).symm⟩
  exact ⟨p, hp, S, ⟨MulEquiv.ofBijective φ hφ⟩⟩

variable {G : Type*} [CommGroup G] [Finite G] {f : Subgroup G → ℤ} {H : Subgroup G}

omit [Finite G] in
private theorem pulled_kernel (H : Subgroup G) (S : Subgroup (G ⧸ H)) :
    (((QuotientGroup.mk' H).subgroupComap S).ker.map (S.comap (QuotientGroup.mk' H)).subtype) =
      H := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (QuotientGroup.eq_one_iff x.val).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
  · intro hg
    have he := (QuotientGroup.eq_one_iff g).mpr hg
    exact ⟨⟨g, show QuotientGroup.mk g ∈ S by rw [he]; exact S.one_mem⟩,
      MonoidHom.mem_ker.mpr (Subtype.ext he), rfl⟩

omit [Finite G] in
private theorem kernel_lt_comap {K : Subgroup G} {Q : Type*} [Group Q]
    (π : K →* Q) (hπ : Function.Surjective π) (L : Subgroup Q) (hL : L ≠ ⊥) :
    π.ker.map K.subtype < (L.comap π).map K.subtype := by
  apply map_subtype_lt_map_subtype.mpr
  refine lt_of_le_of_ne (fun y hy => show π y ∈ L by
    rw [MonoidHom.mem_ker.mp hy]; exact L.one_mem) fun he => hL ?_
  rw [← map_comap_eq_self_of_surjective hπ L, ← he]
  exact eq_bot_iff.mpr (by rintro _ ⟨y, hy, rfl⟩; exact mem_bot.mpr (MonoidHom.mem_ker.mp hy))

theorem cyclic_quotient_of_maximal (hf : IsBorelSmith f) (hH : f H ≠ 0)
    (hm : ∀ K, H < K → f K = 0) : IsCyclic (G ⧸ H) := by
  by_contra hn
  obtain ⟨p, hp, S, ⟨e⟩⟩ := plane_subgroup hn
  have : Fact p.Prime := ⟨hp⟩
  let K := S.comap (QuotientGroup.mk' H)
  let π : K →* Plane p := e.toMonoidHom.comp ((QuotientGroup.mk' H).subgroupComap S)
  have hπ : Function.Surjective π :=
    e.surjective.comp ((QuotientGroup.mk' H).subgroupComap_surjective S
      (QuotientGroup.mk'_surjective H))
  have he : π.ker.map K.subtype = H := by
    have he' : π.ker = ((QuotientGroup.mk' H).subgroupComap S).ker := by
      ext x
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
      exact map_eq_one_iff e e.injective
    rw [he']
    exact pulled_kernel H S
  have hb : pre π ⊥ = H := he
  have hlt (L : Line p) : H < pre π L.val := by
    have hne : L.val ≠ ⊥ := fun h => hp.ne_one (by rw [← L.property, h, card_bot])
    exact he ▸ kernel_lt_comap π hπ L.val hne
  have hK : H < K := by
    have hne : (⊤ : Subgroup (Plane p)) ≠ ⊥ := top_ne_bot
    exact he ▸ (kernel_lt_comap π hπ ⊤ hne).trans_le (map_subtype_le _)
  have h := hf.plane K p π hπ
  rw [hb, hm K hK, mul_zero, add_zero, Finset.sum_eq_zero (fun L _ => hm _ (hlt L))] at h
  exact hH h


private theorem exists_cyclic_subgroup {Q : Type*} [Group Q] [Finite Q] [IsCyclic Q]
    {d : ℕ} (h : d ∣ Nat.card Q) : ∃ A : Subgroup Q, Nat.card A = d := by
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Q)
  rw [← orderOf_eq_card_of_zpowers_eq_top hx] at h
  exact ⟨zpowers (x ^ (orderOf x / d)), (Nat.card_zpowers _).trans
    (orderOf_pow_orderOf_div (orderOf_pos x).ne' h)⟩

private theorem prime_or_four {n : ℕ} (hn : 2 < n) :
    ∃ d : ℕ, d ∣ n ∧ ((d.Prime ∧ d ≠ 2) ∨ d = 4) := by
  by_cases h : 2 ∣ n
  · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n / 2 ≠ 1 by omega)
    by_cases h2 : p = 2
    · subst p
      exact ⟨4, by omega, Or.inr rfl⟩
    exact ⟨p, hd.trans (Nat.div_dvd_of_dvd h), Or.inl ⟨hp, h2⟩⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  exact ⟨p, hd, Or.inl ⟨hp, fun he => h (he ▸ hd)⟩⟩


/-- A maximal nonzero entry has cyclic quotient and the divisibility needed to remove it
by a real representation with this kernel. -/
theorem maximal_support (hf : IsBorelSmith f) (hH : f H ≠ 0) (hm : ∀ K, H < K → f K = 0) :
    IsCyclic (G ⧸ H) ∧ (if H.index ≤ 2 then (1 : ℤ) else 2) ∣ f H := by
  have hc := cyclic_quotient_of_maximal hf hH hm
  refine ⟨hc, ?_⟩
  split
  · exact one_dvd _
  rename_i hi
  obtain ⟨d, hd, hd'⟩ := prime_or_four (Nat.lt_of_not_ge hi)
  obtain ⟨S, hs⟩ := exists_cyclic_subgroup (Q := G ⧸ H) hd
  let K := S.comap (QuotientGroup.mk' H)
  let π : K →* S := (QuotientGroup.mk' H).subgroupComap S
  have hp := (QuotientGroup.mk' H).subgroupComap_surjective S (QuotientGroup.mk'_surjective H)
  have he : π.ker.map K.subtype = H := pulled_kernel H S
  let e := QuotientGroup.quotientKerEquivOfSurjective π hp
  have hcard : Nat.card (K ⧸ π.ker) = d := (Nat.card_congr e.toEquiv).trans hs
  rcases hd' with ⟨hdp, hn⟩ | rfl
  · have hne : (⊤ : Subgroup S) ≠ ⊥ := by
      intro h
      exact hdp.ne_one (by rw [← hs, ← Subgroup.card_top (G := S), h, card_bot])
    have hlt : H < K := he ▸ (kernel_lt_comap π hp ⊤ hne).trans_le (map_subtype_le _)
    have ho := hf.odd K π.ker (by rw [index_eq_card, hcard]; exact hdp)
      (by rw [index_eq_card, hcard]; exact hn)
    rwa [he, hm _ hlt, sub_zero] at ho
  · have hcyc : IsCyclic (K ⧸ π.ker) := isCyclic_of_surjective e.symm e.symm.surjective
    obtain ⟨L, hL⟩ := exists_cyclic_subgroup (Q := K ⧸ π.ker)
      (show 2 ∣ Nat.card (K ⧸ π.ker) by rw [hcard]; decide)
    have hne : L ≠ ⊥ := fun h => by rw [h, card_bot] at hL; contradiction
    have hlt := kernel_lt_comap (QuotientGroup.mk' π.ker)
      (QuotientGroup.mk'_surjective π.ker) L hne
    rw [QuotientGroup.ker_mk', he] at hlt
    have ho := hf.four K π.ker hcard hcyc L hL
    rwa [he, hm _ hlt, sub_zero] at ho

end TopComb.BorelSmith
