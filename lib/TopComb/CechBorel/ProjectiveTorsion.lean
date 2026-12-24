module

public import TopComb.CechBorel.ProjectiveIntegral
public import TopComb.CechBorel.ProjectivePGroup

/-!
# Torsion in the cohomology of fixed sets

* `TopComb.Cech.tsum_rank_pGroup_le`: `∑ rk Ȟⁱ(X^Q, A^Q) ≤ ∑ rk Ȟⁱ(X, A)` for a finite `p`-group `Q`
  (G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
  Theorem III.7.9, applied inductively);
* `TopComb.Cech.torsion_free_of_tsum_rank_le`: if `Ȟ^*(Y; ℤ)` is finitely generated without
  `q`-torsion and `∑ rk_p Ȟⁱ(Y; ℤ_p) ≤ ∑ rk_q Ȟⁱ(Y; ℤ_q)`, then `Ȟ^*(Y; ℤ)` has no `p`-torsion
  (*loc. cit.*, pp. 393–394);
* `TopComb.Cech.torsion_free_of_isClopen`, `TopComb.Cech.cohomologyFG_of_isClopen`: open and closed
  subsets.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum MulAction Set
open scoped Pointwise

universe u

namespace TopComb.Cech

/- The cohomology groups with integral coefficients carry the `ℤ`-module structure of
`ModuleCat ℤ`. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra

section Ranks

variable {p : ℕ} [Fact p.Prime]

/-- A sum over all degrees, as a sum over the degrees `≥ 0`. -/
theorem tsum_Ici_zero (f : ℕ → ℕ∞) : ∑' j : Set.Ici 0, f j = ∑' j, f j := by
  rw [show (Set.Ici 0 : Set ℕ) = univ from eq_univ_of_forall fun _ => Nat.zero_le _]
  exact tsum_univ f

/-- **Floyd's rank inequality for `p`-groups, by induction on the order.** -/
theorem tsum_rank_pGroup_le_of_card (m : ℕ) : ∀ {G : Type} [Group G] [Finite G], Nat.card G = m →
    IsPGroup p G → ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
      [MulAction G X] [ContinuousConstSMul G X] (M : ModuleCat.{u} (ZMod p)), Finitistic X →
      ∀ {A : Set X}, IsClosed A → (∀ g : G, g • A ⊆ A) →
      ∑' j, rankENat (ZMod p) (fixedPointsCohomology G X p M A j) ≤
        ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} X A M j) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G _ _ hm hG X _ _ _ _ _ M hX A hAc hA
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · exact (tsum_rankENat_cohomology_homeomorph M (fixedPointsHomeomorphOfSubsingleton G X)
      rfl).symm.le
  · obtain ⟨H, hHn, hHp⟩ := Smith.exists_normal_subgroup_card_eq_prime hG
    obtain ⟨h₀, hh₀⟩ := (isCyclic_of_prime_card hHp).exists_generator
    have hAH : ∀ h : H, h • A ⊆ A := fun h => hA h
    have hp := (Fact.out : p.Prime).two_le
    have h1 := floyd_rank_inequality hAH M hAc hHp hh₀ hX (i := 1) le_rfl (by omega) 0
    rw [tsum_Ici_zero (fun j => rankENat (ZMod p) (fixedPointsCohomology H X p M A j)),
      tsum_Ici_zero (fun j => rankENat (ZMod p) (cohomology PUnit.{1} X A M j))] at h1
    have hA₁ : ∀ q : G ⧸ H, q • (Subtype.val ⁻¹' A : Set (fixedPoints H X)) ⊆
        Subtype.val ⁻¹' A := fun q => by
      induction q using QuotientGroup.induction_on with | H g => ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hA g ⟨x.1, hx, rfl⟩
    have h2 := ih _ (hm ▸ card_quotient_lt_of_card_eq_prime H hHp) rfl
      (hG.to_quotient H) M hX.fixedPoints (hAc.preimage continuous_subtype_val) hA₁
    exact (tsum_rankENat_cohomology_homeomorph M (fixedPointsQuotientHomeomorph X H) rfl).le.trans
      (h2.trans (le_add_self.trans h1))

/-- **Floyd's rank inequality for `p`-groups** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem III.7.9 (p. 144), applied inductively as on p. 394). Let a finite `p`-group `G`
act on the finitistic space `X` and let `A ⊆ X` be closed and invariant. Then
`∑ᵢ rk Ȟⁱ(X^G, A^G) ≤ ∑ᵢ rk Ȟⁱ(X, A)`. -/
theorem tsum_rank_pGroup_le {G : Type} [Group G] [Finite G] (hG : IsPGroup p G) {X : Type u}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (M : ModuleCat.{u} (ZMod p)) (hX : Finitistic X) {A : Set X}
    (hAc : IsClosed A) (hA : ∀ g : G, g • A ⊆ A) :
    ∑' j, rankENat (ZMod p) (fixedPointsCohomology G X p M A j) ≤
      ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} X A M j) :=
  tsum_rank_pGroup_le_of_card _ rfl hG M hX hAc hA

/-- The total rank of a cohomology projective space. -/
theorem tsum_rank_eq_finrank {Y : Type u} [TopologicalSpace Y] {N : ℕ}
    (hN : ∀ i ≥ N, Subsingleton (CohomologyGroup (ZMod p) Y i))
    [∀ i, FiniteDimensional (ZMod p) (CohomologyGroup (ZMod p) Y i)] :
    ∑' j, rankENat (ZMod p) (CohomologyGroup (ZMod p) Y j) =
      (Module.finrank (ZMod p) (CohomologyRing (ZMod p) Y) : ℕ∞) := by
  rw [tsum_eq_sum (s := Finset.range N) fun i hi => by
    have := hN i (not_lt.1 fun h => hi (Finset.mem_range.2 h))
    exact rankENat_eq_zero, finrank_eq_sum_of_bounded hN, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => rankENat_eq_finrank

end Ranks

section Torsion

variable {Y : Type u} [TopologicalSpace Y]

/-- **No `p`-torsion from ranks** (Bredon, *Introduction to Compact Transformation Groups*,
pp. 393–394). Let `Ȟ^*(Y; ℤ)` be finitely generated without `q`-torsion. If
`∑ rk_p Ȟⁱ(Y; ℤ_p) ≤ ∑ rk_q Ȟⁱ(Y; ℤ_q)`, then `Ȟ^*(Y; ℤ)` has no `p`-torsion. -/
theorem torsion_free_of_tsum_rank_le (h : CohomologyFG Y ∅ intCoeff.{u}) (p q : ℕ)
    [Fact p.Prime] [Fact q.Prime]
    (hq : ∀ i (x : CohomologyGroup ℤ Y i), q • x = 0 → x = 0)
    (hle : ∑' j, rankENat (ZMod p) (CohomologyGroup (ZMod p) Y j) ≤
      ∑' j, rankENat (ZMod q) (CohomologyGroup (ZMod q) Y j)) (i : ℕ)
    (x : CohomologyGroup ℤ Y i) (hx : p • x = 0) : x = 0 := by
  have hf : ∀ i, Module.Finite ℤ (CohomologyGroup ℤ Y i) := h.1
  obtain ⟨N₀, hN₀⟩ := h.2
  obtain ⟨N₁, hN₁⟩ := (gradedFG_cohomology_mod p h).2
  obtain ⟨N₂, hN₂⟩ := (gradedFG_cohomology_mod q h).2
  let N := N₀ + N₁ + N₂ + 1
  have hfp : ∀ i, FiniteDimensional (ZMod p) (CohomologyGroup (ZMod p) Y i) :=
    (gradedFG_cohomology_mod p h).1
  have hfq : ∀ i, FiniteDimensional (ZMod q) (CohomologyGroup (ZMod q) Y i) :=
    (gradedFG_cohomology_mod q h).1
  have hp : ∀ i ≥ N, Subsingleton (CohomologyGroup (ZMod p) Y i) := fun i hi =>
    hN₁ i (by omega)
  have hq' : ∀ i ≥ N, Subsingleton (CohomologyGroup (ZMod q) Y i) := fun i hi =>
    hN₂ i (by omega)
  rw [tsum_rank_eq_finrank hp, tsum_rank_eq_finrank hq', finrank_eq_sum_of_bounded hp,
    finrank_eq_sum_of_bounded hq'] at hle
  replace hle := Nat.cast_le.1 hle
  choose t ht using fun i => exists_card_ker_nsmul_eq_pow (CohomologyGroup ℤ Y i) p
  have hd : ∀ i, Module.finrank (ZMod p) (CohomologyGroup (ZMod p) Y i) =
      Module.finrank ℤ (CohomologyGroup ℤ Y i) + t i + t (i + 1) := by
    intro i
    have h1 := card_cohomology_mod p h i
    have h2 : Nat.card (CohomologyGroup (ZMod p) Y i) =
        p ^ (Module.finrank ℤ (CohomologyGroup ℤ Y i) + t i + t (i + 1)) := by
      rw [pow_add, pow_add, ← ht, ← ht]
      exact h1
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at h2
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le h2
  rw [Finset.sum_congr rfl fun i _ => hd i,
    Finset.sum_congr rfl fun i _ => finrank_mod_eq_finrank_int q h hq i, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at hle
  by_cases hi : i < N
  · have h1 : t i ≤ ∑ i ∈ Finset.range N, t i :=
      Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
    have h2 : t i = 0 := by omega
    have h3 := ht i
    rw [h2, pow_zero] at h3
    have h4 := (Nat.card_eq_one_iff_unique.1 h3).1
    exact congrArg Subtype.val (h4.elim
      (⟨x, hx⟩ : (nsmulAddMonoidHom (α := CohomologyGroup ℤ Y i) p).ker) 0)
  · exact (hN₀ i (by omega)).elim _ _

/-- A nonempty open and closed subset is a retract. -/
theorem exists_retraction_of_isClopen {U : Set Y} (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ r : Y → U, Continuous r ∧ r ∘ Subtype.val = id := by
  classical
  obtain ⟨u₀, hu₀⟩ := hne
  refine ⟨fun y => if h : y ∈ U then ⟨y, h⟩ else ⟨u₀, hu₀⟩, ?_, funext fun u => dite_eq_left u.2⟩
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ U
  · refine ContinuousOn.continuousAt (s := U) ?_ (hU.isOpen.mem_nhds hy)
    refine continuousOn_iff_continuous_domRestrict.2 (continuous_id.congr fun u => ?_)
    exact (dite_eq_left (c := u.1 ∈ U) (t := fun h => (⟨u.1, h⟩ : U)) u.2).symm
  · refine ContinuousOn.continuousAt (s := Uᶜ) ?_ (hU.compl.isOpen.mem_nhds hy)
    exact continuousOn_const.congr fun z hz => dite_eq_right hz

/-- Open and closed subsets inherit finite generation. -/
theorem cohomologyFG_of_isClopen (h : CohomologyFG Y ∅ intCoeff.{u}) {U : Set Y} (hU : IsClopen U)
    (hne : U.Nonempty) : CohomologyFG U ∅ intCoeff.{u} := by
  obtain ⟨hf, N, hN⟩ := h
  have hs := surjective_groupMap_of_isClopen (R := ℤ) hU hne
  refine ⟨fun i => ?_, N, fun i hi => ?_⟩
  · have := hf i
    exact Module.Finite.of_surjective _ (hs i)
  · have := hN i hi
    exact (hs i).subsingleton

/-- Open and closed subsets inherit the absence of torsion. -/
theorem torsion_free_of_isClopen {p : ℕ}
    (h : ∀ i (x : CohomologyGroup ℤ Y i), p • x = 0 → x = 0) {U : Set Y} (hU : IsClopen U)
    (hne : U.Nonempty) (i : ℕ) (x : CohomologyGroup ℤ U i) (hx : p • x = 0) : x = 0 := by
  obtain ⟨r, hr, hri⟩ := exists_retraction_of_isClopen hU hne
  have h1 : groupMap hr i x = 0 := h i _ (by rw [← map_nsmul, hx, map_zero])
  have h2 : ∀ (f : U → U) (hf : Continuous f), f = id → groupMap hf i x = x := by
    rintro f hf rfl
    exact groupMap_id hf x
  rw [← h2 _ (hr.comp continuous_subtype_val) hri, groupMap_comp continuous_subtype_val hr, h1,
    map_zero]

end Torsion

end TopComb.Cech
