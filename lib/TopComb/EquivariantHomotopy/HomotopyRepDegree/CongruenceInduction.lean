module

public import TopComb.GCW.HopfTheorem.DegreeImage
public import Mathlib.GroupTheory.Sylow

/-!
# Congruences between the degrees on fixed sets: the induction

Let `G` be a finite group. For all subgroups `U` of `G` consider the functions `H ↦ d(f^H)` of the
`U`-maps `f` between two spaces. The structure `TopComb.DegreeSystem` contains the properties of
these functions which follow from the equivariant Hopf theorem, and
`TopComb.DegreeSystem.exists_basis_element` is the induction in the proof of tom Dieck,
*Transformation Groups*, II(4.19)(ii), pp. 131–132: for every isotropy group `H` there is a function
`e(H)` with value `|WH|` at `H` which vanishes at the isotropy groups that are not subconjugate to
`H` and all of whose values are divisible by `|WH|`.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb

variable {G : Type} [Group G]

/-- The order of `N_U(K)/K` for subgroups `K ≤ U` of `G`. -/
def weylCard (U K : Subgroup G) : ℕ := K.relIndex (U ⊓ Subgroup.normalizer (K : Set G))

/-- The group `L` is conjugate to a subgroup of `H` by an element of `U`. -/
def IsSubconj (U L H : Subgroup G) : Prop := ∃ u ∈ U, mapConjSubgroup u L ≤ H

/-- The properties of the degree functions of the `U`-maps between two `G`-spaces, `U ≤ G`, which
follow from the equivariant Hopf theorem. The set `iso U` is the set of isotropy groups of `U`, and
`S U` is the group of functions on the subgroups of `G` whose values at the subgroups of `U` are the
degrees of a `U`-map. -/
structure DegreeSystem (iso : Subgroup G → Set (Subgroup G))
    (S : Subgroup G → AddSubgroup (Subgroup G → ℤ)) : Prop where
  le_of_iso {U K} : K ∈ iso U → K ≤ U
  iso_restrict {U V K} : K ∈ iso U → K ≤ V → V ≤ U → K ∈ iso V
  antitone {U V} : V ≤ U → S U ≤ S V
  conj {U K z u} : K ∈ iso U → z ∈ S U → u ∈ U →
    mapConjSubgroup u K ∈ iso U ∧
      (z (mapConjSubgroup u K)).natAbs = (z K).natAbs
  exists_iso {U K} : K ≤ U → ∃ M ∈ iso U, K ≤ M ∧ ∀ z ∈ S U, z M ∣ z K
  dvd {U K z} : K ∈ iso U → z ∈ S U → (∀ L ∈ iso U, K < L → z L = 0) → (weylCard U K : ℤ) ∣ z K
  exists_mem {U K} : K ∈ iso U → ∃ e ∈ S U, e K = weylCard U K ∧
    ∀ L ∈ iso U, ¬ IsSubconj U L K → e L = 0

/-- Subconjugation is transitive. -/
theorem IsSubconj.trans {U L K H : Subgroup G} (h : IsSubconj U L K) (h' : IsSubconj U K H) :
    IsSubconj U L H := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨v, hv, h'⟩ := h'
  exact ⟨v * u, U.mul_mem hv hu, by
    rw [mapConjSubgroup_mul]
    exact (mapConjSubgroup_mono v h).trans h'⟩

/-- Every group is subconjugate to itself. -/
theorem IsSubconj.refl (U L : Subgroup G) : IsSubconj U L L :=
  ⟨1, U.one_mem, (mapConjSubgroup_one L).le⟩

section Finite

variable [Finite G]

/-- If `L` is subconjugate to `H`, then `|L| ≤ |H|`. -/
theorem IsSubconj.card_le {U L H : Subgroup G} (h : IsSubconj U L H) :
    Nat.card L ≤ Nat.card H := by
  obtain ⟨u, -, h⟩ := h
  exact (card_mapConjSubgroup u L).symm.le.trans (Subgroup.card_le_of_le h)

/-- If `L` is subconjugate to `H` and `|H| ≤ |L|`, the groups are conjugate. -/
theorem IsSubconj.exists_eq {U L H : Subgroup G} (h : IsSubconj U L H)
    (hc : Nat.card H ≤ Nat.card L) : ∃ u ∈ U, mapConjSubgroup u L = H := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, hu, Subgroup.eq_of_le_of_card_ge h (hc.trans (card_mapConjSubgroup u L).symm.le)⟩

/-- Induction over the subgroups of a finite group in the order of decreasing cardinality. -/
theorem decreasing_induction {Q : Set (Subgroup G) → Prop} (h0 : Q ∅)
    (h : ∀ (F : Set (Subgroup G)) (K : Subgroup G), K ∉ F →
      (∀ L : Subgroup G, Nat.card K < Nat.card L → L ∈ F) →
      (∀ L ∈ F, Nat.card K ≤ Nat.card L) → Q F → Q (insert K F)) : Q univ := by
  suffices hk : ∀ (k : ℕ) (F : Set (Subgroup G)), Fᶜ.ncard = k →
      (∀ L ∈ F, ∀ M : Subgroup G, Nat.card L < Nat.card M → M ∈ F) → Q F → Q univ from
    hk _ ∅ rfl (fun _ h ↦ absurd h (notMem_empty _)) h0
  intro k
  induction k with
  | zero =>
    intro F hF _ hQ
    rw [ncard_eq_zero, compl_empty_iff] at hF
    exact hF ▸ hQ
  | succ k ih =>
    intro F hF hup hQ
    have hne : Fᶜ.Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨K, hK, hmax⟩ := exists_max_image Fᶜ (fun L ↦ Nat.card L) (toFinite _) hne
    have h1 (L : Subgroup G) (hL : Nat.card K < Nat.card L) : L ∈ F := by
      by_contra h
      exact (hmax L h).not_gt hL
    refine ih (insert K F) ?_ ?_ (h F K hK h1 (fun L hL ↦ ?_) hQ)
    · rw [← union_singleton, compl_union, ← Set.sdiff_eq, ncard_sdiff_singleton_of_mem hK, hF,
        Nat.add_sub_cancel]
    · rintro L (rfl | hL) M hM
      · exact .inr (h1 M hM)
      · exact .inr (hup L hL M hM)
    · by_contra hc
      exact hK (hup L hL K (not_le.mp hc))

end Finite

/-- The index of `A` in the preimage of a subgroup `Q` of `N/A` is the order of `Q`. -/
theorem relIndex_comap_mk {N : Type*} [Group N] (A : Subgroup N) [A.Normal] (Q : Subgroup (N ⧸ A)) :
    A.relIndex (Q.comap (QuotientGroup.mk' A)) = Nat.card Q := by
  have h1 (B : Subgroup N) (hB : B = (⊥ : Subgroup (N ⧸ A)).comap (QuotientGroup.mk' A)) :
      B.relIndex (Q.comap (QuotientGroup.mk' A)) = Nat.card Q := by
    rw [hB, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective _), Subgroup.relIndex_bot_left]
  exact h1 A (by rw [MonoidHom.comap_bot, QuotientGroup.ker_mk'])

/-- If every prime power dividing `a` and `b` divides `x`, then `a` divides `x + c b` for some
integer `c`. -/
theorem exists_dvd_add_mul {a b : ℕ} {x : ℤ}
    (h : ∀ p k : ℕ, p.Prime → p ^ k ∣ a → p ^ k ∣ b → ((p ^ k : ℕ) : ℤ) ∣ x) :
    ∃ c : ℤ, (a : ℤ) ∣ x + c * b := by
  have h1 : a.gcd b ∣ x.natAbs := (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hk ↦
    Int.natCast_dvd.mp (h p k hp (hk.trans (Nat.gcd_dvd_left _ _))
      (hk.trans (Nat.gcd_dvd_right _ _)))
  obtain ⟨m, hm⟩ := Int.natCast_dvd.mpr h1
  refine ⟨-(m * Nat.gcdB a b), m * Nat.gcdA a b, ?_⟩
  rw [hm, Nat.gcd_eq_gcd_ab]
  ring

namespace DegreeSystem

variable [Finite G] {iso : Subgroup G → Set (Subgroup G)}
  {S : Subgroup G → AddSubgroup (Subgroup G → ℤ)} (h : DegreeSystem iso S)
include h

/-- The conclusion of the induction for the subgroup `U` and one isotropy group `H`. -/
def HasElement (iso : Subgroup G → Set (Subgroup G))
    (S : Subgroup G → AddSubgroup (Subgroup G → ℤ)) (U H : Subgroup G) : Prop :=
  ∃ e ∈ S U, e H = weylCard U H ∧ (∀ L ∈ iso U, ¬ IsSubconj U L H → e L = 0) ∧
    ∀ L ∈ iso U, (weylCard U H : ℤ) ∣ e L

/-- If the values of a degree function at the isotropy groups larger than `K` are divisible by `q`,
one can make them zero without changing the value at `K` modulo `q`. -/
theorem exists_vanishing {V K : Subgroup G} (hV : ∀ H ∈ iso V, HasElement iso S V H)
    (hK : K ∈ iso V) {q : ℤ} {z : Subgroup G → ℤ} (hz : z ∈ S V)
    (hq : ∀ L ∈ iso V, K < L → q ∣ z L) :
    ∃ z' ∈ S V, q ∣ z' K - z K ∧ ∀ L ∈ iso V, K < L → z' L = 0 := by
  suffices hs : ∃ z' ∈ S V, q ∣ z' K - z K ∧ (∀ L ∈ iso V, K < L → q ∣ z' L) ∧
      ∀ L ∈ (univ : Set (Subgroup G)), L ∈ iso V → K < L → z' L = 0 by
    obtain ⟨z', h1, h2, -, h3⟩ := hs
    exact ⟨z', h1, h2, fun L ↦ h3 L trivial⟩
  refine decreasing_induction (Q := fun F ↦ ∃ z' ∈ S V, q ∣ z' K - z K ∧
    (∀ L ∈ iso V, K < L → q ∣ z' L) ∧ ∀ L ∈ F, L ∈ iso V → K < L → z' L = 0)
    ⟨z, hz, by simp, hq, fun _ h ↦ absurd h (notMem_empty _)⟩ ?_
  rintro F M hMF hlt hle ⟨z', hz', h1, h2, h3⟩
  by_cases hM : M ∈ iso V ∧ K < M ∧ z' M ≠ 0
  · obtain ⟨hM, hKM, hne⟩ := hM
    obtain ⟨c, hc⟩ := h.dvd hM hz' fun L hL hML ↦
      h3 L (hlt L (card_lt_of_lt hML)) hL (hKM.trans hML)
    obtain ⟨e, he, heM, he0, hed⟩ := hV M hM
    have hqe (L : Subgroup G) (hL : L ∈ iso V) : q ∣ c * e L := by
      refine (h2 M hM hKM).trans ?_
      rw [hc, mul_comm]
      exact mul_dvd_mul_left c (hed L hL)
    refine ⟨z' - c • e, (S V).sub_mem hz' ((S V).zsmul_mem he c), ?_, fun L hL hKL ↦ ?_, ?_⟩
    · have := (h1.sub (hqe K hK))
      rwa [show (z' - c • e) K - z K = z' K - z K - c * e K by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring]
    · exact (h2 L hL hKL).sub (hqe L hL)
    · rintro L (rfl | hLF) hL hKL
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heM, hc]
        ring
      · have hn : ¬ IsSubconj V L M := fun hLM ↦ by
          obtain ⟨u, hu, hu'⟩ := hLM.exists_eq (hle L hLF)
          have h4 := (h.conj hL hz' hu).2
          rw [hu', h3 L hLF hL hKL] at h4
          exact hne (Int.natAbs_eq_zero.mp h4)
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he0 L hL hn, h3 L hLF hL hKL]
        ring
  · refine ⟨z', hz', h1, h2, ?_⟩
    rintro L (rfl | hLF) hL hKL
    · by_contra hne
      exact hM ⟨hL, hKL, hne⟩
    · exact h3 L hLF hL hKL

/-- **The step for `p`-groups.** Suppose that `K` is normal in `V` and that the values of a degree
function of `V` at the isotropy groups larger than `K` are divisible by `|V/K|`. Then so is the
value at `K`. -/
theorem dvd_of_normal {V K : Subgroup G} (hV : ∀ H ∈ iso V, HasElement iso S V H)
    (hK : K ∈ iso V) (hn : V ≤ Subgroup.normalizer (K : Set G)) {z : Subgroup G → ℤ} (hz : z ∈ S V)
    (hq : ∀ L ∈ iso V, K < L → (K.relIndex V : ℤ) ∣ z L) : (K.relIndex V : ℤ) ∣ z K := by
  obtain ⟨z', hz', h1, h2⟩ := h.exists_vanishing hV hK hz hq
  have h3 := h.dvd hK hz' h2
  rw [weylCard, inf_eq_left.mpr hn] at h3
  simpa using h3.sub h1

/-- **tom Dieck II(4.19)(ii), the induction.** For every subgroup `U` and every isotropy group `H`
of `U` there is an element of `S U` with value `|N_U(H)/H|` at `H` which vanishes at the isotropy
groups that are not subconjugate to `H`, and all of whose values are divisible by `|N_U(H)/H|`. -/
theorem exists_basis_element (U H : Subgroup G) (hH : H ∈ iso U) : HasElement iso S U H := by
  induction hN : Nat.card U using Nat.strong_induction_on generalizing U H with
  | _ N ih =>
  subst hN
  suffices hs : ∃ e ∈ S U, e H = weylCard U H ∧ (∀ L ∈ iso U, ¬ IsSubconj U L H → e L = 0) ∧
      ∀ L ∈ (univ : Set (Subgroup G)), L ∈ iso U → (weylCard U H : ℤ) ∣ e L by
    obtain ⟨e, h1, h2, h3, h4⟩ := hs
    exact ⟨e, h1, h2, h3, fun L ↦ h4 L trivial⟩
  refine decreasing_induction (Q := fun F ↦ ∃ e ∈ S U, e H = weylCard U H ∧
    (∀ L ∈ iso U, ¬ IsSubconj U L H → e L = 0) ∧
      ∀ L ∈ F, L ∈ iso U → (weylCard U H : ℤ) ∣ e L) ?_ ?_
  · obtain ⟨e, h1, h2, h3⟩ := h.exists_mem hH
    exact ⟨e, h1, h2, h3, fun _ h ↦ absurd h (notMem_empty _)⟩
  rintro F K hKF hlt hle ⟨e, he, heH, he0, hed⟩
  by_cases hK : K ∈ iso U ∧ ¬ (weylCard U H : ℤ) ∣ e K
  swap
  · refine ⟨e, he, heH, he0, ?_⟩
    rintro L (rfl | hLF) hL
    · by_contra hne
      exact hK ⟨hL, hne⟩
    · exact hed L hLF hL
  obtain ⟨hK, hnd⟩ := hK
  have hKU := h.le_of_iso hK
  -- `K` is conjugate to a proper subgroup of `H`
  have hKH : IsSubconj U K H := by
    by_contra hc
    exact hnd (he0 K hK hc ▸ dvd_zero _)
  have hcard : Nat.card K < Nat.card H := by
    by_contra hc
    obtain ⟨u, hu, hu'⟩ := hKH.exists_eq (not_lt.mp hc)
    have h1 := (h.conj hK he hu).2
    rw [hu', heH] at h1
    exact hnd (Int.natCast_dvd.mpr (h1.symm ▸ dvd_rfl))
  -- the greatest common divisor of `|WH|` and `|WK|` divides the value at `K`
  obtain ⟨c, hc⟩ := exists_dvd_add_mul (a := weylCard U H) (b := weylCard U K) (x := e K)
    fun p k hp h1 h2 ↦ by
      have := Fact.mk hp
      let N := U ⊓ Subgroup.normalizer (K : Set G)
      have hKN : K ≤ N := le_inf hKU Subgroup.le_normalizer
      have hnN : (K.subgroupOf N).Normal :=
        (Subgroup.normal_subgroupOf_iff_le_normalizer hKN).mpr inf_le_right
      obtain ⟨Q, hQ⟩ := Sylow.exists_subgroup_card_pow_prime (G := N ⧸ K.subgroupOf N) p
        (n := k) h2
      let V := (Q.comap (QuotientGroup.mk' (K.subgroupOf N))).map N.subtype
      have hVN : V ≤ N := Subgroup.map_subtype_le _
      have hVU : V ≤ U := hVN.trans inf_le_left
      have hKV : K ≤ V := fun x hx ↦ by
        refine Subgroup.mem_map.mpr ⟨⟨x, hKN hx⟩, ?_, rfl⟩
        rw [Subgroup.mem_comap, show QuotientGroup.mk' (K.subgroupOf N) ⟨x, hKN hx⟩ = 1 from
          (QuotientGroup.eq_one_iff _).mpr hx]
        exact Q.one_mem
      have hind : K.relIndex V = p ^ k := by
        have h3 : K.map (MonoidHom.id G) = (K.subgroupOf N).map N.subtype := by
          rw [Subgroup.map_id, Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hKN]
        rw [Subgroup.map_id] at h3
        have h5 := (relIndex_comap_mk (K.subgroupOf N) Q).trans hQ
        rw [← h5]
        conv_lhs => rw [h3]
        exact Subgroup.relIndex_map_map_of_injective _ _ N.subtype_injective
      have hVlt : Nat.card V < Nat.card U := by
        have h3 := Subgroup.relIndex_mul_card K V
        rw [inf_eq_left.mpr hKV] at h3
        have h4 : p ^ k ≤ weylCard U H := Nat.le_of_dvd
          (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)) h1
        have hHN : H ≤ U ⊓ Subgroup.normalizer (H : Set G) :=
          le_inf (h.le_of_iso hH) Subgroup.le_normalizer
        have h5 := Subgroup.relIndex_mul_card H (U ⊓ Subgroup.normalizer (H : Set G))
        rw [inf_eq_left.mpr hHN] at h5
        have h6 := Subgroup.card_le_of_le
          (inf_le_left : U ⊓ Subgroup.normalizer (H : Set G) ≤ U)
        have h7 : 0 < p ^ k := pow_pos hp.pos k
        calc Nat.card V = p ^ k * Nat.card K := by rw [← h3, hind]
          _ < p ^ k * Nat.card H := Nat.mul_lt_mul_of_pos_left hcard h7
          _ ≤ weylCard U H * Nat.card H := Nat.mul_le_mul_right _ h4
          _ ≤ Nat.card U := h5.le.trans h6
      rw [← hind]
      refine h.dvd_of_normal (fun M hM ↦ ih _ hVlt V M hM rfl) (h.iso_restrict hK hKV hVU)
        (hVN.trans inf_le_right) (h.antitone hVU he) fun L hL hKL ↦ ?_
      obtain ⟨M, hM, hLM, hz⟩ := h.exists_iso ((h.le_of_iso hL).trans hVU)
      rw [hind]
      refine ((Int.natCast_dvd_natCast.mpr h1).trans (hed M (hlt M ?_) hM)).trans (hz e he)
      exact card_lt_of_lt (hKL.trans_le hLM)
  obtain ⟨f, hf, hfK, hf0⟩ := h.exists_mem hK
  refine ⟨e + c • f, (S U).add_mem he ((S U).zsmul_mem hf c), ?_, fun L hL hLH ↦ ?_, ?_⟩
  · simp [heH, hf0 H hH fun hc' ↦ hcard.not_ge hc'.card_le]
  · simp [he0 L hL hLH, hf0 L hL fun hc' ↦ hLH (hc'.trans hKH)]
  · rintro L (rfl | hLF) hL
    · simpa [hfK] using hc
    · have hn : ¬ IsSubconj U L K := fun hLK ↦ by
        obtain ⟨u, hu, hu'⟩ := hLK.exists_eq (hle L hLF)
        have h4 := (h.conj hL he hu).2
        rw [hu'] at h4
        exact hnd (Int.natCast_dvd.mpr (h4 ▸ Int.natCast_dvd.mp (hed L hLF hL)))
      simpa [hf0 L hL hn] using hed L hLF hL

end DegreeSystem

end TopComb
