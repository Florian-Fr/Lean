module

public import TopComb.SubgroupComplexes.SolvableCohenMacaulay

/-!
# Chains of elementary abelian subgroups of the subgroups of a group

For a group `G` and a subgroup `K` the augmented simplicial chain complex of the poset of the
nontrivial elementary abelian `p`-subgroups of `K` is treated as a subcomplex of one chain complex,
in which the vertices are the subgroups of `G`. The subgroups of `G` have an arbitrary linear order,
which gives the signs in the boundary maps.

* `TopComb.SubgroupComplexes.elementaryChains`: the chains of nontrivial elementary abelian
  `p`-subgroups of `K`, together with the empty chain.
* `TopComb.SubgroupComplexes.HasTopCycle`: there is a nonzero cycle on the chains with `r` elements.
* `TopComb.SubgroupComplexes.HasTopCycle.map`: an injective homomorphism maps such cycles to such
  cycles.
* `TopComb.SubgroupComplexes.acyc_elementaryChains_sup`: the reduced homology of the poset of the
  elementary abelian `p`-subgroups of `M A` vanishes below the top degree, if `M` is a normal
  solvable subgroup of order prime to `p` and `A` is an elementary abelian `p`-group. This is
  Quillen's theorem, see `TopComb.SubgroupComplexes.isConnBelow_elementaryAbove`.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial `p`-subgroups of a group*, Adv. Math.
  28 (1978), 101–128.
-/

@[expose] public section

open TopComb.SetChain TauCeti.AbstractSimplicialComplex TopologicalSpace

namespace TopComb.SubgroupComplexes

/-! ### Subgroups as vertices -/

/-- The subgroups of `G` as the vertices of a simplicial complex. This type has a linear order that
is not related to the inclusion of subgroups. -/
def SubgroupVertex (G : Type*) [Group G] : Type _ := Subgroup G

noncomputable instance (G : Type*) [Group G] : LinearOrder (SubgroupVertex G) :=
  (exists_linearOrder (SubgroupVertex G)).some

/-- The subgroup of a vertex. -/
def SubgroupVertex.sub {G : Type*} [Group G] (E : SubgroupVertex G) : Subgroup G := E

variable {p : ℕ} {G G' : Type*} [Group G] [Group G'] (R : Type*) [CommRing R]

/-- The image of a subgroup under a homomorphism. -/
def SubgroupVertex.map (f : G →* G') (E : SubgroupVertex G) : SubgroupVertex G' :=
  Subgroup.map f E

theorem SubgroupVertex.sub_map (f : G →* G') (E : SubgroupVertex G) :
    (E.map f).sub = E.sub.map f := rfl

theorem SubgroupVertex.map_injective {f : G →* G'} (hf : Function.Injective f) :
    Function.Injective (SubgroupVertex.map f) := Subgroup.map_injective hf

variable (p) in
/-- The finite chains of nontrivial elementary abelian `p`-subgroups of `K`, including the empty
chain. -/
def elementaryChains (K : Subgroup G) : Set (Finset (SubgroupVertex G)) :=
  {s | (∀ E ∈ s, E.sub ≠ ⊥ ∧ IsElementaryAbelianSubgroup p E.sub ∧ E.sub ≤ K) ∧
    IsChain (fun E F => E.sub ≤ F.sub) (s : Set (SubgroupVertex G))}

theorem elementaryChains_mono {K L : Subgroup G} (h : K ≤ L) :
    elementaryChains p K ⊆ elementaryChains p L :=
  fun _ hs => ⟨fun E hE => ⟨(hs.1 E hE).1, (hs.1 E hE).2.1, (hs.1 E hE).2.2.trans h⟩, hs.2⟩

theorem image_mem_elementaryChains {f : G →* G'} (hf : Function.Injective f) {K : Subgroup G}
    {s : Finset (SubgroupVertex G)} (hs : s ∈ elementaryChains p K) :
    s.image (SubgroupVertex.map f) ∈ elementaryChains p (K.map f) := by
  constructor
  · intro E hE
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hE
    obtain ⟨h1, h2, h3⟩ := hs.1 F hF
    exact ⟨fun h => h1 ((Subgroup.map_eq_bot_iff_of_injective _ hf).1 h), h2.map f,
      Subgroup.map_mono h3⟩
  · rw [Finset.coe_image]
    rintro _ ⟨E, hE, rfl⟩ _ ⟨F, hF, rfl⟩ hne
    exact (hs.2 hE hF fun h => hne (congrArg _ h)).imp (Subgroup.map_mono ·) (Subgroup.map_mono ·)

theorem supp_elementaryChains_mono {K L : Subgroup G} (h : K ≤ L) {n : ℕ}
    {z : Finset (SubgroupVertex G) →₀ R} (hz : SetChain.supp R (elementaryChains p K) n z) :
    SetChain.supp R (elementaryChains p L) n z := by
  rw [supp_iff] at hz ⊢
  exact fun s hs => ⟨elementaryChains_mono h (hz s hs).1, (hz s hs).2⟩

theorem supp_map_elementaryChains {f : G →* G'} (hf : Function.Injective f) {K : Subgroup G}
    {n : ℕ} {z : Finset (SubgroupVertex G) →₀ R} (hz : SetChain.supp R (elementaryChains p K) n z) :
    SetChain.supp R (elementaryChains p (K.map f)) n (chainMap R (SubgroupVertex.map f) z) :=
  supp_chainMap R (SubgroupVertex.map_injective hf)
    (fun _ hs => image_mem_elementaryChains hf hs) hz

/-! ### Nonzero cycles -/

variable (p) in
/-- There is a nonzero cycle on the chains with `r` elements of nontrivial elementary abelian
`p`-subgroups of `K`. If the order of every elementary abelian `p`-subgroup of `K` divides `p ^ r`,
these chains have the greatest possible number of elements, and the cycle is a nonzero element of
the reduced homology in degree `r - 1`. -/
def HasTopCycle (K : Subgroup G) (r : ℕ) : Prop :=
  ∃ z : Finset (SubgroupVertex G) →₀ R, SetChain.supp R (elementaryChains p K) r z ∧ bd R z = 0 ∧
    z ≠ 0

variable {R}

theorem HasTopCycle.mono {K L : Subgroup G} (h : K ≤ L) {r : ℕ} (hK : HasTopCycle p R K r) :
    HasTopCycle p R L r := by
  obtain ⟨z, h1, h2, h3⟩ := hK
  exact ⟨z, supp_elementaryChains_mono R h h1, h2, h3⟩

theorem HasTopCycle.map {f : G →* G'} (hf : Function.Injective f) {K : Subgroup G} {r : ℕ}
    (hK : HasTopCycle p R K r) : HasTopCycle p R (K.map f) r := by
  obtain ⟨z, h1, h2, h3⟩ := hK
  refine ⟨chainMap R (SubgroupVertex.map f) z, supp_map_elementaryChains R hf h1, ?_, ?_⟩
  · rw [bd_chainMap R (SubgroupVertex.map_injective hf), h2, map_zero]
  · exact fun h => h3 (chainMap_injective R (SubgroupVertex.map_injective hf) (by rw [h, map_zero]))

/-- The empty chain is a cycle. -/
theorem hasTopCycle_zero [Nontrivial R] (K : Subgroup G) : HasTopCycle p R K 0 := by
  refine ⟨Finsupp.single ∅ 1, Finsupp.single_mem_supported R _ ⟨⟨by simp, by simp⟩, rfl⟩, ?_, ?_⟩
  · rw [bd_single_one, bdFace, Finset.sum_empty]
  · exact Finsupp.single_ne_zero.2 one_ne_zero

/-- A nonempty chain with `n` elements has an element of order at least `p ^ n`. -/
theorem exists_pow_le_natCard [Finite G] [Fact p.Prime] {K : Subgroup G}
    {s : Finset (SubgroupVertex G)} (hs : s ∈ elementaryChains p K) (hne : s.Nonempty) :
    ∃ E ∈ s, p ^ s.card ≤ Nat.card E.sub := by
  have hp : p.Prime := Fact.out
  have hpow (E : SubgroupVertex G) (hE : E ∈ s) : ∃ k, Nat.card E.sub = p ^ k :=
    (natCard_eq_pow_iff_isPGroup p).2 (hs.1 E hE).2.1.isPGroup
  obtain ⟨E, hE, hmax⟩ := s.exists_max_image (fun E => Nat.card E.sub) hne
  refine ⟨E, hE, ?_⟩
  obtain ⟨m, hm⟩ := hpow E hE
  rw [hm]
  refine Nat.pow_le_pow_right hp.pos ?_
  have key : s.card ≤ (Finset.Icc 1 m).card := by
    refine Finset.card_le_card_of_injOn (fun F => Nat.log p (Nat.card F.sub)) (fun F hF => ?_) ?_
    · obtain ⟨k, hk⟩ := hpow F hF
      have h1 : k ≠ 0 := by
        rintro rfl
        exact (hs.1 F hF).1 (Subgroup.card_eq_one.1 (by rw [hk, pow_zero]))
      have h2 : k ≤ m := (Nat.pow_le_pow_iff_right hp.one_lt).1 (by
        rw [← hk, ← hm]
        exact hmax F hF)
      simp only [hk, Nat.log_pow hp.one_lt, Finset.coe_Icc, Set.mem_Icc]
      omega
    · intro F hF F' hF' h
      obtain ⟨k, hk⟩ := hpow F hF
      obtain ⟨k', hk'⟩ := hpow F' hF'
      simp only [hk, hk', Nat.log_pow hp.one_lt] at h
      by_contra hne
      rcases hs.2 hF hF' hne with hle | hle
      · exact hne (Subgroup.eq_of_le_of_card_ge hle (hk'.trans (h ▸ hk.symm)).le)
      · exact hne (Subgroup.eq_of_le_of_card_ge hle (hk.trans (h ▸ hk'.symm)).le).symm
  simpa using key

/-! ### Vanishing of the homology below the top degree -/

section Acyclic

variable (R) [Fact p.Prime]

private theorem acyc_elementaryChains_top {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    {N : Subgroup G} [N.Normal] (hN : ¬ p ∣ Nat.card N)
    (hcomm : ∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ N) (hpow : ∀ g : G, g ^ p ∈ N) {r : ℕ}
    (hr : N.index = p ^ (r + 1)) : Acyc R (elementaryChains p (⊤ : Subgroup G)) r := by
  classical
  have hbot : IsElementaryAbelianSubgroup p (⊥ : Subgroup G) := by
    simp [IsElementaryAbelianSubgroup]
  have h1 := isConnBelow_elementaryAbove hN hcomm hpow hr hbot (e := 0) (by simp) (Nat.zero_le r)
  have h2 := isAcyclicBelow_of_isConnBelow (R := R)
    ((IsConnBelow.homeomorph_iff (Nerve.realizationHomeomorph _) _).1 h1)
  obtain ⟨o⟩ := exists_linearOrder (ElementaryAbove p (⊥ : Subgroup G))
  have h3 := h2 o r (by omega)
  let f : ElementaryAbove p (⊥ : Subgroup G) → SubgroupVertex G := fun F => F.1
  have hf : Function.Injective f := Subtype.val_injective
  refine (acyc_iff_of_image R hf fun t => ⟨fun ht => ?_, ?_⟩).2 h3
  · refine ⟨t.preimage f hf.injOn, ?_, ?_⟩
    · rcases (t.preimage f hf.injOn).eq_empty_or_nonempty with h | h
      · exact .inl h
      · refine .inr (mem_orderComplex_iff.2 ⟨h, fun E hE F hF hne => ?_⟩)
        exact ht.2 (Finset.mem_preimage.1 hE) (Finset.mem_preimage.1 hF) fun h => hne (hf h)
    · refine (Finset.image_preimage f t hf.injOn).trans (Finset.filter_true_of_mem fun E hE => ?_)
      exact ⟨⟨E, bot_lt_iff_ne_bot.2 (ht.1 E hE).1, (ht.1 E hE).2.1⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨fun E hE => ?_, ?_⟩
    · obtain ⟨F, _, rfl⟩ := Finset.mem_image.1 hE
      exact ⟨F.2.1.ne', F.2.2, le_top⟩
    · rcases hs with rfl | hs
      · simp
      · rw [Finset.coe_image]
        rintro _ ⟨E, hE, rfl⟩ _ ⟨F, hF, rfl⟩ hne
        exact (mem_orderComplex_iff.1 hs).2 hE hF fun h => hne (congrArg _ h)

omit [Fact p.Prime] in
/-- The elementary abelian subgroups of `K` as subgroups of `G`. -/
theorem acyc_elementaryChains_iff (K : Subgroup G) (j : ℕ) :
    Acyc R (elementaryChains p K) j ↔ Acyc R (elementaryChains p (⊤ : Subgroup K)) j := by
  classical
  let g (E : SubgroupVertex G) : SubgroupVertex K := E.sub.subgroupOf K
  refine acyc_iff_of_image R (S := elementaryChains p (⊤ : Subgroup K))
    (T := elementaryChains p K) (SubgroupVertex.map_injective K.subtype_injective) fun t =>
    ⟨fun ht => ⟨t.image g, ⟨fun E hE => ?_, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hE
    obtain ⟨h1, h2, h3⟩ := ht.1 F hF
    refine ⟨fun h => h1 ?_, h2.subgroupOf K, le_top⟩
    rw [← Subgroup.map_subgroupOf_eq_of_le h3]
    exact (Subgroup.map_eq_bot_iff_of_injective _ K.subtype_injective).2 h
  · rw [Finset.coe_image]
    rintro _ ⟨E, hE, rfl⟩ _ ⟨F, hF, rfl⟩ hne
    exact (ht.2 hE hF fun h => hne (congrArg _ h)).imp (Subgroup.comap_mono ·)
      (Subgroup.comap_mono ·)
  · rw [Finset.image_image]
    refine (Finset.image_congr fun E hE => ?_).trans Finset.image_id
    exact Subgroup.map_subgroupOf_eq_of_le (ht.1 E hE).2.2
  · rintro ⟨s, hs, rfl⟩
    exact elementaryChains_mono (Subgroup.map_subtype_le _)
      (image_mem_elementaryChains K.subtype_injective hs)

variable {G : Type} [Group G] [Finite G] [Group.IsSolvable G]

omit [Group.IsSolvable G] in
/-- The order of a product with a normal subgroup of order prime to `p`. -/
theorem index_subgroupOf_sup {M A : Subgroup G} [M.Normal] (hM : ¬ p ∣ Nat.card M)
    (hA : IsElementaryAbelianSubgroup p A) : (M.subgroupOf (M ⊔ A)).index = Nat.card A := by
  change M.relIndex (M ⊔ A) = _
  rw [Subgroup.relIndex_sup_left, ← Subgroup.inf_relIndex_right,
    inf_eq_bot_of_not_dvd hA hM, Subgroup.relIndex_bot_left]

/-- **The homology below the top degree** (D. Quillen, 1978). Let `M` be a normal subgroup of a
finite solvable group whose order is prime to `p`, and let `A` be an elementary abelian subgroup of
order `p ^ (r + 1)`. Then every cycle on the chains with `r` elements of nontrivial elementary
abelian `p`-subgroups of `M A` is a boundary. -/
theorem acyc_elementaryChains_sup {M A : Subgroup G} [M.Normal] (hM : ¬ p ∣ Nat.card M)
    (hA : IsElementaryAbelianSubgroup p A) {r : ℕ} (hr : Nat.card A = p ^ (r + 1)) :
    Acyc R (elementaryChains p (M ⊔ A)) r := by
  rw [acyc_elementaryChains_iff]
  have hmem (g : (M ⊔ A : Subgroup G)) : ∃ a ∈ A, 
      QuotientGroup.mk' M g.1 = QuotientGroup.mk' M a := by
    obtain ⟨m, hm, a, ha, h⟩ := Subgroup.mem_sup_of_normal_left.1 g.2
    refine ⟨a, ha, ?_⟩
    rw [← h, map_mul, show QuotientGroup.mk' M m = 1 from (QuotientGroup.eq_one_iff m).2 hm,
      one_mul]
  refine acyc_elementaryChains_top R (N := M.subgroupOf (M ⊔ A)) ?_ (fun g h => ?_) (fun g => ?_)
    ((index_subgroupOf_sup hM hA).trans hr)
  · rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv]
  · obtain ⟨a, ha, ha'⟩ := hmem g
    obtain ⟨b, hb, hb'⟩ := hmem h
    refine Subgroup.mem_subgroupOf.2 ((QuotientGroup.eq_one_iff _).1 ?_)
    change QuotientGroup.mk' M (g.1 * h.1 * g.1⁻¹ * h.1⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ha', hb', ← map_mul, hA.1 a ha b hb, map_mul,
      mul_inv_cancel_right, mul_inv_cancel]
  · obtain ⟨a, ha, ha'⟩ := hmem g
    refine Subgroup.mem_subgroupOf.2 ((QuotientGroup.eq_one_iff _).1 ?_)
    change QuotientGroup.mk' M (g.1 ^ p) = 1
    rw [map_pow, ha', ← map_pow, hA.2 a ha, map_one]

end Acyclic

end TopComb.SubgroupComplexes
