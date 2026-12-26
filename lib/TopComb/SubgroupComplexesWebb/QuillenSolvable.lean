module

public import TopComb.PosetProducts.ChainSupremum
public import TopComb.SubgroupComplexesWebb.FaithfulAction

/-!
# Quillen's conjecture for solvable groups

D. Quillen conjectured that the poset `A_p(G)` of the nontrivial elementary abelian `p`-subgroups of
a finite group `G` is contractible only if `G` has a normal `p`-subgroup different from `1`, and
proved this for solvable groups. The result is proved here in the following form.

* `TopComb.SubgroupComplexes.exists_normal_centralizer_le`: if a finite solvable group `G` has no
  normal `p`-subgroup `P ≠ 1`, then it has a normal subgroup `N` whose order is prime to `p` and
  which contains its centralizer.
* `TopComb.SubgroupComplexes.hasTopCycle_top`: in this case every elementary abelian `p`-subgroup of
  order `p ^ r` gives rise to a nonzero cycle on the chains with `r` elements of `A_p(G)`.
* `TopComb.SubgroupComplexes.hasNonzeroHomology_elementaryPSubgroupPoset`: **Quillen's theorem**: if
  `p ^ r` is the greatest order of an elementary abelian `p`-subgroup, then the reduced homology of
  `A_p(G)` in degree `r - 1`, which is the dimension of `A_p(G)`, is not zero, for coefficients in
  any nontrivial commutative ring, for instance the rational numbers.
* `TopComb.SubgroupComplexes.contractibleSpace_elementaryPSubgroupPoset_iff`,
  `TopComb.SubgroupComplexes.contractibleSpace_pSubgroupPoset_iff`: the poset `A_p(G)`, and equally
  the poset `S_p(G)`, of a finite solvable group is contractible if and only if `G` has a normal
  `p`-subgroup different from `1`.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial `p`-subgroups of a group*, Adv. Math.
  28 (1978), 101–128.
-/

@[expose] public section

open TopComb.SetChain TauCeti.AbstractSimplicialComplex TopologicalSpace

namespace TopComb.SubgroupComplexes

variable {p : ℕ} [Fact p.Prime]

/-! ### A normal subgroup that contains its centralizer -/

section Centralizer

variable {G : Type*} [Group G] [Finite G]

/-- A nontrivial normal subgroup of a finite solvable group contains a normal subgroup different
from `1` that is a `q`-group for some prime number `q`. -/
theorem exists_normal_isPGroup_le [Group.IsSolvable G] {C : Subgroup G} (hC : C.Normal)
    (hne : C ≠ ⊥) : ∃ (q : ℕ) (L : Subgroup G), q.Prime ∧ L.Normal ∧ L ≤ C ∧ L ≠ ⊥ ∧
      IsPGroup q L := by
  obtain ⟨L, ⟨hLn, hLC, hLne⟩, hmin⟩ := (Set.toFinite {L : Subgroup G | L.Normal ∧ L ≤ C ∧
    L ≠ ⊥}).exists_minimal ⟨C, hC, le_rfl, hne⟩
  have hcomm : ∀ x ∈ L, ∀ y ∈ L, x * y = y * x := by
    have h1 : ⁅L, L⁆ = ⊥ := by
      by_contra h
      have h2 := Subgroup.commutator_le_self L
      exact (Group.IsSolvable.commutator_lt_of_ne_bot hLne).not_ge
        (hmin ⟨inferInstance, h2.trans hLC, h⟩ h2)
    intro x hx y hy
    have := Subgroup.commutator_mem_commutator hx hy
    rw [h1, Subgroup.mem_bot] at this
    exact commutatorElement_eq_one_iff_mul_comm.1 this
  have hcard : Nat.card L ≠ 1 := fun h => hLne (Subgroup.card_eq_one.1 h)
  obtain ⟨q, hq, hqL⟩ := Nat.exists_prime_and_dvd hcard
  have : Fact q.Prime := ⟨hq⟩
  let T : Subgroup G :=
    { carrier := {x | x ∈ L ∧ x ^ q = 1}
      one_mem' := ⟨one_mem L, one_pow q⟩
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [(show Commute x y from hcomm x hx.1 y hy.1).mul_pow, hx.2, hy.2, one_mul]⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have hTL : T ≤ L := fun _ hx => hx.1
  have hTn : T.Normal := ⟨fun x hx g => ⟨hLn.conj_mem x hx.1 g, by
    rw [conj_pow, hx.2, mul_one, mul_inv_cancel]⟩⟩
  have hTne : T ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := L) q hqL
    intro h
    have hxT : x.1 ∈ T := ⟨x.2, by
      rw [← Subgroup.coe_pow, ← hx, pow_orderOf_eq_one, Subgroup.coe_one]⟩
    rw [h, Subgroup.mem_bot] at hxT
    have h1 : x = 1 := Subtype.ext hxT
    rw [h1, orderOf_one] at hx
    exact hq.one_lt.ne hx
  have hLT := hmin ⟨hTn, hTL.trans hLC, hTne⟩ hTL
  exact ⟨q, L, hq, hLn, hLC, hLne, fun x => ⟨1, Subtype.ext (by
    rw [pow_one]
    exact (hLT x.2).2)⟩⟩

/-- Let `D` be a finite group with a central subgroup `Z` such that `D / Z` is a `p`-group. If the
order of `Z` is prime to `p`, then the Sylow `p`-subgroups of `D` are normal. -/
theorem _root_.Sylow.normal_of_central {D : Type*} [Group D] [Finite D] {Z : Subgroup D}
    (hZ : ∀ z ∈ Z, ∀ d : D, z * d = d * z) {k : ℕ} (hidx : Z.index = p ^ k) (P : Sylow p D) :
    P.1.Normal := by
  have hp : p.Prime := Fact.out
  have htop : Z ⊔ P.1 = ⊤ := by
    rw [← Subgroup.index_eq_one]
    have h1 : (Z ⊔ P.1).index ∣ Z.index := Subgroup.index_dvd_of_le le_sup_left
    have h2 : (Z ⊔ P.1).index ∣ P.1.index := Subgroup.index_dvd_of_le le_sup_right
    refine Nat.eq_one_of_dvd_coprimes ?_ h1 h2
    rw [hidx]
    exact ((hp.coprime_iff_not_dvd.2 P.not_dvd_index).pow_left k)
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← htop]
  refine sup_le (fun z hz => ?_) Subgroup.le_normalizer
  rw [Subgroup.mem_normalizer_iff]
  intro x
  rw [hZ z hz x, mul_inv_cancel_right]

/-- **A normal subgroup that contains its centralizer.** If a finite solvable group `G` has no
normal `p`-subgroup different from `1`, then there is a normal subgroup `N` whose order is prime to
`p` and which contains its centralizer. This is a special case of a lemma of P. Hall and G.
Higman. -/
theorem exists_normal_centralizer_le [Group.IsSolvable G]
    (hO : ∀ P : Subgroup G, P.Normal → IsPGroup p P → P = ⊥) :
    ∃ N : Subgroup G, N.Normal ∧ ¬ p ∣ Nat.card N ∧ Subgroup.centralizer (N : Set G) ≤ N := by
  have hp : p.Prime := Fact.out
  obtain ⟨N, ⟨hNn, hN⟩, hmax⟩ := (Set.toFinite {N : Subgroup G | N.Normal ∧
    ¬ p ∣ Nat.card N}).exists_maximal ⟨⊥, inferInstance, by
      rw [Subgroup.card_bot]
      exact hp.not_dvd_one⟩
  refine ⟨N, hNn, hN, ?_⟩
  by_contra hCN
  set C := Subgroup.centralizer (N : Set G) with hCdef
  have hCn : C.Normal := inferInstance
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hker : q.ker = N := QuotientGroup.ker_mk' N
  have hsolv : Group.IsSolvable (G ⧸ N) := Group.isSolvable_of_surjective hq
  obtain ⟨l, L, hl, hLn, hLC, hLne, hLl⟩ := exists_normal_isPGroup_le (C := C.map q)
    (hCn.map q hq) (fun h => hCN (by
      rw [Subgroup.map_eq_bot_iff, hker] at h
      exact h))
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨k, hk⟩ := (natCard_eq_pow_iff_isPGroup l).2 hLl
  have hkne : k ≠ 0 := by
    rintro rfl
    exact hLne (Subgroup.card_eq_one.1 (by rw [hk, pow_zero]))
  by_cases hlp : l = p
  · subst hlp
    let D : Subgroup G := L.comap q ⊓ C
    have hDn : D.Normal := inferInstance
    let f : D →* G ⧸ N := q.comp D.subtype
    have hrange : f.range = L := by
      refine le_antisymm ?_ fun y hy => ?_
      · rintro _ ⟨x, rfl⟩
        exact x.2.1
      · obtain ⟨c, hc, rfl⟩ := hLC hy
        exact ⟨⟨c, hy, hc⟩, rfl⟩
    have hidx : f.ker.index = l ^ k := by rw [Subgroup.index_ker, hrange, hk]
    obtain ⟨P⟩ : Nonempty (Sylow l D) := inferInstance
    have hPn : P.1.Normal := P.normal_of_central (Z := f.ker) (fun z hz d => by
      have hzN : z.1 ∈ N := hker.le hz
      exact Subtype.ext (Subgroup.mem_centralizer_iff.1 d.2.2 z.1 hzN)) hidx
    have hPc : P.1.Characteristic := P.characteristic_of_normal hPn
    have hPbot := hO (P.1.map D.subtype) inferInstance (P.isPGroup.map D.subtype)
    rw [Subgroup.map_eq_bot_iff_of_injective _ D.subtype_injective] at hPbot
    refine P.not_dvd_index ?_
    rw [hPbot, Subgroup.index_bot]
    exact (dvd_pow_self l hkne).trans (hidx ▸ f.ker.index_dvd_card)
  · have hKn : (L.comap q).Normal := hLn.comap q
    have hNK : N ≤ L.comap q := hker.ge.trans (Subgroup.comap_mono bot_le)
    have hK : ¬ p ∣ Nat.card (L.comap q) := by
      have h1 : Nat.card (L.comap q) = Nat.card N * l ^ k := by
        rw [← Subgroup.card_mul_index (N.subgroupOf (L.comap q)),
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNK).toEquiv, ← hk]
        congr 1
        change N.relIndex (L.comap q) = _
        have h2 : ((⊥ : Subgroup (G ⧸ N)).comap q).relIndex (L.comap q) = Nat.card L := by
          rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective hq,
            Subgroup.relIndex_bot_left]
        rwa [MonoidHom.comap_bot, hker] at h2
      rw [h1, hp.dvd_mul]
      rintro (h | h)
      · exact hN h
      · exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h)).symm
    refine hLne ?_
    have h2 : L.comap q ≤ N := hmax ⟨hKn, hK⟩ hNK
    rw [← Subgroup.map_comap_eq_self_of_surjective hq L, Subgroup.map_eq_bot_iff, hker]
    exact h2

end Centralizer

/-! ### Quillen's theorem -/

section Quillen

variable {G : Type} [Group G] [Finite G] [Group.IsSolvable G] {R : Type*} [CommRing R]
  [Nontrivial R]

/-- **Cycles for elementary abelian subgroups** (D. Quillen, 1978). Let `G` be a finite solvable
group without a normal `p`-subgroup different from `1`. If `G` has an elementary abelian
`p`-subgroup of order `p ^ r`, then there is a nonzero cycle on the chains with `r` elements of
nontrivial elementary abelian `p`-subgroups. -/
theorem hasTopCycle_top (hO : ∀ P : Subgroup G, P.Normal → IsPGroup p P → P = ⊥)
    {A : Subgroup G} (hA : IsElementaryAbelianSubgroup p A) {r : ℕ} (hr : Nat.card A = p ^ r) :
    HasTopCycle p R (⊤ : Subgroup G) r := by
  obtain ⟨N, hNn, hN, hC⟩ := exists_normal_centralizer_le hO
  refine (hasTopCycle_of_faithful hN hA hr fun a ha hc => ?_).mono le_top
  have h : a ∈ N ⊓ A := ⟨hC (Subgroup.mem_centralizer_iff.2 fun x hx => (hc x hx).symm), ha⟩
  rwa [inf_eq_bot_of_not_dvd hA hN, Subgroup.mem_bot] at h

/-- The reduced homology `H̃_{j-1}(K; R)` is not zero: for every linear order of the vertices there
is a cycle on the faces with `j` vertices that is not a boundary. Compare
`TopComb.IsAcyclicBelow`. -/
def _root_.TopComb.HasNonzeroHomology {ι : Type*} (R : Type*) [CommRing R]
    (K : PreAbstractSimplicialComplex ι) (j : ℕ) : Prop :=
  ∀ _ : LinearOrder ι, ¬ Acyc R (augFaces K) j

/-- **Quillen's theorem on solvable groups** (D. Quillen, *Homotopy properties of the poset of
nontrivial `p`-subgroups of a group*, 1978). Let `G` be a finite solvable group without a normal
`p`-subgroup different from `1`, and let `p ^ r` be the greatest order of an elementary abelian
`p`-subgroup of `G`. Then the reduced homology of the poset `A_p(G)` of the nontrivial elementary
abelian `p`-subgroups in degree `r - 1`, which is the dimension of `A_p(G)`, is not zero, for
coefficients in every nontrivial commutative ring, for instance in the rational numbers. -/
theorem hasNonzeroHomology_elementaryPSubgroupPoset
    (hO : ∀ P : Subgroup G, P.Normal → IsPGroup p P → P = ⊥) {A : Subgroup G}
    (hA : IsElementaryAbelianSubgroup p A) {r : ℕ} (hr : Nat.card A = p ^ r)
    (hmax : ∀ E : Subgroup G, IsElementaryAbelianSubgroup p E → Nat.card E ≤ p ^ r) :
    HasNonzeroHomology R
      (orderComplex (ElementaryPSubgroupPoset p G)).toPreAbstractSimplicialComplex r := by
  classical
  intro o h
  let f : ElementaryPSubgroupPoset p G → SubgroupVertex G := fun F => F.1
  have hf : Function.Injective f := Subtype.val_injective
  have h' : Acyc R (elementaryChains p (⊤ : Subgroup G)) r := by
    refine (acyc_iff_of_image R hf fun t => ⟨fun ht => ?_, ?_⟩).2 h
    · refine ⟨t.preimage f hf.injOn, ?_, ?_⟩
      · rcases (t.preimage f hf.injOn).eq_empty_or_nonempty with h | h
        · exact .inl h
        · refine .inr (mem_orderComplex_iff.2 ⟨h, fun E hE F hF hne => ?_⟩)
          exact ht.2 (Finset.mem_preimage.1 hE) (Finset.mem_preimage.1 hF) fun h => hne (hf h)
      · refine (Finset.image_preimage f t hf.injOn).trans
          (Finset.filter_true_of_mem fun E hE => ?_)
        obtain ⟨h1, h2, -⟩ := ht.1 E hE
        exact ⟨⟨E, h1, (natCard_eq_pow_iff_isPGroup p).2 h2.isPGroup, h2⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨fun E hE => ?_, ?_⟩
      · obtain ⟨F, _, rfl⟩ := Finset.mem_image.1 hE
        exact ⟨F.2.1, F.2.2.2, le_top⟩
      · rcases hs with rfl | hs
        · simp
        · rw [Finset.coe_image]
          rintro _ ⟨E, hE, rfl⟩ _ ⟨F, hF, rfl⟩ hne
          exact (mem_orderComplex_iff.1 hs).2 hE hF fun h => hne (congrArg _ h)
  obtain ⟨z, hz, hbz, hz0⟩ := hasTopCycle_top (R := R) hO hA hr
  obtain ⟨y, hy, rfl⟩ := h' z hz hbz
  have hy0 : y = 0 := by
    by_contra hy0
    obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 hy0
    have hs1 := (supp_iff R).1 hy s hs
    obtain ⟨E, hE, hcard⟩ := exists_pow_le_natCard hs1.1 (Finset.card_pos.1 (by omega))
    have h1 := hcard.trans (hmax E.sub (hs1.1.1 E hE).2.1)
    rw [hs1.2, Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at h1
    omega
  exact hz0 (by rw [hy0, map_zero])

omit [Group.IsSolvable G] in
/-- There is an elementary abelian `p`-subgroup of the greatest order. -/
theorem exists_isElementaryAbelianSubgroup_max (p : ℕ) [Fact p.Prime] (G : Type*) [Group G]
    [Finite G] : ∃ (A : Subgroup G) (r : ℕ), IsElementaryAbelianSubgroup p A ∧
      Nat.card A = p ^ r ∧ ∀ E : Subgroup G, IsElementaryAbelianSubgroup p E →
        Nat.card E ≤ p ^ r := by
  have hbot : IsElementaryAbelianSubgroup p (⊥ : Subgroup G) := by
    simp [IsElementaryAbelianSubgroup]
  obtain ⟨A, hA, hmax⟩ := (Set.toFinite {A : Subgroup G |
    IsElementaryAbelianSubgroup p A}).exists_maximalFor
      (fun A : Subgroup G => Nat.card A) _ ⟨⊥, hbot⟩
  obtain ⟨r, hr⟩ := (natCard_eq_pow_iff_isPGroup p).2 (IsElementaryAbelianSubgroup.isPGroup hA)
  exact ⟨A, r, hA, hr, fun E hE => hr ▸ (le_total (Nat.card E) (Nat.card A)).elim id
    fun h => hmax hE h⟩

/-- Rational top homology in terms of singular homology: if `p ^ (m + 2)` is the greatest order of
an elementary abelian `p`-subgroup, the singular homology of the order complex of `A_p(G)` in degree
`m + 1` is not zero. -/
theorem not_isZero_singularHomology_elementaryPSubgroupPoset {R : Type} [CommRing R] [Nontrivial R]
    (hO : ∀ P : Subgroup G, P.Normal → IsPGroup p P → P = ⊥) {A : Subgroup G}
    (hA : IsElementaryAbelianSubgroup p A) {m : ℕ} (hr : Nat.card A = p ^ (m + 2))
    (hmax : ∀ E : Subgroup G, IsElementaryAbelianSubgroup p E → Nat.card E ≤ p ^ (m + 2)) :
    ¬ CategoryTheory.Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R)
      (m + 1)).obj (ModuleCat.of R R)).obj
        (TopCat.of (orderComplex (ElementaryPSubgroupPoset p G)).Realization)) := by
  have h := hasNonzeroHomology_elementaryPSubgroupPoset (R := R) hO hA hr hmax
  generalize orderComplex (ElementaryPSubgroupPoset p G) = K at h ⊢
  obtain ⟨o⟩ := exists_linearOrder (ElementaryPSubgroupPoset p G)
  exact fun h' => h o ((isZero_singularHomology_iff_hZero R m).1 h')

/-- **Quillen's theorem, contractibility** (D. Quillen, 1978). For a finite solvable group `G` the
poset `A_p(G)` of the nontrivial elementary abelian `p`-subgroups is contractible if and only if `G`
has a normal `p`-subgroup different from `1`. -/
theorem contractibleSpace_elementaryPSubgroupPoset_iff :
    ContractibleSpace (orderComplex (ElementaryPSubgroupPoset p G)).Realization ↔
      ∃ P : Subgroup G, P.Normal ∧ IsPGroup p P ∧ P ≠ ⊥ := by
  constructor
  · intro hcon
    by_contra hP
    push Not at hP
    obtain ⟨A, r, hA, hr, hmax⟩ := exists_isElementaryAbelianSubgroup_max p G
    obtain ⟨o⟩ := exists_linearOrder (ElementaryPSubgroupPoset p G)
    exact hasNonzeroHomology_elementaryPSubgroupPoset (R := ℤ) hP hA hr hmax o
      (PosetProducts.isAcyclicBelow_of_contractibleSpace _ (r + 1) o r r.lt_succ_self)
  · rintro ⟨P, hPn, hP, hne⟩
    exact contractibleSpace_elementaryPSubgroupPoset
      ⟨P, hne, (natCard_eq_pow_iff_isPGroup p).2 hP⟩

/-- **Quillen's theorem for the poset of all `p`-subgroups** (D. Quillen, 1978). For a finite
solvable group `G` the poset `S_p(G)` of the nontrivial `p`-subgroups is contractible if and only if
`G` has a normal `p`-subgroup different from `1`. -/
theorem contractibleSpace_pSubgroupPoset_iff :
    ContractibleSpace (orderComplex (PSubgroupPoset p G)).Realization ↔
      ∃ P : Subgroup G, P.Normal ∧ IsPGroup p P ∧ P ≠ ⊥ := by
  classical
  obtain ⟨e, -⟩ := exists_homotopyEquiv_elementaryPSubgroupPoset p G
  rw [← contractibleSpace_elementaryPSubgroupPoset_iff]
  exact ⟨fun _ => e.contractibleSpace, fun _ => e.symm.contractibleSpace⟩

end Quillen

end TopComb.SubgroupComplexes
