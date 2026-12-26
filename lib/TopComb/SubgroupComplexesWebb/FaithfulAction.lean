module

public import TopComb.SubgroupComplexesWebb.ElementaryChains

/-!
# Nonzero homology classes for elementary abelian groups with a faithful action

Let `N` be a normal solvable subgroup of a finite group whose order is prime to `p`, and let `A` be
an elementary abelian `p`-group of order `p ^ r` that acts faithfully on `N`. Then the reduced
homology of the poset of the nontrivial elementary abelian `p`-subgroups of `N A` does not vanish in
the top degree `r - 1`, for coefficients in any nontrivial commutative ring.

* `TopComb.SubgroupComplexes.HasTopCycle.step`: let `M ≤ N` be a normal subgroup, and let `H` be a
  subgroup of index `p` in `A` that centralizes `N / M`, while `A` does not. If there is a nonzero
  top cycle for `M H`, then there is a nonzero top cycle for `N A`. The cycle for `M H` is a
  boundary in the complexes of `M A` and of the conjugate `(M A) ^ n`, and the difference of the two
  chains is a cycle. It is not zero since the two complexes have no common chain of the greatest
  length.
* `TopComb.SubgroupComplexes.hasTopCycle_of_faithful`: **the theorem for faithful actions.**

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial `p`-subgroups of a group*, Adv. Math.
  28 (1978), 101–128.
-/

@[expose] public section

open TopComb.SetChain

namespace TopComb.SubgroupComplexes

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {G : Type} [Group G] [Finite G]

/-! ### The suspension step -/

section Step

variable {M N A H : Subgroup G} [M.Normal]

private theorem natCard_sup (hM : ¬ p ∣ Nat.card M) (hA : IsElementaryAbelianSubgroup p A) :
    Nat.card (M ⊔ A : Subgroup G) = Nat.card M * Nat.card A := by
  rw [← index_subgroupOf_sup hM hA, ← Subgroup.card_mul_index (M.subgroupOf (M ⊔ A)),
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : M ≤ M ⊔ A)).toEquiv]

/-- An elementary abelian subgroup of `M A` of the same order as `A` determines `M A`. -/
private theorem sup_eq_of_card_le (hM : ¬ p ∣ Nat.card M) (hA : IsElementaryAbelianSubgroup p A)
    {E K : Subgroup G} (hE : IsElementaryAbelianSubgroup p E) (hEK : E ≤ K) (hMK : M ≤ K)
    (hK : Nat.card K = Nat.card (M ⊔ A : Subgroup G)) (hcard : Nat.card A ≤ Nat.card E) :
    M ⊔ E = K := by
  refine Subgroup.eq_of_le_of_card_ge (sup_le hMK hEK) ?_
  rw [hK, natCard_sup hM hA, natCard_sup hM hE]
  exact Nat.mul_le_mul_left _ hcard

omit [Finite G] in
private theorem map_conj_le (hHM : ∀ h ∈ H, ∀ x ∈ N, h * x * h⁻¹ * x⁻¹ ∈ M) {x : G} (hx : x ∈ N) :
    (M ⊔ H).map (MulAut.conj x).toMonoidHom ≤ M ⊔ H := by
  rw [Subgroup.map_sup]
  refine sup_le ?_ ?_
  · rintro _ ⟨m, hm, rfl⟩
    exact Subgroup.mem_sup_left (‹M.Normal›.conj_mem m hm x)
  · rintro _ ⟨h, hh, rfl⟩
    have h1 := hHM h⁻¹ (inv_mem hh) x hx
    have h2 : x * h * x⁻¹ = h * (h⁻¹ * x * h⁻¹⁻¹ * x⁻¹) := by group
    change x * h * x⁻¹ ∈ _
    rw [h2]
    exact mul_mem (Subgroup.mem_sup_right hh) (Subgroup.mem_sup_left h1)

/-- **The suspension of a top cycle.** Let `M ≤ N` be subgroups of a finite solvable group whose
orders are prime to `p`, with `M` normal. Let `A` be an elementary abelian `p`-subgroup of order
`p ^ (r + 1)` and let `H` be a subgroup of `G` that acts trivially on `N / M`, while there are `a`
in `A` and `x` in `N` with `[a, x] ∉ M`. If there is a nonzero cycle on the chains with `r` elements
of nontrivial elementary abelian `p`-subgroups of `M H`, where `H ≤ A`, then there is a nonzero
cycle on the chains with `r + 1` elements for `N A`. -/
theorem HasTopCycle.step [Group.IsSolvable G] [N.Normal] (hMN : M ≤ N) (hN : ¬ p ∣ Nat.card N)
    (hA : IsElementaryAbelianSubgroup p A) {r : ℕ} (hr : Nat.card A = p ^ (r + 1)) (hHA : H ≤ A)
    (hHM : ∀ h ∈ H, ∀ x ∈ N, h * x * h⁻¹ * x⁻¹ ∈ M) {a x : G} (ha : a ∈ A) (hx : x ∈ N)
    (hax : a * x * a⁻¹ * x⁻¹ ∉ M) (hz : HasTopCycle p R (M ⊔ H) r) :
    HasTopCycle p R (N ⊔ A) (r + 1) := by
  classical
  have hM : ¬ p ∣ Nat.card M := fun h => hN (h.trans (Subgroup.card_dvd_of_le hMN))
  have hac := acyc_elementaryChains_sup R hM hA hr
  have hle : M ⊔ H ≤ M ⊔ A := sup_le_sup_left hHA M
  have hinj (y : G) : Function.Injective (MulAut.conj y).toMonoidHom := (MulAut.conj y).injective
  obtain ⟨z, h1, h2, h3⟩ := hz
  obtain ⟨w, hw, hwz⟩ := hac z (supp_elementaryChains_mono R hle h1) h2
  let f (y : G) : SubgroupVertex G → SubgroupVertex G :=
    SubgroupVertex.map (MulAut.conj y).toMonoidHom
  have hf (y : G) : Function.Injective (f y) := SubgroupVertex.map_injective (hinj y)
  have h1' : SetChain.supp R (elementaryChains p (M ⊔ A)) r (chainMap R (f x⁻¹) z) :=
    supp_elementaryChains_mono R ((map_conj_le hHM (inv_mem hx)).trans hle)
      (supp_map_elementaryChains R (hinj _) h1)
  obtain ⟨w', hw', hwz'⟩ := hac _ h1' (by rw [bd_chainMap R (hf _), h2, map_zero])
  have hw'' := supp_map_elementaryChains R (hinj x) hw'
  have hbd : bd R (chainMap R (f x) w') = z := by
    rw [bd_chainMap R (hf x), hwz', chainMap_comp]
    have : f x ∘ f x⁻¹ = id := funext fun E => by
      change Subgroup.map _ (Subgroup.map _ E.sub) = E.sub
      rw [Subgroup.map_map]
      convert Subgroup.map_id E.sub
      ext y
      change x * (x⁻¹ * y * x⁻¹⁻¹) * x⁻¹ = y
      group
    rw [this, chainMap_id]
  have hMA : M ⊔ A ≤ N ⊔ A := sup_le_sup_right hMN A
  have hMA' : (M ⊔ A).map (MulAut.conj x).toMonoidHom ≤ N ⊔ A := by
    rintro _ ⟨y, hy, rfl⟩
    have hx' : x ∈ N ⊔ A := Subgroup.mem_sup_left hx
    exact mul_mem (mul_mem hx' (hMA hy)) (inv_mem hx')
  refine ⟨w - chainMap R (f x) w', sub_mem (supp_elementaryChains_mono R hMA hw)
    (supp_elementaryChains_mono R hMA' hw''), by rw [map_sub, hwz, hbd, sub_self], fun h => ?_⟩
  have hwne : w ≠ 0 := by
    rintro rfl
    exact h3 (by rw [← hwz, map_zero])
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 hwne
  have hs1 := (supp_iff R).1 hw s hs
  have hs2 := (supp_iff R).1 hw'' s (by rwa [← sub_eq_zero.1 h])
  obtain ⟨E, hE, hcard⟩ := exists_pow_le_natCard hs1.1 (Finset.card_pos.1 (by omega))
  rw [hs1.2, ← hr] at hcard
  have hE1 := hs1.1.1 E hE
  have hE2 := hs2.1.1 E hE
  have hMx : M ≤ (M ⊔ A).map (MulAut.conj x).toMonoidHom := by
    intro m hm
    refine ⟨x⁻¹ * m * x, Subgroup.mem_sup_left ?_, ?_⟩
    · simpa using ‹M.Normal›.conj_mem m hm x⁻¹
    · change x * (x⁻¹ * m * x) * x⁻¹ = m
      group
  have heq : M ⊔ A = (M ⊔ A).map (MulAut.conj x).toMonoidHom :=
    (sup_eq_of_card_le hM hA hE1.2.1 hE1.2.2 le_sup_left rfl hcard).symm.trans
      (sup_eq_of_card_le hM hA hE1.2.1 hE2.2.2 hMx
        (Nat.card_congr ((M ⊔ A).equivMapOfInjective _ (hinj x)).toEquiv).symm hcard)
  refine hax ?_
  have h4 : a * x * a⁻¹ * x⁻¹ ∈ M ⊔ A := by
    have h5 : x * a⁻¹ * x⁻¹ ∈ M ⊔ A := by
      rw [heq]
      exact ⟨a⁻¹, Subgroup.mem_sup_right (inv_mem ha), rfl⟩
    have h6 : a * x * a⁻¹ * x⁻¹ = a * (x * a⁻¹ * x⁻¹) := by group
    rw [h6]
    exact mul_mem (Subgroup.mem_sup_right ha) h5
  have h5 : a * x * a⁻¹ * x⁻¹ ∈ N :=
    mul_mem (‹N.Normal›.conj_mem x hx a) (inv_mem hx)
  obtain ⟨m, hm, b, hb, hmb⟩ := Subgroup.mem_sup_of_normal_left.1 h4
  have hbN' : b ∈ N := by
    rw [← inv_mul_cancel_left m b, hmb]
    exact mul_mem (inv_mem (hMN hm)) h5
  have hbN : b ∈ N ⊓ A := ⟨hbN', hb⟩
  rw [inf_eq_bot_of_not_dvd hA hN, Subgroup.mem_bot] at hbN
  rw [← hmb, hbN, mul_one]
  exact hm

end Step

/-! ### Subgroups that act trivially on a quotient -/

omit [Finite G] in
/-- An element of order `p` that centralizes a normal subgroup `M` whose order is prime to `p` and
acts trivially on `N / M` centralizes `N`. -/
theorem commute_of_commutator_mem {M N : Subgroup G} (hM : ¬ p ∣ Nat.card M) {a : G}
    (ha : a ^ p = 1) (hcM : ∀ m ∈ M, a * m = m * a) (hN : ∀ x ∈ N, a * x * a⁻¹ * x⁻¹ ∈ M) {x : G}
    (hx : x ∈ N) : a * x = x * a := by
  obtain ⟨m, hm⟩ : ∃ m, m = a * x * a⁻¹ * x⁻¹ := ⟨_, rfl⟩
  have hmM : m ∈ M := hm ▸ hN x hx
  have h1 : a * x * a⁻¹ = m * x := by rw [hm]; group
  have h2 (i : ℕ) : a ^ i * x * (a ^ i)⁻¹ = m ^ i * x := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h3 : a * m ^ i * a⁻¹ = m ^ i := by
        rw [hcM _ (pow_mem hmM i), mul_inv_cancel_right]
      calc a ^ (i + 1) * x * (a ^ (i + 1))⁻¹ = a * (a ^ i * x * (a ^ i)⁻¹) * a⁻¹ := by
            rw [pow_succ']; group
        _ = (a * m ^ i * a⁻¹) * (a * x * a⁻¹) := by
            rw [ih]
            simp only [mul_assoc, inv_mul_cancel_left]
        _ = m ^ (i + 1) * x := by rw [h3, h1, pow_succ, mul_assoc]
  have h4 : m ^ p = 1 := by
    have := h2 p
    rw [ha, one_mul, inv_one, mul_one] at this
    exact (right_eq_mul.1 this)
  have h5 : m = 1 := by
    have h6 : orderOf (⟨m, hmM⟩ : M) ∣ p := orderOf_dvd_of_pow_eq_one (Subtype.ext h4)
    have h7 : orderOf (⟨m, hmM⟩ : M) ∣ Nat.card M := orderOf_dvd_natCard _
    rcases (Nat.dvd_prime Fact.out).1 h6 with h | h
    · exact congrArg Subtype.val (orderOf_eq_one_iff.1 h)
    · exact (hM (h ▸ h7)).elim
  rw [h5, one_mul] at h1
  exact mul_inv_eq_iff_eq_mul.1 h1

/-- The elements of `A` that act trivially on `N / M`. -/
def trivialOn (A N M : Subgroup G) [M.Normal] : Subgroup G :=
  A ⊓ (Subgroup.centralizer ((N.map (QuotientGroup.mk' M) : Subgroup (G ⧸ M)) : Set (G ⧸ M))).comap
    (QuotientGroup.mk' M)

omit [Finite G] in
theorem mem_trivialOn_iff {A N M : Subgroup G} [M.Normal] {a : G} :
    a ∈ trivialOn A N M ↔ a ∈ A ∧ ∀ x ∈ N, a * x * a⁻¹ * x⁻¹ ∈ M := by
  refine and_congr_right fun _ => ?_
  refine Subgroup.mem_comap.trans (Subgroup.mem_centralizer_iff.trans ?_)
  have key (x : G) : QuotientGroup.mk' M x * QuotientGroup.mk' M a =
      QuotientGroup.mk' M a * QuotientGroup.mk' M x ↔ a * x * a⁻¹ * x⁻¹ ∈ M := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_mul, map_mul, map_inv,
      map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul, eq_comm]
  constructor
  · exact fun h x hx => (key x).1 (h _ (Subgroup.mem_map_of_mem _ hx))
  · rintro h _ ⟨x, hx, rfl⟩
    exact (key x).2 (h x hx)

/-- Let `M` be a normal subgroup of `G = N A` that is maximal among the normal subgroups of `G` that
are contained in `N` and different from `N`. Then the elements of the elementary abelian `p`-group
`A` that act trivially on `N / M` form a subgroup whose index in `A` is at most `p`. -/
theorem natCard_le_trivialOn [Group.IsSolvable G] {A N M : Subgroup G} [N.Normal] [M.Normal]
    (hMN : M < N) (hmax : ∀ L : Subgroup G, L.Normal → M ≤ L → L < N → L = M)
    (hN : ¬ p ∣ Nat.card N) (hA : IsElementaryAbelianSubgroup p A) (hNA : N ⊔ A = ⊤) :
    Nat.card A ≤ Nat.card (trivialOn A N M) * p := by
  by_contra hlt
  rw [not_le] at hlt
  have hM : ¬ p ∣ Nat.card M := fun h => hN (h.trans (Subgroup.card_dvd_of_le hMN.le))
  let q := QuotientGroup.mk' M
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective M
  have hker : q.ker = M := QuotientGroup.ker_mk' M
  have hNn : (N.map q).Normal := Subgroup.Normal.map ‹_› q hq
  have hsolv : Group.IsSolvable (G ⧸ M) := Group.isSolvable_of_surjective hq
  have hcomap {L L' : Subgroup (G ⧸ M)} (h : L.comap q = L'.comap q) : L = L' :=
    Subgroup.comap_injective hq h
  have hNc : (N.map q).comap q = N := by
    rw [Subgroup.comap_map_eq, hker, sup_eq_left.2 hMN.le]
  have hNbot : N.map q ≠ ⊥ := fun h => hMN.not_ge (by
    rw [Subgroup.map_eq_bot_iff, hker] at h
    exact h)
  have hmin (L : Subgroup (G ⧸ M)) (hL : L.Normal) (hLN : L ≤ N.map q) (hLbot : L ≠ ⊥) :
      L = N.map q := by
    by_contra hne
    refine hLbot (hcomap ?_)
    rw [MonoidHom.comap_bot, hker]
    refine hmax _ (hL.comap q) ?_ (lt_of_le_of_ne ((Subgroup.comap_mono hLN).trans hNc.le)
      fun h => hne (hcomap (h.trans hNc.symm)))
    exact hker.ge.trans (Subgroup.comap_mono bot_le)
  have hcomm : ∀ x ∈ N.map q, ∀ y ∈ N.map q, x * y = y * x := by
    have h1 : ⁅N.map q, N.map q⁆ = ⊥ := by
      by_contra h
      exact (Group.IsSolvable.commutator_lt_of_ne_bot hNbot).ne
        (hmin _ inferInstance (Subgroup.commutator_le_self _) h)
    intro x hx y hy
    have := Subgroup.commutator_mem_commutator hx hy
    rw [h1, Subgroup.mem_bot] at this
    exact commutatorElement_eq_one_iff_mul_comm.1 this
  have htop : N.map q ⊔ A.map q = ⊤ := by
    rw [← Subgroup.map_sup, hNA, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 hq]
  have hH := hA.mono (inf_le_left : trivialOn A N M ≤ A)
  obtain ⟨z, hz, hzE, hzc⟩ := exists_mem_center_notMem hcomm hNbot hmin (hA.map q) htop
    (E := (trivialOn A N M).map q) (by
      have h1 : Nat.card ((trivialOn A N M).map q) = _ := natCard_map_mk' hH hM
      have h2 : Nat.card (A.map q) = _ := natCard_map_mk' hA hM
      rwa [h1, h2])
  obtain ⟨a, ha, rfl⟩ := hz
  refine hzE (Subgroup.mem_map_of_mem q ⟨ha, ?_⟩)
  exact Subgroup.mem_comap.2 (Subgroup.mem_centralizer_iff.2 fun y _ => (hzc y).symm)

/-! ### The theorem for faithful actions -/

private theorem hasTopCycle_aux [Nontrivial R] (n : ℕ) : ∀ (G : Type) [Group G] [Finite G]
    [Group.IsSolvable G] (N A : Subgroup G) [N.Normal] (r : ℕ), Nat.card G = n → ¬ p ∣ Nat.card N →
      IsElementaryAbelianSubgroup p A → Nat.card A = p ^ r → N ⊔ A = ⊤ →
        (∀ a ∈ A, (∀ x ∈ N, a * x = x * a) → a = 1) → HasTopCycle p R (N ⊔ A) r := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ _ N A _ r hG hN hA hr hNA hfaith
  have hp : p.Prime := Fact.out
  obtain _ | r := r
  · exact hasTopCycle_zero _
  -- the group `N` is not trivial
  have hNbot : N ≠ ⊥ := by
    rintro rfl
    have hA1 : A = ⊥ := (Subgroup.eq_bot_iff_forall A).2 fun a ha => hfaith a ha fun x hx => by
      rw [Subgroup.mem_bot.1 hx, mul_one, one_mul]
    rw [hA1, Subgroup.card_bot] at hr
    exact (Nat.one_lt_pow (Nat.succ_ne_zero r) hp.one_lt).ne hr
  -- a maximal normal subgroup of `G` in `N`
  obtain ⟨M, ⟨hMn, hMN⟩, hmax⟩ := (Set.toFinite {M : Subgroup G | M.Normal ∧ M < N}).exists_maximal
    ⟨⊥, inferInstance, bot_lt_iff_ne_bot.2 hNbot⟩
  have hM : ¬ p ∣ Nat.card M := fun h => hN (h.trans (Subgroup.card_dvd_of_le hMN.le))
  have hidx := natCard_le_trivialOn hMN (fun L hL hML hLN => le_antisymm (hmax ⟨hL, hLN⟩ hML) hML)
    hN hA hNA
  -- the induction hypothesis for `M B`
  have key (B : Subgroup G) (hBA : B ≤ A) (hBM : ∀ b ∈ B, ∀ x ∈ N, b * x * b⁻¹ * x⁻¹ ∈ M) (t : ℕ)
      (ht : Nat.card B = p ^ t) : HasTopCycle p R (M ⊔ B) t := by
    have hB := hA.mono hBA
    have hlt : Nat.card (M ⊔ B : Subgroup G) < n := by
      rw [← hG, ← Subgroup.card_top (G := G), ← hNA, natCard_sup hM hB, natCard_sup hN hA]
      refine Nat.mul_lt_mul_of_lt_of_le ?_ (Subgroup.card_le_of_le hBA) Nat.card_pos
      exact lt_of_le_of_ne (Subgroup.card_le_of_le hMN.le) fun h =>
        hMN.ne (Subgroup.eq_of_le_of_card_ge hMN.le h.ge)
    have hcard {L : Subgroup G} (hL : L ≤ M ⊔ B) : Nat.card (L.subgroupOf (M ⊔ B)) = Nat.card L :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hL).toEquiv
    have hsup : M.subgroupOf (M ⊔ B) ⊔ B.subgroupOf (M ⊔ B) = ⊤ := by
      rw [← Subgroup.subgroupOf_sup le_sup_left le_sup_right, Subgroup.subgroupOf_self]
    have h := ih _ hlt (M ⊔ B : Subgroup G) (M.subgroupOf (M ⊔ B)) (B.subgroupOf (M ⊔ B)) t rfl
      (by rwa [hcard le_sup_left]) (hB.subgroupOf _) (by rw [hcard le_sup_right, ht]) hsup
      fun b hb hcb => Subtype.ext (hfaith b.1 (hBA hb) fun x hx => ?_)
    · rw [hsup] at h
      have h' := h.map (M ⊔ B : Subgroup G).subtype_injective
      rwa [← MonoidHom.range_eq_map, Subgroup.range_subtype] at h'
    · refine commute_of_commutator_mem hM (hA.2 _ (hBA hb)) (fun m hm => ?_) (hBM _ hb) hx
      exact congrArg Subtype.val (hcb ⟨m, Subgroup.mem_sup_left hm⟩ hm)
  by_cases htriv : ∀ b ∈ A, ∀ x ∈ N, b * x * b⁻¹ * x⁻¹ ∈ M
  · exact (key A le_rfl htriv _ hr).mono (sup_le_sup_right hMN.le A)
  · push Not at htriv
    obtain ⟨a, ha, x, hx, hax⟩ := htriv
    have hBA : trivialOn A N M ≤ A := inf_le_left
    obtain ⟨t, ht⟩ := (natCard_eq_pow_iff_isPGroup p).2 (hA.mono hBA).isPGroup
    have ht' : t = r := by
      have h1 : r + 1 ≤ t + 1 := (Nat.pow_le_pow_iff_right hp.one_lt).1 (by
        rw [← hr, pow_succ, ← ht]
        exact hidx)
      have h2 : t < r + 1 := (Nat.pow_lt_pow_iff_right hp.one_lt).1 (by
        rw [← ht, ← hr]
        refine lt_of_le_of_ne (Subgroup.card_le_of_le hBA) fun h => hax ?_
        have := Subgroup.eq_of_le_of_card_ge hBA h.ge
        exact (mem_trivialOn_iff.1 (this ▸ ha)).2 x hx)
      omega
    subst ht'
    have hB := fun b hb => (mem_trivialOn_iff.1 hb : b ∈ A ∧ ∀ x ∈ N, b * x * b⁻¹ * x⁻¹ ∈ M).2
    exact (key _ hBA hB _ ht).step hMN.le hN hA hr hBA hB ha hx hax

/-- **Faithful actions of elementary abelian groups** (D. Quillen, *Homotopy properties of the poset
of nontrivial `p`-subgroups of a group*, 1978). Let `N` be a solvable normal subgroup of a finite
group whose order is prime to `p`, and let `A` be an elementary abelian `p`-subgroup of order
`p ^ r` such that no element `a ≠ 1` of `A` centralizes `N`. Then the poset of the nontrivial
elementary abelian `p`-subgroups of `N A` has a nonzero cycle on the chains with `r` elements, for
coefficients in every nontrivial commutative ring. These are the chains of the greatest length, so
the reduced homology in degree `r - 1` is not zero. -/
theorem hasTopCycle_of_faithful [Nontrivial R] {N A : Subgroup G} [N.Normal] [Group.IsSolvable N]
    (hN : ¬ p ∣ Nat.card N) (hA : IsElementaryAbelianSubgroup p A) {r : ℕ}
    (hr : Nat.card A = p ^ r) (hfaith : ∀ a ∈ A, (∀ x ∈ N, a * x = x * a) → a = 1) :
    HasTopCycle p R (N ⊔ A) r := by
  have hcard {L : Subgroup G} (hL : L ≤ N ⊔ A) : Nat.card (L.subgroupOf (N ⊔ A)) = Nat.card L :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hL).toEquiv
  have hsup : N.subgroupOf (N ⊔ A) ⊔ A.subgroupOf (N ⊔ A) = ⊤ := by
    rw [← Subgroup.subgroupOf_sup le_sup_left le_sup_right, Subgroup.subgroupOf_self]
  have hsolv : Group.IsSolvable (N ⊔ A : Subgroup G) := by
    have h1 : Group.IsSolvable (N.subgroupOf (N ⊔ A)) := Group.isSolvable_of_isSolvable_injective
      (f := (Subgroup.subgroupOfEquivOfLe (le_sup_left : N ≤ N ⊔ A)).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe (le_sup_left : N ≤ N ⊔ A)).injective
    have h2 : Group.IsSolvable ((N ⊔ A : Subgroup G) ⧸ N.subgroupOf (N ⊔ A)) := by
      refine Group.isSolvable_of_comm fun g h => ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ g
      obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective _ h
      have hmem (g : (N ⊔ A : Subgroup G)) : ∃ a ∈ A.subgroupOf (N ⊔ A),
          QuotientGroup.mk' (N.subgroupOf (N ⊔ A)) g = QuotientGroup.mk' _ a := by
        have hg : g ∈ N.subgroupOf (N ⊔ A) ⊔ A.subgroupOf (N ⊔ A) := hsup ▸ Subgroup.mem_top g
        obtain ⟨m, hm, a, ha, h⟩ := Subgroup.mem_sup_of_normal_left.1 hg
        refine ⟨a, ha, ?_⟩
        rw [← h, map_mul, show QuotientGroup.mk' (N.subgroupOf (N ⊔ A)) m = 1 from
          (QuotientGroup.eq_one_iff m).2 hm, one_mul]
      obtain ⟨a, ha, ha'⟩ := hmem g
      obtain ⟨b, hb, hb'⟩ := hmem h
      rw [ha', hb', ← map_mul, ← map_mul, (hA.subgroupOf _).1 a ha b hb]
    exact Group.isSolvable_of_subgroup_quotient (N.subgroupOf (N ⊔ A))
  have h := hasTopCycle_aux (p := p) (R := R) _ (N ⊔ A : Subgroup G) (N.subgroupOf (N ⊔ A))
    (A.subgroupOf (N ⊔ A)) r rfl (by rwa [hcard le_sup_left]) (hA.subgroupOf _)
    (by rw [hcard le_sup_right, hr]) hsup fun a ha hca =>
      Subtype.ext (hfaith a.1 ha fun x hx =>
        congrArg Subtype.val (hca ⟨x, Subgroup.mem_sup_left hx⟩ hx))
  rw [hsup] at h
  have h' := h.map (N ⊔ A : Subgroup G).subtype_injective
  rwa [← MonoidHom.range_eq_map, Subgroup.range_subtype] at h'

end TopComb.SubgroupComplexes
