module

public import TopComb.AntichainCutsets.StronglyConnectedGradings
public import Mathlib.Order.ModularLattice

/-!
# Posets with connected open intervals, and semimodular lattices

* `isStronglyConnected_Icc_of_isConnectedPoset`, `isStronglyConnected_of_isConnectedPoset`: **a
  bounded poset of finite height is strongly connected if every open interval that is not an
  antichain is connected** (A. Björner for finite posets, S. Foldes and R. Woodroofe).
* `isPairwiseLocallyStronglyConnected_of_isUpperModularLattice`: semimodular lattices of locally
  finite height are pairwise-locally strongly connected, and
  `exists_isGrading_forall_iff_of_isUpperModularLattice`: **their antichain cutsets are exactly the
  level sets.**

The proof of the first statement is an induction on the height. Two maximal chains of `[a, b]` that
contain an element `z` with `a < z < b` are joined by exchanges in `[a, z]` and in `[z, b]`. A path
of comparable elements in the open interval gives a sequence of such pairs.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 11.7.
* S. Foldes, R. Woodroofe, *Antichain cutsets of strongly connected posets*, arXiv:1109.5705.
-/

@[expose] public section

open Set

namespace TopComb.AntichainCutsets

variable {P : Type*} [PartialOrder P] {a b x y z : P} {E E' : Set P}

variable (P) in
/-- **Connected posets**: any two elements are joined by a finite sequence of elements in which
neighbours are comparable. -/
def IsConnectedPoset : Prop :=
  ∀ x y : P, Relation.ReflTransGen (fun u v => u ≤ v ∨ v ≤ u) x y

/-- Two maximal chains of `[a, b]` with a common element `z` are joined by exchanges, if this holds
for the maximal chains of `[a, z]` and of `[z, b]`. -/
theorem reflTransGen_exchangeStep_of_mem (haz : a ≤ z) (hzb : z ≤ b)
    (h₁ : IsExchangeConnected (maxChainsIn (Icc a z)))
    (h₂ : IsExchangeConnected (maxChainsIn (Icc z b))) (hE : E ∈ maxChainsIn (Icc a b))
    (hE' : E' ∈ maxChainsIn (Icc a b)) (hz : z ∈ E) (hz' : z ∈ E') :
    Relation.ReflTransGen (ExchangeStep (maxChainsIn (Icc a b))) E E' := by
  have hab := haz.trans hzb
  have ha := left_mem_of_maxChainsIn_Icc hab hE
  have hb := right_mem_of_maxChainsIn_Icc hab hE
  have ha' := left_mem_of_maxChainsIn_Icc hab hE'
  have hb' := right_mem_of_maxChainsIn_Icc hab hE'
  have hs₁ : Icc a z ⊆ Icc a b := Icc_subset_Icc_right hzb
  have hs₂ : Icc z b ⊆ Icc a b := Icc_subset_Icc_left haz
  have hc₁ := inter_Icc_mem_maxChainsIn hE' ha' hz' hs₁
  have hc₂ := inter_Icc_mem_maxChainsIn hE' hz' hb' hs₂
  have hF := replaceIcc_mem_maxChainsIn hE ha hz haz hs₁ hc₁
  have hzF : z ∈ replaceIcc E a z (E' ∩ Icc a z) := .inr ⟨hz', haz, le_rfl⟩
  have hbF : b ∈ replaceIcc E a z (E' ∩ Icc a z) := .inl ⟨hb, .inr hzb⟩
  refine (reflTransGen_replaceIcc h₁ haz hs₁ hE ha hz hc₁).trans ?_
  convert reflTransGen_replaceIcc h₂ hzb hs₂ hF hzF hbF hc₂ using 1
  refine (isAntichain_maxChainsIn _).eq hE' (replaceIcc_mem_maxChainsIn hF hzF hbF hzb hs₂ hc₂) ?_
  intro x hx
  rcases hE'.2.1.total hx hz' with h | h
  · exact .inl ⟨.inr ⟨hx, (hE'.1 hx).1, h⟩, .inl h⟩
  · exact .inr ⟨hx, h, (hE'.1 hx).2⟩

/-- **Connected open intervals.** Let `[a, b]` be an interval of finite height such that every open
interval `(x, y)` in it that contains two elements `u < v` is connected. Then `[a, b]` is strongly
connected. -/
theorem isStronglyConnected_Icc_of_isConnectedPoset (hh : HasFiniteHeight (Icc a b))
    (h : ∀ x y, a ≤ x → y ≤ b → (∃ u ∈ Ioo x y, ∃ v ∈ Ioo x y, u < v) →
      IsConnectedPoset (Ioo x y)) : IsStronglyConnected (Icc a b) := by
  rw [isStronglyConnected_coe_iff]
  obtain ⟨n, hn⟩ := hh
  replace hn : ∃ n, ∀ c : Finset P, IsChain (· ≤ ·) (c : Set P) → (c : Set P) ⊆ Icc a b →
      c.card ≤ n := by
    refine ⟨n + 1, fun c hc hc' => ?_⟩
    classical
    have := hn (c.subtype (· ∈ Icc a b)) fun u hu v hv huv => hc (Finset.mem_subtype.1 hu)
      (Finset.mem_subtype.1 hv) (Subtype.val_injective.ne huv)
    rwa [Finset.card_subtype, Finset.filter_true_of_mem fun x hx => hc' hx] at this
  clear n
  obtain ⟨n, hn⟩ := hn
  induction n generalizing a b with
  | zero =>
    intro E hE E' hE'
    rw [(isAntichain_maxChainsIn _).eq hE hE' fun x hx => by
      simpa using hn {x} (by simp) (by simpa using hE.1 hx)]
  | succ n ih =>
    -- a smaller interval, with an element `t` of `[a, b]` comparable to its elements
    have hI {u v t : P} (hu : a ≤ u) (hv : v ≤ b) (ht : t ∈ Icc a b) (ht' : t ∉ Icc u v)
        (h' : ∀ x ∈ Icc u v, t ≤ x ∨ x ≤ t) : IsExchangeConnected (maxChainsIn (Icc u v)) := by
      classical
      refine ih (fun x y hx hy => h x y (hu.trans hx) (hy.trans hv)) fun c hc hc' => ?_
      have := hn (insert t c) (by
        rw [Finset.coe_insert]
        exact hc.insert fun y hy _ => h' y (hc' hy)) (by
        rw [Finset.coe_insert]
        exact insert_subset ht (hc'.trans (Icc_subset_Icc hu hv)))
      rw [Finset.card_insert_of_notMem fun h => ht' (hc' h)] at this
      omega
    have h₁ {z : P} (hz : z ∈ Ioo a b) := hI le_rfl hz.2.le
      (right_mem_Icc.2 (hz.1.trans hz.2).le) (fun h => hz.2.not_ge h.2)
      fun x hx => .inr (hx.2.trans hz.2.le)
    have h₂ {z : P} (hz : z ∈ Ioo a b) := hI hz.1.le le_rfl
      (left_mem_Icc.2 (hz.1.trans hz.2).le) (fun h => hz.1.not_ge h.1)
      fun x hx => .inl (hz.1.le.trans hx.1)
    have key {z : P} (hz : z ∈ Ioo a b) {E E' : Set P} (hE : E ∈ maxChainsIn (Icc a b))
        (hE' : E' ∈ maxChainsIn (Icc a b)) (hzE : z ∈ E) (hzE' : z ∈ E') :=
      reflTransGen_exchangeStep_of_mem hz.1.le hz.2.le (h₁ hz) (h₂ hz) hE hE' hzE hzE'
    intro E hE E' hE'
    have hbd {E : Set P} (hE : E ∈ maxChainsIn (Icc a b)) {x : P} (hx : x ∈ E) (hxa : x ≠ a)
        (hxb : x ≠ b) : x ∈ Ioo a b :=
      ⟨lt_of_le_of_ne (hE.1 hx).1 hxa.symm, lt_of_le_of_ne (hE.1 hx).2 hxb⟩
    -- a chain without elements between `a` and `b` is contained in every other one
    have hsub {E E' : Set P} (hE : E ∈ maxChainsIn (Icc a b)) (hE' : E' ∈ maxChainsIn (Icc a b))
        (h : ¬ ∃ x ∈ E, x ∈ Ioo a b) : E = E' := by
      refine (isAntichain_maxChainsIn _).eq hE hE' fun x hx' => ?_
      have hab := (hE.1 hx').1.trans (hE.1 hx').2
      by_cases hxa : x = a
      · exact hxa ▸ left_mem_of_maxChainsIn_Icc hab hE'
      by_cases hxb : x = b
      · exact hxb ▸ right_mem_of_maxChainsIn_Icc hab hE'
      exact absurd ⟨x, hx', hbd hE hx' hxa hxb⟩ h
    by_cases hx : ∃ x ∈ E, x ∈ Ioo a b
    swap
    · rw [hsub hE hE' hx]
    by_cases hy : ∃ y ∈ E', y ∈ Ioo a b
    swap
    · rw [hsub hE' hE hy]
    obtain ⟨x, hxE, hx⟩ := hx
    obtain ⟨y, hyE', hy⟩ := hy
    by_cases huv : ∃ u ∈ Ioo a b, ∃ v ∈ Ioo a b, u < v
    · -- a path of comparable elements gives a sequence of chains with common elements
      have hpath := h a b le_rfl le_rfl huv ⟨x, hx⟩ ⟨y, hy⟩
      suffices H : ∀ w : Ioo a b, Relation.ReflTransGen (fun u v => u ≤ v ∨ v ≤ u) ⟨x, hx⟩ w →
          ∃ D ∈ maxChainsIn (Icc a b), w.1 ∈ D ∧
            Relation.ReflTransGen (ExchangeStep (maxChainsIn (Icc a b))) E D by
        obtain ⟨D, hD, hyD, hED⟩ := H _ hpath
        exact hED.trans (key hy hD hE' hyD hyE')
      intro w hw
      induction hw with
      | refl => exact ⟨E, hE, hxE, .refl⟩
      | @tail u v _ huv ih' =>
        obtain ⟨D, hD, huD, hED⟩ := ih'
        have hI {t : P} (ht : t ∈ Ioo a b) : t ∈ Icc a b := Ioo_subset_Icc_self ht
        obtain ⟨D', hD', hu', hv'⟩ : ∃ D ∈ maxChainsIn (Icc a b), u.1 ∈ D ∧ v.1 ∈ D := by
          rcases huv with h | h
          · exact exists_maxChainsIn_pair h (hI u.2) (hI v.2)
          · exact (exists_maxChainsIn_pair (x := v.1) (y := u.1) h (hI v.2) (hI u.2)).imp
              fun _ h => ⟨h.1, h.2.2, h.2.1⟩
        exact ⟨D', hD', hv', hED.trans (key u.2 hD hD' huD hu')⟩
    · -- the open interval is an antichain
      have hcov {z : P} (hz : z ∈ Ioo a b) {E : Set P} (hE : E ∈ maxChainsIn (Icc a b))
          (hzE : z ∈ E) : E = {a, z, b} := by
        have hab := (hz.1.trans hz.2).le
        ext w
        constructor
        · intro hw
          by_contra hne
          simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
          have hw' := hbd hE hw hne.1 hne.2.2
          rcases hE.2.1.total hw hzE with h | h
          · exact huv ⟨w, hw', z, hz, lt_of_le_of_ne h hne.2.1⟩
          · exact huv ⟨z, hz, w, hw', lt_of_le_of_ne h (Ne.symm hne.2.1)⟩
        · rintro (rfl | rfl | rfl)
          · exact left_mem_of_maxChainsIn_Icc hab hE
          · exact hzE
          · exact right_mem_of_maxChainsIn_Icc hab hE
      by_cases hxy : x = y
      · exact key hx hE hE' hxE (hxy ▸ hyE')
      · refine .single ⟨hE, hE', ?_⟩
        rw [hcov hx hE hxE, hcov hy hE' hyE',
          show symmDiff ({a, x, b} : Set P) {a, y, b} = {x, y} from ?_, ncard_pair hxy]
        ext w
        have h₁ := hx.1.ne'
        have h₂ := hx.2.ne
        have h₃ := hy.1.ne'
        have h₄ := hy.2.ne
        simp only [mem_symmDiff, mem_insert_iff, mem_singleton_iff]
        constructor
        · tauto
        · rintro (rfl | rfl) <;> tauto

/-- **Posets with connected open intervals.** A bounded poset of finite height is strongly connected
if every open interval of nonzero height, that is, with two elements `u < v`, is connected.
Lemma 11 of arXiv:1109.5705. -/
theorem isStronglyConnected_of_isConnectedPoset [BoundedOrder P] (hh : HasFiniteHeight P)
    (h : ∀ x y : P, (∃ u ∈ Ioo x y, ∃ v ∈ Ioo x y, u < v) → IsConnectedPoset (Ioo x y)) :
    IsStronglyConnected P := by
  have := isStronglyConnected_Icc_of_isConnectedPoset (hh.icc ⊥ ⊤) fun x y _ _ => h x y
  rwa [isStronglyConnected_coe_iff, Icc_bot_top, ← isStronglyConnected_iff] at this

theorem exists_covBy_mem_of_finite {c : Set P} (h : x < y) (hc : c ∈ maxChainsIn (Icc x y))
    (hfin : c.Finite) : ∃ p ∈ c, x ⋖ p := by
  obtain ⟨p, ⟨hp, hxp⟩, hmin⟩ := (hfin.inter_of_left (Ioi x)).exists_minimal
    ⟨y, right_mem_of_maxChainsIn_Icc h.le hc, h⟩
  refine ⟨p, hp, hxp, fun u hxu hup => ?_⟩
  refine (hmin ⟨hc.2.2 u ⟨hxu.le, hup.le.trans (hc.1 hp).2⟩ fun z hz => ?_, hxu⟩ hup.le).not_gt hup
  rcases (hc.1 hz).1.eq_or_lt with h' | h'
  · exact .inr (h' ▸ hxu.le)
  · exact .inl (hup.le.trans ((hc.2.1.total hz hp).elim (fun h => hmin ⟨hz, h'⟩ h) id))

/-! ### Semimodular lattices -/

section Semimodular

variable {L : Type*} [Lattice L] [IsUpperModularLattice L]

theorem exists_covBy_le_of_lt (hd : IsDiscretePoset P) (h : x < y) : ∃ p, x ⋖ p ∧ p ≤ y := by
  obtain ⟨c, hc, hfin⟩ := hd.exists_finite h.le
  obtain ⟨p, hp, hxp⟩ := exists_covBy_mem_of_finite h hc hfin
  exact ⟨p, hxp, (hc.1 hp).2⟩

/-- In a semimodular lattice an open interval with two elements `u < v` is connected. -/
theorem isConnectedPoset_Ioo_of_isUpperModularLattice (hd : IsDiscretePoset L) {x y : L}
    (h : ∃ u ∈ Ioo x y, ∃ v ∈ Ioo x y, u < v) : IsConnectedPoset (Ioo x y) := by
  -- the join of two covers of `x` is not `y`
  have hcov {p q : L} (hp : x ⋖ p) (hq : x ⋖ q) (hpq : p ≠ q) : q ⋖ p ⊔ q := by
    refine covBy_sup_of_inf_covBy_left ?_
    rwa [show p ⊓ q = x from ((hp.eq_or_eq (le_inf hp.le hq.le) inf_le_left).resolve_right
      fun h => hpq ((hq.eq_or_eq hp.le (inf_eq_left.1 h)).resolve_left hp.ne'))]
  have hlt {p q : L} (hp : x ⋖ p) (hq : x ⋖ q) (hpy : p < y) (hqy : q < y) : p ⊔ q < y := by
    refine lt_of_le_of_ne (sup_le hpy.le hqy.le) fun e => ?_
    have hpq : p ≠ q := by rintro rfl; exact hpy.ne (by simpa using e)
    have hp' : p ⋖ y := e ▸ sup_comm q p ▸ hcov hq hp hpq.symm
    have hq' : q ⋖ y := e ▸ hcov hp hq hpq
    obtain ⟨u, hu, v, hv, huv⟩ := h
    obtain ⟨t, ht, htu⟩ := exists_covBy_le_of_lt hd hu.1
    have key {p : L} (hp : x ⋖ p) (hp' : p ⋖ y) (hne : p ≠ t) : False := by
      have h₁ := hcov hp ht hne
      have h₂ : p ⊔ t = y := (hp'.eq_or_eq le_sup_left (sup_le hp'.le
        (htu.trans hu.2.le))).resolve_left fun h => by
          rw [h] at h₁
          exact hne ((hp.eq_or_eq ht.le h₁.le).resolve_left ht.ne').symm
      rw [h₂] at h₁
      exact h₁.2 (htu.trans_lt huv) hv.2
    by_cases hpt : p = t
    · exact key hq hq' fun h => hpq (hpt.trans h.symm)
    · exact key hp hp' hpt
  intro p q
  obtain ⟨p', hp, hpp'⟩ := exists_covBy_le_of_lt hd p.2.1
  obtain ⟨q', hq, hqq'⟩ := exists_covBy_le_of_lt hd q.2.1
  have hp'y := hpp'.trans_lt p.2.2
  have hq'y := hqq'.trans_lt q.2.2
  let r : Ioo x y := ⟨p' ⊔ q', hp.lt.trans_le le_sup_left, hlt hp hq hp'y hq'y⟩
  exact (((Relation.ReflTransGen.single (b := ⟨p', hp.lt, hp'y⟩) (.inr hpp')).tail (c := r)
    (.inl le_sup_left)).tail (c := ⟨q', hq.lt, hq'y⟩) (.inr le_sup_right)).tail (.inl hqq')

/-- Semimodular lattices of locally finite height are locally and pairwise-locally strongly
connected. -/
theorem isPairwiseLocallyStronglyConnected_of_isUpperModularLattice
    (hh : ∀ a b : L, a ≤ b → HasFiniteHeight (Icc a b)) : IsPairwiseLocallyStronglyConnected L :=
  isPairwiseLocallyStronglyConnected_of_isLocallyStronglyConnected
    (fun a b hab => isStronglyConnected_Icc_of_isConnectedPoset (hh a b hab) fun _ _ _ _ =>
      isConnectedPoset_Ioo_of_isUpperModularLattice (isDiscretePoset_of_hasFiniteHeight hh))
    (fun x y => ⟨x ⊓ y, inf_le_left, inf_le_right⟩) fun x y => ⟨x ⊔ y, le_sup_left, le_sup_right⟩

/-- **Semimodular lattices.** A semimodular lattice of locally finite height has a grading with
values in a set of integers, and its antichain cutsets are exactly the level sets. The first case of
Proposition 3 of arXiv:1109.5705. -/
theorem exists_isGrading_forall_iff_of_isUpperModularLattice
    (hh : ∀ a b : L, a ≤ b → HasFiniteHeight (Icc a b)) :
    ∃ (R : Set ℤ) (ρ : L → R), IsGrading ρ ∧
      ∀ A : Set L, IsAntichainCutset A ↔ IsLevelSet ρ A :=
  (isPairwiseLocallyStronglyConnected_of_isUpperModularLattice hh).exists_isGrading_forall_iff
    (isDiscretePoset_of_hasFiniteHeight hh)

end Semimodular

end TopComb.AntichainCutsets
