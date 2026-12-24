module

public import TopComb.Combinatorics.PartitionLattice

/-!
# Partitions into pairs and points

A *pairing* is a partition of a set `V` whose blocks have at most two elements. This file studies
the maximal pairings among those that refine a given partition `t`: in every block of `t` at most
one point is not in a pair.

* `TopComb.IsPairing`, `TopComb.IsMaxPairing t`: pairings, and the maximal pairings that refine `t`.
* `TopComb.IsPairing.exists_isMaxPairing`: a pairing that refines `t` refines a maximal one.
* `TopComb.IsMaxPairing.exists_perm`: any two maximal pairings `σ`, `σ'` that refine `t` and are
  refined by a pairing `a` are conjugate under a permutation of `V` that preserves all partitions
  coarser than `t` and all partitions finer than `a`.
* `TopComb.IsPairing.exists_perm_of_partitionRank_eq`: two pairings with the same number of pairs
  that are refined by `a` are conjugate under a permutation that fixes the points of the pairs of
  `a`; `TopComb.exists_perm_of_image_partitionRank_eq`: two chains of pairings with the same numbers
  of pairs are conjugate.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: pp. 198–199.
-/

@[expose] public section

open Set

namespace TopComb

variable {V : Type*}

/-! ### Permutations that preserve a partition -/

theorem setoidCongr_one (r : Setoid V) : setoidCongr (1 : Equiv.Perm V) r = r := rfl

theorem setoidCongr_mul (g h : Equiv.Perm V) (r : Setoid V) :
    setoidCongr (g * h) r = setoidCongr g (setoidCongr h r) := rfl

/-- A permutation that maps every block of `t` to itself preserves the partitions coarser than `t`.
-/
theorem setoidCongr_eq_of_le {g : Equiv.Perm V} {t s : Setoid V} (hg : ∀ x, t (g x) x)
    (h : t ≤ s) : setoidCongr g s = s := by
  refine Setoid.ext fun x y => ?_
  obtain ⟨x, rfl⟩ := g.surjective x
  obtain ⟨y, rfl⟩ := g.surjective y
  rw [setoidCongr_apply_apply]
  exact ⟨fun hxy => s.trans' (h (hg x)) (s.trans' hxy (s.symm' (h (hg y)))),
    fun hxy => s.trans' (s.symm' (h (hg x))) (s.trans' hxy (h (hg y)))⟩

/-- A permutation that fixes the points in the nontrivial blocks of `a` preserves the partitions
finer than `a`. -/
theorem setoidCongr_eq_of_ge {g : Equiv.Perm V} {a s : Setoid V}
    (hg : ∀ x y, a x y → x ≠ y → g x = x) (h : s ≤ a) : setoidCongr g s = s := by
  have key : ∀ x y, s x y → setoidCongr g s x y := fun x y hxy => by
    rcases eq_or_ne x y with rfl | hne
    · exact Setoid.refl' _ _
    · have h₁ := hg x y (h hxy) hne
      have h₂ := hg y x (a.symm' (h hxy)) hne.symm
      rw [← h₁, ← h₂, setoidCongr_apply_apply]
      exact hxy
  refine Setoid.ext fun x y => ⟨fun hxy => ?_, key x y⟩
  obtain ⟨x, rfl⟩ := g.surjective x
  obtain ⟨y, rfl⟩ := g.surjective y
  rw [setoidCongr_apply_apply] at hxy
  rcases eq_or_ne x y with rfl | hne
  · exact Setoid.refl' _ _
  · rwa [hg x y (h hxy) hne, hg y x (a.symm' (h hxy)) hne.symm]

/-! ### Pairings -/

/-- A partition is a pairing if its blocks have at most two elements. -/
def IsPairing (r : Setoid V) : Prop := ∀ x y z, r x y → r x z → x = y ∨ x = z ∨ y = z

variable {r s t a σ σ' : Setoid V}

theorem isPairing_bot : IsPairing (⊥ : Setoid V) := fun _ _ _ h _ => .inl h

theorem IsPairing.mono (h : IsPairing r) (hs : s ≤ r) : IsPairing s :=
  fun x y z hy hz => h x y z (hs hy) (hs hz)

theorem isPairing_blockSetoid_pair (a b : V) : IsPairing (blockSetoid {a, b}) := by
  rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨hx', hz⟩)
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp

theorem IsPairing.setoidCongr (h : IsPairing r) (g : Equiv.Perm V) :
    IsPairing (TopComb.setoidCongr g r) := fun _ _ _ hy hz =>
  (h _ _ _ hy hz).imp (fun e => g.symm.injective e)
    (.imp (fun e => g.symm.injective e) fun e => g.symm.injective e)

theorem isPairing_setoidCongr_iff {g : Equiv.Perm V} :
    IsPairing (setoidCongr g r) ↔ IsPairing r := by
  refine ⟨fun h => ?_, fun h => h.setoidCongr g⟩
  have := h.setoidCongr g⁻¹
  rwa [← setoidCongr_mul, inv_mul_cancel, setoidCongr_one] at this

/-- The partition with one block is not a pairing if there are at least three points. -/
theorem not_isPairing_top (hV : 3 ≤ Nat.card V) : ¬ IsPairing (⊤ : Setoid V) := by
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hV
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := Fintype.two_lt_card_iff.1 hV
  intro h
  rcases h x y z trivial trivial with e | e | e
  exacts [hxy e, hxz e, hyz e]

/-! ### Maximal pairings -/

/-- The maximal elements among the pairings that refine the partition `t`. -/
def IsMaxPairing (t σ : Setoid V) : Prop := Maximal (fun s => IsPairing s ∧ s ≤ t) σ

theorem IsMaxPairing.isPairing (h : IsMaxPairing t σ) : IsPairing σ := h.prop.1

theorem IsMaxPairing.le (h : IsMaxPairing t σ) : σ ≤ t := h.prop.2

theorem IsMaxPairing.eq_of_le (h : IsMaxPairing t σ) (hs : IsPairing s) (hst : s ≤ t)
    (hσ : σ ≤ s) : σ = s := Maximal.eq_of_le h ⟨hs, hst⟩ hσ

/-- Every pairing that refines `t` refines a maximal one. -/
theorem IsPairing.exists_isMaxPairing [Finite V] (h : IsPairing a) (hat : a ≤ t) :
    ∃ σ, a ≤ σ ∧ IsMaxPairing t σ :=
  (toFinite {s : Setoid V | IsPairing s ∧ s ≤ t}).exists_le_maximal
    (show IsPairing a ∧ a ≤ t from ⟨h, hat⟩)

/-- A maximal pairing below a coarser partition that still refines `s` is maximal below `s`. -/
theorem IsMaxPairing.of_le (h : IsMaxPairing t σ) (hst : s ≤ t) (hσ : σ ≤ s) :
    IsMaxPairing s σ := ⟨⟨h.isPairing, hσ⟩, fun u hu hle =>
    h.2 (show IsPairing u ∧ u ≤ t from ⟨hu.1, hu.2.trans hst⟩) hle⟩

/-- A pairing that refines `t` is maximal if and only if every block of `t` has at most one point
that is not in a pair. -/
theorem IsMaxPairing.rel_of_forall_eq (h : IsMaxPairing t σ) {x y : V} (hxy : t x y)
    (hx : ∀ z, σ x z → z = x) (hy : ∀ z, σ y z → z = y) : x = y := by
  by_contra hne
  have hnr : ¬ σ x y := fun h => hne (hx y h).symm
  have hp : IsPairing (mergeBlocks σ x y) := by
    have key : ∀ z, σ x z ∨ σ y z → z = x ∨ z = y := fun z hz => hz.imp (hx z) (hy z)
    rintro u v w (huv | ⟨hu, hv⟩) (huw | ⟨hu', hw⟩)
    · exact h.isPairing u v w huv huw
    · rcases key u hu' with rfl | rfl
      exacts [.inl (hx v huv).symm, .inl (hy v huv).symm]
    · rcases key u hu with rfl | rfl
      exacts [.inr (.inl (hx w huw).symm), .inr (.inl (hy w huw).symm)]
    · rcases key u hu with rfl | rfl <;> rcases key v hv with rfl | rfl <;>
        rcases key w hw with rfl | rfl <;> simp
  have := h.eq_of_le hp (mergeBlocks_le_iff.2 ⟨h.le, hxy⟩) (le_mergeBlocks σ x y)
  exact hnr (this ▸ mergeBlocks_rel σ x y)

/-- A maximal pairing that refines a partition `t ≠ ⊥` contains a pair. -/
theorem IsMaxPairing.ne_bot (h : IsMaxPairing t σ) (ht : t ≠ ⊥) : σ ≠ ⊥ := by
  rintro rfl
  refine ht (le_bot_iff.1 fun x y hxy => ?_)
  exact h.rel_of_forall_eq hxy (fun _ e => Eq.symm e) fun _ e => Eq.symm e

/-- A maximal pairing is not the partition with one block if there are at least three points. -/
theorem IsPairing.ne_top (h : IsPairing r) (hV : 3 ≤ Nat.card V) : r ≠ ⊤ :=
  fun e => not_isPairing_top hV (e ▸ h)

/-- The image of a maximal pairing under a permutation. -/
theorem IsMaxPairing.setoidCongr (h : IsMaxPairing t σ) (g : Equiv.Perm V) :
    IsMaxPairing (TopComb.setoidCongr g t) (TopComb.setoidCongr g σ) := by
  refine ⟨⟨h.isPairing.setoidCongr g, (TopComb.setoidCongr g).monotone h.le⟩, fun s hs hle => ?_⟩
  obtain ⟨s, rfl⟩ := (TopComb.setoidCongr g).surjective s
  have hs₁ := isPairing_setoidCongr_iff.1 hs.1
  exact (TopComb.setoidCongr g).monotone
    (h.2 ⟨hs₁, (TopComb.setoidCongr g).le_iff_le.1 hs.2⟩ ((TopComb.setoidCongr g).le_iff_le.1 hle))

/-- **Maximal pairings are conjugate.** Let `σ` and `σ'` be maximal among the pairings that refine
`t`, and let both be refined by `a`. Then a permutation takes `σ` to `σ'` that maps every block of
`t` to itself and fixes the points of the pairs of `a`. In particular it preserves all partitions
that are coarser than `t` or finer than `a`. -/
theorem IsMaxPairing.exists_perm [Finite V] (hσ : IsMaxPairing t σ) (hσ' : IsMaxPairing t σ')
    (ha : a ≤ σ) (ha' : a ≤ σ') : ∃ g : Equiv.Perm V, (∀ x, t (g x) x) ∧
      (∀ x y, a x y → x ≠ y → g x = x) ∧ TopComb.setoidCongr g σ = σ' := by
  classical
  induction hi : σ ⊓ σ' using WellFoundedGT.induction generalizing σ with
  | _ i ih =>
  subst hi
  by_cases hle : σ' ≤ σ
  · exact ⟨1, fun x => t.refl' x, fun _ _ _ _ => rfl,
      (hσ'.eq_of_le hσ.isPairing hσ.le hle).symm⟩
  -- A pair `x y` of `σ'` that is not a pair of `σ`; the point `x` has a partner `x'` in `σ`.
  obtain ⟨x, y, hxy, hnxy, x', hx', hne⟩ : ∃ x y, σ' x y ∧ ¬ σ x y ∧ ∃ x', σ x x' ∧ x' ≠ x := by
    obtain ⟨x, y, hxy, hnxy⟩ : ∃ x y, σ' x y ∧ ¬ σ x y := by
      by_contra! H
      exact hle fun x y => H x y
    by_cases hx : ∀ z, σ x z → z = x
    · by_cases hy : ∀ z, σ y z → z = y
      · exact (hnxy (hσ.rel_of_forall_eq (hσ'.le hxy) hx hy ▸ σ.refl' x)).elim
      · push Not at hy
        exact ⟨y, x, σ'.symm' hxy, fun h => hnxy (σ.symm' h), hy⟩
    · push Not at hx
      exact ⟨x, y, hxy, hnxy, hx⟩
  have hxney : x ≠ y := fun e => hnxy (e ▸ σ.refl' x)
  have hx'y : x' ≠ y := fun e => hnxy (e ▸ hx')
  -- The partners are unique.
  have hy₁ : ∀ v, σ' y v → v = y ∨ v = x := fun v hv => by
    rcases hσ'.isPairing y x v (σ'.symm' hxy) hv with e | e | e
    exacts [(hxney e.symm).elim, .inl e.symm, .inr e.symm]
  have hx₁ : ∀ v, σ' x v → v = x ∨ v = y := fun v hv => by
    rcases hσ'.isPairing x y v hxy hv with e | e | e
    exacts [(hxney e).elim, .inl e.symm, .inr e.symm]
  have hx'₁ : ∀ v, σ x' v → v = x' ∨ v = x := fun v hv => by
    rcases hσ.isPairing x' x v (σ.symm' hx') hv with e | e | e
    exacts [(hne e).elim, .inl e.symm, .inr e.symm]
  -- A common pair of `σ` and `σ'` contains neither `y` nor `x'`.
  have hfix : ∀ u v, σ u v → σ' u v → u ≠ v → Equiv.swap y x' u = u := by
    intro u v h h' huv
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
    · rintro rfl
      rcases hy₁ v h' with rfl | rfl
      exacts [huv rfl, hnxy (σ.symm' h)]
    · rintro rfl
      rcases hx'₁ v h with rfl | rfl
      · exact huv rfl
      · rcases hx₁ u (σ'.symm' h') with e | e
        exacts [hne e, hx'y e]
  have htw : ∀ u, t (Equiv.swap y x' u) u := by
    have h₁ : t y x' := t.trans' (t.symm' (hσ'.le hxy)) (hσ.le hx')
    intro u
    rcases eq_or_ne u y with rfl | hu
    · rw [Equiv.swap_apply_left]
      exact t.symm' h₁
    rcases eq_or_ne u x' with rfl | hu'
    · rwa [Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hu hu']
  have hinf : TopComb.setoidCongr (Equiv.swap y x') (σ ⊓ σ') = σ ⊓ σ' :=
    setoidCongr_eq_of_ge (a := σ ⊓ σ') (fun u v h => hfix u v h.1 h.2) le_rfl
  have hmono := (TopComb.setoidCongr (Equiv.swap y x')).monotone
    (inf_le_left : σ ⊓ σ' ≤ σ)
  rw [hinf] at hmono
  have hmax : IsMaxPairing t (TopComb.setoidCongr (Equiv.swap y x') σ) := by
    have := hσ.setoidCongr (Equiv.swap y x')
    rwa [setoidCongr_eq_of_le htw le_rfl] at this
  have hlt : σ ⊓ σ' < TopComb.setoidCongr (Equiv.swap y x') σ ⊓ σ' := by
    refine lt_of_le_not_ge (le_inf hmono inf_le_right) fun h => hnxy (h ⟨?_, hxy⟩).1
    have h₁ : Equiv.swap y x' x = x := Equiv.swap_apply_of_ne_of_ne hxney hne.symm
    have h₂ : Equiv.swap y x' x' = y := Equiv.swap_apply_right y x'
    have := (setoidCongr_apply_apply (e := Equiv.swap y x') (r := σ) (x := x) (y := x')).2 hx'
    rwa [h₁, h₂] at this
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := ih _ hlt hmax ((le_inf ha ha').trans hmono) rfl
  refine ⟨g * Equiv.swap y x', fun u => t.trans' (hg₁ _) (htw u), fun u v h huv => ?_, hg₃⟩
  rw [Equiv.Perm.mul_apply, hfix u v (ha h) (ha' h) huv, hg₂ u v h huv]

/-! ### Pairings with the same number of pairs -/

/-- **Pairings with the same number of pairs are conjugate.** If `σ` and `σ'` are pairings of the
same rank that are refined by `a`, then a permutation takes `σ` to `σ'` that fixes the points of the
pairs of `a`. -/
theorem IsPairing.exists_perm_of_partitionRank_eq [Finite V] (hσ : IsPairing σ)
    (hσ' : IsPairing σ') (hrank : partitionRank σ = partitionRank σ') (ha : a ≤ σ) (ha' : a ≤ σ') :
    ∃ g : Equiv.Perm V, (∀ x y, a x y → x ≠ y → g x = x) ∧ TopComb.setoidCongr g σ = σ' := by
  classical
  induction hi : σ ⊓ σ' using WellFoundedGT.induction generalizing σ with
  | _ i ih =>
  subst hi
  have heq : ∀ {s t : Setoid V}, s ≤ t → partitionRank s = partitionRank t → s = t :=
    fun hle h => hle.eq_or_lt.resolve_right fun hlt => (partitionRank_strictMono hlt).ne h
  by_cases hle : σ' ≤ σ
  · exact ⟨1, fun _ _ _ _ => rfl, (heq hle hrank.symm).symm⟩
  have hle' : ¬ σ ≤ σ' := fun h => hle (heq h hrank).ge
  -- A pair `x y` of `σ'` and a pair `u v` of `σ` that are not common to both.
  obtain ⟨x, y, u, v, hxy, hnxy, huv, hnuv, huy, hvx, hvy⟩ : ∃ x y u v, σ' x y ∧ ¬ σ x y ∧ σ u v ∧
      ¬ σ' u v ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
    obtain ⟨x, y, hxy, hnxy⟩ : ∃ x y, σ' x y ∧ ¬ σ x y := by
      by_contra! H
      exact hle fun x y => H x y
    have hne : x ≠ y := fun e => hnxy (e ▸ σ.refl' x)
    have key : ∀ x y, σ' x y → ¬ σ x y → x ≠ y → ∀ z, σ x z → z ≠ x → ∃ x y u v, σ' x y ∧
        ¬ σ x y ∧ σ u v ∧ ¬ σ' u v ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
      intro x y hxy hnxy hne z hz hzx
      have hzy : z ≠ y := fun e => hnxy (e ▸ hz)
      refine ⟨x, y, x, z, hxy, hnxy, hz, fun h => ?_, hne, hzx, hzy⟩
      rcases hσ' x y z hxy h with e | e | e
      exacts [hne e, hzx e.symm, hzy e.symm]
    by_cases hx : ∀ z, σ x z → z = x
    · by_cases hy : ∀ z, σ y z → z = y
      · obtain ⟨u, v, huv, hnuv⟩ : ∃ u v, σ u v ∧ ¬ σ' u v := by
          by_contra! H
          exact hle' fun x y => H x y
        have huv' : u ≠ v := fun e => hnuv (e ▸ σ'.refl' u)
        refine ⟨x, y, u, v, hxy, hnxy, huv, hnuv, ?_, ?_, ?_⟩
        · rintro rfl
          exact huv' (hy v huv).symm
        · rintro rfl
          exact huv' (hx u (σ.symm' huv))
        · rintro rfl
          exact huv' (hy u (σ.symm' huv))
      · push Not at hy
        obtain ⟨z, hz, hzy⟩ := hy
        exact key y x (σ'.symm' hxy) (fun h => hnxy (σ.symm' h)) hne.symm z hz hzy
    · push Not at hx
      obtain ⟨z, hz, hzx⟩ := hx
      exact key x y hxy hnxy hne z hz hzx
  have hne : x ≠ y := fun e => hnxy (e ▸ σ.refl' x)
  have hne' : u ≠ v := fun e => hnuv (e ▸ σ'.refl' u)
  have hpartner : ∀ {s : Setoid V}, IsPairing s → ∀ {p q r}, s p q → s p r → p ≠ q → p ≠ r →
      q = r := fun hs _ _ _ h₁ h₂ h₃ h₄ => ((hs _ _ _ h₁ h₂).resolve_left h₃).resolve_left h₄
  set w : Equiv.Perm V := Equiv.swap x u * Equiv.swap y v with hw
  have hwu : w u = x := by
    rw [hw, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huy hne', Equiv.swap_apply_right]
  have hwv : w v = y := by
    rw [hw, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hne.symm huy.symm]
  -- The points of the common pairs are fixed.
  have hfix : ∀ p q, σ p q → σ' p q → p ≠ q → w p = p := by
    intro p q h h' hpq
    have hpx : p ≠ x := by
      rintro rfl
      exact hnxy (hpartner hσ' hxy h' hne hpq ▸ h)
    have hpy : p ≠ y := by
      rintro rfl
      exact hnxy (hpartner hσ' (σ'.symm' hxy) h' hne.symm hpq ▸ σ.symm' h)
    have hpu : p ≠ u := by
      rintro rfl
      exact hnuv (hpartner hσ huv h hne' hpq ▸ h')
    have hpv : p ≠ v := by
      rintro rfl
      exact hnuv (hpartner hσ (σ.symm' huv) h hne'.symm hpq ▸ σ'.symm' h')
    rw [hw, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hpy hpv,
      Equiv.swap_apply_of_ne_of_ne hpx hpu]
  have hinf : TopComb.setoidCongr w (σ ⊓ σ') = σ ⊓ σ' :=
    setoidCongr_eq_of_ge (a := σ ⊓ σ') (fun p q h => hfix p q h.1 h.2) le_rfl
  have hmono := (TopComb.setoidCongr w).monotone (inf_le_left : σ ⊓ σ' ≤ σ)
  rw [hinf] at hmono
  have hlt : σ ⊓ σ' < TopComb.setoidCongr w σ ⊓ σ' := by
    refine lt_of_le_not_ge (le_inf hmono inf_le_right) fun h => hnxy (h ⟨?_, hxy⟩).1
    have := (setoidCongr_apply_apply (e := w) (r := σ) (x := u) (y := v)).2 huv
    rwa [hwu, hwv] at this
  have hrank' : partitionRank (TopComb.setoidCongr w σ) = partitionRank σ := by
    rw [partitionRank, partitionRank, numBlocks_setoidCongr]
  obtain ⟨g, hg₂, hg₃⟩ := ih _ hlt (hσ.setoidCongr w) (hrank'.trans hrank)
    ((le_inf ha ha').trans hmono) rfl
  refine ⟨g * w, fun p q h hpq => ?_, hg₃⟩
  rw [Equiv.Perm.mul_apply, hfix p q (ha h) (ha' h) hpq, hg₂ p q h hpq]

/-- A nonempty finite chain has a largest element. -/
theorem exists_forall_le_of_isChain {P : Type*} [PartialOrder P] {s : Finset P}
    (hs : IsChain (· ≤ ·) (s : Set P)) (hne : s.Nonempty) : ∃ m ∈ s, ∀ r ∈ s, r ≤ m := by
  obtain ⟨m, hm⟩ := s.exists_maximal hne
  exact ⟨m, hm.prop, fun r hr => (hs.total hr hm.prop).elim id fun h => hm.2 hr h⟩

/-- **Chains of pairings with the same numbers of pairs are conjugate.** -/
theorem exists_perm_of_image_partitionRank_eq [Finite V] {s t : Finset (Setoid V)}
    (hs : IsChain (· ≤ ·) (s : Set (Setoid V))) (ht : IsChain (· ≤ ·) (t : Set (Setoid V)))
    (hsp : ∀ r ∈ s, IsPairing r) (htp : ∀ r ∈ t, IsPairing r)
    (h : partitionRank '' (s : Set (Setoid V)) = partitionRank '' (t : Set (Setoid V))) :
    ∃ g : Equiv.Perm V, ∀ r, setoidCongr g r ∈ t ↔ r ∈ s := by
  classical
  induction hn : s.card generalizing s t with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hn
    rw [Finset.coe_empty, image_empty, eq_comm, image_eq_empty, Finset.coe_eq_empty] at h
    exact ⟨1, fun r => by simp [h]⟩
  | succ n ih =>
    have hsne : s.Nonempty := Finset.card_pos.1 (by omega)
    have htne : t.Nonempty := by
      rw [← Finset.coe_nonempty, ← image_nonempty (f := partitionRank), ← h]
      exact hsne.to_set.image _
    obtain ⟨m, hm, hmax⟩ := exists_forall_le_of_isChain hs hsne
    obtain ⟨m', hm', hmax'⟩ := exists_forall_le_of_isChain ht htne
    have hrank : partitionRank m = partitionRank m' := by
      obtain ⟨r, hr, hr'⟩ : partitionRank m ∈ partitionRank '' (t : Set (Setoid V)) :=
        h ▸ ⟨m, hm, rfl⟩
      obtain ⟨r₁, hr₁, hr₁'⟩ : partitionRank m' ∈ partitionRank '' (s : Set (Setoid V)) :=
        h ▸ ⟨m', hm', rfl⟩
      have h₁ := partitionRank_strictMono.monotone (hmax' r hr)
      have h₂ := partitionRank_strictMono.monotone (hmax r₁ hr₁)
      omega
    have hsub : ∀ {s t : Finset (Setoid V)} {m m' : Setoid V}, (∀ r ∈ s, r ≤ m) →
        partitionRank '' (s : Set (Setoid V)) ⊆ partitionRank '' (t : Set (Setoid V)) →
        partitionRank m = partitionRank m' →
        partitionRank '' (s.erase m : Set (Setoid V)) ⊆
          partitionRank '' (t.erase m' : Set (Setoid V)) := by
      rintro s t m m' hmax hst hrank _ ⟨r, hr, rfl⟩
      obtain ⟨hne, hr⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hr)
      obtain ⟨r', hr', he⟩ := hst ⟨r, hr, rfl⟩
      refine ⟨r', Finset.mem_coe.2 (Finset.mem_erase.2 ⟨?_, hr'⟩), he⟩
      rintro rfl
      exact (partitionRank_strictMono ((hmax r hr).lt_of_ne hne)).ne (he.symm.trans hrank.symm)
    have hs' := hs.mono (Finset.coe_subset.2 (Finset.erase_subset m s))
    have ht' := ht.mono (Finset.coe_subset.2 (Finset.erase_subset m' t))
    obtain ⟨g, hg⟩ := ih hs' ht' (fun r hr => hsp r (Finset.mem_of_mem_erase hr))
      (fun r hr => htp r (Finset.mem_of_mem_erase hr))
      ((hsub hmax h.subset hrank).antisymm (hsub hmax' h.symm.subset hrank.symm))
      (by rw [Finset.card_erase_of_mem hm]; omega)
    -- The largest element of `t` without `m'`.
    obtain ⟨a, ham, hag, hta⟩ : ∃ a, a ≤ m' ∧ a ≤ setoidCongr g m ∧ ∀ r ∈ t.erase m', r ≤ a := by
      rcases (t.erase m').eq_empty_or_nonempty with he | hne
      · exact ⟨⊥, bot_le, bot_le, fun r hr => absurd hr (he ▸ Finset.notMem_empty r)⟩
      · obtain ⟨a, ha, hta⟩ := exists_forall_le_of_isChain ht' hne
        obtain ⟨b, rfl⟩ := (setoidCongr g).surjective a
        exact ⟨_, hmax' _ (Finset.mem_of_mem_erase ha), (setoidCongr g).monotone
          (hmax b (Finset.mem_of_mem_erase ((hg b).1 ha))), hta⟩
    obtain ⟨k, hk, hkm⟩ := ((hsp m hm).setoidCongr g).exists_perm_of_partitionRank_eq (htp m' hm')
      (by rw [partitionRank, numBlocks_setoidCongr]; exact hrank) hag ham
    have hfix : ∀ r ∈ t.erase m', setoidCongr k r = r := fun r hr =>
      setoidCongr_eq_of_ge hk (hta r hr)
    refine ⟨k * g, fun r => ?_⟩
    rw [setoidCongr_mul]
    constructor
    · intro hr
      by_cases he : setoidCongr k (setoidCongr g r) = m'
      · have := (setoidCongr g).injective ((setoidCongr k).injective (he.trans hkm.symm))
        exact this ▸ hm
      · have h₁ := Finset.mem_erase.2 ⟨he, hr⟩
        have h₂ := (setoidCongr k).injective (hfix _ h₁)
        rw [h₂] at h₁
        exact Finset.mem_of_mem_erase ((hg r).1 h₁)
    · intro hr
      by_cases he : r = m
      · rw [he, hkm]
        exact hm'
      · have h₁ := (hg r).2 (Finset.mem_erase.2 ⟨he, hr⟩)
        rw [hfix _ h₁]
        exact Finset.mem_of_mem_erase h₁

end TopComb
