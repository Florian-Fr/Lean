module

public import TopComb.HomPlus.RelativeMatching

/-!
# Removing one vertex of a cycle with `3k + 1` vertices

Let `m = 3k + 1` with `k ≥ 1`. The cells of `Hom₊(C_m, K_W)` whose support does not contain the
vertex `0` form the complex `Hom₊(C_m ∖ {0}, K_W)`. The other cells have an acyclic matching: if `i`
is the smallest element of `η 0`, and `l` is the first number for which `i` does not belong to the
factor `η (3l + 3)`, then `i` is added to the factor `η (3l + 2)` or deleted from it.

* `JoinComplex.without L v`: the cells of `L` for which the factor with the index `v` is empty.
* `JoinComplex.cycleRelMatching`: the matching.
* `JoinComplex.bijective_restrictMap_without`: **the restriction from `Hom₊(C_m, K_W)` to
  `Hom₊(C_m ∖ {0}, K_W)` is an isomorphism on cohomology.**

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: the proof of Theorem 20.27,
  p. 376.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory

namespace TopComb.JoinComplex

/-- The cells of `L` for which the factor with the index `v` is empty. -/
def without {V W : Type*} (L : JoinComplex V W) (v : V) : JoinComplex V W where
  carrier := {η | η ∈ L ∧ η v = ∅}
  lower' _ _ h hη := ⟨L.lower h hη.1, subset_empty.1 (hη.2 ▸ h v)⟩

theorem mem_without {V W : Type*} {L : JoinComplex V W} {v : V} {η : V → Finset W} :
    η ∈ L.without v ↔ η ∈ L ∧ η v = ∅ := Iff.rfl

theorem without_le {V W : Type*} (L : JoinComplex V W) (v : V) : L.without v ≤ L := fun _ h => h.1

/-- The cells for which one factor is empty do not have full support. -/
theorem without_le_properCells {V W : Type*} [Fintype V] (L : JoinComplex V W) (v : V) :
    L.without v ≤ L.properCells := fun η h => mem_properCells.2 ⟨h.1, fun h' => by
  have := mem_supp.1 (h' ▸ mem_univ v)
  rw [h.2] at this
  exact not_nonempty_empty this⟩

section Cycle

variable {m k : ℕ} [NeZero m] {W : Type} [LinearOrder W]

theorem ofNat_ne_ofNat {a b : ℕ} (ha : a < m) (hb : b < m) (h : a ≠ b) :
    (Fin.ofNat m a) ≠ (Fin.ofNat m b) := fun e => h (by
  have := congrArg Fin.val e
  rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)

theorem ofNat_add_one (a : ℕ) : Fin.ofNat m a + 1 = Fin.ofNat m (a + 1) := by
  refine Fin.ext ?_
  change (a % m + 1 % m) % m = (a + 1) % m
  rw [← Nat.add_mod]

theorem ofNat_self : Fin.ofNat m m = 0 := Fin.ext (Nat.mod_self m)

theorem ofNat_zero' : Fin.ofNat m 0 = 0 := rfl

omit [LinearOrder W] in
/-- Neighbouring factors of a cell have no common elements. -/
theorem notMem_of_mem_cyclePlus (hm : 2 ≤ m) {η : Fin m → Finset W} (hη : η ∈ cyclePlus m W)
    {a : ℕ} {i : W} : (i ∈ η (Fin.ofNat m a) → i ∉ η (Fin.ofNat m (a + 1))) := fun h h' => by
  have := (mem_cyclePlus hm).1 hη (Fin.ofNat m a)
  rw [ofNat_add_one] at this
  exact disjoint_left.1 this h h'

variable [Nonempty W]

/-- The smallest element of the factor with the index `0`. -/
def firstElt (η : Fin m → Finset W) : W :=
  if h : (η 0).Nonempty then (η 0).min' h else Classical.arbitrary W

theorem firstElt_mem {η : Fin m → Finset W} (h : (η 0).Nonempty) : firstElt η ∈ η 0 := by
  rw [firstElt, dite_eq_left h]
  exact min'_mem _ _

theorem firstElt_congr {η θ : Fin m → Finset W} (h : η 0 = θ 0) : firstElt η = firstElt θ := by
  unfold firstElt
  simp only [h]

/-- The first number `l` for which the smallest element of `η 0` does not belong to the factor with
the index `3l + 3`. -/
def firstGap (η : Fin m → Finset W) : ℕ :=
  sInf {l | firstElt η ∉ η (Fin.ofNat m (3 * l + 3))}

variable (hm : m = 3 * k + 1) (hk : 0 < k)

include hm hk

/-- The set of the numbers in the definition of `firstGap` contains `k - 1`. -/
theorem firstElt_notMem_last {η : Fin m → Finset W} (hη : η ∈ cyclePlus m W)
    (h : (η 0).Nonempty) : firstElt η ∉ η (Fin.ofNat m (3 * (k - 1) + 3)) := fun h' => by
  refine notMem_of_mem_cyclePlus (by omega) hη h' ?_
  rw [show 3 * (k - 1) + 3 + 1 = m by omega, ofNat_self]
  exact firstElt_mem h

theorem firstGap_lt {η : Fin m → Finset W} (hη : η ∈ cyclePlus m W) (h : (η 0).Nonempty) :
    firstGap η < k := by
  have : firstGap η ≤ k - 1 := Nat.sInf_le (firstElt_notMem_last hm hk hη h)
  omega

theorem firstElt_notMem {η : Fin m → Finset W} (hη : η ∈ cyclePlus m W) (h : (η 0).Nonempty) :
    firstElt η ∉ η (Fin.ofNat m (3 * firstGap η + 3)) :=
  Nat.sInf_mem (s := {l | firstElt η ∉ η (Fin.ofNat m (3 * l + 3))})
    ⟨k - 1, firstElt_notMem_last hm hk hη h⟩

omit hm hk in
theorem firstElt_mem_of_lt {η : Fin m → Finset W} {l : ℕ} (h : l < firstGap η) :
    firstElt η ∈ η (Fin.ofNat m (3 * l + 3)) := not_not.1 (Nat.notMem_of_lt_sInf h)

/-- The smallest element of `η 0` does not belong to the factor with the index `3l + 1` for the
number `l = firstGap η`. -/
theorem firstElt_notMem_pred {η : Fin m → Finset W} (hη : η ∈ cyclePlus m W)
    (h : (η 0).Nonempty) : firstElt η ∉ η (Fin.ofNat m (3 * firstGap η + 1)) := by
  rcases Nat.eq_zero_or_pos (firstGap η) with h0 | h0
  · rw [h0]
    refine notMem_of_mem_cyclePlus (by omega) hη ?_
    rw [mul_zero, ofNat_zero']
    exact firstElt_mem h
  · refine notMem_of_mem_cyclePlus (by omega) hη ?_
    have := firstElt_mem_of_lt (η := η) (l := firstGap η - 1) (by omega)
    rwa [show 3 * (firstGap η - 1) + 3 = 3 * firstGap η by omega] at this

omit hm hk [Nonempty W] in
/-- An element can be added to a factor if it does not belong to the neighbouring factors. -/
theorem update_insert_mem_cyclePlus (hm : 2 ≤ m) {η : Fin m → Finset W} (hη : η ∈ cyclePlus m W)
    {v : Fin m} {i : W} (h : i ∉ η (v + 1)) (h' : ∀ u, u + 1 = v → i ∉ η u) :
    Function.update η v (insert i (η v)) ∈ cyclePlus m W := by
  have hη' := (mem_cyclePlus hm).1 hη
  refine (mem_cyclePlus hm).2 fun u => ?_
  have hne : u + 1 ≠ u := fun e => by
    exact ofNat_ne_ofNat (m := m) (a := 1) (b := 0) (by omega) (by omega) one_ne_zero
      (add_eq_left.1 e)
  rcases eq_or_ne u v with rfl | hu
  · rw [Function.update_self, Function.update_of_ne hne, disjoint_insert_left]
    exact ⟨h, hη' u⟩
  · rcases eq_or_ne (u + 1) v with hv | hv
    · rw [Function.update_of_ne hu, hv, Function.update_self, disjoint_insert_right]
      exact ⟨h' u hv, hv ▸ hη' u⟩
    · rw [Function.update_of_ne hu, Function.update_of_ne hv]
      exact hη' u

theorem gapVertex_ne_zero {η : Fin m → Finset W} (h : firstGap η < k) :
    (Fin.ofNat m (3 * firstGap η + 2)) ≠ 0 := by
  rw [← ofNat_zero']
  exact ofNat_ne_ofNat (by omega) (by omega) (by omega)

omit hk in
theorem gapVertex_ne {η : Fin m → Finset W} (h : firstGap η < k) {l : ℕ} (hl : l < k) :
    (Fin.ofNat m (3 * l + 3)) ≠ (Fin.ofNat m (3 * firstGap η + 2)) :=
  ofNat_ne_ofNat (by omega) (by omega) (by omega)

/-- **The matching of the cells of `Hom₊(C_m, K_W)`** with the vertex `0` in the support, for
`m = 3k + 1`. -/
def cycleRelMatching : RelMatching (cyclePlus m W) ((cyclePlus m W).without 0) where
  Low η := η ∈ cyclePlus m W ∧ (η 0).Nonempty ∧ firstElt η ∉ η (Fin.ofNat m (3 * firstGap η + 2))
  vertex η := (Fin.ofNat m (3 * firstGap η + 2))
  elt := firstElt
  rk η := #(η 0) * k + firstGap η
  notMem a ha h := ha.2.1.ne_empty h.2
  elt_notMem a ha := ha.2.2
  up_mem a ha := by
    refine update_insert_mem_cyclePlus (by omega) ha.1 ?_ fun u hu => ?_
    · rw [ofNat_add_one]
      exact firstElt_notMem hm hk ha.1 ha.2.1
    · rw [show 3 * firstGap a + 2 = 3 * firstGap a + 1 + 1 from rfl, ← ofNat_add_one] at hu
      rw [add_right_cancel hu]
      exact firstElt_notMem_pred hm hk ha.1 ha.2.1
  exists_low η hη h0 hl := by
    have hne : (η 0).Nonempty := nonempty_iff_ne_empty.2 fun h => h0 ⟨hη, h⟩
    have hi : firstElt η ∈ η (Fin.ofNat m (3 * firstGap η + 2)) :=
      not_not.1 fun h => hl ⟨hη, hne, h⟩
    have hlt := firstGap_lt hm hk hη hne
    set v : Fin m := (Fin.ofNat m (3 * firstGap η + 2)) with hv
    set a := eraseAt η v (firstElt η) with ha
    have ha0 : a 0 = η 0 := eraseAt_of_ne (gapVertex_ne_zero hm hk hlt).symm _
    have hai : firstElt a = firstElt η := firstElt_congr ha0
    have hal : firstGap a = firstGap η := by
      have key : ∀ l < k, a (Fin.ofNat m (3 * l + 3)) = η (Fin.ofNat m (3 * l + 3)) :=
        fun l hl => eraseAt_of_ne (gapVertex_ne hm hlt hl) _
      have hL : a ∈ cyclePlus m W := (cyclePlus m W).lower (eraseAt_le _ _ _) hη
      have h1 := firstElt_notMem hm hk hL (ha0 ▸ hne)
      have h2 := firstElt_notMem hm hk hη hne
      rw [key _ (firstGap_lt hm hk hL (ha0 ▸ hne)), hai] at h1
      rw [← key _ hlt, ← hai] at h2
      exact le_antisymm (Nat.sInf_le h2) (Nat.sInf_le h1)
    refine ⟨a, ⟨(cyclePlus m W).lower (eraseAt_le _ _ _) hη, ha0 ▸ hne, ?_⟩, ?_⟩
    · rw [hai, hal, ← hv, ha, eraseAt_self]
      exact notMem_erase _ _
    · rw [hai, hal, ← hv, ha, eraseAt_self, insert_erase hi, eraseAt, Function.update_idem,
        Function.update_eq_self]
  rk_lt a ha u w hw hne hb := by
    have hlt := firstGap_lt hm hk ha.1 ha.2.1
    set v : Fin m := (Fin.ofNat m (3 * firstGap a + 2)) with hv
    set θ := Function.update a v (insert (firstElt a) (a v)) with hθ
    set b := eraseAt θ u w with hb'
    have hv0 : v ≠ 0 := gapVertex_ne_zero hm hk hlt
    have hθ0 : θ 0 = a 0 := Function.update_of_ne hv0.symm _ _
    have hbl := firstGap_lt hm hk hb.1 hb.2.1
    rcases eq_or_ne u 0 with rfl | hu
    · have h1 : b 0 = (a 0).erase w := by rw [hb', eraseAt_self, hθ0]
      have h2 : #(b 0) + 1 = #(a 0) := by
        rw [h1]
        exact card_erase_add_one (hθ0 ▸ hw)
      rw [← h2, add_one_mul]
      omega
    · have hb0 : b 0 = a 0 := (eraseAt_of_ne hu.symm _).trans hθ0
      have hbi : firstElt b = firstElt a := firstElt_congr hb0
      rw [hb0]
      refine Nat.add_lt_add_left (lt_of_le_of_ne (Nat.sInf_le fun h => ?_) fun h => ?_) _
      · have h1 := eraseAt_le θ u w _ h
        rw [hθ, Function.update_of_ne (gapVertex_ne hm hlt hlt), hbi] at h1
        exact firstElt_notMem hm hk ha.1 ha.2.1 h1
      · refine hb.2.2 ?_
        rw [show firstGap b = firstGap a from h, ← hv, hbi]
        have h1 : firstElt a ∈ θ v := by
          rw [hθ, Function.update_self]
          exact mem_insert_self _ _
        rcases eq_or_ne u v with rfl | huv
        · rw [hb', eraseAt_self]
          exact mem_erase.2 ⟨fun e => hne (by rw [e]), h1⟩
        · rwa [hb', eraseAt_of_ne huv.symm]

/-- **The restriction to the cycle without a vertex**: for `m = 3k + 1` the restriction from
`Hom₊(C_m, K_W)` to `Hom₊(C_m ∖ {0}, K_W)` is an isomorphism on cohomology. -/
theorem bijective_restrictMap_without {R : Type} [CommRing R] (M : ModuleCat.{0} R) (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap
      (restrictMap R M ((cyclePlus m W).without_le 0)) n) :=
  (cycleRelMatching hm hk).bijective_restrictMap _
    ⟨(mem_cyclePlus (by omega)).2 fun _ => disjoint_empty_left _, rfl⟩ M n

end Cycle

section Retraction

variable {m k n : ℕ} [NeZero m] [NeZero n] {R : Type} [CommRing R]

/-- **The restriction to the cells with proper support has a left inverse** for `m = 3k + 1`,
`k ≥ 1`: `Hʲ(Hom₊(C_m, K_n)) → Hʲ(X)` is the inclusion of a direct summand. -/
theorem exists_leftInverse_homologyToProper (hm : m = 3 * k + 1) (hk : 0 < k) (M : ModuleCat.{0} R)
    (j : ℕ) : ∃ g : (cochainComplex R (cycleProper m n) M).homology j →ₗ[R]
      (cochainComplex R (cyclePlus m (Fin n)) M).homology j,
        g ∘ₗ homologyToProper R (cyclePlus m (Fin n)) M j = LinearMap.id := by
  let e := LinearEquiv.ofBijective _
    (bijective_restrictMap_without (W := Fin n) hm hk M j)
  let ρ := (HomologicalComplex.homologyMap
    (restrictMap R M ((cyclePlus m (Fin n)).without_le_properCells 0)) j).hom
  refine ⟨e.symm.toLinearMap ∘ₗ ρ, LinearMap.ext fun x => ?_⟩
  refine (LinearEquiv.symm_apply_eq e).2 ?_
  refine (congrArg (fun φ => φ.hom x) (HomologicalComplex.homologyMap_comp
    (restrictMap R M (cyclePlus m (Fin n)).properCells_le)
    (restrictMap R M ((cyclePlus m (Fin n)).without_le_properCells 0)) j)).symm

end Retraction

end TopComb.JoinComplex
