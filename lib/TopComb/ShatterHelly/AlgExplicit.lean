module

public import TopComb.ShatterHelly.AlgCone

/-!
# Koszul complexes with explicit signs

The elements of the Koszul complex of the forms `l 0, …, l (t - 1)` are described by families
`v I` that are indexed by the subsets `I` of `{0, …, t - 1}`, with the differential
`(-1)^|I| D (v I) + ∑ i ∈ I, ε(i, I) l i (v (I \ {i}))`, where `ε(i, I)` is the parity of the
number of elements of `I` below `i`. The linear map `toKos` sends a family to an element of the
iterated mapping cone and commutes with the differentials. The consequence `acyclic_kos_of_family`
reduces the vanishing of homology to a statement on families.
-/

@[expose] public section

open Finset

namespace TopComb.ShatterHelly

universe u v w

variable {K : Type u} [Field K] {L : Type w} [AddCommGroup L] [Module K L]

/-- The sign `ε(i, I)`: the parity of the number of elements of `I` below `i`. -/
def kosSign (K : Type u) [Field K] (i : ℕ) (I : Finset ℕ) : K := (-1) ^ (I.filter (· < i)).card

theorem kosSign_mul_self (i : ℕ) (I : Finset ℕ) : kosSign K i I * kosSign K i I = 1 := by
  rw [kosSign, ← mul_pow]
  simp

theorem kosSign_insert_top {t : ℕ} {I : Finset ℕ} (hI : I ⊆ range t) :
    kosSign K t (insert t I) = (-1) ^ I.card := by
  have h : (insert t I).filter (· < t) = I := by
    ext k
    have := @hI k
    simp only [mem_filter, mem_insert, Finset.mem_range] at *
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · omega
      · exact h1
    · exact fun h => ⟨Or.inr h, this h⟩
  rw [kosSign, h]

theorem kosSign_insert_of_le {t i : ℕ} (I : Finset ℕ) (h : i ≤ t) :
    kosSign K i (insert t I) = kosSign K i I := by
  rw [kosSign, kosSign, filter_insert, ite_eq_right (by omega)]

theorem kosSign_insert_of_lt {t i : ℕ} {I : Finset ℕ} (ht : t ∉ I) (h : t < i) :
    kosSign K i (insert t I) = -kosSign K i I := by
  rw [kosSign, kosSign, filter_insert, ite_eq_left h, card_insert_of_notMem (by simp [ht]),
    pow_succ]
  ring

/-- Interchanging two indices changes the product of the signs. -/
theorem kosSign_exchange {i k : ℕ} {I : Finset ℕ} (hi : i ∉ I) (hk : k ∈ I) :
    kosSign K i (insert i I) * kosSign K k (insert i I) =
      -(kosSign K k I * kosSign K i (insert i (I.erase k))) := by
  obtain ⟨J, hJ, rfl⟩ : ∃ J, k ∉ J ∧ insert k J = I := ⟨I.erase k, by simp, insert_erase hk⟩
  have hik : i ≠ k := fun h => hi (h ▸ mem_insert_self _ _)
  have hiJ : i ∉ J := fun h => hi (mem_insert_of_mem h)
  rw [erase_insert hJ, kosSign_insert_of_le _ le_rfl, kosSign_insert_of_le _ le_rfl,
    kosSign_insert_of_le _ le_rfl]
  rcases lt_or_gt_of_ne hik with h | h
  · rw [kosSign_insert_of_lt hi h, kosSign_insert_of_le _ h.le, kosSign_insert_of_le _ le_rfl]
    ring
  · rw [kosSign_insert_of_le _ h.le, kosSign_insert_of_lt hJ h, kosSign_insert_of_le _ le_rfl]
    ring

/-- The product of two signs for the removal of two elements is antisymmetric. -/
theorem kosSign_erase_antisymm {i k : ℕ} {I : Finset ℕ} (hi : i ∈ I) (hk : k ∈ I) (h : i ≠ k) :
    kosSign K i I * kosSign K k (I.erase i) = -(kosSign K k I * kosSign K i (I.erase k)) := by
  have hk' : k ∈ I.erase i := mem_erase.mpr ⟨h.symm, hk⟩
  have h1 := kosSign_exchange (K := K) (notMem_erase i I) hk'
  rw [insert_erase hi] at h1
  have h2 : insert i ((I.erase i).erase k) = I.erase k := by
    rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨h, hi⟩)]
  rw [h2] at h1
  linear_combination (kosSign K k (I.erase i) * kosSign K k I) * h1 -
    (kosSign K i I * kosSign K k (I.erase i)) * kosSign_mul_self (K := K) k I -
    (kosSign K k I * kosSign K i (I.erase k)) * kosSign_mul_self (K := K) k (I.erase i)

variable (P : GradedComplex.{u, v, w} K L) (l : ℕ → L)

/-- The part of the differential of a family that comes from the forms. -/
def famDelta (v : Finset ℕ → P.carrier) (I : Finset ℕ) : P.carrier :=
  ∑ i ∈ I, kosSign K i I • P.act (l i) (v (I.erase i))

/-- The differential of a family. -/
def famD (v : Finset ℕ → P.carrier) (I : Finset ℕ) : P.carrier :=
  (-1 : K) ^ I.card • P.D (v I) + famDelta P l v I

/-- The element of the Koszul complex that belongs to a family. -/
def toKos : ∀ t, (Finset ℕ → P.carrier) →ₗ[K] (kos l t P).carrier
  | 0 => LinearMap.proj ∅
  | t + 1 => ((toKos t).prod ((toKos t).comp
      (LinearMap.pi fun I => (-1 : K) ^ I.card • LinearMap.proj (insert t I))) :
        (Finset ℕ → P.carrier) →ₗ[K] (kos l t P).carrier × (kos l t P).carrier)

theorem toKos_succ (t : ℕ) (v : Finset ℕ → P.carrier) :
    toKos P l (t + 1) v = ((toKos P l t v,
      toKos P l t fun I => (-1 : K) ^ I.card • v (insert t I)) :
        (kos l t P).carrier × (kos l t P).carrier) := rfl

variable {P l}

theorem toKos_congr : ∀ {t : ℕ} {v v' : Finset ℕ → P.carrier}, (∀ I ⊆ range t, v I = v' I) →
    toKos P l t v = toKos P l t v'
  | 0, v, v', h => h ∅ (empty_subset _)
  | t + 1, v, v', h => by
    have hr : range t ⊆ range (t + 1) := range_subset_range.mpr t.le_succ
    rw [toKos_succ, toKos_succ]
    refine Prod.ext (toKos_congr fun I hI => h I (hI.trans hr)) (toKos_congr fun I hI => ?_)
    rw [h _ (insert_subset (by simp) (hI.trans hr))]

theorem toKos_act (m : L) : ∀ (t : ℕ) (v : Finset ℕ → P.carrier),
    toKos P l t (fun I => P.act m (v I)) = (kos l t P).act m (toKos P l t v)
  | 0, v => rfl
  | t + 1, v => by
    rw [toKos_succ, toKos_succ]
    refine Prod.ext (toKos_act m t v) ?_
    refine Eq.trans ?_ (toKos_act m t _)
    exact toKos_congr fun I _ => (map_smul (P.act m) _ _).symm

theorem famD_insert (t : ℕ) (v : Finset ℕ → P.carrier) {I : Finset ℕ} (hI : I ⊆ range t) :
    (-1 : K) ^ I.card • famD P l v (insert t I) =
      P.act (l t) (v I) - famD P l (fun I => (-1 : K) ^ I.card • v (insert t I)) I := by
  have ht : t ∉ I := fun h => by simpa using hI h
  have hs : (-1 : K) ^ I.card * (-1) ^ I.card = 1 := by rw [← mul_pow]; simp
  have key : famDelta P l v (insert t I) = (-1 : K) ^ I.card • P.act (l t) (v I) -
      (-1 : K) ^ I.card • famDelta P l (fun I => (-1 : K) ^ I.card • v (insert t I)) I := by
    rw [famDelta, sum_insert ht, erase_insert ht, kosSign_insert_top hI, sub_eq_add_neg]
    congr 1
    rw [famDelta, smul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hit : i < t := by simpa using hI hi
    rw [kosSign_insert_of_le _ hit.le, erase_insert_of_ne hit.ne', map_smul, smul_smul, smul_smul,
      ← neg_smul]
    congr 1
    have h1 : I.card = (I.erase i).card + 1 := (card_erase_add_one hi).symm
    have hs' : (-1 : K) ^ (I.erase i).card * (-1) ^ (I.erase i).card = 1 := by
      rw [← mul_pow]; simp
    rw [h1, pow_succ]
    linear_combination (-kosSign K i I) * hs'
  rw [famD, key, famD, card_insert_of_notMem ht, pow_succ, map_smul]
  simp only [smul_add, smul_sub, smul_smul, hs, one_smul]
  rw [show (-1 : K) ^ I.card * ((-1) ^ I.card * -1) = -1 by linear_combination (-1 : K) * hs]
  rw [neg_smul, one_smul]
  abel

/-- The map `toKos` commutes with the differentials. -/
theorem toKos_famD : ∀ (t : ℕ) (v : Finset ℕ → P.carrier),
    (kos l t P).D (toKos P l t v) = toKos P l t (famD P l v)
  | 0, v => by
    change P.D (v ∅) = famD P l v ∅
    simp [famD, famDelta]
  | t + 1, v => by
    rw [toKos_succ, toKos_succ]
    refine Prod.ext (toKos_famD t v) ?_
    change (kos l t P).act (l t) (toKos P l t v) - (kos l t P).D (toKos P l t _) = _
    rw [toKos_famD t, ← toKos_act, ← map_sub]
    exact toKos_congr fun I hI => (famD_insert t v hI).symm

theorem toKos_mem : ∀ {t : ℕ} {h j : ℤ} {v : Finset ℕ → P.carrier},
    (∀ I ⊆ range t, v I ∈ P.G (h + I.card) (j - I.card)) → toKos P l t v ∈ (kos l t P).G h j
  | 0, h, j, v, H => by
    have := H ∅ (empty_subset _)
    change v ∅ ∈ P.G h j
    simpa using this
  | t + 1, h, j, v, H => by
    have hr : range t ⊆ range (t + 1) := range_subset_range.mpr t.le_succ
    rw [toKos_succ]
    refine ⟨toKos_mem fun I hI => H I (hI.trans hr), toKos_mem fun I hI => ?_⟩
    have ht : t ∉ I := fun h => by simpa using hI h
    have := H (insert t I) (insert_subset (by simp) (hI.trans hr))
    rw [card_insert_of_notMem ht] at this
    refine Submodule.smul_mem _ _ ?_
    convert this using 2 <;> push_cast <;> ring

theorem eq_zero_of_toKos_eq_zero : ∀ {t : ℕ} {v : Finset ℕ → P.carrier}, toKos P l t v = 0 →
    ∀ I ⊆ range t, v I = 0
  | 0, v, H, I, hI => by
    have hI' : I = ∅ := subset_empty.mp hI
    subst hI'
    exact H
  | t + 1, v, H, I, hI => by
    rw [toKos_succ] at H
    obtain ⟨H1, H2⟩ := Prod.mk.inj (show _ = ((0, 0) :
      (kos l t P).carrier × (kos l t P).carrier) from H)
    by_cases ht : t ∈ I
    · have := eq_zero_of_toKos_eq_zero H2 (I.erase t) fun i hi => by
        have h1 := hI (mem_of_mem_erase hi)
        have h2 := ne_of_mem_erase hi
        simp only [Finset.mem_range] at *
        omega
      rw [insert_erase ht] at this
      exact (smul_eq_zero.mp this).resolve_left (pow_ne_zero _ (by simp))
    · refine eq_zero_of_toKos_eq_zero H1 I fun i hi => ?_
      have h1 := hI hi
      have h2 : i ≠ t := fun h => ht (h ▸ hi)
      simp only [Finset.mem_range] at *
      omega

variable (P l)

/-- The family that belongs to an element of the Koszul complex. -/
def ofKos : ∀ t, (kos l t P).carrier → Finset ℕ → P.carrier
  | 0, x, I => if I = ∅ then x else 0
  | t + 1, x, I =>
    let y : (kos l t P).carrier × (kos l t P).carrier := x
    if t ∈ I then (-1 : K) ^ (I.erase t).card • ofKos t y.2 (I.erase t) else ofKos t y.1 I

variable {P l}

theorem ofKos_succ (t : ℕ) (y z : (kos l t P).carrier) (I : Finset ℕ) :
    ofKos P l (t + 1) ((y, z) : (kos l t P).carrier × (kos l t P).carrier) I =
      if t ∈ I then (-1 : K) ^ (I.erase t).card • ofKos P l t z (I.erase t)
      else ofKos P l t y I := rfl

theorem toKos_ofKos : ∀ (t : ℕ) (x : (kos l t P).carrier), toKos P l t (ofKos P l t x) = x
  | 0, _ => ite_eq_left (e := (0 : P.carrier)) (rfl : (∅ : Finset ℕ) = ∅)
  | t + 1, x => by
    obtain ⟨y, z⟩ : (kos l t P).carrier × (kos l t P).carrier := x
    rw [toKos_succ]
    refine Prod.ext ?_ ?_
    · refine Eq.trans (toKos_congr fun I hI => ?_) (toKos_ofKos t y)
      have ht : t ∉ I := fun h => by simpa using hI h
      rw [ofKos_succ, ite_eq_right ht]
    · refine Eq.trans (toKos_congr fun I hI => ?_) (toKos_ofKos t z)
      have ht : t ∉ I := fun h => by simpa using hI h
      rw [ofKos_succ, ite_eq_left (mem_insert_self _ _), erase_insert ht, smul_smul, ← mul_pow]
      simp

theorem ofKos_mem : ∀ {t : ℕ} {h j : ℤ} {x : (kos l t P).carrier}, x ∈ (kos l t P).G h j →
    ∀ I, ofKos P l t x I ∈ P.G (h + I.card) (j - I.card)
  | 0, h, j, x, H, I => by
    change (if I = ∅ then (show P.carrier from x) else 0) ∈ _
    split_ifs with hI
    · subst hI
      have h1 : (show P.carrier from x) ∈ P.G h j := H
      simp only [card_empty, Nat.cast_zero, add_zero, sub_zero]
      exact h1
    · exact zero_mem _
  | t + 1, h, j, x, H, I => by
    obtain ⟨y, z⟩ : (kos l t P).carrier × (kos l t P).carrier := x
    obtain ⟨h1, h2⟩ : y ∈ (kos l t P).G h j ∧ z ∈ (kos l t P).G (h + 1) (j - 1) := H
    rw [ofKos_succ]
    split_ifs with hI
    · refine Submodule.smul_mem _ _ ?_
      have := ofKos_mem h2 (I.erase t)
      convert this using 2 <;> rw [← card_erase_add_one hI] <;> push_cast <;> ring
    · exact ofKos_mem h1 I

/-- A cycle of the Koszul complex gives a family with vanishing differential. -/
theorem famD_ofKos {t : ℕ} (x y : (kos l t P).carrier) (H : (kos l t P).D x = y) :
    ∀ I ⊆ range t, famD P l (ofKos P l t x) I = ofKos P l t y I := by
  intro I hI
  have h : toKos P l t (famD P l (ofKos P l t x) - ofKos P l t y) = 0 := by
    rw [map_sub, ← toKos_famD, toKos_ofKos, toKos_ofKos, H, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_toKos_eq_zero h I hI)

/-- The homology of a Koszul complex vanishes in some degree if every family of this degree with
vanishing differential is the differential of a family. -/
theorem acyclic_kos_of_family {t : ℕ} {h j : ℤ}
    (H : ∀ v : Finset ℕ → P.carrier, (∀ I, v I ∈ P.G (h + I.card) (j - I.card)) →
      (∀ I ⊆ range t, famD P l v I = 0) →
      ∃ u : Finset ℕ → P.carrier, (∀ I ⊆ range t, u I ∈ P.G (h + 1 + I.card) (j - I.card)) ∧
        ∀ I ⊆ range t, famD P l u I = v I) :
    (kos l t P).Acyclic h j := by
  intro x hx hD
  obtain ⟨u, hu, hu'⟩ := H (ofKos P l t x) (ofKos_mem hx) fun I hI => by
    rw [famD_ofKos x 0 hD I hI]
    have : toKos P l t (ofKos P l t 0) = 0 := toKos_ofKos t 0
    exact eq_zero_of_toKos_eq_zero this I hI
  refine ⟨toKos P l t u, toKos_mem hu, ?_⟩
  rw [toKos_famD, toKos_congr hu', toKos_ofKos]

/-- If the homology of a Koszul complex vanishes in some degree and `v` is a family of this degree
with vanishing differential, then its component at the empty set is a boundary. -/
theorem exists_of_acyclic_kos {t : ℕ} {h j : ℤ} (H : (kos l t P).Acyclic h j)
    (v : Finset ℕ → P.carrier) (hv : ∀ I ⊆ range t, v I ∈ P.G (h + I.card) (j - I.card))
    (hD : ∀ I ⊆ range t, famD P l v I = 0) : ∃ u ∈ P.G (h + 1) j, P.D u = v ∅ := by
  obtain ⟨y, hy, hy'⟩ := H (toKos P l t v) (toKos_mem hv) (by
    rw [toKos_famD, toKos_congr (v' := 0) hD, map_zero])
  refine ⟨ofKos P l t y ∅, by simpa using ofKos_mem hy ∅, ?_⟩
  have h1 : toKos P l t (famD P l (ofKos P l t y) - v) = 0 := by
    rw [map_sub, ← toKos_famD, toKos_ofKos, hy', sub_self]
  have h2 := sub_eq_zero.mp (eq_zero_of_toKos_eq_zero h1 ∅ (empty_subset _))
  rw [← h2]
  simp [famD, famDelta]

end TopComb.ShatterHelly
