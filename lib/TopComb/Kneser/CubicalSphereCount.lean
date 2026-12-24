module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import TopComb.Kneser.CubicalMatching

/-!
# The number of critical pairs

`KneserPair.card_isCriticalPair`: for `n ≥ 2k ≥ 2` the number of the critical pairs `(A, B)` of
`TopComb.Kneser.CubicalMatching` is `∑ m ∈ [k, n), m.choose (k - 1) * (m - k).choose (n - 2k)`.
Here `m` is the largest element that is not in `B`, the first factor counts the sets `A ∖ {m}`, and
the second factor counts the sets of the elements that are in neither set.
-/

@[expose] public section

open Finset

namespace TopComb.KneserPair

variable {n k : ℕ}

/-- The elements less than `m` that are not in `A`, without the largest one. -/
def innerFree (m : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  (Iio m \ A).filter fun i => ∃ j ∈ Iio m \ A, i < j

theorem card_innerFree {m : Fin n} {A : Finset (Fin n)} (hA : A ⊆ Iio m) (hk : 1 ≤ k)
    (hc : #A = k - 1) (hm : k ≤ (m : ℕ)) : #(innerFree m A) = m - k := by
  have h₁ : #(Iio m \ A) = m - (k - 1) := by rw [card_sdiff_of_subset hA, Fin.card_Iio, hc]
  have hne : (Iio m \ A).Nonempty := card_pos.mp (by omega)
  have h₂ : innerFree m A = (Iio m \ A).erase ((Iio m \ A).max' hne) := by
    ext i
    rw [innerFree, mem_filter, mem_erase]
    constructor
    · rintro ⟨hi, j, hj, hij⟩
      exact ⟨(hij.trans_le (le_max' _ j hj)).ne, hi⟩
    · rintro ⟨hi, hi'⟩
      exact ⟨hi', _, max'_mem _ hne, (le_max' _ i hi').lt_of_ne hi⟩
  rw [h₂, card_erase_of_mem (max'_mem _ hne), h₁]
  omega

/-- The triples `(m, A ∖ {m}, F)`, where `F` is the set of the elements in neither set. -/
def criticalTriples (n k : ℕ) : Finset (Σ _ : Fin n, Σ _ : Finset (Fin n), Finset (Fin n)) :=
  (univ.filter fun m : Fin n => k ≤ (m : ℕ)).sigma fun m =>
    (powersetCard (k - 1) (Iio m)).sigma fun A => powersetCard (n - 2 * k) (innerFree m A)

theorem mem_criticalTriples {m : Fin n} {A F : Finset (Fin n)} :
    ⟨m, A, F⟩ ∈ criticalTriples n k ↔
      k ≤ (m : ℕ) ∧ (A ⊆ Iio m ∧ #A = k - 1) ∧ F ⊆ innerFree m A ∧ #F = n - 2 * k := by
  simp [criticalTriples, mem_powersetCard]

theorem card_criticalTriples (hk : 1 ≤ k) : #(criticalTriples n k) =
    ∑ m ∈ Ico k n, m.choose (k - 1) * (m - k).choose (n - 2 * k) := by
  have h : ∀ m ∈ univ.filter (fun m : Fin n => k ≤ (m : ℕ)),
      #((powersetCard (k - 1) (Iio m)).sigma fun A =>
        powersetCard (n - 2 * k) (innerFree m A)) =
      (m : ℕ).choose (k - 1) * ((m : ℕ) - k).choose (n - 2 * k) := fun m hm => by
    rw [card_sigma, sum_const_nat (m := ((m : ℕ) - k).choose (n - 2 * k)), card_powersetCard,
      Fin.card_Iio]
    intro A hA
    rw [mem_powersetCard] at hA
    rw [card_powersetCard, card_innerFree hA.1 hk hA.2 (mem_filter.mp hm).2]
  rw [criticalTriples, card_sigma, sum_congr rfl h]
  refine sum_bij (fun m _ => (m : ℕ)) (fun m hm => ?_) (fun _ _ _ _ h => Fin.ext h)
    (fun m hm => ?_) fun _ _ => rfl
  · exact mem_Ico.mpr ⟨(mem_filter.mp hm).2, m.2⟩
  · exact ⟨⟨m, (mem_Ico.mp hm).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hm).1⟩, rfl⟩

/-- The properties of the pair `(A ∪ {m}, (A ∪ {m} ∪ F)ᶜ)` given by a triple. -/
theorem isCriticalPair_of_mem_criticalTriples (hk : 1 ≤ k) (h : 2 * k ≤ n) {m : Fin n}
    {A F : Finset (Fin n)} (hT : ⟨m, A, F⟩ ∈ criticalTriples n k) :
    ∃ p : KneserPair n k, p.1 = (insert m A, (insert m A ∪ F)ᶜ) ∧ IsCriticalPair p := by
  obtain ⟨hm, ⟨hA, hAc⟩, hF, hFc⟩ := mem_criticalTriples.mp hT
  have hmA : m ∉ A := fun h => (mem_Iio.mp (hA h)).false
  have hF' : ∀ i ∈ F, i < m ∧ i ∉ A ∧ ∃ j, (j < m ∧ j ∉ A) ∧ i < j := fun i hi => by
    have := hF hi
    simp only [innerFree, mem_filter, mem_sdiff, mem_Iio] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hd : Disjoint (insert m A) F := disjoint_right.mpr fun i hi hc =>
    (mem_insert.mp hc).elim (hF' i hi).1.ne (hF' i hi).2.1
  have h₁ : #(insert m A) = k := by
    rw [card_insert_of_notMem hmA]
    omega
  have h₂ : #(insert m A ∪ F)ᶜ = k := by
    rw [card_compl, card_union_of_disjoint hd, h₁, hFc, Fintype.card_fin]
    omega
  refine ⟨⟨(insert m A, (insert m A ∪ F)ᶜ), h₁.ge, h₂.ge,
    disjoint_compl_right.mono_left subset_union_left⟩, rfl, isCriticalPair_iff.mpr ⟨h₁, h₂, ?_⟩⟩
  have hne : (Iio m \ A).Nonempty := card_pos.mp (by
    rw [card_sdiff_of_subset hA, Fin.card_Iio]
    omega)
  have ht := max'_mem _ hne
  set t := (Iio m \ A).max' hne with ht'
  rw [mem_sdiff, mem_Iio] at ht
  have hmax (j : Fin n) (hj : j < m) (hjA : j ∉ A) : j ≤ t :=
    le_max' _ j (mem_sdiff.mpr ⟨mem_Iio.mpr hj, hjA⟩)
  refine ⟨m, mem_insert_self m A, t, ?_, ht.1, fun i hi => ?_, fun i hi hi' => ?_⟩
  · refine mem_compl.mpr fun hc => ?_
    rcases mem_union.mp hc with hc | hc
    · exact (mem_insert.mp hc).elim ht.1.ne ht.2
    · obtain ⟨-, -, j, hj, hj'⟩ := hF' t hc
      exact hj'.not_ge (hmax j hj.1 hj.2)
  · refine mem_compl.mpr fun hc => ?_
    rcases mem_union.mp hc with hc | hc
    · rcases mem_insert.mp hc with rfl | hc
      · exact hi.false
      · exact hi.not_gt (mem_Iio.mp (hA hc))
    · exact hi.not_gt (hF' i hc).1
  · by_contra hc
    exact hi.not_ge (hmax i hi' fun h => hc (mem_insert_of_mem h))

/-- Every critical pair comes from a triple. -/
theorem exists_mem_criticalTriples {p : KneserPair n k} (hp : IsCriticalPair p) :
    ∃ m A F, ⟨m, A, F⟩ ∈ criticalTriples n k ∧ p.1 = (insert m A, (insert m A ∪ F)ᶜ) := by
  obtain ⟨h₁, h₂, m, hm, t, ht, htm, hB, hA⟩ := isCriticalPair_iff.mp hp
  have hd := p.2.2.2
  have hlt : p.1.1.erase m ⊆ Iio m := fun i hi => mem_Iio.mpr <| by
    rw [mem_erase] at hi
    exact lt_of_not_ge fun hc => disjoint_left.mp hd hi.2 (hB i (hc.lt_of_ne hi.1.symm))
  have htA : t ∉ p.1.1 := disjoint_right.mp hd ht
  refine ⟨m, p.1.1.erase m, (p.1.1 ∪ p.1.2)ᶜ, mem_criticalTriples.mpr
    ⟨?_, ⟨hlt, by rw [card_erase_of_mem hm, h₁]⟩, fun i hi => ?_, ?_⟩, ?_⟩
  · have h : insert t (p.1.1.erase m) ⊆ Iio m := insert_subset (mem_Iio.mpr htm) hlt
    have h := card_le_card h
    rw [card_insert_of_notMem fun hc => htA (mem_of_mem_erase hc), card_erase_of_mem hm, h₁,
      Fin.card_Iio] at h
    omega
  · rw [mem_compl, mem_union, not_or] at hi
    have him : i < m := lt_of_le_of_ne (not_lt.mp fun hc => hi.2 (hB i hc)) fun e => hi.1 (e ▸ hm)
    have hit : i < t := lt_of_le_of_ne (not_lt.mp fun hc => hi.1 (hA i hc him))
      fun e => hi.2 (e ▸ ht)
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_Iio.mpr him, fun hc => hi.1 (mem_of_mem_erase hc)⟩,
      t, mem_sdiff.mpr ⟨mem_Iio.mpr htm, fun hc => htA (mem_of_mem_erase hc)⟩, hit⟩
  · rw [card_compl, card_union_of_disjoint hd, h₁, h₂, Fintype.card_fin]
    omega
  · rw [insert_erase hm]
    refine Prod.ext rfl (Finset.ext fun i => ?_)
    have : i ∈ p.1.2 → i ∉ p.1.1 := fun hi => disjoint_right.mp hd hi
    simp only [mem_compl, mem_union]
    tauto

/-- **The number of the critical pairs.** For `n ≥ 2k ≥ 2` there are
`∑ m ∈ [k, n), m.choose (k - 1) * (m - k).choose (n - 2k)` critical pairs. -/
theorem card_isCriticalPair (hk : 1 ≤ k) (h : 2 * k ≤ n) :
    Fintype.card {p : KneserPair n k // IsCriticalPair p} =
      ∑ m ∈ Ico k n, m.choose (k - 1) * (m - k).choose (n - 2 * k) := by
  rw [← card_criticalTriples hk, Fintype.card_subtype]
  symm
  choose! f hf hf' using fun (x : Σ _ : Fin n, Σ _ : Finset (Fin n), Finset (Fin n))
    (hx : x ∈ criticalTriples n k) => isCriticalPair_of_mem_criticalTriples hk h hx
  refine card_bij f (fun x hx => mem_filter.mpr ⟨mem_univ _, hf' x hx⟩) ?_ ?_
  · rintro ⟨m, A, F⟩ hx ⟨m', A', F'⟩ hx' he
    have e := (hf _ hx).symm.trans ((congrArg Subtype.val he).trans (hf _ hx'))
    obtain ⟨-, ⟨hA, -⟩, hF, -⟩ := mem_criticalTriples.mp hx
    obtain ⟨-, ⟨hA', -⟩, hF', -⟩ := mem_criticalTriples.mp hx'
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.mp e
    dsimp only at e₁ e₂
    rw [compl_inj_iff] at e₂
    have hF₁ : ∀ i ∈ F, i < m ∧ i ∉ A := fun i hi => by
      have := (mem_filter.mp (hF hi)).1
      rwa [mem_sdiff, mem_Iio] at this
    have hF₁' : ∀ i ∈ F', i < m' ∧ i ∉ A' := fun i hi => by
      have := (mem_filter.mp (hF' hi)).1
      rwa [mem_sdiff, mem_Iio] at this
    -- The element `m` is the largest element of `A ∪ {m}`.
    have hle {a b : Fin n} {S : Finset (Fin n)} (hS : S ⊆ Iio b) (ha : a ∈ insert b S) : a ≤ b :=
      (mem_insert.mp ha).elim le_of_eq fun h => (mem_Iio.mp (hS h)).le
    obtain rfl : m = m' := le_antisymm (hle hA' (e₁ ▸ mem_insert_self m A))
      (hle hA (e₁ ▸ mem_insert_self m' A'))
    have hm : m ∉ A := fun h => (mem_Iio.mp (hA h)).false
    have hm' : m ∉ A' := fun h => (mem_Iio.mp (hA' h)).false
    obtain rfl : A = A' := by rw [← erase_insert hm, e₁, erase_insert hm']
    have hd {G : Finset (Fin n)} (hG : ∀ i ∈ G, i < m ∧ i ∉ A) :
        (insert m A ∪ G) \ insert m A = G :=
      union_sdiff_cancel_left (disjoint_right.mpr fun i hi hc =>
        (mem_insert.mp hc).elim (hG i hi).1.ne (hG i hi).2)
    obtain rfl : F = F' := by rw [← hd hF₁, e₂, hd hF₁']
    rfl
  · intro p hp
    obtain ⟨m, A, F, hx, he⟩ := exists_mem_criticalTriples (mem_filter.mp hp).2
    exact ⟨⟨m, A, F⟩, hx, Subtype.ext ((hf _ hx).trans he.symm)⟩

end TopComb.KneserPair
