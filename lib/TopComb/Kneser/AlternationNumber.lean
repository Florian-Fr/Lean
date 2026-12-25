module

public import TopComb.Kneser.AlmostDefect
public import TopComb.Kneser.Product
public import TopComb.Kneser.Restriction
public import Mathlib.Data.Fintype.Sort

@[expose] public section

/-!
# Alternation numbers and the chromatic number of Kneser hypergraphs

A tuple `A₁, …, A_r` of pairwise disjoint subsets of a linearly ordered set is alternating if
between any two elements of one `Aᵢ` there is an element of another `Aⱼ`
(`TopComb.IsAlternatingTuple`). For a family `F` of subsets of an ordered set with `n` elements,
`TopComb.orderAlternation r m F` is the largest number of elements of an alternating `r`-tuple for
which the members of `F` inside the parts have a proper coloring with `m` colors as an `r`-uniform
Kneser hypergraph. For `m = 0` these are the alternating tuples without a member of `F` in a part.
The least value over all orders is `TopComb.alternationNumber r m F`.

M. Alishahi and H. Hajiabolhassan proved that the Kneser hypergraph `KG^r(F)` has chromatic number
at least `(n - alt_r(F)) / (r - 1)`. This is at least the bound of Dol'nikov and Kříž by the
colorability defect, since `n - alt_r(F) ≥ cd_r(F)`
(`TopComb.orderAlternation_le_card_sub_colorabilityDefect`).

* `TopComb.not_familyColorable_of_orderAlternation`,
  `TopComb.card_le_mul_familyChromatic_add_alternationNumber`: the bound for every `r ≥ 2` and every
  `m`, `n ≤ (r - 1)(χ - m) + alt`. In the paper `m + 1` is the index of the alternation number, and
  the bound is stated for prime `r` or for `m = 0`; the case of general `m` follows from `m = 0`
  for the members whose color is not among the first `m` colors.
* `TopComb.orderAlternation_almostStable_le`: for the `k`-sets without two consecutive elements the
  alternation number is at most `r(k - 1)`.

For a prime power `r` the points of the stretched moment curve give the bound, since the Tverberg
tuples of these points are alternating (`TopComb.IsColorfulTuple.isAlternatingTuple`). A product
argument as in the theorem of Kříž gives all other `r`.

## References

* M. Alishahi, H. Hajiabolhassan, *On the chromatic number of general Kneser hypergraphs*,
  J. Combin. Theory Ser. B 115 (2015), 186–209, arXiv:1302.5394.
-/

noncomputable section

open Finset

namespace TopComb

variable {α β ι : Type*}

/-- Pairwise disjoint sets such that between any two elements of one of them there is an element of
another one. -/
def IsAlternatingTuple [LT α] (A : ι → Finset α) : Prop :=
  (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    ∀ i, ∀ a ∈ A i, ∀ b ∈ A i, a < b → ∃ j ≠ i, ∃ x ∈ A j, a < x ∧ x < b

theorem IsAlternatingTuple.map [LinearOrder α] [LinearOrder β] {A : ι → Finset β}
    (hA : IsAlternatingTuple A) (e : β ↪o α) :
    IsAlternatingTuple fun i => (A i).map e.toEmbedding := by
  refine ⟨fun i j hij => (disjoint_map _).2 (hA.1 i j hij), fun i a ha b hb hab => ?_⟩
  obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
  obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
  obtain ⟨j, hj, x, hx, h1, h2⟩ := hA.2 i a' ha' b' hb' (e.lt_iff_lt.1 hab)
  exact ⟨j, hj, e x, mem_map_of_mem _ hx, e.lt_iff_lt.2 h1, e.lt_iff_lt.2 h2⟩

/-- The parts of a Tverberg tuple of the stretched moment curve alternate. -/
theorem IsColorfulTuple.isAlternatingTuple {r d N : ℕ} (hr : 2 ≤ r)
    {S : Fin r → Finset (Fin N)} (hS : IsColorfulTuple r d S) : IsAlternatingTuple S := by
  obtain ⟨e, c, hc, hSj⟩ := hS
  have hmem {j a} : a ∈ S j ↔ ∃ k, c k = j ∧ e k = a := by
    rw [hSj j]
    simp
  refine ⟨fun i j hij => disjoint_left.2 fun a ha hb => ?_, fun q a ha b hb hab => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := hmem.1 ha
    obtain ⟨l, hl, hkl⟩ := hmem.1 hb
    rw [e.injective hkl] at hl
    exact hij (hk.symm.trans hl)
  · obtain ⟨k, hk, rfl⟩ := hmem.1 ha
    obtain ⟨l, hl, rfl⟩ := hmem.1 hb
    have hkl : k.val < l.val := e.lt_iff_lt.1 hab
    let m : Fin ((r - 1) * (d + 1) + 1) := ⟨k.val + 1, by omega⟩
    have h1 := hc.ne_of_consecutive hr (u := k) (v := m) rfl
    have h2 : m.val ≠ l.val := fun h => h1 (by rw [Fin.ext h, hk, hl])
    refine ⟨c m, fun h => h1 (hk.trans h.symm), e m, hmem.2 ⟨m, rfl, rfl⟩, ?_, ?_⟩
    · exact e.lt_iff_lt.2 (Fin.lt_def.2 (by simp [m]))
    · exact e.lt_iff_lt.2 (Fin.lt_def.2 (by simp only [m] at h2 ⊢; omega))

/-! ### Alternation numbers -/

section Order

variable [Fintype α] [LinearOrder α] {r m c : ℕ} {F G : Set (Finset α)} {E : Finset α}

open Classical in
/-- The largest number of elements of an alternating `r`-tuple of subsets of `E` such that the
members of `F` inside its parts have a proper coloring with `m` colors. -/
def alternationOn (r m : ℕ) (E : Finset α) (F : Set (Finset α)) : ℕ :=
  (univ.filter fun A : Fin r → Finset α => (∀ i, A i ⊆ E) ∧ IsAlternatingTuple A ∧
    FamilyColorable r m {σ ∈ F | ∃ i, σ ⊆ A i}).sup fun A => ∑ i, (A i).card

/-- The alternation number of `F` for the order of the ground set. For `m = 0` it is the largest
number of elements of an alternating `r`-tuple without a member of `F` in one of the parts; in
arXiv:1302.5394 it is `alt_{r,σ}(F, m + 1)` for the order `σ`. -/
def orderAlternation (r m : ℕ) (F : Set (Finset α)) : ℕ := alternationOn r m univ F

theorem sum_card_le_alternationOn {A : Fin r → Finset α} (hE : ∀ i, A i ⊆ E)
    (hA : IsAlternatingTuple A) (hF : FamilyColorable r m {σ ∈ F | ∃ i, σ ⊆ A i}) :
    ∑ i, (A i).card ≤ alternationOn r m E F := by
  classical
  exact le_sup (f := fun A : Fin r → Finset α => ∑ i, (A i).card)
    (mem_filter.2 ⟨mem_univ _, hE, hA, hF⟩)

theorem sum_card_le_orderAlternation {A : Fin r → Finset α} (hA : IsAlternatingTuple A)
    (hF : FamilyColorable r m {σ ∈ F | ∃ i, σ ⊆ A i}) :
    ∑ i, (A i).card ≤ orderAlternation r m F :=
  sum_card_le_alternationOn (fun _ => subset_univ _) hA hF

theorem alternationOn_le {b : ℕ} (h : ∀ A : Fin r → Finset α, (∀ i, A i ⊆ E) →
    IsAlternatingTuple A → FamilyColorable r m {σ ∈ F | ∃ i, σ ⊆ A i} →
      ∑ i, (A i).card ≤ b) : alternationOn r m E F ≤ b := by
  classical
  exact Finset.sup_le fun A hA =>
    h A (mem_filter.1 hA).2.1 (mem_filter.1 hA).2.2.1 (mem_filter.1 hA).2.2.2

theorem orderAlternation_le {b : ℕ} (h : ∀ A : Fin r → Finset α, IsAlternatingTuple A →
    FamilyColorable r m {σ ∈ F | ∃ i, σ ⊆ A i} → ∑ i, (A i).card ≤ b) :
    orderAlternation r m F ≤ b :=
  alternationOn_le fun A _ => h A

omit [Fintype α] [LinearOrder α] in
/-- Without colors no part contains a member. -/
theorem familyColorable_zero_iff_avoids (hr : 0 < r) {A : Fin r → Finset α} :
    FamilyColorable r 0 {σ ∈ F | ∃ i, σ ⊆ A i} ↔ ∀ i, ∀ σ ∈ F, ¬ σ ⊆ A i := by
  rw [familyColorable_zero_iff hr, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h i σ hσ hsub => h σ ⟨hσ, i, hsub⟩, fun h σ hσ => hσ.2.elim fun i => h i σ hσ.1⟩

theorem exists_eq_alternationOn (hr : 0 < r) (hF : ∅ ∉ F) (E : Finset α) :
    ∃ A : Fin r → Finset α, (∀ i, A i ⊆ E) ∧ IsAlternatingTuple A ∧
      FamilyColorable r m {σ ∈ F | ∃ i, σ ⊆ A i} ∧ ∑ i, (A i).card = alternationOn r m E F := by
  classical
  obtain ⟨A, hA, h⟩ := exists_mem_eq_sup (univ.filter fun A : Fin r → Finset α =>
      (∀ i, A i ⊆ E) ∧ IsAlternatingTuple A ∧ FamilyColorable r m {σ ∈ F | ∃ i, σ ⊆ A i})
    ⟨fun _ => ∅, mem_filter.2 ⟨mem_univ _, fun _ => empty_subset _,
      ⟨fun _ _ _ => disjoint_empty_left _, fun _ a ha => (notMem_empty a ha).elim⟩,
      ((familyColorable_zero_iff_avoids hr).2 fun i σ hσ hsub =>
        hF (subset_empty.1 hsub ▸ hσ)).mono_colors (Nat.zero_le m)⟩⟩
    fun A => ∑ i, (A i).card
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hA
  exact ⟨A, h1, h2, h3, h.symm⟩

theorem orderAlternation_le_card : orderAlternation r m F ≤ Fintype.card α :=
  orderAlternation_le fun A hA _ => by
    rw [← card_biUnion fun i _ j _ hij => hA.1 i j hij]
    exact card_le_univ _

/-- The alternation number is at most the largest number of elements of `r` disjoint sets without a
member of `F`. -/
theorem orderAlternation_le_card_sub_colorabilityDefect (hr : 0 < r) :
    orderAlternation r 0 F ≤ Fintype.card α - colorabilityDefect r F :=
  orderAlternation_le fun _ hA h =>
    sum_card_le_card_sub_colorabilityDefect hA.1 ((familyColorable_zero_iff_avoids hr).1 h)

/-- Alternation numbers of a family on an ordered set `β` that is mapped to a subset of `α`. -/
theorem orderAlternation_comap_le [Fintype β] [LinearOrder β] (e : β ↪o α)
    (hE : ∀ b, e b ∈ E) :
    orderAlternation r m {σ | σ.map e.toEmbedding ∈ F} ≤ alternationOn r m E F := by
  refine orderAlternation_le fun A hA h => ?_
  have h1 := sum_card_le_alternationOn (E := E) (F := F) (m := m) (fun i x hx => by
    obtain ⟨b, -, rfl⟩ := mem_map.1 hx
    exact hE b) (hA.map e) ((h.map e.toEmbedding).mono ?_)
  · simpa only [card_map] using h1
  · rintro σ ⟨hσ, i, hi⟩
    obtain ⟨τ, hτ, rfl⟩ := subset_map_iff.1 hi
    exact ⟨τ, ⟨hσ, i, hτ⟩, rfl⟩

end Order

/-! ### The lower bound -/

/-- The stretched moment curve gives a topological-defect witness with value `n - alt_r(F)`. -/
theorem tcdWitness_orderAlternation {r n : ℕ} (hr : 2 ≤ r) (F : Set (Finset (Fin n))) :
    TcdWitness r F (n - orderAlternation r 0 F) := by
  classical
  set m := orderAlternation r 0 F with hm
  have hmn : m ≤ n := by simpa using orderAlternation_le_card (r := r) (m := 0) (F := F)
  set t := (r - 1) * (n + 1) - m with ht
  have hmle : m + 1 ≤ (r - 1) * (n + 1) := by
    have h := Nat.mul_le_mul_right (n + 1) (show 1 ≤ r - 1 by omega)
    omega
  set N := n + t - 1 with hN
  have hnN : n ≤ N + 1 := by omega
  let e := Fin.castLEEmb hnN
  refine ⟨N, n, hnN, affMap (stretchedPts n (N + 1)), by omega,
    (continuous_affMap _).continuousOn, ?_⟩
  intro σ hσ hdisj hmeet
  obtain ⟨S, hsub, hS⟩ := exists_isColorfulTuple_of_imagesMeet_affMap_stretched
    (by omega) hdisj hmeet
  have hSa := hS.isAlternatingTuple hr
  have hcard := (isTverbergTuple_of_isColorfulTuple (by omega) hS).2
  let A : Fin r → Finset (Fin n) := fun i => (S i).preimage e e.injective.injOn
  have hA : IsAlternatingTuple A := by
    refine ⟨fun i j hij => disjoint_left.2 fun a ha hb =>
      disjoint_left.1 (hSa.1 i j hij) (mem_preimage.1 ha) (mem_preimage.1 hb), ?_⟩
    intro i a ha b hb hab
    obtain ⟨j, hj, x, hx, h1, h2⟩ := hSa.2 i _ (mem_preimage.1 ha) _ (mem_preimage.1 hb)
      (show e a < e b from hab)
    have hxn : x.val < n := (Fin.lt_def.1 h2).trans b.2
    exact ⟨j, hj, ⟨x.val, hxn⟩, mem_preimage.2 hx, h1, h2⟩
  have hlow : ∑ i, (A i).card ≤ m := by
    refine sum_card_le_orderAlternation hA ((familyColorable_zero_iff_avoids (by omega)).2 ?_)
    intro i τ hτ hsubτ
    apply (hσ i).2 (τ.map e) ⟨τ, hτ, rfl⟩
    intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hv
    exact hsub i (mem_preimage.1 (hsubτ ha))
  have htotal := sum_card_le_sum_preimage_add hnN hSa.1
  change (∑ i, (S i).card) ≤ (∑ i, (A i).card) + (N + 1 - n) at htotal
  omega

/-- The product step: the bound for the subsets of the ground set and uniformity `q`, together with
the theorem of Dol'nikov and Kříž for uniformity `p`, gives the bound for uniformity `pq`. -/
private theorem not_familyColorable_mul_of_alternationOn {n p q c : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {F : Set (Finset (Fin n))} (hF : ∅ ∉ F)
    (hQ : ∀ E : Finset (Fin n), (q - 1) * c < E.card - alternationOn q 0 E F →
      ¬ FamilyColorable q c {σ ∈ F | σ ⊆ E})
    (hc : (p * q - 1) * c < n - orderAlternation (p * q) 0 F) :
    ¬ FamilyColorable (p * q) c F := by
  classical
  rintro ⟨col, hcol, hproper⟩
  let Γ : Set (Finset (Fin n)) := {E | (q - 1) * c < E.card - alternationOn q 0 E F}
  have hΓ : ∅ ∉ Γ := fun h => by
    change _ < (∅ : Finset (Fin n)).card - _ at h
    simp at h
  have hbudget : (p - 1) * c + p * ((q - 1) * c) = (p * q - 1) * c := by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ p by omega)
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ q by omega)
    have h1 : (p + 1) * (q + 1) - 1 = p + (p + 1) * q := by
      rw [Nat.mul_succ]
      omega
    rw [h1]
    simp only [Nat.add_sub_cancel]
    ring
  have hΓcd : (p - 1) * c < colorabilityDefect p Γ := by
    obtain ⟨X, hXd, hXΓ, hXcard⟩ :=
      (colorabilityDefect_le_iff hΓ).1 (le_refl (colorabilityDefect p Γ))
    rw [Fintype.card_fin] at hXcard
    choose B hBX hBa hBF hBcard using fun i =>
      exists_eq_alternationOn (r := q) (m := 0) (by omega) hF (X i)
    have hXi (i) : (X i).card ≤ ∑ j, (B i j).card + (q - 1) * c := by
      have := hXΓ i (X i)
      have h1 : ¬ (q - 1) * c < (X i).card - alternationOn q 0 (X i) F := fun h =>
        this h subset_rfl
      rw [hBcard i]
      omega
    let D : Fin (p * q) → Finset (Fin n) := fun x =>
      B (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
    have hD : IsAlternatingTuple D := by
      constructor
      · intro x y hxy
        by_cases hi : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
        · have hj : (finProdFinEquiv.symm x).2 ≠ (finProdFinEquiv.symm y).2 := fun hj =>
            hxy (finProdFinEquiv.symm.injective (Prod.ext hi hj))
          have h := (hBa (finProdFinEquiv.symm x).1).1 _ _ hj
          simpa only [D, ← hi] using h
        · exact (hXd _ _ hi).mono (hBX _ _) (hBX _ _)
      · intro x a ha b hb hab
        obtain ⟨j, hj, y, hy, h1, h2⟩ := (hBa (finProdFinEquiv.symm x).1).2 _ a ha b hb hab
        refine ⟨finProdFinEquiv ((finProdFinEquiv.symm x).1, j), fun h => hj ?_, y, ?_, h1, h2⟩
        · rw [← h, Equiv.symm_apply_apply]
        · simpa only [D, Equiv.symm_apply_apply] using hy
    have hsum : ∑ x, (D x).card = ∑ i, ∑ j, (B i j).card :=
      (finProdFinEquiv.symm.sum_comp fun z : Fin p × Fin q => (B z.1 z.2).card).trans
        (Fintype.sum_prod_type _)
    have h1 : ∑ x, (D x).card ≤ orderAlternation (p * q) 0 F :=
      sum_card_le_orderAlternation hD ((familyColorable_zero_iff_avoids (by positivity)).2
        fun x => (familyColorable_zero_iff_avoids (by omega)).1 (hBF _) _)
    have h2 : ∑ i, (X i).card ≤ (∑ i, ∑ j, (B i j).card) + p * ((q - 1) * c) :=
      (sum_le_sum fun i _ => hXi i).trans_eq (by rw [sum_add_distrib]; simp)
    omega
  have hlocal : ∀ E ∈ Γ, ∃ τ : Fin q → Finset (Fin n),
      (∀ j, τ j ∈ F) ∧ (∀ j, τ j ⊆ E) ∧
      (∀ i j, i ≠ j → Disjoint (τ i) (τ j)) ∧ ∀ i j, col (τ i) = col (τ j) := by
    intro E hE
    obtain ⟨τ, hτ, hd, hm⟩ := not_familyColorable_iff.1 (hQ E hE) col
      (fun σ hσ => hcol σ hσ.1)
    exact ⟨τ, fun j => (hτ j).1, fun j => (hτ j).2, hd, hm⟩
  choose! τ hτF hτE hτd hτc using hlocal
  let i₀ : Fin p := ⟨0, by omega⟩
  let j₀ : Fin q := ⟨0, by omega⟩
  obtain ⟨A, hA, hAd, hAc⟩ := not_familyColorable_iff.1
    (not_familyColorable_of_colorabilityDefect hp hΓ hΓcd)
    (fun E => col (τ E j₀)) (fun E hE => hcol _ (hτF E hE j₀))
  let D : Fin (p * q) → Finset (Fin n) := fun x =>
    τ (A (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2
  have hD : ∀ x y, x ≠ y → Disjoint (D x) (D y) := by
    intro x y hxy
    by_cases hi : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
    · have hj : (finProdFinEquiv.symm x).2 ≠ (finProdFinEquiv.symm y).2 := fun hj =>
        hxy (finProdFinEquiv.symm.injective (Prod.ext hi hj))
      have h := hτd _ (hA (finProdFinEquiv.symm x).1) _ _ hj
      simpa only [D, ← hi] using h
    · exact (hAd _ _ hi).mono (hτE _ (hA _) _) (hτE _ (hA _) _)
  have hmono (x : Fin (p * q)) : col (D x) = col (τ (A i₀) j₀) :=
    (hτc _ (hA _) _ j₀).trans (hAc _ i₀)
  obtain ⟨x, y, hxy⟩ := hproper D (fun x => hτF _ (hA _) _) hD
  exact hxy ((hmono x).trans (hmono y).symm)

private theorem not_familyColorable_fin {n r c : ℕ} (hr : 2 ≤ r) {F : Set (Finset (Fin n))}
    (hF : ∅ ∉ F) (hc : (r - 1) * c < n - orderAlternation r 0 F) : ¬ FamilyColorable r c F := by
  induction r using Nat.strong_induction_on generalizing n c with
  | ind r ih =>
    by_cases hpp : IsPrimePow r
    · exact not_familyColorable_of_tcdWitness hpp (tcdWitness_orderAlternation hr F) hc
    obtain ⟨p, ⟨q, rfl⟩, hp, hplt⟩ := Nat.exists_dvd_of_not_prime2 hr
      (fun hprime => hpp hprime.isPrimePow)
    have hq : 2 ≤ q := by
      by_contra! h
      interval_cases q <;> omega
    refine not_familyColorable_mul_of_alternationOn hp hq hF (fun E hE hcol => ?_) hc
    refine ih q (by nlinarith) hq (empty_not_mem_restrictFamily hF E) ?_
      ((hcol.restrict E).mono fun σ hσ => ⟨hσ, map_orderEmbOfFin_subset E σ⟩)
    have := orderAlternation_comap_le (r := q) (m := 0) (F := F) (E.orderEmbOfFin rfl)
      fun b => E.orderEmbOfFin_mem rfl b
    exact hE.trans_le (Nat.sub_le_sub_left this _)

section Main

variable [Fintype α] {r m c : ℕ} {F : Set (Finset α)}

omit [Fintype α] in
/-- A family with the empty set as a member has no proper coloring. -/
theorem not_familyColorable_of_empty_mem (hF : ∅ ∈ F) : ¬ FamilyColorable r c F := by
  rintro ⟨col, -, h⟩
  obtain ⟨i, j, hij⟩ := h (fun _ => ∅) (fun _ => hF) fun _ _ _ => disjoint_empty_left _
  exact hij rfl

/-- **The lower bound of Alishahi and Hajiabolhassan**, for every `r ≥ 2` and every `m`: if
`(r - 1)(c - m) < n - alt` for the alternation number with `m` colors in some order of the ground
set, `KG^r(F)` has no proper coloring with `c` colors. -/
theorem not_familyColorable_of_orderAlternation [LinearOrder α] (hr : 2 ≤ r)
    (hc : (r - 1) * (c - m) < Fintype.card α - orderAlternation r m F) :
    ¬ FamilyColorable r c F := by
  by_cases hF : ∅ ∈ F
  · exact not_familyColorable_of_empty_mem hF
  rintro ⟨col, hcol, hproper⟩
  -- the members whose color is not among the first `m`
  let F' : Set (Finset α) := {σ ∈ F | m ≤ col σ}
  have h1 : FamilyColorable r (c - m) F' := by
    refine ⟨fun σ => col σ - m, fun σ hσ => ?_, fun σ hσ hd => ?_⟩
    · have := hcol σ hσ.1
      have := hσ.2
      change col σ - m < c - m
      omega
    · obtain ⟨i, j, hij⟩ := hproper σ (fun i => (hσ i).1) hd
      have := (hσ i).2
      have := (hσ j).2
      exact ⟨i, j, by change col (σ i) - m ≠ col (σ j) - m; omega⟩
  have h2 : orderAlternation r 0 F' ≤ orderAlternation r m F := by
    refine orderAlternation_le fun A hA h => sum_card_le_orderAlternation hA ?_
    rw [familyColorable_zero_iff_avoids (by omega)] at h
    exact ⟨col, fun σ hσ => not_le.1 fun hm => hσ.2.elim fun i => h i σ ⟨hσ.1, hm⟩,
      fun σ hσ => hproper σ fun i => (hσ i).1⟩
  let e : Fin (Fintype.card α) ≃o α := Fintype.orderIsoFinOfCardEq α rfl
  have h3 := orderAlternation_comap_le (r := r) (m := 0) (F := F') (E := univ) e.toOrderEmbedding
    fun _ => mem_univ _
  refine not_familyColorable_fin hr (F := {σ | σ.map e.toOrderEmbedding.toEmbedding ∈ F'})
    (fun h => hF (by simpa using h.1)) (hc.trans_le (Nat.sub_le_sub_left (h3.trans h2) _))
    (FamilyColorable.comap e.toOrderEmbedding.toEmbedding (h1.mono ?_))
  rintro _ ⟨σ, hσ, rfl⟩
  exact hσ

/-- The least alternation number over all orders of the ground set; `alt_r(F, m + 1)` in
arXiv:1302.5394. -/
def alternationNumber (r m : ℕ) (F : Set (Finset α)) : ℕ :=
  ⨅ e : α ≃ Fin (Fintype.card α), orderAlternation r m {σ | σ.map e.symm.toEmbedding ∈ F}

/-- The least alternation number is attained by an order of the ground set. -/
theorem exists_linearOrder_orderAlternation_le (r m : ℕ) (F : Set (Finset α)) :
    ∃ _ : LinearOrder α, orderAlternation r m F ≤ alternationNumber r m F := by
  classical
  have : Nonempty (α ≃ Fin (Fintype.card α)) := ⟨Fintype.equivFin α⟩
  obtain ⟨e, he⟩ := Nat.sInf_mem (Set.range_nonempty fun e : α ≃ Fin (Fintype.card α) =>
    orderAlternation r m {σ | σ.map e.symm.toEmbedding ∈ F})
  change _ = alternationNumber r m F at he
  let _ : LinearOrder α := LinearOrder.lift' e e.injective
  let e' : α ≃o Fin (Fintype.card α) := { e with map_rel_iff' := Iff.rfl }
  refine ⟨inferInstance, he ▸ le_trans (orderAlternation_le fun A hA h => ?_)
    (orderAlternation_comap_le (E := univ) e'.toOrderEmbedding fun _ => mem_univ _)⟩
  refine sum_card_le_orderAlternation hA (h.mono fun σ hσ => ⟨?_, hσ.2⟩)
  have h1 : (σ.map e'.toOrderEmbedding.toEmbedding).map e.symm.toEmbedding = σ := by
    ext x
    simp [e']
  have h2 := hσ.1
  change (σ.map e'.toOrderEmbedding.toEmbedding).map e.symm.toEmbedding ∈ F at h2
  rwa [h1] at h2

/-- The least alternation number is at most that of every order. -/
theorem alternationNumber_le_orderAlternation [LinearOrder α] (r m : ℕ) (F : Set (Finset α)) :
    alternationNumber r m F ≤ orderAlternation r m F := by
  let e : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq α rfl).symm
  exact (ciInf_le (OrderBot.bddBelow _) e.toEquiv).trans
    (orderAlternation_comap_le (E := univ) e.symm.toOrderEmbedding fun _ => mem_univ _)

/-- **The lower bound of Alishahi and Hajiabolhassan** for the chromatic number:
`n ≤ (r - 1)(χ(KG^r(F)) - m) + alt`, for the least alternation number with `m` colors over all
orders of the ground set. For `m = 0` this is the bound `χ(KG^r(F)) ≥ (n - alt_r(F)) / (r - 1)`. -/
theorem card_le_mul_familyChromatic_add_alternationNumber (hr : 2 ≤ r) (hF : ∅ ∉ F) (m : ℕ) :
    Fintype.card α ≤ (r - 1) * (familyChromatic r F - m) + alternationNumber r m F := by
  obtain ⟨_, h⟩ := exists_linearOrder_orderAlternation_le r m F
  by_contra! hlt
  exact not_familyColorable_of_orderAlternation (m := m) hr (by omega)
    (familyColorable_familyChromatic hr hF)

/-- The bound by the alternation number is at least the bound by the colorability defect. -/
theorem colorabilityDefect_le_card_sub_alternationNumber (hr : 0 < r) :
    colorabilityDefect r F ≤ Fintype.card α - alternationNumber r 0 F := by
  classical
  let _ : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  have h1 := (alternationNumber_le_orderAlternation r 0 F).trans
    (orderAlternation_le_card_sub_colorabilityDefect hr)
  have := colorabilityDefect_le_card r F
  omega

end Main

/-- The `k`-subsets of `[n]` without two consecutive elements have alternation number at most
`r(k - 1)`. With `TopComb.not_familyColorable_of_orderAlternation` this is the lower bound in the
theorem of F. Meunier on almost stable Kneser hypergraphs. -/
theorem orderAlternation_almostStable_le {n r k : ℕ} (hr : 0 < r) (hk : 1 ≤ k) :
    orderAlternation r 0 {σ : Finset (Fin n) | σ ∈ kSets n k ∧ IsAlmostStable σ} ≤
      r * (k - 1) := by
  refine orderAlternation_le fun A hA h => ?_
  rw [familyColorable_zero_iff_avoids hr] at h
  have h1 (i) : (A i).card ≤ k - 1 := by
    by_contra! hlt
    obtain ⟨σ, hσ, hcard⟩ := exists_subset_card_eq (show k ≤ (A i).card by omega)
    refine h i σ ⟨hcard, fun a ha b hb hab => ?_⟩ hσ
    obtain ⟨-, -, x, -, h1, h2⟩ := hA.2 i a (hσ ha) b (hσ hb) (Fin.lt_def.2 (by omega))
    rw [Fin.lt_def] at h1 h2
    omega
  exact (sum_le_sum fun i _ => h1 i).trans_eq (by simp)

end TopComb
