module

public import TopComb.Kneser.StableProduct
public import TopComb.Kneser.StableBounds
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# The stable Kneser hypergraph conjecture

The conjecture of Ziegler and of Alon, Drewnowski and Łuczak (Conjecture 6.1 of
arXiv:1607.01003, Conjecture 3.9 of arXiv:1710.09434): for `r ≥ 2`, `k ≥ 1` and `n ≥ r k`, the
`r`-stable `k`-subsets of `[n]` span an `r`-uniform Kneser hypergraph of chromatic number
`⌈(n - r(k - 1)) / (r - 1)⌉`.

* `StableKneserConjecture r`: the conjecture at uniformity `r`, for all `n` and `k`.
* `IsStable.map_orderEmbOfFin_mul`: a `q`-stable subset of a `p`-stable set, in the induced
  cyclic order of that set, is `p q`-stable.
* `stableKneserBound_mul_stable`: the product step of Alon, Drewnowski and Łuczak: the lower
  bounds for `p`-stable sets at uniformity `p` and `q`-stable sets at uniformity `q` give the
  lower bound for `p q`-stable sets at uniformity `p q`. A coloring of the `p q`-stable `k`-sets
  colors each `p`-stable set `E` of size `q (k - 1) + (q - 1) c + 1` by a monochromatic
  `q`-tuple of `q`-stable `k`-subsets of `E` (in the order of `E`); a monochromatic `p`-tuple of
  such sets `E` gives a monochromatic `p q`-tuple.
* `stableKneserConjecture_mul`, `stableKneserConjecture_two` (Schrijver),
  `stableKneserConjecture_two_pow`, `stableKneserConjecture_of_prime`: the consequences stated in
  Section 6 of arXiv:1607.01003.
-/

noncomputable section

open Finset

namespace TopComb

/-- **The stable Kneser hypergraph conjecture** at uniformity `r` (Ziegler; Alon, Drewnowski and
Łuczak): for all `k ≥ 1` and `n ≥ r k`, the `r`-stable `k`-subsets of `[n]` have `r`-uniform
Kneser chromatic number `⌈(n - r(k - 1)) / (r - 1)⌉`, written `(n - r(k - 1) + r - 2) / (r - 1)`.
Conjecture 6.1 of arXiv:1607.01003 and Conjecture 3.9 of arXiv:1710.09434. -/
def StableKneserConjecture (r : ℕ) : Prop :=
  ∀ n k : ℕ, 1 ≤ k → r * k ≤ n →
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsStable r σ} = (n - r * (k - 1) + r - 2) / (r - 1)

/-- Increasing embeddings with `p`-stable image stretch index gaps by the factor `p`. -/
theorem orderEmbedding_mul_gap_le {m n p : ℕ} (e : Fin m ↪o Fin n)
    (hstab : ∀ i j : Fin m, i ≠ j → p ≤ ((e j).val + n - (e i).val) % n) :
    ∀ (d : ℕ) (a b : Fin m), b.val = a.val + d → p * d + (e a).val ≤ (e b).val := by
  intro d
  induction d with
  | zero =>
    intro a b hab
    have : a = b := Fin.ext (by omega)
    subst this
    simp
  | succ d ih =>
    intro a b hab
    let c : Fin m := ⟨a.val + d, by have := b.isLt; omega⟩
    have h1 := ih a c rfl
    have hcb : c < b := by change a.val + d < b.val; omega
    have hlt : (e c).val < (e b).val := e.strictMono hcb
    have h2 := hstab c b hcb.ne
    have hb := (e b).isLt
    rw [show (e b).val + n - (e c).val = ((e b).val - (e c).val) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
    rw [Nat.mul_succ]
    omega

/-- **Stability under restriction, multiplied.** If `E` is `p`-stable in `[n]`, a set which is
`q`-stable in the induced cyclic order of `E` is `p q`-stable in `[n]`. -/
theorem IsStable.map_orderEmbOfFin_mul {n p q : ℕ} {E : Finset (Fin n)} (hE : IsStable p E)
    {τ : Finset (Fin E.card)} (hτ : IsStable q τ) :
    IsStable (p * q) (τ.map (E.orderEmbOfFin rfl).toEmbedding) := by
  set m := E.card
  let e : Fin m ↪o Fin n := E.orderEmbOfFin rfl
  have hstab : ∀ i j : Fin m, i ≠ j → p ≤ ((e j).val + n - (e i).val) % n := by
    intro i j hij
    exact hE (e i) (E.orderEmbOfFin_mem rfl i) (e j) (E.orderEmbOfFin_mem rfl j)
      (fun h => hij (e.injective h))
  have hgap := orderEmbedding_mul_gap_le e hstab
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
  have hij : i ≠ j := fun h => hxy (congrArg e h)
  have hs := hτ i hi j hj hij
  change p * q ≤ ((e j).val + n - (e i).val) % n
  have hi' := i.isLt
  have hj' := j.isLt
  have hei := (e i).isLt
  have hej := (e j).isLt
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hlt' : (e i).val < (e j).val := e.strictMono hlt
    have hlt'' : i.val < j.val := hlt
    rw [show j.val + m - i.val = (j.val - i.val) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hs
    rw [show (e j).val + n - (e i).val = ((e j).val - (e i).val) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h1 := hgap (j.val - i.val) i j (by omega)
    have h2 : p * q ≤ p * (j.val - i.val) := Nat.mul_le_mul_left p hs
    omega
  · have hgt' : (e j).val < (e i).val := e.strictMono hgt
    have hgt'' : j.val < i.val := hgt
    rw [Nat.mod_eq_of_lt (by omega)] at hs
    rw [Nat.mod_eq_of_lt (by omega)]
    let first : Fin m := ⟨0, by omega⟩
    let last : Fin m := ⟨m - 1, by omega⟩
    have h1 := hgap j.val first j (by simp [first])
    have h2 := hgap (m - 1 - i.val) i last (by simp [last]; omega)
    have hfl : first ≠ last := fun h => by
      have := congrArg Fin.val h
      simp [first, last] at this
      omega
    have h3 := hstab last first hfl.symm
    have hlf : (e first).val < (e last).val := e.strictMono (by
      change 0 < m - 1
      omega)
    have hl := (e last).isLt
    rw [Nat.mod_eq_of_lt (by omega)] at h3
    have h4 : p * q ≤ p * (j.val + (m - 1 - i.val) + 1) :=
      Nat.mul_le_mul_left p (by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at h4
    omega

/-- **The product step of Alon, Drewnowski and Łuczak** in colorability form: the sharp lower
bounds for the `p`-stable sets at uniformity `p` and for the `q`-stable sets at uniformity `q`,
for all sizes, give the sharp lower bound for the `p q`-stable sets at uniformity `p q`. -/
theorem stableKneserBound_mul_stable {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hP : ∀ k, 1 ≤ k → StableKneserBound p p k) (hQ : ∀ k, 1 ≤ k → StableKneserBound q q k)
    {k : ℕ} (hk : 1 ≤ k) : StableKneserBound (p * q) (p * q) k := by
  classical
  intro n c hn hc hcolor
  have hpq : 2 ≤ p * q := le_trans hp (Nat.le_mul_of_pos_right p (by omega))
  have hrk : (p * q) * k = (p * q) * (k - 1) + p * q := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  obtain ⟨c, hcpos, hc, hcolor⟩ : ∃ c', 1 ≤ c' ∧
      (p * q - 1) * c' < n - (p * q) * (k - 1) ∧
      FamilyColorable (p * q) c' {σ ∈ kSets n k | IsStable (p * q) σ} := by
    by_cases hc0 : c = 0
    · refine ⟨1, le_rfl, ?_, hcolor.mono_colors (by omega)⟩
      simp only [Nat.mul_one]
      omega
    · exact ⟨c, by omega, hc, hcolor⟩
  obtain ⟨col, hcol, hproper⟩ := hcolor
  set m := q * (k - 1) + (q - 1) * c + 1 with hm
  let Γ : Set (Finset (Fin n)) := {E ∈ kSets n m | IsStable p E}
  have hqc : q - 1 ≤ (q - 1) * c := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (q - 1) hcpos
  have hqk : q * k = q * (k - 1) + q := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hlocal : ∀ E ∈ Γ, ∃ τ : Fin q → Finset (Fin n),
      (∀ j, τ j ∈ {σ ∈ kSets n k | IsStable (p * q) σ}) ∧ (∀ j, τ j ⊆ E) ∧
      (∀ i j, i ≠ j → Disjoint (τ i) (τ j)) ∧ ∀ i j, col (τ i) = col (τ j) := by
    intro E hE
    have hEcard : E.card = m := hE.1
    have hnot := hQ k hk E.card c (by omega) (by omega)
    let e := (E.orderEmbOfFin rfl).toEmbedding
    obtain ⟨τ, hτ, hd, hmono⟩ := not_familyColorable_iff.mp hnot
      (fun σ => col (σ.map e)) (fun σ hσ => hcol _
        ⟨by simpa only [mem_kSets, card_map] using hσ.1, hE.2.map_orderEmbOfFin_mul hσ.2⟩)
    refine ⟨fun j => (τ j).map e, fun j => ⟨?_, hE.2.map_orderEmbOfFin_mul (hτ j).2⟩,
      fun j => map_orderEmbOfFin_subset E (τ j),
      fun i j hij => (disjoint_map e).mpr (hd i j hij), hmono⟩
    simpa only [mem_kSets, card_map] using (hτ j).1
  choose! τ hτS hτE hτd hτc using hlocal
  have hpm : p * m ≤ n := by
    have h1 : p * m = p * q * (k - 1) + p * ((q - 1) * c) + p := by
      rw [hm, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    have h2 : p * ((q - 1) * c) + (p - 1) * c = (p * q - 1) * c := by
      rw [← Nat.mul_assoc, ← Nat.add_mul]
      congr 1
      have : p * (q - 1) = p * q - p := Nat.mul_sub_one p q
      have : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
      omega
    have h3 : p - 1 ≤ (p - 1) * c := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (p - 1) hcpos
    omega
  have hpbound : (p - 1) * c < n - p * (m - 1) := by
    have h1 : p * (m - 1) = p * q * (k - 1) + p * ((q - 1) * c) := by
      rw [hm, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_assoc]
    have h2 : p * ((q - 1) * c) + (p - 1) * c = (p * q - 1) * c := by
      rw [← Nat.mul_assoc, ← Nat.add_mul]
      congr 1
      have : p * (q - 1) = p * q - p := Nat.mul_sub_one p q
      have : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
      omega
    omega
  have hm1 : 1 ≤ m := by omega
  let j₀ : Fin q := ⟨0, by omega⟩
  obtain ⟨A, hA, hAd, hAc⟩ := not_familyColorable_iff.mp (hP m hm1 n c hpm hpbound)
    (fun E => col (τ E j₀)) (fun E hE => hcol _ (hτS E hE j₀))
  let D : Fin (p * q) → Finset (Fin n) := fun x =>
    τ (A (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2
  have hD : ∀ x y, x ≠ y → Disjoint (D x) (D y) := by
    intro x y hxy
    by_cases hi : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
    · have hj : (finProdFinEquiv.symm x).2 ≠ (finProdFinEquiv.symm y).2 := by
        intro hj
        exact hxy (finProdFinEquiv.symm.injective (Prod.ext hi hj))
      have h := hτd _ (hA (finProdFinEquiv.symm x).1) _ _ hj
      simpa only [D, ← hi] using h
    · exact (hAd _ _ hi).mono (hτE _ (hA _) _) (hτE _ (hA _) _)
  let i₀ : Fin p := ⟨0, by omega⟩
  have hmono (x : Fin (p * q)) : col (D x) = col (τ (A i₀) j₀) :=
    (hτc _ (hA _) _ j₀).trans (hAc _ i₀)
  obtain ⟨x, y, hxy⟩ := hproper D (fun x => hτS _ (hA _) _) hD
  exact hxy ((hmono x).trans (hmono y).symm)

/-- The conjecture at uniformity `r` gives the sharp lower bound for every `k`. -/
theorem StableKneserConjecture.stableKneserBound {r : ℕ} (hr : 2 ≤ r)
    (h : StableKneserConjecture r) {k : ℕ} (hk : 1 ≤ k) : StableKneserBound r r k :=
  stableKneserBound_of_familyChromatic hr fun n hn => h n k hk hn

/-- The sharp lower bounds for every `k` give the conjecture. -/
theorem stableKneserConjecture_of_bound {r : ℕ} (hr : 2 ≤ r)
    (h : ∀ k, 1 ≤ k → StableKneserBound r r k) : StableKneserConjecture r :=
  fun _ k hk hn => (h k hk).familyChromatic hr hk hn

/-- **Alon, Drewnowski and Łuczak** (Section 6 of arXiv:1607.01003): the stable Kneser
conjecture for `p` and for `q` implies it for `p q`. -/
theorem stableKneserConjecture_mul {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hP : StableKneserConjecture p) (hQ : StableKneserConjecture q) :
    StableKneserConjecture (p * q) :=
  stableKneserConjecture_of_bound (le_trans hp (Nat.le_mul_of_pos_right p (by omega)))
    fun _ hk => stableKneserBound_mul_stable hp hq (fun _ hk => hP.stableKneserBound hp hk)
      (fun _ hk => hQ.stableKneserBound hq hk) hk

/-- **The case `r = 2`** of the stable Kneser conjecture is Schrijver's theorem. -/
theorem stableKneserConjecture_two : StableKneserConjecture 2 :=
  fun _ _ hk hn => familyChromatic_two_stable_kSets le_rfl hk hn

/-- The stable Kneser conjecture holds for every power of two. -/
theorem stableKneserConjecture_two_pow {a : ℕ} (ha : 1 ≤ a) :
    StableKneserConjecture (2 ^ a) := by
  induction a, ha using Nat.le_induction with
  | base => simpa using stableKneserConjecture_two
  | succ a ha ih =>
    rw [pow_succ']
    exact stableKneserConjecture_mul le_rfl (Nat.one_lt_two_pow (by omega))
      stableKneserConjecture_two ih

/-- **Primes suffice** (Section 6 of arXiv:1607.01003): if the stable Kneser conjecture holds
for every prime, it holds for every `r ≥ 2`. -/
theorem stableKneserConjecture_of_prime (h : ∀ p, p.Prime → StableKneserConjecture p) :
    ∀ r, 2 ≤ r → StableKneserConjecture r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
    obtain ⟨s, rfl⟩ := hpr
    have hs : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | h
      · simp at hr
      · exact h
    by_cases hs1 : s = 1
    · subst hs1
      simpa using h p hp
    · have hp2 := hp.two_le
      exact stableKneserConjecture_mul hp2 (by omega) (h p hp)
        (ih s (by
          have : 2 * s ≤ p * s := Nat.mul_le_mul_right s hp2
          omega) (by omega))

end TopComb
