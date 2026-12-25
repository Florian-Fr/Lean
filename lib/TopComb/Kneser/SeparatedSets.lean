module

public import TopComb.Kneser.StableBounds
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Almost stable Kneser hypergraphs

A set of integers is almost `s`-stable if any two of its elements differ by at least `s`; in
contrast to `s`-stable sets, the distance is not measured cyclically. F. Meunier, *The chromatic
number of almost stable Kneser hypergraphs* (arXiv:0912.4748), shows that the Kneser hypergraph
`KG^r(n, k)` keeps its chromatic number `⌈(n - r(k - 1)) / (r - 1)⌉` after restriction to the
almost `2^μ(r)`-stable sets, where `μ(r)` is the number of prime factors of `r` with multiplicity.

* `IsSeparated s σ`: any two elements of `σ` differ by at least `s`.
* `KneserBoundOn r k P`: the lower bound `(r - 1) c ≥ n - r (k - 1)` for colorings with `c` colors
  of the `k`-subsets with the property `P`.
* `kneserBoundOn_mul`: the product step. If the bound holds at uniformity `p` for the sets with
  property `P` and at uniformity `q` for the sets with property `Q`, it holds at uniformity `p q`
  for all sets that arise as a `Q`-subset, in the induced order, of a `P`-set.
* `familyChromatic_isSeparated_mul`: Lemma 2 of arXiv:0912.4748.
* `familyChromatic_isSeparated_two_pow_cardFactors`: Corollary 1 of arXiv:0912.4748.
-/

@[expose] public section

noncomputable section

open Finset ArithmeticFunction

namespace TopComb

/-- `σ` is almost `s`-stable (arXiv:0912.4748): any two distinct elements differ by at least
`s`. -/
def IsSeparated {n : ℕ} (s : ℕ) (σ : Finset (Fin n)) : Prop :=
  ∀ i ∈ σ, ∀ j ∈ σ, i < j → i.val + s ≤ j.val

theorem IsSeparated.mono {n s t : ℕ} {σ : Finset (Fin n)} (h : IsSeparated t σ) (hst : s ≤ t) :
    IsSeparated s σ :=
  fun i hi j hj hij => le_trans (Nat.add_le_add_left hst _) (h i hi j hj hij)

/-- Every set is almost `1`-stable. -/
theorem isSeparated_one {n : ℕ} (σ : Finset (Fin n)) : IsSeparated 1 σ :=
  fun _ _ _ _ hij => hij

/-- Almost `2`-stable sets are the sets without two consecutive elements. -/
theorem isSeparated_two_iff {n : ℕ} {σ : Finset (Fin n)} : IsSeparated 2 σ ↔ IsAlmostStable σ := by
  constructor
  · intro h i hi j hj hij
    have := h i hi j hj (Fin.lt_def.mpr (by omega))
    omega
  · intro h i hi j hj hij
    have h1 := h i hi j hj
    have h2 := Fin.lt_def.mp hij
    omega

/-- An `s`-stable set is almost `s`-stable. -/
theorem IsStable.isSeparated {n s : ℕ} {σ : Finset (Fin n)} (h : IsStable s σ) :
    IsSeparated s σ := by
  intro i hi j hj hij
  have h1 := h i hi j hj hij.ne
  have h2 := Fin.lt_def.mp hij
  have h3 := j.isLt
  rw [show j.val + n - i.val = (j.val - i.val) + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-- An almost `t`-stable subset of an almost `s`-stable set `E`, in the induced order of `E`, is
almost `s t`-stable. -/
theorem IsSeparated.map_orderEmbOfFin {n s t : ℕ} {E : Finset (Fin n)} (hE : IsSeparated s E)
    {τ : Finset (Fin E.card)} (hτ : IsSeparated t τ) :
    IsSeparated (s * t) (τ.map (E.orderEmbOfFin rfl).toEmbedding) := by
  let e : Fin E.card ↪o Fin n := E.orderEmbOfFin rfl
  have hgap : ∀ (d : ℕ) (a b : Fin E.card), b.val = a.val + d → (e a).val + s * d ≤ (e b).val := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      rw [show b = a from Fin.ext hab]
      simp
    | succ d ih =>
      intro a b hab
      let c : Fin E.card := ⟨a.val + d, by have := b.isLt; omega⟩
      have h1 := ih a c rfl
      have hcb : c < b := Fin.lt_def.mpr (by simp only [c]; omega)
      have h2 := hE (e c) (E.orderEmbOfFin_mem rfl c) (e b) (E.orderEmbOfFin_mem rfl b)
        (e.strictMono hcb)
      rw [Nat.mul_succ]
      omega
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
  have hij : i < j := e.lt_iff_lt.mp hxy
  have h1 := hτ i hi j hj hij
  have h2 := Fin.lt_def.mp hij
  have h3 := hgap (j.val - i.val) i j (by omega)
  have h4 : s * t ≤ s * (j.val - i.val) := Nat.mul_le_mul_left s (by omega)
  change (e i).val + s * t ≤ (e j).val
  omega

/-- The sharp lower bound of Alon, Frankl and Lovász at uniformity `r`, for the `k`-subsets of
`[n]` with the property `P`, for all `n ≥ r k`. -/
def KneserBoundOn (r k : ℕ) (P : ∀ n, Finset (Fin n) → Prop) : Prop :=
  ∀ n c : ℕ, r * k ≤ n → (r - 1) * c < n - r * (k - 1) →
    ¬ FamilyColorable r c {σ | σ ∈ kSets n k ∧ P n σ}

/-- The bound `KneserBoundOn` determines the chromatic number, by the coloring of Erdős. -/
theorem KneserBoundOn.familyChromatic_eq {r k n : ℕ} {P : ∀ n, Finset (Fin n) → Prop}
    (h : KneserBoundOn r k P) (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * k ≤ n) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ P n σ} = (n - r * (k - 1) + r - 2) / (r - 1) :=
  familyChromatic_eq_of_subset_kSets hr hk hn (fun _ hσ => hσ.1) fun c hc => h n c hn hc

/-- The values of the chromatic numbers give the bound `KneserBoundOn`. -/
theorem kneserBoundOn_of_familyChromatic {r k : ℕ} {P : ∀ n, Finset (Fin n) → Prop} (hr : 2 ≤ r)
    (h : ∀ n, r * k ≤ n →
      familyChromatic r {σ | σ ∈ kSets n k ∧ P n σ} = (n - r * (k - 1) + r - 2) / (r - 1)) :
    KneserBoundOn r k P := by
  intro n c hn hc hcolor
  have hχ := familyChromatic_le hcolor
  rw [h n hn] at hχ
  have hceil := le_mul_ceil_div (a := n - r * (k - 1)) (by omega : 0 < r - 1)
  rw [show n - r * (k - 1) + (r - 1) - 1 = n - r * (k - 1) + r - 2 by omega] at hceil
  have hmul := Nat.mul_le_mul_left (r - 1) hχ
  omega

theorem KneserBoundOn.mono {r k : ℕ} {P Q : ∀ n, Finset (Fin n) → Prop} (h : KneserBoundOn r k P)
    (hPQ : ∀ n σ, P n σ → Q n σ) : KneserBoundOn r k Q :=
  fun n c hn hc hcolor => h n c hn hc (hcolor.mono fun σ hσ => ⟨hσ.1, hPQ n σ hσ.2⟩)

/-- **The product step** (Lemma 3.3 of N. Alon, L. Drewnowski and T. Łuczak, *Stable Kneser
hypergraphs and ideals in ℕ with the Nikodým property* (2009), and Lemma 2 of arXiv:0912.4748), for
arbitrary properties `P`, `Q`, `R` such that a `Q`-subset, in the induced order, of a `P`-set has
the property `R`. A coloring of the `R`-sets of size `k` colors each `P`-set `E` with
`q (k - 1) + (q - 1) c + 1` elements by a monochromatic disjoint `q`-tuple of subsets of `E`; a
monochromatic disjoint `p`-tuple of such sets `E` gives a monochromatic disjoint `p q`-tuple. -/
theorem kneserBoundOn_mul {p q k : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hk : 1 ≤ k)
    {P Q R : ∀ n, Finset (Fin n) → Prop} (hP : ∀ m, 1 ≤ m → KneserBoundOn p m P)
    (hQ : KneserBoundOn q k Q)
    (hR : ∀ (n : ℕ) (E : Finset (Fin n)) (τ : Finset (Fin E.card)), P n E → Q E.card τ →
      R n (τ.map (E.orderEmbOfFin rfl).toEmbedding)) :
    KneserBoundOn (p * q) k R := by
  classical
  intro n c hn hc hcolor
  have hpq : 2 ≤ p * q := le_trans hp (Nat.le_mul_of_pos_right p (by omega))
  have hrk : (p * q) * k = (p * q) * (k - 1) + p * q := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  obtain ⟨c, hcpos, hc, hcolor⟩ : ∃ c', 1 ≤ c' ∧
      (p * q - 1) * c' < n - (p * q) * (k - 1) ∧
      FamilyColorable (p * q) c' {σ | σ ∈ kSets n k ∧ R n σ} := by
    by_cases hc0 : c = 0
    · refine ⟨1, le_rfl, ?_, hcolor.mono_colors (by omega)⟩
      simp only [Nat.mul_one]
      omega
    · exact ⟨c, by omega, hc, hcolor⟩
  obtain ⟨col, hcol, hproper⟩ := hcolor
  set m := q * (k - 1) + (q - 1) * c + 1 with hm
  have hqc : q - 1 ≤ (q - 1) * c := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (q - 1) hcpos
  have hqk : q * k = q * (k - 1) + q := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hlocal : ∀ E ∈ {E | E ∈ kSets n m ∧ P n E}, ∃ τ : Fin q → Finset (Fin n),
      (∀ j, τ j ∈ {σ | σ ∈ kSets n k ∧ R n σ}) ∧ (∀ j, τ j ⊆ E) ∧
      (∀ i j, i ≠ j → Disjoint (τ i) (τ j)) ∧ ∀ i j, col (τ i) = col (τ j) := by
    intro E hE
    have hEcard : E.card = m := hE.1
    let e := (E.orderEmbOfFin rfl).toEmbedding
    have hmem : ∀ σ, σ ∈ kSets E.card k ∧ Q E.card σ →
        σ.map e ∈ {σ | σ ∈ kSets n k ∧ R n σ} := fun σ hσ =>
      ⟨by simpa only [mem_kSets, card_map] using hσ.1, hR n E σ hE.2 hσ.2⟩
    obtain ⟨τ, hτ, hd, hmono⟩ := not_familyColorable_iff.mp
      (hQ E.card c (by omega) (by omega)) (fun σ => col (σ.map e)) (fun σ hσ => hcol _ (hmem σ hσ))
    exact ⟨fun j => (τ j).map e, fun j => hmem _ (hτ j), fun j => map_orderEmbOfFin_subset E (τ j),
      fun i j hij => (disjoint_map e).mpr (hd i j hij), hmono⟩
  choose! τ hτS hτE hτd hτc using hlocal
  have h1 : p * (m - 1) = p * q * (k - 1) + p * ((q - 1) * c) := by
    rw [hm, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_assoc]
  have h2 : p * ((q - 1) * c) + (p - 1) * c = (p * q - 1) * c := by
    rw [← Nat.mul_assoc, ← Nat.add_mul]
    congr 1
    have : p * (q - 1) = p * q - p := Nat.mul_sub_one p q
    have : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
    omega
  have h3 : p - 1 ≤ (p - 1) * c := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (p - 1) hcpos
  have h4 : p * m = p * (m - 1) + p := by
    rw [← Nat.mul_succ]
    congr 1
  let j₀ : Fin q := ⟨0, by omega⟩
  let i₀ : Fin p := ⟨0, by omega⟩
  obtain ⟨A, hA, hAd, hAc⟩ := not_familyColorable_iff.mp
    (hP m (by omega) n c (by omega) (by omega))
    (fun E => col (τ E j₀)) (fun E hE => hcol _ (hτS E hE j₀))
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
  obtain ⟨x, y, hxy⟩ := hproper D (fun x => hτS _ (hA _) _) hD
  exact hxy ((hmono x).trans (hmono y).symm)

/-- **Lemma 2 of arXiv:0912.4748.** If for `i = 1, 2` the almost `sᵢ`-stable `k`-subsets of `[n]`
have the `rᵢ`-uniform Kneser chromatic number `⌈(n - rᵢ(k - 1)) / (rᵢ - 1)⌉` for all `k ≥ 1` and
`n ≥ rᵢ k`, then the almost `s₁ s₂`-stable `k`-subsets of `[n]` have the `r₁ r₂`-uniform Kneser
chromatic number `⌈(n - r(k - 1)) / (r - 1)⌉`, `r = r₁ r₂`, for all `k ≥ 1` and `n ≥ r k`. -/
theorem familyChromatic_isSeparated_mul {r₁ r₂ s₁ s₂ : ℕ} (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂)
    (h₁ : ∀ n k, 1 ≤ k → r₁ * k ≤ n → familyChromatic r₁ {σ | σ ∈ kSets n k ∧ IsSeparated s₁ σ} =
      (n - r₁ * (k - 1) + r₁ - 2) / (r₁ - 1))
    (h₂ : ∀ n k, 1 ≤ k → r₂ * k ≤ n → familyChromatic r₂ {σ | σ ∈ kSets n k ∧ IsSeparated s₂ σ} =
      (n - r₂ * (k - 1) + r₂ - 2) / (r₂ - 1))
    {n k : ℕ} (hk : 1 ≤ k) (hn : r₁ * r₂ * k ≤ n) :
    familyChromatic (r₁ * r₂) {σ | σ ∈ kSets n k ∧ IsSeparated (s₁ * s₂) σ} =
      (n - r₁ * r₂ * (k - 1) + r₁ * r₂ - 2) / (r₁ * r₂ - 1) := by
  have h : KneserBoundOn (r₁ * r₂) k (fun _ => IsSeparated (s₁ * s₂)) :=
    kneserBoundOn_mul hr₁ hr₂ hk (P := fun _ => IsSeparated s₁) (Q := fun _ => IsSeparated s₂)
      (fun m hm => kneserBoundOn_of_familyChromatic hr₁ fun n => h₁ n m hm)
      (kneserBoundOn_of_familyChromatic hr₂ fun n => h₂ n k hk)
      fun _ _ _ hE hτ => hE.map_orderEmbOfFin hτ
  exact h.familyChromatic_eq (le_trans hr₁ (Nat.le_mul_of_pos_right r₁ (by omega))) hk hn

/-- The lower bound for almost `2^μ(r)`-stable sets, by induction over the prime factors of
`r`. -/
theorem kneserBoundOn_isSeparated_two_pow_cardFactors {r : ℕ} (hr : 2 ≤ r) :
    ∀ k, 1 ≤ k → KneserBoundOn r k (fun _ => IsSeparated (2 ^ cardFactors r)) := by
  have hbase : ∀ r, 2 ≤ r → ∀ k, 1 ≤ k → KneserBoundOn r k (fun _ => IsSeparated 2) :=
    fun r hr k hk => (kneserBoundOn_of_familyChromatic hr
      fun n hn => familyChromatic_two_stable_kSets hr hk hn).mono fun _ _ => IsStable.isSeparated
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
    have hq0 : q ≠ 0 := by rintro rfl; simp at hr
    intro k hk
    rw [cardFactors_mul hp.ne_zero hq0, cardFactors_apply_prime hp, pow_add, pow_one]
    by_cases hq1 : q = 1
    · subst hq1
      simpa using hbase p hp.two_le k hk
    · have hq2 : 2 ≤ q := by omega
      exact kneserBoundOn_mul hp.two_le hq2 hk (hbase p hp.two_le)
        (ih q (by nlinarith [hp.two_le]) hq2 k hk) fun _ _ _ hE hτ => hE.map_orderEmbOfFin hτ

/-- **Corollary 1 of arXiv:0912.4748.** Let `μ(r)` be the number of prime factors of `r`, counted
with multiplicity. For `r ≥ 2`, `k ≥ 1` and `n ≥ r k`, the Kneser hypergraph on the almost
`2^μ(r)`-stable `k`-subsets of `[n]` has the chromatic number `⌈(n - r(k - 1)) / (r - 1)⌉` of the
Kneser hypergraph on all `k`-subsets. For `r` prime this is the equality obtained from Theorem 1 of
arXiv:0912.4748. -/
theorem familyChromatic_isSeparated_two_pow_cardFactors {r n k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hn : r * k ≤ n) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsSeparated (2 ^ cardFactors r) σ} =
      (n - r * (k - 1) + r - 2) / (r - 1) :=
  (kneserBoundOn_isSeparated_two_pow_cardFactors hr k hk).familyChromatic_eq hr hk hn

/-- **Theorem 1 of arXiv:0912.4748**, for every `r ≥ 2` in place of a prime: the Kneser hypergraph
on the almost `2`-stable `k`-subsets of `[n]`, `n ≥ r k`, has chromatic number
`⌈(n - r(k - 1)) / (r - 1)⌉`. -/
theorem familyChromatic_isSeparated_two {r n k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * k ≤ n) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsSeparated 2 σ} =
      (n - r * (k - 1) + r - 2) / (r - 1) := by
  have h1 : 1 ≤ cardFactors r := cardFactors_pos_iff_one_lt.mpr (by omega)
  have h2 : 2 ≤ 2 ^ cardFactors r := by
    simpa using Nat.pow_le_pow_right (n := 2) (by omega) h1
  exact ((kneserBoundOn_isSeparated_two_pow_cardFactors hr k hk).mono
    fun _ _ h => h.mono h2).familyChromatic_eq hr hk hn

end TopComb
