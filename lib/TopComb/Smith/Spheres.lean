module

public import TopComb.Smith.Floyd
public import TopComb.Smith.FixedQuotient
public import TopComb.Smith.RankEngine
public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-!
# Smith's theorems on homology spheres and disks

Bredon, *Introduction to Compact Transformation Groups*, Section III.5 (pp. 129–130):

* **Theorem III.5.1** (`Smith.fixed_isModHomologySphere`): if a `p`-group `G` acts regularly on a
  finite-dimensional complex `K` which is a mod `p` homology `n`-sphere, then `K^G` is a mod `p`
  homology `r`-sphere for some `−1 ≤ r ≤ n` (`r = −1` meaning that `K^G` is empty), and `n − r` is
  even if `p` is odd.
* **Theorem III.5.2** (`Smith.fixed_isModHomologyDisk`): the same for mod `p` homology `n`-disks
  `(K, L)`, with `0 ≤ r ≤ n`.

As in the book, the case of a group of prime order uses III.4.1 and III.4.3 (in the form
`χ(K, L) = p χ(σ) + χ(K^G, L^G)`, `Smith.homologyEulerChar_eq_mul_add`), and an induction on `|G|`
reduces `p`-groups to it: a central subgroup `G'` of order `p`, the regular `G/G'`-complex `K^{G'}`
and `F(G, K) = F(G/G', F(G', K))` (`TopComb.Smith.FixedQuotient`). A nonempty complex has
`H_0 ≠ 0` (`Smith.one_le_rankENat_homology_zero`), through the augmentation.
-/

noncomputable section

open Finsupp CategoryTheory TauCeti AbstractSimplicialComplex HomologicalComplex

namespace TopComb.Smith

universe u

section Augmentation

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι) {k : Type} [Field k]

/-- The augmentation `C_0(K; k) → k`, summing the coefficients. -/
def augmentation : RelChain K ⊥ k 0 →ₗ[k] k :=
  Finsupp.linearCombination k fun _ => 1

theorem augmentation_comp_boundary :
    augmentation K ∘ₗ RelChain.boundary (K := K) (L := ⊥) k 0 = 0 := by
  have hbot : ∀ d : RealizationCell K 0, d.1.1 ∉ (⊥ : PreAbstractSimplicialComplex ι) :=
    fun _ h => h.elim
  refine lhom_ext fun c r => ?_
  rw [LinearMap.comp_apply, RelChain.boundary_single, map_sum, Fin.sum_univ_two,
    LinearMap.zero_apply, RelChain.proj_single_of_notMem (hbot (c.cell.face 0)),
    RelChain.proj_single_of_notMem (hbot (c.cell.face 1))]
  simp [augmentation]

/-- **A complex with a vertex has `H_0 ≠ 0`**: the class of a vertex is not a boundary, since the
augmentation of a boundary vanishes. -/
theorem one_le_rankENat_homology_zero (v : ι) :
    1 ≤ rankENat k ((relChainComplex K ⊥ k).homology 0) := by
  let X := relChainComplex K ⊥ k
  let c : RelCell K (⊥ : PreAbstractSimplicialComplex ι) 0 :=
    ⟨RealizationCell.vertex K v, fun h => h.elim⟩
  have hd : X.d 0 0 = 0 := X.shape 0 0 (by simp)
  let e := X.isoHomologyι 0 0 ChainComplex.next_nat_zero hd
  let x : (X.sc 0).X₂ := (single c (1 : k) : RelChain K ⊥ k 0)
  have hne : (X.sc 0).pOpcycles x ≠ 0 := by
    rw [Ne, ShortComplex.moduleCat_pOpcycles_eq_zero_iff (X.sc 0) x]
    rintro ⟨y, hy⟩
    have hf : (X.sc 0).f = (X.XIsoOfEq (ChainComplex.prev ℕ 0)).hom ≫ X.d 1 0 :=
      (X.XIsoOfEq_hom_comp_d (ChainComplex.prev ℕ 0) 0).symm
    rw [hf, ModuleCat.hom_comp, LinearMap.comp_apply, relChainComplex_d] at hy
    let y' : RelChain K ⊥ k (0 + 1) := (X.XIsoOfEq (ChainComplex.prev ℕ 0)).hom.hom y
    have hy' : RelChain.boundary (K := K) (L := ⊥) k 0 y' = (single c 1 : RelChain K ⊥ k 0) :=
      hy
    have := LinearMap.congr_fun (augmentation_comp_boundary K (k := k)) y'
    rw [LinearMap.comp_apply, LinearMap.zero_apply, hy'] at this
    simp [augmentation] at this
  have hnt : Nontrivial (X.homology 0) := by
    refine ⟨e.inv.hom ((X.sc 0).pOpcycles x), 0, fun h => hne ?_⟩
    have := congrArg e.hom.hom h
    rw [map_zero] at this
    rw [← this]
    change _ = (e.inv ≫ e.hom).hom _
    rw [e.inv_hom_id]
    rfl
  rw [rankENat, ← map_one Cardinal.toENat]
  exact OrderHomClass.mono Cardinal.toENat (Cardinal.one_le_iff_pos.mpr rank_pos)

/-- A complex on an empty vertex type has no homology. -/
theorem subsingleton_homology_of_isEmpty [IsEmpty ι] (L : PreAbstractSimplicialComplex ι)
    (n : ℕ) : Subsingleton ((relChainComplex K L k).homology n) := by
  refine subsingleton_homology_of_subsingleton _ n ?_
  have : IsEmpty (RelCell K L n) := ⟨fun c => by
    obtain ⟨v, -⟩ := (K.isRelLowerSet_faces c.cell.1.2).1
    exact isEmptyElim v⟩
  change Subsingleton (RelCell K L n →₀ k)
  infer_instance

end Augmentation

section EulerSigma

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [K.IsSimplicialAction G] [IsInvariant L G] {p : ℕ} [Fact p.Prime] {g : G}

/-- **`χ(K^G, L^G) ≡ χ(K, L) (mod p)`** (Bredon, III.4.3), without reference to `K/G`. -/
theorem homologyEulerChar_fixed_modEq (hS : SmithHypotheses K p g)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    (hfin : ∑' j, rankENat (ZMod p) (relHomology K L p j) < ⊤) :
    homologyEulerChar (relChainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p)) ≡
      homologyEulerChar (relChainComplex K L (ZMod p)) [ZMOD p] := by
  rw [(homologyEulerChar_eq_mul_add hS hK hfin).2]
  exact (Int.modEq_iff_dvd.mpr ⟨homologyEulerChar (smithChainComplex K L p g (p - 1)),
    by ring⟩)

end EulerSigma

section Combinatorics

/-- Over `ℕ`, a sum equal to `1` has exactly one nonzero term, equal to `1`. -/
theorem exists_eq_one_of_sum_eq_one {s : Finset ℕ} {a : ℕ → ℕ} (h : ∑ j ∈ s, a j = 1) :
    ∃ r ∈ s, a r = 1 ∧ ∀ j ∈ s, j ≠ r → a j = 0 := by
  obtain ⟨r, hr, hr0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h]; exact one_ne_zero)
  have hr1 : a r ≤ 1 := h ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr
  refine ⟨r, hr, by omega, fun j hj hjr => ?_⟩
  have := Finset.sum_le_sum_of_subset (f := a)
    (Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hr))
  rw [Finset.sum_pair hjr, h] at this
  omega

/-- Parity from a congruence of signs modulo an odd prime. -/
theorem even_sub_of_neg_one_pow_modEq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {n r : ℕ} (hrn : r ≤ n)
    (h : ((-1 : ℤ) ^ r) ≡ (-1) ^ n [ZMOD p]) : Even (n - r) := by
  rw [Nat.even_sub hrn]
  have hdvd := h.dvd
  rcases Nat.even_or_odd n with hn | hn <;> rcases Nat.even_or_odd r with hr | hr
  · exact iff_of_true hn hr
  · exfalso
    rw [hn.neg_one_pow, hr.neg_one_pow] at hdvd
    have : (p : ℤ) ∣ 2 := by simpa using hdvd
    have := Nat.le_of_dvd two_pos (Int.natCast_dvd_natCast.mp this)
    have := hp.two_le; omega
  · exfalso
    rw [hn.neg_one_pow, hr.neg_one_pow] at hdvd
    have : (p : ℤ) ∣ 2 := by
      have : (p : ℤ) ∣ -(-1 - 1) := dvd_neg.mpr hdvd
      simpa using this
    have := Nat.le_of_dvd two_pos (Int.natCast_dvd_natCast.mp this)
    have := hp.two_le; omega
  · exact iff_of_false (Nat.not_even_iff_odd.mpr hn) (Nat.not_even_iff_odd.mpr hr)

/-- A prime does not divide `±1`. -/
theorem not_modEq_zero_neg_one_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬ ((0 : ℤ) ≡ (-1) ^ n [ZMOD p]) := fun h => by
  have hdvd := h.dvd
  rw [sub_zero] at hdvd
  have := Int.natAbs_dvd_natAbs.mpr hdvd
  simp only [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, Int.natAbs_natCast,
    Nat.dvd_one] at this
  exact hp.one_lt.ne' this

/-- **The numerical core of Theorem III.5.1**: ranks `a_j` of a nonempty complex, vanishing above
`n`, of total at most `2`, with Euler characteristic `≡ 1 + (−1)^n (mod p)`, are those of an
`r`-sphere for some `r ≤ n`, and `n − r` is even if `p` is odd. -/
theorem sphere_ranks {p : ℕ} (hp : p.Prime) {n : ℕ} (a : ℕ → ℕ) (hvan : ∀ j, n < j → a j = 0)
    (hsum : ∑ j ∈ Finset.range (n + 1), a j ≤ 2) (h0 : 1 ≤ a 0)
    (hχ : ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * a j ≡ 1 + (-1) ^ n [ZMOD p]) :
    ∃ r ≤ n, (∀ j, a j = (if j = 0 then 1 else 0) + (if j = r then 1 else 0)) ∧
      (p ≠ 2 → Even (n - r)) := by
  have hsplit : ∀ f : ℕ → ℤ, ∑ j ∈ Finset.range (n + 1), f j =
      f 0 + ∑ j ∈ Finset.Ioc 0 n, f j := fun f => by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rfl
  have hsplitN : ∑ j ∈ Finset.range (n + 1), a j = a 0 + ∑ j ∈ Finset.Ioc 0 n, a j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rfl
  rw [hsplitN] at hsum
  rw [hsplit, pow_zero, one_mul] at hχ
  rcases Nat.eq_zero_or_pos (∑ j ∈ Finset.Ioc 0 n, a j) with hT | hT
  · -- all higher ranks vanish
    have hz : ∀ j ∈ Finset.Ioc 0 n, a j = 0 := Finset.sum_eq_zero_iff.mp hT
    have hzχ : ∑ j ∈ Finset.Ioc 0 n, (-1 : ℤ) ^ j * a j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hz j hj]; simp
    rw [hzχ, add_zero] at hχ
    have ha0 : a 0 = 2 := by
      rcases (show a 0 = 1 ∨ a 0 = 2 by omega) with h1 | h2
      · exfalso
        rw [h1, Nat.cast_one] at hχ
        have h' : (1 : ℤ) + 0 ≡ 1 + (-1) ^ n [ZMOD p] := by rw [add_zero]; exact hχ
        exact not_modEq_zero_neg_one_pow hp n (Int.ModEq.add_left_cancel' 1 h')
      · exact h2
    refine ⟨0, Nat.zero_le _, fun j => ?_, fun hp2 => ?_⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [ha0]
      · by_cases hjn : j ≤ n
        · rw [hz j (Finset.mem_Ioc.mpr ⟨hj, hjn⟩)]; simp [hj.ne']
        · rw [hvan j (by omega)]; simp [hj.ne']
    · rw [Nat.sub_zero]
      refine (even_sub_of_neg_one_pow_modEq hp hp2 (Nat.zero_le n) ?_)
      rw [ha0] at hχ
      have h' : (1 : ℤ) + 1 ≡ 1 + (-1) ^ n [ZMOD p] := by
        rw [show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by norm_num]; exact hχ
      rw [pow_zero]
      exact Int.ModEq.add_left_cancel' 1 h'
  · -- exactly one higher rank
    have ha0 : a 0 = 1 := by omega
    have hT1 : ∑ j ∈ Finset.Ioc 0 n, a j = 1 := by omega
    obtain ⟨r, hr, har, hoth⟩ := exists_eq_one_of_sum_eq_one hT1
    obtain ⟨hr0, hrn⟩ := Finset.mem_Ioc.mp hr
    have hrχ : ∑ j ∈ Finset.Ioc 0 n, (-1 : ℤ) ^ j * a j = (-1) ^ r := by
      rw [Finset.sum_eq_single r (fun j hj hjr => by rw [hoth j hj hjr]; simp)
        (fun h => absurd hr h), har]
      simp
    rw [hrχ, ha0] at hχ
    rw [Nat.cast_one] at hχ
    refine ⟨r, hrn, fun j => ?_, fun hp2 => even_sub_of_neg_one_pow_modEq hp hp2 hrn
      (Int.ModEq.add_left_cancel' 1 hχ)⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [ha0, hr0.ne]
    · by_cases hjn : j ≤ n
      · by_cases hjr : j = r
        · subst hjr; simp [har, hj.ne']
        · rw [hoth j (Finset.mem_Ioc.mpr ⟨hj, hjn⟩) hjr]; simp [hj.ne', hjr]
      · rw [hvan j (by omega)]
        simp [hj.ne', show j ≠ r by omega]

/-- **The numerical core of Theorem III.5.2**: ranks vanishing above `n`, of total at most `1`,
with Euler characteristic `≡ (−1)^n (mod p)`, are those of an `r`-disk for some `r ≤ n`, and
`n − r` is even if `p` is odd. -/
theorem disk_ranks {p : ℕ} (hp : p.Prime) {n : ℕ} (a : ℕ → ℕ) (hvan : ∀ j, n < j → a j = 0)
    (hsum : ∑ j ∈ Finset.range (n + 1), a j ≤ 1)
    (hχ : ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * a j ≡ (-1) ^ n [ZMOD p]) :
    ∃ r ≤ n, (∀ j, a j = if j = r then 1 else 0) ∧ (p ≠ 2 → Even (n - r)) := by
  rcases Nat.eq_zero_or_pos (∑ j ∈ Finset.range (n + 1), a j) with hT | hT
  · exfalso
    have hz : ∀ j ∈ Finset.range (n + 1), a j = 0 := Finset.sum_eq_zero_iff.mp hT
    have : ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * a j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hz j hj]; simp
    rw [this] at hχ
    exact not_modEq_zero_neg_one_pow hp n hχ
  · obtain ⟨r, hr, har, hoth⟩ :=
      exists_eq_one_of_sum_eq_one (s := Finset.range (n + 1)) (a := a) (by omega)
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrχ : ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * a j = (-1) ^ r := by
      rw [Finset.sum_eq_single r (fun j hj hjr => by rw [hoth j hj hjr]; simp)
        (fun h => absurd hr h), har]
      simp
    rw [hrχ] at hχ
    refine ⟨r, hrn, fun j => ?_, fun hp2 => even_sub_of_neg_one_pow_modEq hp hp2 hrn hχ⟩
    by_cases hjr : j = r
    · subst hjr; simp [har]
    · by_cases hjn : j ≤ n
      · rw [hoth j (Finset.mem_range.mpr (by omega)) hjr]; simp [hjr]
      · rw [hvan j (by omega)]; simp [hjr]

/-- **The dichotomy of Theorem III.5.1**: if `f j = a j` are ranks bounded by those of an
`n`-sphere, in the sense of `Smith.exists_ranks_of_tsum_Ici_le`, vanishing in the case `E` and with
`f 0 ≥ 1` otherwise, then `E` holds (and `n` is odd if `p` is odd) or `f` consists of the ranks of
an `r`-sphere, `r ≤ n`, and `n − r` is even if `p` is odd. -/
theorem sphere_ranks_or {p : ℕ} (hp : p.Prime) {n : ℕ} {f : ℕ → ℕ∞} {E : Prop}
    (hE : E → ∀ j, f j = 0) (hE' : ¬ E → 1 ≤ f 0)
    (h : ∃ a : ℕ → ℕ, (∀ j, f j = a j) ∧ (∀ j, n < j → a j = 0) ∧
      ∑ j ∈ Finset.range (n + 1), a j ≤
        ∑ j ∈ Finset.range (n + 1), ((if j = 0 then 1 else 0) + (if j = n then 1 else 0)) ∧
      ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * a j ≡ ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j *
        (((if j = 0 then 1 else 0) + (if j = n then 1 else 0) : ℕ) : ℤ) [ZMOD p]) :
    (E ∧ (p ≠ 2 → Odd n)) ∨ ∃ r ≤ n,
      (∀ j, f j = (((if j = 0 then 1 else 0) + (if j = r then 1 else 0) : ℕ) : ℕ∞)) ∧
        (p ≠ 2 → Even (n - r)) := by
  obtain ⟨a, ha, hvan, hsum, hχ⟩ := h
  have hc2 : ∑ j ∈ Finset.range (n + 1), ((if j = 0 then 1 else 0) + (if j = n then 1 else 0)) =
      2 := by
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  have hcχ : ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j *
      (((if j = 0 then 1 else 0) + (if j = n then 1 else 0) : ℕ) : ℤ) = 1 + (-1) ^ n := by
    push_cast
    simp_rw [mul_add, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  rw [hc2] at hsum
  rw [hcχ] at hχ
  by_cases he : E
  · refine Or.inl ⟨he, fun hp2 => ?_⟩
    have hz : ∀ j, a j = 0 := fun j => by exact_mod_cast (ha j).symm.trans (hE he j)
    simp only [hz, Nat.cast_zero, mul_zero, Finset.sum_const_zero] at hχ
    by_contra hn
    rw [(Nat.not_odd_iff_even.mp hn).neg_one_pow] at hχ
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (Int.natCast_dvd_natCast.mp (by simpa using hχ.dvd)))
  · obtain ⟨r, hrn, har, hpar⟩ :=
      sphere_ranks hp a hvan hsum (by exact_mod_cast (hE' he).trans_eq (ha 0)) hχ
    exact Or.inr ⟨r, hrn, fun i => by rw [ha, har i], hpar⟩

/-- **The conclusion of Theorem III.5.2**: if `f j = a j` are ranks bounded by those of an
`n`-disk, in the sense of `Smith.exists_ranks_of_tsum_Ici_le`, then `f` consists of the ranks of an
`r`-disk, `r ≤ n`, and `n − r` is even if `p` is odd. -/
theorem exists_disk_ranks {p : ℕ} (hp : p.Prime) {n : ℕ} {f : ℕ → ℕ∞}
    (h : ∃ a : ℕ → ℕ, (∀ j, f j = a j) ∧ (∀ j, n < j → a j = 0) ∧
      ∑ j ∈ Finset.range (n + 1), a j ≤ ∑ j ∈ Finset.range (n + 1), (if j = n then 1 else 0) ∧
      ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * a j ≡ ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j *
        ((if j = n then 1 else 0 : ℕ) : ℤ) [ZMOD p]) :
    ∃ r ≤ n, (∀ j, f j = ((if j = r then 1 else 0 : ℕ) : ℕ∞)) ∧ (p ≠ 2 → Even (n - r)) := by
  obtain ⟨a, ha, hvan, hsum, hχ⟩ := h
  obtain ⟨r, hrn, har, hpar⟩ := disk_ranks hp a hvan (by simpa using hsum) (by simpa using hχ)
  exact ⟨r, hrn, fun i => by rw [ha, har i], hpar⟩

end Combinatorics

section Ranks

variable {k : Type*} [Field k] {V W : ℕ → Type u} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]

/-- **Floyd's inequality and Euler characteristics** (Bredon, proofs of Theorems III.5.1 and
III.5.2, p. 129): if `rk W j = c j` is finite, `c j = 0` for `j > n`,
`∑_{j ≥ m} rk V j ≤ ∑_{j ≥ m} rk W j` for every `m`, and `χ(V) ≡ χ(W) (mod q)` when `W` has finite
total rank, then the ranks `a j` of `V` are finite, vanish for `j > n`, and satisfy
`∑_{j ≤ n} a j ≤ ∑_{j ≤ n} c j` and `∑ (−1)^j a j ≡ ∑ (−1)^j c j (mod q)`. -/
theorem exists_ranks_of_tsum_Ici_le {q : ℤ} {n : ℕ} (c : ℕ → ℕ)
    (hc : ∀ j, rankENat k (W j) = c j) (hcn : ∀ j, n < j → c j = 0)
    (hfl : ∀ m : ℕ, ∑' j : Set.Ici m, rankENat k (V j) ≤ ∑' j : Set.Ici m, rankENat k (W j))
    (hχ : ∑' j, rankENat k (W j) < ⊤ → gradedEulerChar k V ≡ gradedEulerChar k W [ZMOD q]) :
    ∃ a : ℕ → ℕ, (∀ j, rankENat k (V j) = a j) ∧ (∀ j, n < j → a j = 0) ∧
      ∑ j ∈ Finset.range (n + 1), a j ≤ ∑ j ∈ Finset.range (n + 1), c j ∧
      ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * a j ≡
        ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * c j [ZMOD q] := by
  have hW0 : ∀ j, n + 1 ≤ j → rankENat k (W j) = 0 := fun j hj => by
    rw [hc, hcn j (by omega)]; rfl
  have hsum : ∀ m, ∑' j : Set.Ici m, rankENat k (V j) ≤
      ((∑ j ∈ Finset.Ico m (n + 1), c j : ℕ) : ℕ∞) := fun m => by
    refine (hfl m).trans_eq ?_
    rw [tsum_Ici_eq_sum_Ico (f := fun j => rankENat k (W j)) m (n + 1) hW0]
    push_cast
    exact Finset.sum_congr rfl fun j _ => hc j
  have hle : ∀ j, rankENat k (V j) ≤ ((∑ j ∈ Finset.Ico j (n + 1), c j : ℕ) : ℕ∞) := fun j =>
    (le_tsum (fun i : Set.Ici j => rankENat k (V i)) ⟨j, Set.self_mem_Ici⟩).trans (hsum j)
  have hV0 : ∀ j, n + 1 ≤ j → rankENat k (V j) = 0 := fun j hj => by
    simpa [Finset.Ico_eq_empty (show ¬ j < n + 1 by omega)] using hle j
  have : ∀ j, FiniteDimensional k (V j) := fun j =>
    finiteDimensional_of_rankENat_lt_top ((hle j).trans_lt (ENat.natCast_lt_top _))
  have : ∀ j, FiniteDimensional k (W j) := fun j =>
    finiteDimensional_of_rankENat_lt_top (by rw [hc]; exact ENat.natCast_lt_top _)
  have hcf : ∀ j, Module.finrank k (W j) = c j := fun j => by
    exact_mod_cast rankENat_eq_finrank.symm.trans (hc j)
  refine ⟨fun j => Module.finrank k (V j), fun j => rankENat_eq_finrank, fun j hj => ?_, ?_, ?_⟩
  · exact_mod_cast rankENat_eq_finrank.symm.trans (hV0 j hj)
  · have h := hsum 0
    rw [tsum_Ici_eq_sum_Ico (f := fun j => rankENat k (V j)) 0 (n + 1) hV0,
      ← Finset.range_eq_Ico] at h
    simp only [rankENat_eq_finrank] at h
    exact_mod_cast h
  · have h := hχ (by
      rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj => hW0 j (by simpa using hj)]
      exact ENat.sum_lt_top.mpr fun j _ => by rw [hc]; exact ENat.natCast_lt_top _)
    rw [gradedEulerChar_eq_sum (n + 1) fun j hj =>
        rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp (hV0 j hj)),
      gradedEulerChar_eq_sum (n + 1) fun j hj =>
        rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp (hW0 j hj))] at h
    simpa only [hcf] using h

end Ranks

section Definitions

variable (p : ℕ)

/-- `K` is a **mod `p` homology `n`-sphere** (Bredon, p. 129): `H(K; 𝔽_p) ≅ H(Sⁿ; 𝔽_p)`, i.e.
`H_i(K; 𝔽_p)` has rank `1` for `i = 0` and `i = n` (rank `2` in degree `0` if `n = 0`) and
vanishes otherwise. -/
def IsModHomologySphere {κ : Type u} [LinearOrder κ] (K : AbstractSimplicialComplex κ) (n : ℕ) :
    Prop :=
  ∀ i, rankENat (ZMod p) ((relChainComplex K ⊥ (ZMod p)).homology i) =
    (((if i = 0 then 1 else 0) + (if i = n then 1 else 0) : ℕ) : ℕ∞)

/-- `(K, L)` is a **mod `p` homology `n`-disk** (Bredon, p. 129): `H_i(K, L; 𝔽_p) = 0` for
`i ≠ n` and `H_n(K, L; 𝔽_p) ≅ 𝔽_p`. -/
def IsModHomologyDisk {κ : Type u} [LinearOrder κ] (K : AbstractSimplicialComplex κ)
    (L : PreAbstractSimplicialComplex κ) (n : ℕ) : Prop :=
  ∀ i, rankENat (ZMod p) ((relChainComplex K L (ZMod p)).homology i) =
    ((if i = n then 1 else 0 : ℕ) : ℕ∞)

end Definitions

section PrimeOrder

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [K.IsSimplicialAction G] [IsInvariant L G] {p : ℕ} [Fact p.Prime] {g : G}

omit [LinearOrder ι] [K.IsSimplicialAction G] in
/-- `∅^G = ∅`. -/
theorem preFixedComplex_bot :
    preFixedComplex G (⊥ : PreAbstractSimplicialComplex ι) = ⊥ :=
  SetLike.ext fun s =>
    ⟨fun h => ((PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ s).mp h).elim,
      fun h => h.elim⟩

omit [K.IsSimplicialAction G] in
/-- `H(K^G, ∅^G) = H(K^G)`. -/
theorem fixedHomology_bot (n : ℕ) :
    fixedHomology K ⊥ p G n = (relChainComplex (fixedComplex G K) ⊥ (ZMod p)).homology n := by
  simp only [fixedHomology, preFixedComplex_bot]

omit [K.IsSimplicialAction G] in
/-- `χ(K^G, ∅^G) = χ(K^G)`. -/
theorem homologyEulerChar_fixed_bot :
    homologyEulerChar (relChainComplex (fixedComplex G K) (preFixedComplex G ⊥) (ZMod p)) =
      homologyEulerChar (relChainComplex (fixedComplex G K) ⊥ (ZMod p)) := by
  simp only [preFixedComplex_bot]

/-- **The ranks of the fixed complex, prime order** (Bredon, proofs of Theorems III.5.1 and III.5.2,
pp. 129–130): `Smith.exists_ranks_of_tsum_Ici_le` for the homology of `(K^G, L^G)` and `(K, L)`,
by Theorems III.4.1 and III.4.3. -/
theorem exists_fixed_homology_ranks (hS : SmithHypotheses K p g) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    {n : ℕ} (c : ℕ → ℕ) (hc : ∀ j, rankENat (ZMod p) (relHomology K L p j) = c j)
    (hcn : ∀ j, n < j → c j = 0) :
    ∃ a : ℕ → ℕ, (∀ j, rankENat (ZMod p) (fixedHomology K L p G j) = a j) ∧
      (∀ j, n < j → a j = 0) ∧
      ∑ j ∈ Finset.range (n + 1), a j ≤ ∑ j ∈ Finset.range (n + 1), c j ∧
      ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * a j ≡
        ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * c j [ZMOD p] :=
  exists_ranks_of_tsum_Ici_le c hc hcn
    (fun m => le_add_self.trans (floyd_rank_inequality hS hK le_rfl
      (Nat.le_sub_one_of_lt (Fact.out : p.Prime).one_lt) m))
    (homologyEulerChar_fixed_modEq hS hK)

/-- **Theorem III.5.1 for a group of prime order** (Bredon, p. 129). -/
theorem prime_fixed_isModHomologySphere (hS : SmithHypotheses K p g)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ} (hsph : IsModHomologySphere p K n) :
    (IsEmpty (MulAction.fixedPoints G ι) ∧ (p ≠ 2 → Odd n)) ∨
      ∃ r ≤ n, IsModHomologySphere p (fixedComplex G K) r ∧ (p ≠ 2 → Even (n - r)) := by
  obtain ⟨a, ha, h⟩ := exists_fixed_homology_ranks (n := n) (L := ⊥) hS hK _ hsph
    fun j hj => by simp [show j ≠ 0 by omega, show j ≠ n by omega]
  refine sphere_ranks_or (Fact.out : p.Prime) (fun he j => ?_) (fun he => ?_)
    ⟨a, fun j => by rw [← ha, fixedHomology_bot], h⟩
  · have := subsingleton_homology_of_isEmpty (fixedComplex G K) (k := ZMod p) ⊥ j
    exact rankENat_eq_zero
  · obtain ⟨v⟩ := not_isEmpty_iff.mp he
    exact one_le_rankENat_homology_zero (fixedComplex G K) v

/-- **Theorem III.5.2 for a group of prime order** (Bredon, p. 130). -/
theorem prime_fixed_isModHomologyDisk (hS : SmithHypotheses K p g)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ} (hdisk : IsModHomologyDisk p K L n) :
    ∃ r ≤ n, IsModHomologyDisk p (fixedComplex G K) (preFixedComplex G L) r ∧
      (p ≠ 2 → Even (n - r)) :=
  exists_disk_ranks (Fact.out : p.Prime) (exists_fixed_homology_ranks hS hK _ hdisk
    fun j hj => by simp [show j ≠ n by omega])

end PrimeOrder

section PGroup

/-- Homology spheres are invariant under isomorphisms of chain complexes. -/
theorem IsModHomologySphere.of_iso {p : ℕ} [Fact p.Prime] {κ₁ κ₂ : Type u} [LinearOrder κ₁]
    [LinearOrder κ₂]
    {K₁ : AbstractSimplicialComplex κ₁} {K₂ : AbstractSimplicialComplex κ₂}
    (e : relChainComplex K₁ ⊥ (ZMod p) ≅ relChainComplex K₂ ⊥ (ZMod p)) {n : ℕ}
    (h : IsModHomologySphere p K₁ n) : IsModHomologySphere p K₂ n := fun i => by
  rw [← h i]
  exact (rankENat_congr ((homologyFunctor _ _ i).mapIso e).toLinearEquiv).symm

/-- Homology disks are invariant under isomorphisms of chain complexes. -/
theorem IsModHomologyDisk.of_iso {p : ℕ} [Fact p.Prime] {κ₁ κ₂ : Type u} [LinearOrder κ₁]
    [LinearOrder κ₂]
    {K₁ : AbstractSimplicialComplex κ₁} {L₁ : PreAbstractSimplicialComplex κ₁}
    {K₂ : AbstractSimplicialComplex κ₂} {L₂ : PreAbstractSimplicialComplex κ₂}
    (e : relChainComplex K₁ L₁ (ZMod p) ≅ relChainComplex K₂ L₂ (ZMod p)) {n : ℕ}
    (h : IsModHomologyDisk p K₁ L₁ n) : IsModHomologyDisk p K₂ L₂ n := fun i => by
  rw [← h i]
  exact (rankENat_congr ((homologyFunctor _ _ i).mapIso e).toLinearEquiv).symm

variable {ι : Type u} [LinearOrder ι] {G : Type*} [Group G] [MulAction G ι]

/-- For the trivial group, `K^G = K`. -/
def relChainComplexFixedTrivialIso [Subsingleton G] (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type) [Ring R] :
    relChainComplex (fixedComplex G K) (preFixedComplex G L) R ≅ relChainComplex K L R :=
  relChainComplexIsoOfEquiv R _ _ _ _
    { toFun := Subtype.val
      invFun := fun v => ⟨v, fun g => by rw [Subsingleton.elim g 1, one_smul]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun s => by rw [mem_fixedComplex_iff]; rfl)
    (fun s => by rw [preFixedComplex, PreAbstractSimplicialComplex.mem_restrict_iff_map]; rfl)

/-- `(K^{G'})^{G/G'} ≅ K^G` for the absolute chains. -/
def relChainComplexFixedQuotientBotIso (H : Subgroup G) [H.Normal]
    (K : AbstractSimplicialComplex ι) (R : Type) [Ring R] :
    relChainComplex (fixedComplex (G ⧸ H) (fixedComplex H K)) ⊥ R ≅
      relChainComplex (fixedComplex G K) ⊥ R :=
  relChainComplexIsoOfEquiv R _ _ _ _ (fixedPointsQuotientEquiv H)
    (mem_fixedComplex_fixedComplex_iff H) (fun _ => Iff.rfl)

omit [LinearOrder ι] in
/-- **A nontrivial `p`-group has a normal subgroup of order `p`** (in its center). -/
theorem exists_normal_subgroup_card_eq_prime {p : ℕ} [Fact p.Prime] [Finite G] [Nontrivial G]
    (hG : IsPGroup p G) : ∃ H : Subgroup G, H.Normal ∧ Nat.card H = p := by
  have := hG.center_nontrivial
  have hZ : IsPGroup p (Subgroup.center G) := hG.to_subgroup _
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).mp hZ
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hk
    exact (Finite.one_lt_card_iff_nontrivial.mpr this).ne' hk
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) p
    (by rw [hk]; exact dvd_pow_self p hk0)
  refine ⟨Subgroup.zpowers (z : G), ⟨fun n hn g => ?_⟩, ?_⟩
  · have hnc : n ∈ Subgroup.center G := Subgroup.zpowers_le.mpr z.2 hn
    rw [Subgroup.mem_center_iff.mp hnc g, mul_inv_cancel_right]
    exact hn
  · rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz]

omit [LinearOrder ι] in
/-- Points fixed by `G` are fixed by a subgroup. -/
theorem isEmpty_fixedPoints_of_subgroup (H : Subgroup G)
    (h : IsEmpty (MulAction.fixedPoints H ι)) : IsEmpty (MulAction.fixedPoints G ι) :=
  ⟨fun v => h.elim ⟨v.1, fun k => v.2 k⟩⟩

/-- **Theorem III.5.1** (Bredon, p. 129): if a `p`-group `G` acts regularly on a
finite-dimensional complex `K` (with a vertex order on which `G` is increasing on faces) and `K`
is a mod `p` homology `n`-sphere, then either `K^G` is empty (the sphere of dimension `−1`) and
`n` is odd if `p` is odd, or `K^G` is a mod `p` homology `r`-sphere for some `r ≤ n` with `n − r`
even if `p` is odd. -/
theorem fixed_isModHomologySphere {p : ℕ} [Fact p.Prime] (m : ℕ) :
    ∀ {G : Type*} [Group G] [Finite G], Nat.card G = m → IsPGroup p G →
    ∀ {ι : Type u} [LinearOrder ι] [MulAction G ι] (K : AbstractSimplicialComplex ι)
      [IsRegularAction K G], SmulStrictMonoOnFaces K G → (∃ N, ∀ s ∈ K, s.card ≤ N) →
      ∀ {n : ℕ}, IsModHomologySphere p K n →
        (IsEmpty (MulAction.fixedPoints G ι) ∧ (p ≠ 2 → Odd n)) ∨
          ∃ r ≤ n, IsModHomologySphere p (fixedComplex G K) r ∧ (p ≠ 2 → Even (n - r)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G _ _ hm hG ι _ _ K _ hmono hK n hsph
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · refine Or.inr ⟨n, le_rfl, ?_, fun _ => by simp⟩
    refine IsModHomologySphere.of_iso ?_ hsph
    have e := relChainComplexFixedTrivialIso (G := G) K ⊥ (ZMod p)
    rw [preFixedComplex_bot] at e
    exact e.symm
  · obtain ⟨H, hHn, hHp⟩ := exists_normal_subgroup_card_eq_prime hG
    have : Fact (Nat.card H).Prime := hHp ▸ inferInstance
    obtain ⟨h₀, hh₀⟩ := (isCyclic_of_prime_card (p := Nat.card H) rfl).exists_generator
    have hS : SmithHypotheses K p h₀ :=
      ⟨hHp, hh₀, IsRegularAction.conditionA', hmono.subgroup H⟩
    rcases prime_fixed_isModHomologySphere hS hK hsph with ⟨he, hpar⟩ | ⟨r₁, hr₁, hsph₁, hpar₁⟩
    · exact Or.inl ⟨isEmpty_fixedPoints_of_subgroup H he, hpar⟩
    · have hcard : Nat.card (G ⧸ H) < m := by
        have h := Subgroup.card_eq_card_quotient_mul_card_subgroup H
        rw [hHp, ← hm] at *
        have hpos : 0 < Nat.card (G ⧸ H) := Nat.card_pos
        have := (Fact.out : p.Prime).one_lt
        nlinarith
      obtain ⟨N, hN⟩ := hK
      rcases ih _ hcard rfl (hG.to_quotient H) (fixedComplex H K)
          (hmono.fixedComplex H) ⟨N, card_le_of_mem_fixedComplex hN⟩ hsph₁ with
        ⟨he, hpar⟩ | ⟨r₂, hr₂, hsph₂, hpar₂⟩
      · refine Or.inl ⟨(fixedPointsQuotientEquiv H).symm.isEmpty, fun hp2 => ?_⟩
        have h1 := hpar₁ hp2
        have h2 := hpar hp2
        have : n = (n - r₁) + r₁ := by omega
        rw [this]
        exact h1.add_odd h2
      · refine Or.inr ⟨r₂, hr₂.trans hr₁,
          IsModHomologySphere.of_iso (relChainComplexFixedQuotientBotIso H K (ZMod p)) hsph₂,
          fun hp2 => ?_⟩
        have : n - r₂ = (n - r₁) + (r₁ - r₂) := by omega
        rw [this]
        exact (hpar₁ hp2).add (hpar₂ hp2)

/-- **Theorem III.5.2** (Bredon, p. 130): if a `p`-group `G` acts regularly on a
finite-dimensional complex `K`, `L` is an invariant subcomplex and `(K, L)` is a mod `p` homology
`n`-disk, then `(K^G, L^G)` is a mod `p` homology `r`-disk for some `0 ≤ r ≤ n`, with `n − r` even
if `p` is odd. -/
theorem fixed_isModHomologyDisk {p : ℕ} [Fact p.Prime] (m : ℕ) :
    ∀ {G : Type*} [Group G] [Finite G], Nat.card G = m → IsPGroup p G →
    ∀ {ι : Type u} [LinearOrder ι] [MulAction G ι] (K : AbstractSimplicialComplex ι)
      [IsRegularAction K G] (L : PreAbstractSimplicialComplex ι) [IsInvariant L G],
      SmulStrictMonoOnFaces K G → (∃ N, ∀ s ∈ K, s.card ≤ N) →
      ∀ {n : ℕ}, IsModHomologyDisk p K L n →
        ∃ r ≤ n, IsModHomologyDisk p (fixedComplex G K) (preFixedComplex G L) r ∧
          (p ≠ 2 → Even (n - r)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G _ _ hm hG ι _ _ K _ L _ hmono hK n hdisk
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · exact ⟨n, le_rfl, IsModHomologyDisk.of_iso
      (relChainComplexFixedTrivialIso (G := G) K L (ZMod p)).symm hdisk, fun _ => by simp⟩
  · obtain ⟨H, hHn, hHp⟩ := exists_normal_subgroup_card_eq_prime hG
    have : Fact (Nat.card H).Prime := hHp ▸ inferInstance
    obtain ⟨h₀, hh₀⟩ := (isCyclic_of_prime_card (p := Nat.card H) rfl).exists_generator
    have hS : SmithHypotheses K p h₀ :=
      ⟨hHp, hh₀, IsRegularAction.conditionA', hmono.subgroup H⟩
    obtain ⟨r₁, hr₁, hdisk₁, hpar₁⟩ := prime_fixed_isModHomologyDisk (L := L) hS hK hdisk
    have hcard : Nat.card (G ⧸ H) < m := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup H
      rw [hHp, ← hm] at *
      have hpos : 0 < Nat.card (G ⧸ H) := Nat.card_pos
      have := (Fact.out : p.Prime).one_lt
      nlinarith
    obtain ⟨N, hN⟩ := hK
    obtain ⟨r₂, hr₂, hdisk₂, hpar₂⟩ := ih _ hcard rfl (hG.to_quotient H) (fixedComplex H K)
      (preFixedComplex H L) (hmono.fixedComplex H) ⟨N, card_le_of_mem_fixedComplex hN⟩ hdisk₁
    refine ⟨r₂, hr₂.trans hr₁,
      IsModHomologyDisk.of_iso (relChainComplexFixedQuotientIso H (ZMod p) L) hdisk₂,
      fun hp2 => ?_⟩
    have : n - r₂ = (n - r₁) + (r₁ - r₂) := by omega
    rw [this]
    exact (hpar₁ hp2).add (hpar₂ hp2)

end PGroup

end TopComb.Smith
