module

public import TopComb.Smith.Floyd
public import TopComb.Smith.FixedQuotient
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

end Combinatorics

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

/-- The ranks and Euler characteristics of a pair with finite total rank, as finite sums. -/
theorem homology_data {κ : Type u} [LinearOrder κ] (K' : AbstractSimplicialComplex κ)
    (L' : PreAbstractSimplicialComplex κ) (N : ℕ) (hN : ∀ s ∈ K', s.card ≤ N)
    (hfd : ∀ j, FiniteDimensional (ZMod p) ((relChainComplex K' L' (ZMod p)).homology j)) :
    (∀ m, ∑' j : Set.Ici m, rankENat (ZMod p) ((relChainComplex K' L' (ZMod p)).homology j) =
      ((∑ j ∈ Finset.Ico m N,
        Module.finrank (ZMod p) ((relChainComplex K' L' (ZMod p)).homology j) : ℕ) : ℕ∞)) ∧
    homologyEulerChar (relChainComplex K' L' (ZMod p)) = ∑ j ∈ Finset.range N,
      (-1 : ℤ) ^ j * Module.finrank (ZMod p) ((relChainComplex K' L' (ZMod p)).homology j) := by
  have hv : ∀ j, N ≤ j → Subsingleton ((relChainComplex K' L' (ZMod p)).homology j) :=
    fun j hj => subsingleton_relHomology (L := L') (ZMod p) hN hj
  refine ⟨fun m => ?_, homologyEulerChar_eq_sum _ N hv⟩
  rw [tsum_Ici_eq_sum_Ico (f := fun j => rankENat (ZMod p)
      ((relChainComplex K' L' (ZMod p)).homology j)) m N fun j hj => by
    have := hv j hj; exact rankENat_eq_zero]
  push_cast
  exact Finset.sum_congr rfl fun j _ => rankENat_eq_finrank

/-- **Theorem III.5.1 for a group of prime order** (Bredon, p. 129). -/
theorem prime_fixed_isModHomologySphere (hS : SmithHypotheses K p g)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ} (hsph : IsModHomologySphere p K n) :
    (IsEmpty (MulAction.fixedPoints G ι) ∧ (p ≠ 2 → Odd n)) ∨
      ∃ r ≤ n, IsModHomologySphere p (fixedComplex G K) r ∧ (p ≠ 2 → Even (n - r)) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨N₀, hN₀⟩ := hK
  set N := max N₀ (n + 1) with hNdef
  have hN : ∀ s ∈ K, s.card ≤ N := fun s hs => (hN₀ s hs).trans (le_max_left _ _)
  have hNF := card_le_of_mem_fixedComplex (G := G) hN
  -- the homology of `K`
  have hfdK : ∀ j, FiniteDimensional (ZMod p) ((relChainComplex K ⊥ (ZMod p)).homology j) :=
    fun j => finiteDimensional_of_rankENat_lt_top (by rw [hsph j]; exact ENat.natCast_lt_top _)
  have hfrK : ∀ j, Module.finrank (ZMod p) ((relChainComplex K ⊥ (ZMod p)).homology j) =
      (if j = 0 then 1 else 0) + (if j = n then 1 else 0) := fun j => by
    have := hsph j; rw [rankENat_eq_finrank] at this; exact_mod_cast this
  obtain ⟨hsumK, hχK⟩ := homology_data K ⊥ N hN hfdK
  have hfin : ∑' j, rankENat (ZMod p) (relHomology K ⊥ p j) < ⊤ := by
    rw [tsum_eq_sum (s := Finset.range N) fun j hj => by
      have := subsingleton_relHomology (L := ⊥) (ZMod p) hN
        (by simpa using hj : N ≤ j)
      exact rankENat_eq_zero]
    exact ENat.sum_lt_top.mpr fun j _ => by rw [hsph j]; exact ENat.natCast_lt_top _
  have hχKv : homologyEulerChar (relChainComplex K ⊥ (ZMod p)) = 1 + (-1) ^ n := by
    rw [hχK]
    simp_rw [hfrK]
    push_cast
    simp_rw [mul_add, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq', hNdef]
  -- the homology of `K^G`
  obtain ⟨hfdF', -⟩ := homologyEulerChar_eq_mul_add (L := ⊥) hS ⟨N, hN⟩ hfin
  have hχ := homologyEulerChar_fixed_modEq (L := ⊥) hS ⟨N, hN⟩ hfin
  have hfdF : ∀ j, FiniteDimensional (ZMod p)
      ((relChainComplex (fixedComplex G K) ⊥ (ZMod p)).homology j) :=
    fun j => by have := hfdF' j; rwa [fixedHomology_bot] at this
  rw [homologyEulerChar_fixed_bot, hχKv] at hχ
  obtain ⟨hsumF, hχF⟩ := homology_data (fixedComplex G K) ⊥ N hNF hfdF
  let a : ℕ → ℕ := fun j =>
    Module.finrank (ZMod p) ((relChainComplex (fixedComplex G K) ⊥ (ZMod p)).homology j)
  have h41 : ∀ m, ∑ j ∈ Finset.Ico m N, a j ≤
      ∑ j ∈ Finset.Ico m N, ((if j = 0 then 1 else 0) + (if j = n then 1 else 0)) := fun m => by
    have h := le_trans le_add_self (floyd_rank_inequality (L := ⊥) hS ⟨N, hN⟩ le_rfl
      (Nat.le_sub_one_of_lt hp.one_lt) m)
    rw [show (∑' j : Set.Ici m, rankENat (ZMod p) (fixedHomology K ⊥ p G j)) =
      ∑' j : Set.Ici m, rankENat (ZMod p)
        ((relChainComplex (fixedComplex G K) ⊥ (ZMod p)).homology j) from
      tsum_congr fun j => by rw [fixedHomology_bot]] at h
    rw [hsumF m, hsumK m] at h
    simp_rw [hfrK] at h
    exact_mod_cast h
  have hvan : ∀ j, n < j → a j = 0 := fun j hj => by
    by_cases hjN : j < N
    · have h := h41 (n + 1)
      have hz : ∑ j ∈ Finset.Ico (n + 1) N,
          ((if j = 0 then 1 else 0) + (if j = n then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_Ico] at hi; simp [show i ≠ 0 by omega, show i ≠ n by omega]
      rw [hz] at h
      exact Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp h) j (Finset.mem_Ico.mpr ⟨hj, hjN⟩)
    · have := subsingleton_relHomology (K := fixedComplex G K) (L := ⊥) (ZMod p) hNF
        (not_lt.mp hjN)
      exact Module.finrank_zero_of_subsingleton
  have hsplit : ∀ f : ℕ → ℤ, (∀ j, n < j → f j = 0) →
      ∑ j ∈ Finset.range N, f j = ∑ j ∈ Finset.range (n + 1), f j := fun f hf =>
    (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj =>
      hf j (by simp at hj; omega)).symm
  have hsum : ∑ j ∈ Finset.range (n + 1), a j ≤ 2 := by
    have h := h41 0
    rw [← Finset.range_eq_Ico] at h
    have h' : ∑ j ∈ Finset.range N, ((if j = 0 then 1 else 0) + (if j = n then 1 else 0)) = 2 := by
      rw [Finset.sum_add_distrib]; simp [Finset.sum_ite_eq', hNdef]
    rw [h'] at h
    refine le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_right _ _))) h
  have hχF' : ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * a j ≡ 1 + (-1) ^ n [ZMOD p] := by
    rw [← hsplit (fun j => (-1 : ℤ) ^ j * a j) fun j hj => by simp [hvan j hj]]
    rw [hχF] at hχ
    exact hχ
  by_cases he : IsEmpty (MulAction.fixedPoints G ι)
  · refine Or.inl ⟨he, fun hp2 => ?_⟩
    have hz : ∀ j, a j = 0 := fun j => by
      have := subsingleton_homology_of_isEmpty (fixedComplex G K) (k := ZMod p) ⊥ j
      exact Module.finrank_zero_of_subsingleton
    simp only [hz, Nat.cast_zero, mul_zero, Finset.sum_const_zero] at hχF'
    rcases Nat.even_or_odd n with hn | hn
    · exfalso
      rw [hn.neg_one_pow] at hχF'
      have := hχF'.dvd
      have h2 : (p : ℤ) ∣ 2 := by simpa using this
      have := Nat.le_of_dvd two_pos (Int.natCast_dvd_natCast.mp h2)
      have := hp.two_le; omega
    · exact hn
  · obtain ⟨v⟩ := not_isEmpty_iff.mp he
    have h0 : 1 ≤ a 0 := by
      have := one_le_rankENat_homology_zero (fixedComplex G K) (k := ZMod p) v
      rw [rankENat_eq_finrank] at this
      exact_mod_cast this
    obtain ⟨r, hrn, har, hpar⟩ := sphere_ranks hp a hvan hsum h0 hχF'
    refine Or.inr ⟨r, hrn, fun i => ?_, hpar⟩
    rw [rankENat_eq_finrank]
    exact_mod_cast har i

/-- **Theorem III.5.2 for a group of prime order** (Bredon, p. 130). -/
theorem prime_fixed_isModHomologyDisk (hS : SmithHypotheses K p g)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ} (hdisk : IsModHomologyDisk p K L n) :
    ∃ r ≤ n, IsModHomologyDisk p (fixedComplex G K) (preFixedComplex G L) r ∧
      (p ≠ 2 → Even (n - r)) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨N₀, hN₀⟩ := hK
  set N := max N₀ (n + 1) with hNdef
  have hN : ∀ s ∈ K, s.card ≤ N := fun s hs => (hN₀ s hs).trans (le_max_left _ _)
  have hNF := card_le_of_mem_fixedComplex (G := G) hN
  have hfdK : ∀ j, FiniteDimensional (ZMod p) ((relChainComplex K L (ZMod p)).homology j) :=
    fun j => finiteDimensional_of_rankENat_lt_top (by rw [hdisk j]; exact ENat.natCast_lt_top _)
  have hfrK : ∀ j, Module.finrank (ZMod p) ((relChainComplex K L (ZMod p)).homology j) =
      if j = n then 1 else 0 := fun j => by
    have := hdisk j; rw [rankENat_eq_finrank] at this; exact_mod_cast this
  obtain ⟨hsumK, hχK⟩ := homology_data K L N hN hfdK
  have hfin : ∑' j, rankENat (ZMod p) (relHomology K L p j) < ⊤ := by
    rw [tsum_eq_sum (s := Finset.range N) fun j hj => by
      have := subsingleton_relHomology (L := L) (ZMod p) hN
        (by simpa using hj : N ≤ j)
      exact rankENat_eq_zero]
    exact ENat.sum_lt_top.mpr fun j _ => by rw [hdisk j]; exact ENat.natCast_lt_top _
  have hχKv : homologyEulerChar (relChainComplex K L (ZMod p)) = (-1) ^ n := by
    rw [hχK]
    simp_rw [hfrK]
    push_cast
    simp [Finset.sum_ite_eq', hNdef]
  obtain ⟨hfdF, -⟩ := homologyEulerChar_eq_mul_add hS ⟨N, hN⟩ hfin
  have hχ := homologyEulerChar_fixed_modEq hS ⟨N, hN⟩ hfin
  rw [hχKv] at hχ
  obtain ⟨hsumF, hχF⟩ := homology_data (fixedComplex G K) (preFixedComplex G L) N hNF hfdF
  let a : ℕ → ℕ := fun j => Module.finrank (ZMod p) (fixedHomology K L p G j)
  have h41 : ∀ m, ∑ j ∈ Finset.Ico m N, a j ≤
      ∑ j ∈ Finset.Ico m N, (if j = n then 1 else 0) := fun m => by
    have h := le_trans le_add_self (floyd_rank_inequality (L := L) hS ⟨N, hN⟩ le_rfl
      (Nat.le_sub_one_of_lt hp.one_lt) m)
    rw [hsumF m, hsumK m] at h
    simp_rw [hfrK] at h
    exact_mod_cast h
  have hvan : ∀ j, n < j → a j = 0 := fun j hj => by
    by_cases hjN : j < N
    · have h := h41 (n + 1)
      have hz : ∑ j ∈ Finset.Ico (n + 1) N, (if j = n then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_Ico] at hi; simp [show i ≠ n by omega]
      rw [hz] at h
      exact Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp h) j (Finset.mem_Ico.mpr ⟨hj, hjN⟩)
    · have := subsingleton_relHomology (K := fixedComplex G K) (L := preFixedComplex G L)
        (ZMod p) hNF (not_lt.mp hjN)
      exact Module.finrank_zero_of_subsingleton
  have hsplit : ∀ f : ℕ → ℤ, (∀ j, n < j → f j = 0) →
      ∑ j ∈ Finset.range N, f j = ∑ j ∈ Finset.range (n + 1), f j := fun f hf =>
    (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj =>
      hf j (by simp at hj; omega)).symm
  have hsum : ∑ j ∈ Finset.range (n + 1), a j ≤ 1 := by
    have h := h41 0
    rw [← Finset.range_eq_Ico] at h
    have h' : ∑ j ∈ Finset.range N, (if j = n then 1 else 0) = 1 := by
      simp [Finset.sum_ite_eq', hNdef]
    rw [h'] at h
    exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_right _ _))) h
  have hχF' : ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * a j ≡ (-1) ^ n [ZMOD p] := by
    rw [← hsplit (fun j => (-1 : ℤ) ^ j * a j) fun j hj => by simp [hvan j hj]]
    rw [hχF] at hχ
    exact hχ
  obtain ⟨r, hrn, har, hpar⟩ := disk_ranks hp a hvan hsum hχF'
  refine ⟨r, hrn, fun i => ?_, hpar⟩
  rw [rankENat_eq_finrank]
  exact_mod_cast har i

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
