import RandomThresholds.EntropyChain

/-! Weighted enumeration of finite separator-tree decoration codes.
Each skeleton edge (or root stem) carries an arbitrary positive-size chain.
The finite truncation is exact for total size N. The reconstruction of
embedded irreducible maps from these combinatorial codes remains external. -/
namespace RandomThresholds.Pruning

open scoped BigOperators

section Chain

variable {B C : Type*} [Fintype B] [Fintype C]

/-- A finite truncation of all chains, including the empty chain. -/
abbrev ChainCode (C : Type*) (N : ℕ) := Σ n : Fin (N+1), Fin n.val → C

def chainCodeSize (size : C → ℕ) {N : ℕ} (p : ChainCode C N) : ℕ :=
  ∑ i, size (p.2 i)

noncomputable def chainCodeWeight (w : C → ℝ) {N : ℕ} (p : ChainCode C N) : ℝ :=
  ∏ i, w (p.2 i)

theorem sum_chainCodeWeight (w : C → ℝ) (N : ℕ) :
    ∑ p : ChainCode C N, chainCodeWeight w p =
      ∑ n ∈ Finset.range (N+1), chainMass w n := by
  classical
  unfold chainCodeWeight
  rw [Fintype.sum_sigma]
  change (∑ n : Fin (N+1), chainMass w n.val) = _
  rw [Fin.sum_univ_eq_sum_range]

theorem sum_chainCodeWeight_le (w : C → ℝ) (hw : ∀ c, 0 ≤ w c)
    (hsum : ∑ c, w c ≤ 37/64) (N : ℕ) :
    ∑ p : ChainCode C N, chainCodeWeight w p ≤ 64/27 := by
  rw [sum_chainCodeWeight]
  exact chainMass_sum_le w hw hsum _

omit [Fintype C] in
theorem chainCodeWeight_eq_pow (size : C → ℕ) (z : ℝ) {N : ℕ} (p : ChainCode C N) :
    chainCodeWeight (fun c => z^(size c)) p = z^(chainCodeSize size p) := by
  unfold chainCodeWeight chainCodeSize
  rw [Finset.prod_pow_eq_pow_sum]

/-- A skeleton code records one block per skeleton vertex, one chain per
edge/root stem, plus r integer records (shape, exit slots, and marks). -/
abbrev SkeletonCode (B C : Type*) (j k r N : ℕ) :=
  (Fin j → B) × (Fin k → ChainCode C N) × (Fin r → Fin (N+1))

def skeletonCodeSize (sizeB : B → ℕ) (sizeC : C → ℕ) {j k r N : ℕ}
    (p : SkeletonCode B C j k r N) : ℕ :=
  (∑ i, sizeB (p.1 i)) + ∑ i, chainCodeSize sizeC (p.2.1 i)

noncomputable def skeletonCodeWeight (wB : B → ℝ) (wC : C → ℝ) {j k r N : ℕ}
    (p : SkeletonCode B C j k r N) : ℝ :=
  (∏ i, wB (p.1 i)) * ∏ i, chainCodeWeight wC (p.2.1 i)

omit [Fintype B] [Fintype C] in
theorem skeletonCodeWeight_eq_pow (sizeB : B → ℕ) (sizeC : C → ℕ) (z : ℝ)
    {j k r N : ℕ} (p : SkeletonCode B C j k r N) :
    skeletonCodeWeight (fun b => z^(sizeB b)) (fun c => z^(sizeC c)) p =
      z^(skeletonCodeSize sizeB sizeC p) := by
  simp only [skeletonCodeWeight,skeletonCodeSize,chainCodeWeight_eq_pow,
    Finset.prod_pow_eq_pow_sum,pow_add]

/-- Exact weighted enumeration of all decoration codes. -/
theorem skeletonCode_mass (wB : B → ℝ) (wC : C → ℝ) (j k r N : ℕ) :
    ∑ p : SkeletonCode B C j k r N, skeletonCodeWeight wB wC p =
      ((N+1:ℕ):ℝ)^r * (∑ b, wB b)^j *
        (∑ p : ChainCode C N, chainCodeWeight wC p)^k := by
  classical
  unfold skeletonCodeWeight
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul]
  have hB := Fintype.sum_pow wB j
  have hC := Fintype.sum_pow (fun p : ChainCode C N => chainCodeWeight wC p) k
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [← hC]
  rw [← Finset.sum_mul]
  rw [← hB]

/-- The bound on decoration mass is exponential only in skeleton size,
independent of the number of suppressed one-child nodes. -/
theorem skeletonCode_mass_le (wB : B → ℝ) (wC : C → ℝ)
    (hB : ∀ b, 0 ≤ wB b) (hC : ∀ c, 0 ≤ wC c)
    (hmB : ∑ b, wB b ≤ 1) (hmC : ∑ c, wC c ≤ 37/64) (j k r N : ℕ) :
    ∑ p : SkeletonCode B C j k r N, skeletonCodeWeight wB wC p ≤
      ((N+1:ℕ):ℝ)^r * (64/27)^k := by
  rw [skeletonCode_mass]
  have hB0 : 0 ≤ ∑ b, wB b := Finset.sum_nonneg fun b _ => hB b
  have hC0 : 0 ≤ ∑ p : ChainCode C N, chainCodeWeight wC p :=
    Finset.sum_nonneg fun p _ => Finset.prod_nonneg fun i _ => hC (p.2 i)
  have hb := pow_le_pow_left₀ hB0 hmB j
  have hc := pow_le_pow_left₀ hC0 (sum_chainCodeWeight_le wC hC hmC N) k
  calc
    _ ≤ ((N+1:ℕ):ℝ)^r * 1^j * (64/27)^k := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hb (by positivity)
      · exact hc
      · positivity
      · positivity
    _ = _ := by simp

/-- Exact-size decoration codes, counted without retaining total chain
length in the bound. -/
noncomputable def sizeSkeletonCodes (sizeB : B → ℕ) (sizeC : C → ℕ)
    (j k r N : ℕ) : Finset (SkeletonCode B C j k r N) := by
  classical
  exact Finset.univ.filter fun p => skeletonCodeSize sizeB sizeC p = N

theorem sizeSkeletonCodes_card_le (sizeB : B → ℕ) (sizeC : C → ℕ) (z : ℝ) (hz : 0 < z)
    (hmB : ∑ b, z^(sizeB b) ≤ 1) (hmC : ∑ c, z^(sizeC c) ≤ 37/64)
    (j k r N : ℕ) :
    ((sizeSkeletonCodes sizeB sizeC j k r N).card:ℝ) ≤
      ((N+1:ℕ):ℝ)^r * (64/27)^k / z^N := by
  classical
  apply (le_div_iff₀ (pow_pos hz N)).mpr
  calc
    _ = ∑ _p ∈ sizeSkeletonCodes sizeB sizeC j k r N, z^N := by simp
    _ = ∑ p ∈ sizeSkeletonCodes sizeB sizeC j k r N,
        skeletonCodeWeight (fun b => z^(sizeB b)) (fun c => z^(sizeC c)) p := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [skeletonCodeWeight_eq_pow]
      have h : skeletonCodeSize sizeB sizeC p = N := by
        simpa [sizeSkeletonCodes] using hp
      rw [h]
    _ ≤ ∑ p : SkeletonCode B C j k r N,
        skeletonCodeWeight (fun b => z^(sizeB b)) (fun c => z^(sizeC c)) p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro p _ _
      rw [skeletonCodeWeight_eq_pow]
      positivity
    _ ≤ _ := skeletonCode_mass_le _ _ (fun b => pow_nonneg hz.le _)
      (fun c => pow_nonneg hz.le _) hmB hmC j k r N

end Chain

#print axioms sum_chainCodeWeight_le
#print axioms skeletonCode_mass
#print axioms sizeSkeletonCodes_card_le

end RandomThresholds.Pruning
