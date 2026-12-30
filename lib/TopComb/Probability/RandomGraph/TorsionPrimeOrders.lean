module

public import TopComb.Probability.RandomGraph.TorsionPatternLimit
public import TopComb.Probability.RandomGraph.TorsionPatternJoin
public import TopComb.Probability.RandomGraph.TorsionPrimeBlock
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Torsion of every prime order in random complexes of large dimension

Let `ℓ` be a prime number. The triangles and edges of `exists_triangles_det`, whose boundary block
has determinant `± ℓ`, are the facets and the interior ridges of a pattern of dimension two. This
block is injective over the integers and singular modulo `ℓ`. The join of the pattern with a simplex
gives a pattern in every dimension `d ≥ 2`.

* `RidgePattern.card_support_bd_le`: the boundary of the chain of the pattern with `N` facets has at
  most `N (d + 1)` ridges in its support;
* `RidgePattern.exists_prime_pattern`: the pattern of dimension `d` for the prime `ℓ`;
* `tendsto_hasOrder_prime`: if `d ≥ 6 ℓ - 1`, `n p → ∞` and `n p ≤ a log n` with
  `0 < a < 1 / (6 ℓ - 1)`, then `H_{d-1}(Y_d(n, p); ℤ)` has an element of order `ℓ` with
  probability tending to one; `exists_forall_tendsto_hasOrder_prime` is the form with an
  unspecified constant `N_ℓ`;
* `exists_forall_tendsto_hasOrder_primes`: the same for all primes in a finite set at once.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter Topology TopComb.SetChain TopComb.Expansion

namespace TopComb.LinialMeshulam

namespace RidgePattern

section Support

variable {Λ : Type} [LinearOrder Λ] {d ℓ : ℕ}

/-- The boundary of a chain on the `N` facets of a pattern has at most `N (d + 1)` ridges in its
support. -/
theorem card_support_bd_le (P : RidgePattern Λ d) {z : Finset Λ →₀ ZMod ℓ}
    (hz : P.IsModularKernel z) : #(bd (ZMod ℓ) z).support ≤ #P.facets * (d + 1) := by
  have h : (bd (ZMod ℓ) z).support ⊆ P.facets.biUnion fun T => T.image T.erase := by
    intro t ht
    have h1 := Finsupp.mem_support_iff.1 ht
    rw [bd, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] at h1
    obtain ⟨T, hT, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    rw [Finsupp.smul_apply, smul_eq_mul] at h2
    have h3 := right_ne_zero_of_mul h2
    rw [bdFace_apply] at h3
    obtain ⟨v, hv, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
    refine Finset.mem_biUnion.2 ⟨T, hz.supported T (Finsupp.mem_support_iff.1 hT),
      Finset.mem_image.2 ⟨v, hv, ?_⟩⟩
    by_contra h5
    exact h4 (ite_eq_right h5)
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le_card_mul _ _ _ fun T hT => ?_)
  exact Finset.card_image_le.trans (P.card_facets T hT).le

end Support

section Block

variable {K N : ℕ} (T S : Fin N → Finset (Fin K))

/-- The pattern with the facets `T` and the interior ridges `S`. -/
def ofBlock (hT : ∀ j, #(T j) = 3) (hS : ∀ i, #(S i) = 2) (h : ∀ j, ∃ i, S i ⊆ T j) :
    RidgePattern (Fin K) 2 where
  facets := univ.image T
  ridges := univ.image S
  card_facets := by
    intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ht
    exact hT j
  card_ridges := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hr
    exact hS i
  exists_ridge := by
    intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨i, hi⟩ := h j
    exact ⟨S i, Finset.mem_image_of_mem _ (mem_univ i), hi⟩

/-- The block of the boundary matrix. -/
def blockMatrix : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j => bdFace ℤ (T j) (S i)

/-- A nonsingular block has no zero column. -/
theorem exists_subset_of_det_ne_zero (h : (blockMatrix T S).det ≠ 0) (j : Fin N) :
    ∃ i, S i ⊆ T j := by
  by_contra! hne
  refine h (Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_)
  rw [blockMatrix, Matrix.of_apply, bdFace_apply]
  refine Finset.sum_eq_zero fun v _ => ite_eq_right fun h' => hne i ?_
  exact h' ▸ Finset.erase_subset _ _

variable {T S} (hT : ∀ j, #(T j) = 3) (hS : ∀ i, #(S i) = 2) (h : ∀ j, ∃ i, S i ⊆ T j)
  (hinj : Function.Injective T)

include hinj in
theorem ofBlock_integralKernelTrivial (hdet : (blockMatrix T S).det ≠ 0) :
    (ofBlock T S hT hS h).IntegralKernelTrivial := by
  intro x hx hr
  have hsupp (s : Finset (Fin K)) (hs : x s ≠ 0) : ∃ j, T j = s := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 (hx s hs)
    exact ⟨j, hj⟩
  have h1 : (blockMatrix T S).mulVec (fun j => x (T j)) = 0 := by
    ext i
    have h2 := hr (S i) (Finset.mem_image_of_mem _ (mem_univ i))
    rw [bd_apply_of_supported hinj x hsupp] at h2
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← h2]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h3 := Matrix.eq_zero_of_mulVec_eq_zero hdet h1
  ext s
  by_contra hs
  obtain ⟨j, rfl⟩ := hsupp s hs
  exact hs (congrFun h3 j)

include hinj in
/-- If a prime `ℓ` divides the determinant of the block, then the block has a nonzero vector in its
kernel modulo `ℓ`. -/
theorem exists_isModularKernel_ofBlock {ℓ : ℕ} [Fact ℓ.Prime]
    (hdet : (ℓ : ℤ) ∣ (blockMatrix T S).det) :
    ∃ z : Finset (Fin K) →₀ ZMod ℓ, (ofBlock T S hT hS h).IsModularKernel z := by
  classical
  have h1 : ((blockMatrix T S).map (Int.castRingHom (ZMod ℓ))).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdet
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
  let z : Finset (Fin K) →₀ ZMod ℓ :=
    Finsupp.embDomain ⟨T, hinj⟩ (Finsupp.equivFunOnFinite.symm v)
  have hzT (j : Fin N) : z (T j) = v j :=
    Finsupp.embDomain_apply_self ⟨T, hinj⟩ (Finsupp.equivFunOnFinite.symm v) j
  have hsupp (s : Finset (Fin K)) (hs : z s ≠ 0) : ∃ j, T j = s := by
    by_contra hne
    refine hs (Finsupp.embDomain_of_notMem_range _ _ _ ?_)
    rintro ⟨j, hj⟩
    exact hne ⟨j, hj⟩
  refine ⟨z, ⟨fun s hs => ?_, fun h0 => hv ?_, fun r hr => ?_⟩⟩
  · obtain ⟨j, rfl⟩ := hsupp s hs
    exact Finset.mem_image_of_mem _ (mem_univ j)
  · ext j
    rw [← hzT, h0]
    rfl
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hr
    rw [bd_apply_of_supported hinj z hsupp]
    refine Eq.trans ?_ (congrFun hv0 i)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hzT, mul_comm, ← intCast_bdFace]
    rfl

/-- **The pattern for a prime number.** For every prime `ℓ` and every dimension `d ≥ 2` there is a
pattern with `N = 6 ℓ - 1` facets and equally many interior ridges whose block of the boundary
matrix is injective over the integers and not injective modulo `ℓ`. -/
theorem exists_prime_pattern (ℓ : ℕ) [hℓ : Fact ℓ.Prime] {d : ℕ} (hd : 2 ≤ d) :
    ∃ (Λ : Type) (_ : LinearOrder Λ) (_ : Fintype Λ) (P : RidgePattern Λ d)
      (z : Finset Λ →₀ ZMod ℓ), P.IntegralKernelTrivial ∧ P.IsModularKernel z ∧
        #P.facets + 1 = 6 * ℓ ∧ #P.ridges + 1 = 6 * ℓ := by
  obtain ⟨K, N, T, S, hN, hTinj, hSinj, hT, hS, _, hdet⟩ := exists_triangles_det hℓ.out.pos
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.out.ne_zero
  have hdet0 : (blockMatrix T S).det ≠ 0 := by
    rcases hdet with h | h
    · exact h.trans_ne hℓ0
    · exact h.trans_ne (neg_ne_zero.2 hℓ0)
  have hdvd : (ℓ : ℤ) ∣ (blockMatrix T S).det := by
    rcases hdet with h | h
    · exact h.symm.dvd
    · exact (dvd_neg.2 dvd_rfl).trans h.symm.dvd
  have hsub := exists_subset_of_det_ne_zero T S hdet0
  obtain ⟨z, hz⟩ := exists_isModularKernel_ofBlock hT hS hsub hTinj hdvd
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 2 := ⟨d - 2, by omega⟩
  refine ⟨_, inferInstance, inferInstance, (ofBlock T S hT hS hsub).join c, joinChain c z,
    join_integralKernelTrivial c (ofBlock_integralKernelTrivial hT hS hsub hTinj hdet0),
    join_isModularKernel c hz, ?_, ?_⟩
  · rw [card_join_facets]
    change #(univ.image T) + 1 = _
    rw [Finset.card_image_of_injective _ hTinj, Finset.card_univ, Fintype.card_fin, hN]
  · rw [card_join_ridges]
    change #(univ.image S) + 1 = _
    rw [Finset.card_image_of_injective _ hSinj, Finset.card_univ, Fintype.card_fin, hN]

end Block

end RidgePattern

/-- **Torsion of every prime order.** Let `ℓ` be a prime number, `d ≥ 6 ℓ - 1` and
`0 < a < 1 / (6 ℓ - 1)`. If `n p → ∞` and `n p ≤ a log n` for all large `n`, then the group
`H_{d-1}(Y; ℤ)` of the random complex `Y = Y_d(n, p)` has an element of order `ℓ` with probability
tending to one. -/
theorem tendsto_hasOrder_prime {ℓ : ℕ} (hℓ : ℓ.Prime) {d : ℕ} (hd : 6 * ℓ - 1 ≤ d) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1 / (6 * ℓ - 1)) (p : ℕ → unitInterval)
    (htop : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop)
    (hlog : ∀ᶠ n : ℕ in atTop, (n : ℝ) * p n ≤ a * Real.log n) :
    Tendsto (fun n : ℕ => (linialMeshulam (Fin n) d (p n)).real (hasOrder (Fin n) d ℓ))
      atTop (𝓝 1) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have h2 := hℓ.two_le
  obtain ⟨Λ, _, _, P, z, hP, hz, hF, hR⟩ := RidgePattern.exists_prime_pattern ℓ
    (by omega : 2 ≤ d)
  refine P.tendsto_hasOrder (by omega) hP hz (δ := 1) (by omega) (fun K hK hne => ?_) ha ?_ p
    htop hlog
  · obtain ⟨T, hT⟩ := hne
    have h3 : #T ≤ #(K.biUnion id) := Finset.card_le_card (Finset.subset_biUnion_of_mem id hT)
    rw [P.card_facets T (hK hT)] at h3
    have h4 := Finset.card_le_card hK
    omega
  · have h3 : (#P.ridges : ℝ) = 6 * ℓ - 1 := by
      have : (#P.ridges : ℝ) + 1 = 6 * ℓ := by exact_mod_cast hR
      linarith
    have h4 : (0 : ℝ) < 6 * ℓ - 1 := by
      have : (2 : ℝ) ≤ ℓ := by exact_mod_cast h2
      linarith
    rw [h3, Nat.cast_one]
    exact (lt_div_iff₀ h4).1 ha'

/-- For every prime number `ℓ` there is a number `N` such that, for all `d ≥ N` and
`0 < a < 1 / N`, the following holds: if `n p → ∞` and `n p ≤ a log n` for all large `n`, then
`H_{d-1}(Y_d(n, p); ℤ)` has an element of order `ℓ` with probability tending to one. -/
theorem exists_forall_tendsto_hasOrder_prime {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ N : ℕ, 0 < N ∧ ∀ d : ℕ, N ≤ d → ∀ a : ℝ, 0 < a → a < 1 / N → ∀ p : ℕ → unitInterval,
      Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop →
      (∀ᶠ n : ℕ in atTop, (n : ℝ) * p n ≤ a * Real.log n) →
      Tendsto (fun n : ℕ => (linialMeshulam (Fin n) d (p n)).real (hasOrder (Fin n) d ℓ))
        atTop (𝓝 1) := by
  have h2 := hℓ.two_le
  refine ⟨6 * ℓ - 1, by omega, fun d hd a ha ha' p htop hlog =>
    tendsto_hasOrder_prime hℓ hd ha ?_ p htop hlog⟩
  rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at ha'

/-- The probability of the intersection of two events. -/
theorem linialMeshulam_real_add_le_inter {V : Type} [Fintype V] (d : ℕ) (p : unitInterval)
    (A B : Set (Set (Finset V))) :
    (linialMeshulam V d p).real A + (linialMeshulam V d p).real B ≤
      (linialMeshulam V d p).real (A ∩ B) + 1 := by
  classical
  rw [linialMeshulam_real_eq, linialMeshulam_real_eq, linialMeshulam_real_eq,
    bernoulliEventProb_setOf, bernoulliEventProb_setOf, bernoulliEventProb_setOf,
    ← Finset.sum_union_inter, ← RandomGraph.sum_bernoulliSubsetWeight
      (ι := SizeFaces V (d + 1)) (p : ℝ), add_comm, ← Finset.filter_and]
  refine add_le_add (le_of_eq (Finset.sum_congr (Finset.ext fun X => ?_) fun _ _ => rfl))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun X _ _ => RandomGraph.bernoulliSubsetWeight_nonneg p.2.1 p.2.2 X)
  simp only [mem_filter, mem_univ, true_and, Set.mem_inter_iff]

/-- **Several primes at once.** For every finite set `Q` of prime numbers there is a number `N` such
that, for all `d ≥ N` and `0 < a < 1 / N`, the following holds: if `n p → ∞` and `n p ≤ a log n` for
all large `n`, then, with probability tending to one, `H_{d-1}(Y_d(n, p); ℤ)` has an element of
order `ℓ` for every `ℓ ∈ Q`. -/
theorem exists_forall_tendsto_hasOrder_primes (Q : Finset ℕ) (hQ : ∀ ℓ ∈ Q, ℓ.Prime) :
    ∃ N : ℕ, 0 < N ∧ ∀ d : ℕ, N ≤ d → ∀ a : ℝ, 0 < a → a < 1 / N → ∀ p : ℕ → unitInterval,
      Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop →
      (∀ᶠ n : ℕ in atTop, (n : ℝ) * p n ≤ a * Real.log n) →
      Tendsto (fun n : ℕ => (linialMeshulam (Fin n) d (p n)).real
        {Y | ∀ ℓ ∈ Q, Y ∈ hasOrder (Fin n) d ℓ}) atTop (𝓝 1) := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, fun d _ a _ _ p _ _ => tendsto_const_nhds.congr fun n => ?_⟩
    simp
  | insert ℓ Q _ ih =>
    obtain ⟨N₁, hN₁, h₁⟩ := exists_forall_tendsto_hasOrder_prime (hQ ℓ (mem_insert_self _ _))
    obtain ⟨N₂, hN₂, h₂⟩ := ih fun q hq => hQ q (mem_insert_of_mem hq)
    refine ⟨max N₁ N₂, lt_max_of_lt_left hN₁, fun d hd a ha ha' p htop hlog => ?_⟩
    have h3 := h₁ d ((le_max_left _ _).trans hd) a ha (ha'.trans_le
      (one_div_le_one_div_of_le (by exact_mod_cast hN₁) (by exact_mod_cast le_max_left _ _)))
      p htop hlog
    have h4 := h₂ d ((le_max_right _ _).trans hd) a ha (ha'.trans_le
      (one_div_le_one_div_of_le (by exact_mod_cast hN₂) (by exact_mod_cast le_max_right _ _)))
      p htop hlog
    have h5 := (h3.add h4).sub_const 1
    rw [add_sub_cancel_right] at h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h5 tendsto_const_nhds (fun n => ?_)
      fun n => measureReal_le_one
    have h6 := linialMeshulam_real_add_le_inter d (p n) (hasOrder (Fin n) d ℓ)
      {Y | ∀ ℓ ∈ Q, Y ∈ hasOrder (Fin n) d ℓ}
    have h7 : {Y | ∀ q ∈ insert ℓ Q, Y ∈ hasOrder (Fin n) d q} =
        hasOrder (Fin n) d ℓ ∩ {Y | ∀ ℓ ∈ Q, Y ∈ hasOrder (Fin n) d ℓ} := by
      ext Y
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, forall_mem_insert]
    dsimp only
    rw [h7]
    linarith

end TopComb.LinialMeshulam
