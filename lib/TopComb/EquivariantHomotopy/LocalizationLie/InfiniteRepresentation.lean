module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.InfiniteSphere
public import TopComb.EquivariantHomotopy.LocalizationLie.DirectLimits
public import TopComb.EquivariantHomotopy.LocalizationLie.OrbitGauge

/-!
# The union of a cofinal sequence of continuous representations

Let `G` be a compact group and `V_0 ⊂ V_1 ⊂ …` a cofinal sequence of continuous representations with
union `V_∞ = ⋃ V_i` (`TopComb.CofinalSequence.Union`), see T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, p. 195. With the colimit topology of the subspaces `V_i`

* the action of `G` on `V_∞` is continuous
  (`TopComb.CofinalSequence.continuousSMul_union_of_compactSpace`);
* there is a continuous invariant norm on `V_∞`, the sum of the invariant norms
  `TopComb.ComplexRep.orbitGauge` of the summands (`TopComb.CofinalSequence.orbitNorm`).

For an arbitrary group each representation of the class `S` is contained in `V_∞` infinitely often
(`TopComb.CofinalSequence.exists_embedding_of_cancel`), since representations of finite dimension
cancel from direct sums. It follows that there are injective `G`-linear maps `T : V_∞ → V_∞` whose
image has arbitrarily many vanishing coordinates, such that no segment from `x ≠ 0` to `T x`
contains the origin (`TopComb.CofinalSequence.exists_shift_of_cancel`).
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti

universe v

namespace TopComb

namespace CofinalSequence

section Embeddings

variable {G : Type v} [Group G] {S : AddSubmonoid (ComplexRepClass G)} (c : CofinalSequence S)

/-- **Embeddings.** Each representation of the class `S` has embeddings in `V_∞` whose first
coordinates vanish. -/
theorem exists_embedding_of_cancel (U : ComplexRep G) (hU : ComplexRepClass.mk U ∈ S) (n : ℕ) :
    ∃ (f : U →ₗ[ℂ] c.Union) (m : ℕ), Function.Injective f ∧ (∀ (g : G) u, f (g • u) = g • f u) ∧
      (∀ u, ∀ k ≤ n, c.coord k (f u) = 0) ∧ ∀ u k, m < k → c.coord k (f u) = 0 := by
  obtain ⟨i, r, hr⟩ := c.exists_eq_add _ (S.add_mem hU (c.mem n))
  obtain ⟨P, hP, f, hf, hfG, hf0, hf1⟩ := c.exists_tail n (max i n) (le_max_right _ _)
  have h1 := GradedMonoidAction.add_step (v := fun i ↦ ComplexRepClass.mk (c.V i))
    (w := fun i ↦ ComplexRepClass.mk (c.W i)) c.mk_succ (le_max_left i n)
  have h2 := GradedMonoidAction.add_step (v := fun i ↦ ComplexRepClass.mk (c.V i))
    (w := fun i ↦ ComplexRepClass.mk (c.W i)) c.mk_succ (le_max_right i n)
  have h3 : ComplexRepClass.mk P = ComplexRepClass.mk U + (r + GradedMonoidAction.step
      (fun i ↦ ComplexRepClass.mk (c.W i)) i (max i n)) := by
    refine add_left_cancel (a := ComplexRepClass.mk (c.V n)) ?_
    rw [hP, h2, ← h1, hr]
    abel
  obtain ⟨R, hR⟩ : ∃ R : ComplexRep G, ComplexRepClass.mk R = r + GradedMonoidAction.step
      (fun i ↦ ComplexRepClass.mk (c.W i)) i (max i n) := Quotient.exists_rep _
  obtain ⟨e, he⟩ : ComplexRep.IsIsomorphic (U.prod R) P :=
    ComplexRepClass.mk_eq_mk_iff.1 (by
      rw [h3, ← hR]
      rfl)
  let k : U →ₗ[ℂ] U × R := LinearMap.inl ℂ U R
  refine ⟨f ∘ₗ e.toLinearMap ∘ₗ k, max i n, hf.comp (e.injective.comp LinearMap.inl_injective),
    fun g u ↦ ?_, fun u ↦ hf0 _, fun u ↦ hf1 _⟩
  have h4 : k (g • u) = g • k u := Prod.ext rfl (smul_zero g).symm
  change f (e (k (g • u))) = g • f (e (k u))
  rw [h4]
  exact (congrArg f (he g (k u))).trans (hfG g _)

/-- **The shift maps.** For each `i` there is an injective `G`-linear map `T : V_∞ → V_∞` such that
the first `i + 1` coordinates of `T x` vanish, and such that for `x ≠ 0` some non-zero coordinate of
`x` vanishes for `T x`. -/
theorem exists_shift_of_cancel (i : ℕ) : ∃ T : c.Union →ₗ[ℂ] c.Union, (∀ (g : G) x, T (g • x) =
    g • T x) ∧
    (∀ x, ∀ k ≤ i, c.coord k (T x) = 0) ∧ (∀ x, x ≠ 0 → T x ≠ 0) ∧
      ∀ x, x ≠ 0 → ∃ k, c.coord k x ≠ 0 ∧ c.coord k (T x) = 0 := by
  have h (k n : ℕ) : ∃ (f : c.block k →ₗ[ℂ] c.Union) (m : ℕ), Function.Injective f ∧
      (∀ (g : G) u, f (g • u) = g • f u) ∧ (∀ u, ∀ l ≤ n, c.coord l (f u) = 0) ∧
        ∀ u l, m < l → c.coord l (f u) = 0 := by
    obtain ⟨f, m, h1, h2, h3, h4⟩ := c.exists_embedding_of_cancel (c.V k) (c.mem k) n
    obtain ⟨b, hb, hbG⟩ := c.exists_block_embedding k
    exact ⟨f ∘ₗ b, m, h1.comp hb, fun g u ↦ by
      change f (b (g • u)) = g • f (b u)
      rw [hbG, h2], fun u ↦ h3 _, fun u ↦ h4 _⟩
  choose f m hf hfG hf0 hf1 using h
  -- the summand of index `k` is mapped to the summands with indices in `(n k, n (k + 1)]`
  let n : ℕ → ℕ := fun k ↦ k.rec i fun k n ↦ max (m k n) n + 1
  have hn : ∀ k, n (k + 1) = max (m k (n k)) (n k) + 1 := fun k ↦ rfl
  have hn1 : StrictMono n := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hn]
    exact Nat.lt_succ_of_le (le_max_right _ _)
  have hn2 : ∀ k u l, n (k + 1) ≤ l → c.coord l (f k (n k) u) = 0 := fun k u l hl ↦
    hf1 _ _ u l (lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) ((hn k).symm.trans_le hl))
  let T : c.Union →ₗ[ℂ] c.Union := DFinsupp.lsum ℕ (M := fun k ↦ c.block k) fun k ↦ f k (n k)
  have hT1 : ∀ k w, T (c.single k w) = f k (n k) w := fun k w ↦
    DFinsupp.lsum_single (M := fun k ↦ c.block k) ℕ (fun k ↦ f k (n k)) k w
  have hT : ∀ {x : c.Union} {N : ℕ}, (∀ k, N ≤ k → c.coord k x = 0) →
      T x = ∑ k ∈ Finset.range N, f k (n k) (c.coord k x) := fun {x N} hx ↦ by
    conv_lhs => rw [c.eq_sum_single hx, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hT1 k _
  have hTc : ∀ {x : c.Union} {N : ℕ}, (∀ k, N ≤ k → c.coord k x = 0) → ∀ l, c.coord l (T x) =
      ∑ k ∈ Finset.range N, c.coord l (f k (n k) (c.coord k x)) := fun hx l ↦ by
    rw [hT hx, map_sum]
  have hmin : ∀ x : c.Union, x ≠ 0 → ∃ k, c.coord k x ≠ 0 ∧ ∀ l < k, c.coord l x = 0 := by
    classical
    intro x hx
    have h1 : ∃ k, c.coord k x ≠ 0 := by
      by_contra h1
      exact hx (ext fun k ↦ (not_not.1 (not_exists.1 h1 k)).trans (map_zero _).symm)
    exact ⟨Nat.find h1, Nat.find_spec h1, fun l hl ↦ not_not.1 (Nat.find_min h1 hl)⟩
  refine ⟨T, fun g x ↦ ?_, fun x k hk ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨N, hN⟩ := c.exists_coord_eq_zero x
    rw [hT hN, hT (x := g • x) (N := N) fun k hk ↦ by rw [coord_smul, hN k hk, smul_zero],
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [coord_smul, hfG]
  · obtain ⟨N, hN⟩ := c.exists_coord_eq_zero x
    rw [hTc hN]
    exact Finset.sum_eq_zero fun l _ ↦ hf0 _ _ _ _ (hk.trans (hn1.monotone (Nat.zero_le l)))
  · obtain ⟨N, hN⟩ := c.exists_coord_eq_zero x
    obtain ⟨k, hk, hk'⟩ := hmin x hx
    obtain ⟨l, hl⟩ : ∃ l, c.coord l (f k (n k) (c.coord k x)) ≠ 0 := by
      by_contra h1
      refine hk ((injective_iff_map_eq_zero _).1 (hf k (n k)) _ (ext fun l ↦ ?_))
      exact (not_not.1 (not_exists.1 h1 l)).trans (map_zero _).symm
    have hl2 : l < n (k + 1) := not_le.1 fun h1 ↦ hl (hn2 k _ l h1)
    refine fun h0 ↦ hl ?_
    have hkN : k ∈ Finset.range N := Finset.mem_range.2 (not_le.1 fun h1 ↦ hk (hN k h1))
    have h1 := hTc hN l
    rw [h0, map_zero, Finset.sum_eq_single_of_mem k hkN] at h1
    · exact h1.symm
    · intro k' _ hne
      rcases lt_or_gt_of_ne hne with h2 | h2
      · rw [hk' k' h2, map_zero, map_zero]
      · exact hf0 _ _ _ _ (hl2.le.trans (hn1.monotone (Nat.succ_le_of_lt h2)))
  · obtain ⟨N, hN⟩ := c.exists_coord_eq_zero x
    obtain ⟨k, hk, hk'⟩ := hmin x hx
    refine ⟨k, hk, ?_⟩
    rw [hTc hN]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases h2 : l < k
    · rw [hk' l h2, map_zero, map_zero]
    · exact hf0 _ _ _ _ ((not_lt.1 h2).trans (hn1.id_le l))

end Embeddings

section Topology

/-- The summands of a cofinal sequence of continuous representations are continuous. -/
instance continuousSMul_block {G : Type v} [Group G] [TopologicalSpace G]
    {S : AddSubmonoid (ComplexRepClass G)} (c : CofinalSequence S) [∀ i, ContinuousSMul G (c.V i)]
    (k : ℕ) : ContinuousSMul G (c.block k) := by
  obtain ⟨f, hf, hfG⟩ := c.exists_block_embedding k
  exact AdmissibleReps.mem_continuous_iff.1
    (AdmissibleReps.of_injective f hf hfG (AdmissibleReps.mem_continuous_iff.2 inferInstance))

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]
  {S : AddSubmonoid (ComplexRepClass G)} (c : CofinalSequence S) [∀ i, ContinuousSMul G (c.V i)]

omit [CompactSpace G] in
/-- **The action of a locally compact group on `V_∞` is continuous**, if the representations `V_i`
are continuous. -/
instance continuousSMul_union_of_compactSpace [LocallyCompactSpace G] : ContinuousSMul G c.Union :=
  ⟨c.continuous_prod_iff.2 fun i ↦ ((c.continuous_incl i).comp continuous_smul).congr fun p ↦
    c.incl_smul i p.1 p.2⟩

/-! ### The norm -/

/-- **The invariant norm on `V_∞`**: the sum of the invariant norms of the coordinates. -/
def orbitNorm (x : c.Union) : ℝ := ∑ᶠ k, (c.block k).orbitGauge (c.coord k x)

/-- The norm as a finite sum, if the coordinates vanish from the index `n` on. -/
theorem orbitNorm_eq_sum {x : c.Union} {n : ℕ} (h : ∀ k, n ≤ k → c.coord k x = 0) :
    c.orbitNorm x = ∑ k ∈ Finset.range n, (c.block k).orbitGauge (c.coord k x) :=
  finsum_eq_sum_of_support_subset _ fun k hk ↦ by
    by_contra h1
    refine hk ?_
    change (c.block k).orbitGauge (c.coord k x) = 0
    rw [h k (by simpa using h1), ComplexRep.orbitGauge_zero]

/-- The norm is not negative. -/
theorem orbitNorm_nonneg (x : c.Union) : 0 ≤ c.orbitNorm x := finsum_nonneg fun k ↦
    (c.block k).orbitGauge_nonneg _

/-- The norm is invariant. -/
theorem orbitNorm_smul (g : G) (x : c.Union) : c.orbitNorm (g • x) = c.orbitNorm x :=
  finsum_congr fun k ↦ (c.block k).orbitGauge_smul g _

/-- The norm is homogeneous. -/
theorem orbitNorm_real_smul (t : ℝ) (x : c.Union) : c.orbitNorm (t • x) = |t| * c.orbitNorm x := by
  obtain ⟨n, hn⟩ := c.exists_coord_eq_zero x
  rw [c.orbitNorm_eq_sum hn, c.orbitNorm_eq_sum (x := t • x) fun k hk ↦ by
    rw [coord_real_smul, hn k hk, smul_zero], Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coord_real_smul, ComplexRep.orbitGauge_real_smul]

/-- The norm of `0` is `0`. -/
theorem orbitNorm_zero : c.orbitNorm 0 = 0 := by
  rw [c.orbitNorm_eq_sum (n := 0) fun k _ ↦ map_zero _, Finset.sum_range_zero]

/-- A vector of norm `0` is `0`. -/
theorem eq_zero_of_orbitNorm {x : c.Union} (h : c.orbitNorm x = 0) : x = 0 := by
  obtain ⟨n, hn⟩ := c.exists_coord_eq_zero x
  rw [c.orbitNorm_eq_sum hn, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    (c.block k).orbitGauge_nonneg _] at h
  refine ext fun k ↦ ?_
  rw [map_zero]
  by_cases hk : k < n
  · exact (c.block k).eq_zero_of_orbitGauge (h k (Finset.mem_range.2 hk))
  · exact hn k (not_lt.1 hk)

/-- The norm of a non-zero vector is positive. -/
theorem orbitNorm_pos {x : c.Union} (h : x ≠ 0) : 0 < c.orbitNorm x :=
  (c.orbitNorm_nonneg x).lt_of_ne fun h' ↦ h (c.eq_zero_of_orbitNorm h'.symm)

/-- The norm is continuous. -/
theorem continuous_orbitNorm : Continuous c.orbitNorm := by
  refine c.continuous_iff.2 fun i ↦ ?_
  have h : Continuous fun v ↦ ∑ k ∈ Finset.range (i + 1),
      (c.block k).orbitGauge (c.coord k (c.incl i v)) :=
    continuous_finsetSum _ fun k _ ↦ (c.block k).continuous_orbitGauge.comp
      (c.coord k ∘ₗ c.incl i).continuous_of_finiteDimensional
  exact h.congr fun v ↦ (c.orbitNorm_eq_sum fun k hk ↦ c.coord_incl i hk v).symm

end Topology

end CofinalSequence

end TopComb
