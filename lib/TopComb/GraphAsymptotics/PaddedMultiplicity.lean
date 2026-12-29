module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import TopComb.GraphAsymptotics.KostkaStable
public import TopComb.GraphAsymptotics.PaddedContent
public import TopComb.GraphAsymptotics.SpechtMultiplicity

/-!
# From invariants of labellings to multiplicities

For a partition `l` of `n` and representations `X k` of the symmetric groups on `k` letters over a
field of characteristic zero, the multiplicity of the Specht module of the padded partition `l[k]`
in `X k` is, for `k ≥ 2n`, a fixed combination with integer coefficients of the dimensions of the
invariants of the labellings with the contents `paddedContent k α`, where `α` has at most `n`
elements. The coefficients are the entries of the inverse of the matrix of stable Kostka numbers.

Hence the leading terms of the dimensions of invariants determine the leading terms of the
multiplicities. If the invariants for the content `paddedContent k α` have the leading term
`C α · k ^ (card α + d)`, and if `C α = ∑ β, K_{β,α} · c β` for `card α = n`, then the multiplicity
of `l[k]` has the leading term `c l · k ^ (n + d)`. In particular, for
`C α = (n! / ∏ α_j!) · g n` the leading term is `dim V_l · g n · k ^ (n + d)`.

## Main definitions

* `TopComb.GraphAsymptotics.paddedMult`: the multiplicity of the Specht module of `l[k]`.
* `TopComb.GraphAsymptotics.rowContent`: the content in which the label `i` occurs as often as the
  length of the `i`-th row of the diagram of `l`.

## Main results

* `TopComb.GraphAsymptotics.finrank_labellingInvariants_paddedContent`: the invariants of a
  labelling with padded content are combinations of the multiplicities with stable coefficients.
* `TopComb.GraphAsymptotics.paddedMult_eq_sum`: the multiplicity as a combination of dimensions of
  invariants.
* `TopComb.GraphAsymptotics.paddedMult_zero`: the multiplicity for the empty partition is the
  dimension of the space of all invariants.
* `TopComb.GraphAsymptotics.isLittleO_paddedMult_sub`: the leading terms, for combinations of
  finitely many families of representations.
* `TopComb.GraphAsymptotics.isLittleO_paddedMult_sub_finrank`,
  `TopComb.GraphAsymptotics.isLittleO_paddedMult`: the case of the constants `(n! / ∏ α_j!) · g n`,
  and the case without leading term.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 5.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Finset Module TauCeti

namespace TopComb.GraphAsymptotics

variable {F : Type*} [Field F] {X : Type*} [AddCommGroup X] [Module F X] {m n k : ℕ}

/-! ### Multiplicities of padded partitions -/

/-- The multiplicity of the Specht module of the padded partition `l[k]` in a representation of the
symmetric group on `k` letters, for a partition `l` of `n`. It is zero if `k` is smaller than the
sum of `n` and the largest part of `l`. -/
def paddedMult (l : n.Partition) (ρ : Representation F (Equiv.Perm (Fin k)) X) : ℕ :=
  if h : n ≤ k ∧ ∀ a ∈ l.parts, n + a ≤ k then spechtMult (padPartition l k h.1) ρ else 0

theorem paddedMult_eq (l : n.Partition) (hk : 2 * n ≤ k)
    (ρ : Representation F (Equiv.Perm (Fin k)) X) :
    paddedMult l ρ = spechtMult (padPartition l k (by omega)) ρ :=
  dite_eq_left ⟨by omega, add_le_of_mem_parts l hk⟩

/-- Isomorphic representations have the same multiplicities of padded partitions. -/
theorem paddedMult_congr [CharZero F] [FiniteDimensional F X] {Y : Type*} [AddCommGroup Y]
    [Module F Y] {ρ : Representation F (Equiv.Perm (Fin k)) X}
    {ρ' : Representation F (Equiv.Perm (Fin k)) Y} (e : ρ.Equiv ρ') (l : n.Partition) :
    paddedMult l ρ = paddedMult l ρ' := by
  unfold paddedMult
  split_ifs
  · exact spechtMult_congr e _
  · rfl

/-- A partition of `k` that contributes to the content `β[k]` is a padded partition of a partition
of a number that is at most the size of `β`. -/
theorem exists_small_of_kostkaNumber_ne_zero {μ : k.Partition} {β : m.Partition} (hm : 2 * m ≤ k)
    (h : kostkaNumber μ (padPartition β k (by omega)) ≠ 0) :
    ∃ (j : ℕ) (hj : j ≤ m) (γ : j.Partition), padPartition γ k (by omega) = μ := by
  obtain ⟨j, hj, γ, hγ, rfl⟩ := exists_eq_padPartition μ
  refine ⟨j, ?_, γ, rfl⟩
  rw [kostkaNumber_def] at h
  have h1 := sum_le_sum_take_rowLens_of_diagramKostkaNumber_ne_zero h 1
  rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
    ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst, sum_range_one, sum_range_one,
    rowLen_padPartition_zero β _ (add_le_of_mem_parts β hm), rowLen_padPartition_zero γ _ hγ] at h1
  omega

/-- The padded partitions of different partitions are different. -/
theorem padPartition_small_injective (hk : 2 * n ≤ k) :
    Function.Injective fun γ : SmallPartition n => padPartition γ.2 k (by omega) := by
  rintro ⟨⟨i, hi⟩, γ⟩ ⟨⟨j, hj⟩, γ'⟩ h
  change i.Partition at γ
  change j.Partition at γ'
  dsimp only at h
  have h1 := rowLen_padPartition_zero γ (by omega) (add_le_of_mem_parts γ (by omega : 2 * i ≤ k))
  have h2 := rowLen_padPartition_zero γ' (by omega) (add_le_of_mem_parts γ' (by omega : 2 * j ≤ k))
  rw [h, h2] at h1
  obtain rfl : i = j := by omega
  exact congrArg _ (padPartition_injective _ h)

/-- **Invariants of a labelling whose content has the partition `β[k]`**: for `k ≥ 2n` they are
combinations of the multiplicities of the padded partitions `γ[k]` with coefficients that do not
depend on `k`. -/
theorem finrank_labellingInvariants_padPartition [CharZero F] [FiniteDimensional F X]
    (ρ : Representation F (Equiv.Perm (Fin k)) X) (hk : 2 * n ≤ k) (β : SmallPartition n)
    (f : Fin k → ℕ) (h : (padPartition β.2 k (by omega)).parts =
      (univ.val.map f).dedup.map (univ.val.map f).count) :
    finrank F (labellingInvariants ρ f) =
      ∑ γ : SmallPartition n, stableKostka γ.2 β.2 * paddedMult γ.2 ρ := by
  have hsize (γ : SmallPartition n) : 2 * (γ.1 : ℕ) ≤ k := by omega
  rw [finrank_labellingInvariants ρ f _ h]
  refine (Fintype.sum_of_injective _ (padPartition_small_injective hk) _ _ (fun μ hμ => ?_)
    fun γ => ?_).symm
  · by_contra h0
    obtain ⟨j, hj, γ, rfl⟩ := exists_small_of_kostkaNumber_ne_zero (hsize β)
      (left_ne_zero_of_mul h0)
    exact hμ ⟨⟨⟨j, by omega⟩, γ⟩, rfl⟩
  · rw [kostkaNumber_padPartition _ _ (hsize γ) (hsize β), paddedMult_eq _ (hsize γ)]

/-! ### Padded contents -/

theorem contentPartition_paddedContent_parts {α : Multiset ℕ} (h : Multiset.card α = n)
    (hk : n ≤ k) : (padPartition (contentPartition α h) k hk).parts =
      (paddedContent k α).dedup.map (paddedContent k α).count := by
  subst h
  have hdedup (j : ℕ) (hj : j ≠ 0) :
      (padZeros j α).dedup = 0 ::ₘ α.dedup.map (· + 1) := by
    refine Multiset.Nodup.ext (Multiset.nodup_dedup _) (Multiset.nodup_cons.2 ⟨by simp,
      (Multiset.nodup_dedup α).map (add_left_injective 1)⟩) |>.2 fun i => ?_
    simp [padZeros, Multiset.mem_replicate, hj]
  have hmap (j : ℕ) : (α.dedup.map (· + 1)).map (padZeros j α).count = α.dedup.map α.count := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => count_succ_padZeros j i α
  rcases hk.eq_or_lt with h' | h'
  · subst h'
    rw [padPartition_parts_self, contentPartition_parts, paddedContent, Nat.sub_self, ← hmap 0]
    congr 1
    rw [padZeros, Multiset.replicate_zero, zero_add,
      Multiset.dedup_map_of_injective (add_left_injective 1)]
  · rw [padPartition_parts _ h', contentPartition_parts, paddedContent, hdedup _ (by omega),
      Multiset.map_cons, count_zero_padZeros, hmap]

/-- The content in which the label `i` occurs as often as the length of the `i`-th row of the
diagram of the partition `l`. -/
def rowContent (l : n.Partition) : Multiset ℕ :=
  (YoungDiagram.ofPartition l).cells.val.map Prod.fst

theorem card_rowContent (l : n.Partition) : Multiset.card (rowContent l) = n := by
  rw [rowContent, Multiset.card_map]
  exact YoungDiagram.card_ofPartition l

theorem count_rowContent (l : n.Partition) (i : ℕ) :
    (rowContent l).count i = (YoungDiagram.ofPartition l).rowLen i := by
  rw [rowContent, Multiset.count_map, YoungDiagram.rowLen_eq_card, YoungDiagram.row, card_def,
    filter_val]
  simp only [eq_comm (a := i)]

/-- The multiplicities of the labels in `rowContent l` are the parts of `l`. -/
theorem contentPartition_rowContent (l : n.Partition) :
    contentPartition (rowContent l) (card_rowContent l) = l := by
  refine Nat.Partition.ext ?_
  rw [contentPartition_parts]
  have h1 : (rowContent l).dedup = Multiset.range ((YoungDiagram.ofPartition l).colLen 0) := by
    refine Multiset.Nodup.ext (Multiset.nodup_dedup _) (Multiset.nodup_range _) |>.2 fun i => ?_
    rw [Multiset.mem_dedup, ← Multiset.count_pos, count_rowContent, Multiset.mem_range,
      ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
  rw [h1, Multiset.map_congr rfl fun i _ => count_rowContent l i,
    ← Multiset.sort_eq l.parts (· ≥ ·), ← YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  rfl

/-- There is a labelling with a given content. -/
theorem exists_labelling {c : Multiset ℕ} (h : Multiset.card c = k) :
    ∃ f : Fin k → ℕ, univ.val.map f = c := by
  subst h
  obtain ⟨L, rfl⟩ : ∃ L : List ℕ, (L : Multiset ℕ) = c := Quot.exists_rep c
  exact ⟨L.get, (Fin.univ_val_map L.get).trans (congrArg _ (List.ofFn_get L))⟩

/-- **The empty partition.** For the partition `l` of zero, `l[k]` is the partition `(k)`, whose
Specht module is trivial, and the multiplicity is the dimension of the space of invariants. -/
theorem paddedMult_zero [CharZero F] [FiniteDimensional F X] (l : Nat.Partition 0)
    (ρ : Representation F (Equiv.Perm (Fin k)) X) :
    paddedMult l ρ = finrank F (Representation.invariants ρ) := by
  have h1 : univ.val.map (fun _ : Fin k => 0) = paddedContent k 0 := by
    simp [paddedContent, padZeros]
  have h2 := finrank_labellingInvariants_padPartition ρ (Nat.zero_le k) (topPartition l)
    (fun _ => 0) (by
      rw [h1, ← contentPartition_paddedContent_parts Multiset.card_zero (Nat.zero_le k)]
      exact congrArg (fun m : Nat.Partition 0 => (padPartition m k (Nat.zero_le k)).parts)
        (Subsingleton.elim _ _))
  have h3 : labellingInvariants ρ (fun _ : Fin k => 0) = Representation.invariants ρ := by
    ext x
    rw [mem_labellingInvariants, Representation.mem_invariants]
    exact ⟨fun h σ => h σ (mem_fiberSubgroup.2 fun _ => rfl), fun h σ _ => h σ⟩
  have h4 (β : SmallPartition 0) : β = topPartition l := by
    obtain ⟨i, β⟩ := β
    obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
    exact congrArg (Sigma.mk _) (Subsingleton.elim (α := Nat.Partition 0) _ _)
  rw [← h3, h2, sum_eq_single (topPartition l) (fun β _ hβ => absurd (h4 β) hβ)
    fun h => absurd (mem_univ _) h, stableKostka_self, one_mul]
  rfl

/-! ### The linear statement -/

section Linear

variable [CharZero F] [FiniteDimensional F X] (ρ : Representation F (Equiv.Perm (Fin k)) X)
  (a : Multiset ℕ → ℕ)
  (ha : ∀ f : Fin k → ℕ, finrank F (labellingInvariants ρ f) = a (univ.val.map f))

include ha

/-- Let `a c` be the dimension of the space of invariants of the labellings with content `c`. For
`k ≥ 2n` and a multiset `α` with at most `n` elements, the value at `paddedContent k α` is a
combination of multiplicities of padded partitions with coefficients that do not depend on `k`. -/
theorem finrank_labellingInvariants_paddedContent (hk : 2 * n ≤ k) (β : SmallPartition n)
    {α : Multiset ℕ} (hα : Multiset.card α = β.1) (hβ : contentPartition α hα = β.2) :
    a (paddedContent k α) = ∑ γ : SmallPartition n, stableKostka γ.2 β.2 * paddedMult γ.2 ρ := by
  obtain ⟨f, hf⟩ := exists_labelling (card_paddedContent (α := α) (k := k) (by omega))
  rw [← hf, ← ha, finrank_labellingInvariants_padPartition ρ hk β]
  rw [← hβ, contentPartition_paddedContent_parts, hf]

/-- **Multiplicities as combinations of dimensions of invariants.** Let `a c` be the dimension of
the space of invariants of the labellings with content `c`. For a partition `l` of `n` and `k ≥ 2n`
the multiplicity of the Specht module of `l[k]` is a combination of the values of `a` at the
contents `paddedContent k α` for finitely many multisets `α` with at most `n` elements. The
coefficients are integers that depend only on `l` and `α`. -/
theorem paddedMult_eq_sum (l : n.Partition) (hk : 2 * n ≤ k) :
    (paddedMult l ρ : ℤ) = ∑ β : SmallPartition n,
      kostkaInverse (topPartition l) β * a (paddedContent k (rowContent β.2)) := by
  have h (β : SmallPartition n) := finrank_labellingInvariants_paddedContent ρ a ha hk β
    (card_rowContent β.2) (contentPartition_rowContent β.2)
  simp_rw [h]
  push_cast
  simp_rw [mul_sum]
  rw [sum_comm]
  have h1 (γ : SmallPartition n) : ∑ β : SmallPartition n, kostkaInverse (topPartition l) β *
      ((stableKostka γ.2 β.2 : ℤ) * paddedMult γ.2 ρ) =
        if γ = topPartition l then (paddedMult γ.2 ρ : ℤ) else 0 := by
    simp_rw [← mul_assoc, mul_comm (kostkaInverse _ _)]
    rw [← sum_mul, sum_stableKostka_mul_kostkaInverse]
    split_ifs <;> simp
  simp_rw [h1]
  rw [sum_ite_eq' univ, ite_eq_left (mem_univ _)]
  rfl

end Linear

/-! ### Leading terms -/

section LeadingTerm

universe u v

variable {F : Type u} [Field F] [CharZero F] {J : Type*} [Fintype J] (z : J → ℝ)
  {X : J → ℕ → Type v} [∀ j k, AddCommGroup (X j k)] [∀ j k, Module F (X j k)]
  [∀ j k, FiniteDimensional F (X j k)]
  (ρ : ∀ j k, Representation F (Equiv.Perm (Fin k)) (X j k)) (a : J → Multiset ℕ → ℕ)
  (ha : ∀ j k (f : Fin k → ℕ),
    finrank F (labellingInvariants (ρ j k) f) = a j (univ.val.map f))

theorem isLittleO_pow_pow_of_lt {p q : ℕ} (h : p < q) :
    (fun k : ℕ => (k : ℝ) ^ p) =o[atTop] fun k : ℕ => (k : ℝ) ^ q :=
  (isLittleO_pow_pow_atTop_of_lt h).comp_tendsto tendsto_natCast_atTop_atTop

include ha

/-- **Leading terms of multiplicities.** Let `X j k`, for `j` in a finite set, be finite-dimensional
representations of the symmetric groups on `k` letters, let `a j c` be the dimension of the
invariants of the labellings with content `c`, and let `z j` be real numbers. Suppose that for every
multiset `α` of labels with at most `n` elements the combination
`∑ j, z j * a j (paddedContent k α)` equals `C α * k ^ (card α + d)` up to `o(k ^ (card α + d))`,
and that `C α = ∑ β, K_{β,α} * c β` for `card α = n`. Then for every partition `l` of `n` the
combination `∑ j, z j * paddedMult l (ρ j k)` of the multiplicities of the Specht module of
`l[k]` equals `c l * k ^ (n + d)` up to `o(k ^ (n + d))`. -/
theorem isLittleO_paddedMult_sub (l : n.Partition) (d : ℕ) (c : n.Partition → ℝ)
    (C : Multiset ℕ → ℝ) (hC : ∀ α (hα : Multiset.card α = n),
      C α = ∑ β : n.Partition, (kostkaNumber β (contentPartition α hα) : ℝ) * c β)
    (h : ∀ α : Multiset ℕ, Multiset.card α ≤ n →
      (fun k : ℕ => ∑ j, z j * (a j (paddedContent k α) : ℝ) -
        C α * (k : ℝ) ^ (Multiset.card α + d)) =o[atTop]
          fun k : ℕ => (k : ℝ) ^ (Multiset.card α + d)) :
    (fun k : ℕ => ∑ j, z j * (paddedMult l (ρ j k) : ℝ) - c l * (k : ℝ) ^ (n + d)) =o[atTop]
      fun k : ℕ => (k : ℝ) ^ (n + d) := by
  let w (β : SmallPartition n) : ℝ := kostkaInverse (topPartition l) β
  let T (β : SmallPartition n) : ℝ := if (β.1 : ℕ) = n then w β * C (rowContent β.2) else 0
  -- the contribution of each content
  have h1 (β : SmallPartition n) : (fun k : ℕ => w β *
      ∑ j, z j * (a j (paddedContent k (rowContent β.2)) : ℝ) - T β * (k : ℝ) ^ (n + d)) =o[atTop]
        fun k : ℕ => (k : ℝ) ^ (n + d) := by
    have h2 := h (rowContent β.2) (by rw [card_rowContent]; omega)
    rw [card_rowContent] at h2
    simp only [T]
    generalize rowContent β.2 = α at h2 ⊢
    by_cases hβ : (β.1 : ℕ) = n
    · rw [hβ] at h2
      refine (h2.const_mul_left (w β)).congr_left fun k => ?_
      rw [ite_eq_left hβ]
      ring
    · have h3 : (β.1 : ℕ) + d < n + d := by omega
      have h4 := ((h2.trans (isLittleO_pow_pow_of_lt h3)).add
        ((isLittleO_pow_pow_of_lt h3).const_mul_left (C α))).const_mul_left (w β)
      refine h4.congr_left fun k => ?_
      rw [ite_eq_right hβ]
      ring
  -- the leading coefficient
  have hT : ∑ β, T β = c l := by
    rw [Fintype.sum_sigma, Fin.sum_univ_castSucc, sum_eq_zero, zero_add]
    · have h5 (β : n.Partition) : T (topPartition β) = ∑ γ : n.Partition,
          (((kostkaNumber γ β : ℤ) * kostkaInverse (topPartition l) (topPartition β) : ℤ) : ℝ) *
            c γ := by
        simp only [T, w]
        rw [ite_eq_left (by rfl)]
        change _ * C (rowContent β) = _
        rw [hC _ (card_rowContent β), mul_sum]
        refine sum_congr rfl fun γ _ => ?_
        rw [contentPartition_rowContent]
        push_cast
        ring
      have h6 : ∑ β : n.Partition, T (topPartition β) = c l := by
        rw [sum_congr rfl fun β _ => h5 β, sum_comm]
        simp_rw [← sum_mul, ← Int.cast_sum, sum_kostkaNumber_mul_kostkaInverse]
        simp
      exact h6
    · intro i _
      refine sum_eq_zero fun β _ => ?_
      simp only [T, Fin.val_castSucc]
      exact ite_eq_right i.2.ne
  refine (IsLittleO.fun_sum fun β (_ : β ∈ univ) => h1 β).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2 * n)] with k hk
  rw [sum_sub_distrib, ← sum_mul, hT]
  congr 1
  have h6 (j : J) : (paddedMult l (ρ j k) : ℝ) =
      ∑ β, w β * (a j (paddedContent k (rowContent β.2)) : ℝ) := by
    have h7 := congrArg (Int.cast : ℤ → ℝ) (paddedMult_eq_sum (ρ j k) (a j) (ha j k) l hk)
    push_cast at h7
    exact h7
  simp_rw [h6, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun β _ => sum_congr rfl fun j _ => by ring

/-- **Leading terms with the dimension of a Specht module.** In the situation of
`isLittleO_paddedMult_sub` suppose that `C α = (card α)! / ∏ α_j! * g (card α)` with the
multiplicities `α_j` of the labels in `α`; the first factor is `α.countPerms`. Then the leading
coefficient for the partition `l` of `n` is `dim V_l * g n`. -/
theorem isLittleO_paddedMult_sub_finrank (l : n.Partition) (d : ℕ) (g : ℕ → ℝ)
    (h : ∀ α : Multiset ℕ, Multiset.card α ≤ n →
      (fun k : ℕ => ∑ j, z j * (a j (paddedContent k α) : ℝ) -
        α.countPerms * g (Multiset.card α) * (k : ℝ) ^ (Multiset.card α + d)) =o[atTop]
          fun k : ℕ => (k : ℝ) ^ (Multiset.card α + d)) :
    (fun k : ℕ => ∑ j, z j * (paddedMult l (ρ j k) : ℝ) -
      finrank F (spechtModule (R := F) l) * g n * (k : ℝ) ^ (n + d)) =o[atTop]
        fun k : ℕ => (k : ℝ) ^ (n + d) := by
  refine isLittleO_paddedMult_sub z ρ a ha l d
    (fun β => finrank F (spechtModule (R := F) β) * g n)
    (fun α => α.countPerms * g (Multiset.card α)) (fun α hα => ?_) h
  rw [← sum_kostkaNumber_mul_finrank_spechtModule (F := F) α hα, hα]
  push_cast
  rw [sum_mul]
  exact sum_congr rfl fun β _ => mul_assoc _ _ _

/-- **Small invariants give small multiplicities.** If for every multiset `α` with at most `n`
elements the combination of the dimensions of the invariants for `paddedContent k α` lies in
`o(k ^ (card α + d))`, then the same combination of the multiplicities of the Specht module of
`l[k]` lies in `o(k ^ (n + d))`. -/
theorem isLittleO_paddedMult (l : n.Partition) (d : ℕ)
    (h : ∀ α : Multiset ℕ, Multiset.card α ≤ n →
      (fun k : ℕ => ∑ j, z j * (a j (paddedContent k α) : ℝ)) =o[atTop]
        fun k : ℕ => (k : ℝ) ^ (Multiset.card α + d)) :
    (fun k : ℕ => ∑ j, z j * (paddedMult l (ρ j k) : ℝ)) =o[atTop]
      fun k : ℕ => (k : ℝ) ^ (n + d) := by
  simpa using isLittleO_paddedMult_sub z ρ a ha l d (fun _ => 0) (fun _ => 0)
    (fun _ _ => by simp) (by simpa using h)

end LeadingTerm

end TopComb.GraphAsymptotics
