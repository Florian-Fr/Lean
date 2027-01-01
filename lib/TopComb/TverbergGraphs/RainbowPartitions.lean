module

public import TopComb.TverbergGraphs.CompleteGraphs
public import TopComb.TverbergGraphs.Criterion

/-!
# Tverberg partitions into rainbow faces for all `r`

Let the vertices of `Δ_n` be colored, let `r ≥ 2`, `d ≥ 1`, `N = (d + 1)(r - 1)`, and let `b(r)` be
the largest prime power that divides `r`. If the color classes `C_i` satisfy
`∑_i ν(|C_i|, r) ≥ N + 1` and `∑_i ν(|C_i|, b(r)) ≥ N`, where
`ν(ℓ, b) = min {ℓ, b, ⌊(ℓ + b + 1)/3⌋}`, then every affine map `Δ_n → ℝ^d` has a Tverberg partition
into `r` rainbow faces. The number `ν(ℓ, b)` is `TopComb.Chessboard.connBound ℓ b`.

A face is rainbow if it contains no edge of the disjoint union of the complete graphs on the color
classes. The complexes of partial proper list colorings of this graph are joins of the complexes for
the color classes, whose connectivity is given by Proposition 3.6 of arXiv:2611.41670.

* `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition`,
  `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition_forall_mem`: **Corollary 1.4 of
  arXiv:2611.41670** for affine maps, without and with the covering of all vertices;
* `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition_of_continuousOn`,
  `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition_forall_mem_of_continuousOn`: the same for
  continuous maps if `r` is a prime power;
* `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition_of_two_mul_card_le`: color classes with
  at most `(b(r) + 1)/2` elements;
* `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition_of_le_card`: `d + 1` color classes with
  at least `2r - 1` elements, for a prime power `r`.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Chessboard TopComb.Nerve TopComb.TverbergCounts

namespace TopComb.TverbergGraphs

/-! ### The disjoint union of the complete graphs on the color classes -/

section Graph

variable {Y ι : Type*} (C : Y → ι)

/-- The disjoint union of the complete graphs on the color classes of the coloring `C`: two
different vertices are adjacent if they have the same color. -/
def colorClassGraph : SimpleGraph Y where
  Adj x y := x ≠ y ∧ C x = C y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {C}

/-- The faces `F_c` respect the graph if and only if they are rainbow. -/
theorem respects_colorClassGraph_iff {Λ : Type*} {F : Λ → Finset Y} :
    Respects (colorClassGraph C) F ↔ ∀ c, Set.InjOn C (F c) :=
  ⟨fun h c x hx y hy hxy => by_contra fun hne => h x y ⟨hne, hxy⟩ c ⟨hx, hy⟩,
    fun h _ _ hvw c hc => hvw.1 (h c hc.1 hc.2 hvw.2)⟩

/-- A vertex has fewer neighbors than its color class has elements. -/
theorem ncard_neighborSet_colorClassGraph_lt [Fintype Y] [DecidableEq ι] (v : Y) :
    ((colorClassGraph C).neighborSet v).ncard < #{w | C w = C v} := by
  classical
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_lt_ncard ⟨fun w hw => ?_, fun h => ?_⟩ (Finset.finite_toSet _)
  · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, hw.2.symm⟩)
  · exact (h (mem_coe.2 (mem_filter.2 ⟨mem_univ v, rfl⟩))).1 rfl

end Graph

/-! ### Connectivity -/

section Connectivity

variable {Y κ ι κ' : Type} [Fintype Y] [DecidableEq Y] [Fintype κ] [DecidableEq κ] [Fintype ι]
  [DecidableEq ι] [DecidableEq κ'] {C : Y → ι} {R : Type*} [CommRing R] {π : κ → κ'} {b : ℕ}

omit [Fintype ι] in
/-- The complexes of partial proper list colorings for the vertices with colors in a set `s`. -/
theorem isAcyclicBelow_listColoringComplex_colorClassGraph_aux
    (hπ : ∀ c, #{c' | π c' = π c} = b) (s : Finset ι) :
    ∀ L : Y → Finset κ, (∀ y, C y ∈ s → (L y).Nonempty) →
      (∀ y, C y ∈ s → IsUnionOfParts π (L y)) → (∀ y, C y ∉ s → L y = ∅) →
        IsAcyclicBelow R (listColoringComplex (colorClassGraph C) L)
          (∑ i ∈ s, connBound #{y | C y = i} b) := by
  induction s using Finset.induction_on with
  | empty => exact fun _ _ _ _ => isAcyclicBelow_zero
  | insert i s hi ih =>
    intro L h1 h2 h0
    rw [sum_insert hi]
    refine isAcyclicBelow_listColoringComplex_of_split (P := {y | C y = i})
      (fun x hx y hy h => hy (h.2.symm.trans hx)) ?_ (ih _ (fun y hy => ?_) (fun y hy => ?_)
        fun y hy => ?_)
    · refine isAcyclicBelow_listColoringComplex_of_clique hπ _ {y | C y = i} _ le_rfl
        (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) fun x hx y hy hxy =>
          ⟨hxy, (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm⟩
      · have hy : C y = i := (mem_filter.1 hy).2
        simpa [hy] using h1 y (hy ▸ mem_insert_self _ _)
      · have hy : C y = i := (mem_filter.1 hy).2
        simpa [hy] using h2 y (hy ▸ mem_insert_self _ _)
      · have hy : C y ≠ i := fun h => hy (mem_filter.2 ⟨mem_univ _, h⟩)
        simp [hy]
    · have hne : C y ≠ i := fun h => hi (h ▸ hy)
      simpa [hne] using h1 y (mem_insert_of_mem hy)
    · have hne : C y ≠ i := fun h => hi (h ▸ hy)
      simpa [hne] using h2 y (mem_insert_of_mem hy)
    · by_cases hne : C y = i
      · simp [hne]
      · simpa [hne] using h0 y (by simp [hne, hy])

/-- Let the finite set of colors of the lists be partitioned into parts with `b` elements, and let
the lists be nonempty unions of parts. The complex of partial proper list colorings of the disjoint
union of the complete graphs on the classes `C_i` is homologically
`(∑_i ν(|C_i|, b) - 2)`-connected. -/
theorem isAcyclicBelow_listColoringComplex_colorClassGraph (hπ : ∀ c, #{c' | π c' = π c} = b)
    {L : Y → Finset κ} (hne : ∀ y, (L y).Nonempty) (hL : ∀ y, IsUnionOfParts π (L y)) :
    IsAcyclicBelow R (listColoringComplex (colorClassGraph C) L)
      (∑ i, connBound #{y | C y = i} b) :=
  isAcyclicBelow_listColoringComplex_colorClassGraph_aux hπ univ L (fun y _ => hne y)
    (fun y _ => hL y) fun _ hy => absurd (mem_univ _) hy

/-- The coloring complex of the disjoint union of the complete graphs on the classes `C_i` for
`r ≥ 1` colors is homologically `(∑_i ν(|C_i|, r) - 2)`-connected. -/
theorem isAcyclicBelow_coloringComplex_colorClassGraph [Nonempty κ] :
    IsAcyclicBelow R (coloringComplex κ (colorClassGraph C))
      (∑ i, connBound #{y | C y = i} (Fintype.card κ)) :=
  isAcyclicBelow_listColoringComplex_colorClassGraph (π := fun _ : κ => ())
    (fun _ => by simp [Finset.card_univ]) (fun _ => univ_nonempty) fun _ _ _ _ _ => mem_univ _

end Connectivity

/-! ### Rainbow faces -/

variable {n d r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {C : Fin (n + 1) → ι}

/-- Under the two conditions on the color classes the coloring complex contains a Tverberg face of
every affine map. -/
theorem exists_isTverbergFace_mem_coloringComplex_colorClassGraph (hr : 2 ≤ r) (hd : 1 ≤ d)
    (h₁ : (d + 1) * (r - 1) + 1 ≤ ∑ i, connBound #{v | C v = i} r)
    (h₂ : (d + 1) * (r - 1) ≤ ∑ i, connBound #{v | C v = i} (largestPrimePower r))
    (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) :
    ∃ σ ∈ coloringComplex (Fin r) (colorClassGraph C), IsTverbergFace a σ := by
  obtain ⟨hb, hbr⟩ := largestPrimePower_spec hr
  obtain ⟨p, α, hp, -, hpα⟩ := (isPrimePow_nat_iff _).1 hb
  have : Fact p.Prime := ⟨hp⟩
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  refine exists_isTverbergFace_mem_coloringComplex (p := p) (α := α) hd hr (hpα ▸ hbr) ?_
    (fun ι' _ π hπ L hne hL => ?_) a
  · refine isAcyclicBelow_coloringComplex_colorClassGraph.mono ?_
    rwa [Fintype.card_fin]
  · refine (isAcyclicBelow_listColoringComplex_colorClassGraph hπ hne hL).mono ?_
    rwa [hpα]

/-- If `r` is a prime power, the first condition on the color classes suffices for a Tverberg face
of every continuous map in the coloring complex. -/
theorem exists_isTverbergFace_mem_coloringComplex_colorClassGraph_of_continuousOn
    (hr : IsPrimePow r) (hd : 1 ≤ d)
    (h₁ : (d + 1) * (r - 1) + 1 ≤ ∑ i, connBound #{v | C v = i} r)
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n)) :
    ∃ σ ∈ coloringComplex (Fin r) (colorClassGraph C), IsTverbergFace f σ := by
  obtain ⟨p, α, hp, -, hpα⟩ := (isPrimePow_nat_iff _).1 hr
  have : Fact p.Prime := ⟨hp⟩
  have : Nonempty (Fin r) := ⟨⟨0, hr.pos⟩⟩
  refine exists_isTverbergFace_mem_coloringComplex_of_continuousOn (p := p) (α := α) hd
    hr.two_le hpα.symm (isAcyclicBelow_coloringComplex_colorClassGraph.mono ?_) hf
  rwa [Fintype.card_fin]

omit [Fintype ι] [DecidableEq ι] in
/-- A Tverberg face in the coloring complex is a Tverberg partition into rainbow faces. -/
theorem exists_rainbow_of_isTverbergFace {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (h : ∃ σ ∈ coloringComplex (Fin r) (colorClassGraph C), IsTverbergFace f σ) :
    ∃ F : Fin r → Finset (Fin (n + 1)), IsTverbergPartition f F ∧ ∀ c, Set.InjOn C (F c) := by
  obtain ⟨σ, hσ, hT⟩ := h
  exact ⟨labelFace σ, hT.isTverbergPartition (coloringComplex_le_indexedJoin hσ),
    respects_colorClassGraph_iff.1 (respects_labelFace hσ)⟩

omit [Fintype ι] in
/-- If no color class has more than `r` elements, a Tverberg face in the coloring complex extends to
a Tverberg partition into rainbow faces that contain all vertices. -/
theorem exists_rainbow_forall_mem_of_isTverbergFace (hC : ∀ i, #{v | C v = i} ≤ r)
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (h : ∃ σ ∈ coloringComplex (Fin r) (colorClassGraph C), IsTverbergFace f σ) :
    ∃ F : Fin r → Finset (Fin (n + 1)), IsTverbergPartition f F ∧ (∀ c, Set.InjOn C (F c)) ∧
      ∀ v, ∃ c, v ∈ F c := by
  obtain ⟨F, h₁, h₂, h₃⟩ := exists_tverbergFace_forall_mem (fun v => by
    rw [Fintype.card_fin]
    exact (ncard_neighborSet_colorClassGraph_lt v).trans_le (hC _)) h
  exact ⟨F, h₁, respects_colorClassGraph_iff.1 h₃, h₂⟩

/-- **A colored Tverberg theorem for all `r`**, Corollary 1.4 of arXiv:2611.41670. Let `r ≥ 2`,
`d ≥ 1`, `N = (d + 1)(r - 1)`, and let the vertices of `Δ_n` be partitioned into color classes `C_i`
with `∑_i ν(|C_i|, r) ≥ N + 1` and `∑_i ν(|C_i|, b(r)) ≥ N`. Then every affine map `Δ_n → ℝ^d` has a
Tverberg partition `(F_1, …, F_r)` into rainbow faces. The first condition implies `n ≥ N`. -/
theorem exists_rainbow_tverbergPartition (hr : 2 ≤ r) (hd : 1 ≤ d)
    (h₁ : (d + 1) * (r - 1) + 1 ≤ ∑ i, connBound #{v | C v = i} r)
    (h₂ : (d + 1) * (r - 1) ≤ ∑ i, connBound #{v | C v = i} (largestPrimePower r))
    (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) :
    ∃ F : Fin r → Finset (Fin (n + 1)), IsTverbergPartition a F ∧ ∀ c, Set.InjOn C (F c) :=
  exists_rainbow_of_isTverbergFace
    (exists_isTverbergFace_mem_coloringComplex_colorClassGraph hr hd h₁ h₂ a)

/-- **Corollary 1.4 of arXiv:2611.41670 with all vertices.** If, in addition, no color class has
more than `r` elements, the rainbow faces `F_1, …, F_r` can be chosen to contain all vertices of
`Δ_n`. -/
theorem exists_rainbow_tverbergPartition_forall_mem (hr : 2 ≤ r) (hd : 1 ≤ d)
    (h₁ : (d + 1) * (r - 1) + 1 ≤ ∑ i, connBound #{v | C v = i} r)
    (h₂ : (d + 1) * (r - 1) ≤ ∑ i, connBound #{v | C v = i} (largestPrimePower r))
    (hC : ∀ i, #{v | C v = i} ≤ r) (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) :
    ∃ F : Fin r → Finset (Fin (n + 1)), IsTverbergPartition a F ∧ (∀ c, Set.InjOn C (F c)) ∧
      ∀ v, ∃ c, v ∈ F c :=
  exists_rainbow_forall_mem_of_isTverbergFace hC
    (exists_isTverbergFace_mem_coloringComplex_colorClassGraph hr hd h₁ h₂ a)

/-- **Corollary 1.4 of arXiv:2611.41670 for continuous maps.** Let `r` be a prime power. The second
condition on the color classes follows from the first, since `b(r) = r`. -/
theorem exists_rainbow_tverbergPartition_of_continuousOn (hr : IsPrimePow r) (hd : 1 ≤ d)
    (h₁ : (d + 1) * (r - 1) + 1 ≤ ∑ i, connBound #{v | C v = i} r)
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n)) :
    ∃ F : Fin r → Finset (Fin (n + 1)), IsTverbergPartition f F ∧ ∀ c, Set.InjOn C (F c) :=
  exists_rainbow_of_isTverbergFace
    (exists_isTverbergFace_mem_coloringComplex_colorClassGraph_of_continuousOn hr hd h₁ hf)

/-- **Corollary 1.4 of arXiv:2611.41670 for continuous maps, with all vertices.** Let `r` be a prime
power. If no color class has more than `r` elements, the rainbow faces can be chosen to contain all
vertices of `Δ_n`. -/
theorem exists_rainbow_tverbergPartition_forall_mem_of_continuousOn (hr : IsPrimePow r)
    (hd : 1 ≤ d) (h₁ : (d + 1) * (r - 1) + 1 ≤ ∑ i, connBound #{v | C v = i} r)
    (hC : ∀ i, #{v | C v = i} ≤ r) {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex n)) :
    ∃ F : Fin r → Finset (Fin (n + 1)), IsTverbergPartition f F ∧ (∀ c, Set.InjOn C (F c)) ∧
      ∀ v, ∃ c, v ∈ F c :=
  exists_rainbow_forall_mem_of_isTverbergFace hC
    (exists_isTverbergFace_mem_coloringComplex_colorClassGraph_of_continuousOn hr hd h₁ hf)

/-- **Small color classes.** Let `n ≥ N = (d + 1)(r - 1)`, and let every color class have at most
`(b(r) + 1)/2` elements. Then every affine map `Δ_n → ℝ^d` has a Tverberg partition into `r` rainbow
faces that contain all vertices (Section 1 of arXiv:2611.41670, after Corollary 1.4). -/
theorem exists_rainbow_tverbergPartition_of_two_mul_card_le (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hn : (d + 1) * (r - 1) ≤ n) (hC : ∀ i, 2 * #{v | C v = i} ≤ largestPrimePower r + 1)
    (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) :
    ∃ F : Fin r → Finset (Fin (n + 1)), IsTverbergPartition a F ∧ (∀ c, Set.InjOn C (F c)) ∧
      ∀ v, ∃ c, v ∈ F c := by
  obtain ⟨-, hbr⟩ := largestPrimePower_spec hr
  have hle := Nat.le_of_dvd (by omega) hbr
  have hsum : ∑ i, #{v | C v = i} = n + 1 := by
    rw [← card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _), card_univ,
      Fintype.card_fin]
  refine exists_rainbow_tverbergPartition_forall_mem hr hd ?_ ?_ (fun i => ?_) a
  · rw [sum_congr rfl fun i _ => connBound_eq_left ((hC i).trans (by omega)), hsum]
    omega
  · rw [sum_congr rfl fun i _ => connBound_eq_left (hC i), hsum]
    omega
  · have := hC i
    omega

/-- **The colored Tverberg theorem of Živaljević and Vrećica.** Let `r` be a prime power, and let at
least `d + 1` color classes have at least `2r - 1` elements. Then every continuous map `Δ_n → ℝ^d`
has a Tverberg partition into `r` rainbow faces (Section 1 of arXiv:2611.41670, after
Corollary 1.4). -/
theorem exists_rainbow_tverbergPartition_of_le_card (hr : IsPrimePow r) (hd : 1 ≤ d)
    {s : Finset ι} (hs : d + 1 ≤ #s) (hC : ∀ i ∈ s, 2 * r - 1 ≤ #{v | C v = i})
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n)) :
    ∃ F : Fin r → Finset (Fin (n + 1)), IsTverbergPartition f F ∧ ∀ c, Set.InjOn C (F c) := by
  have hr2 := hr.two_le
  refine exists_rainbow_tverbergPartition_of_continuousOn hr hd ?_ hf
  calc (d + 1) * (r - 1) + 1 ≤ (d + 1) * r := by
        obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
        rw [Nat.add_sub_cancel, mul_add]
        omega
    _ ≤ #s * r := Nat.mul_le_mul_right _ hs
    _ = ∑ i ∈ s, r := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ s, connBound #{v | C v = i} r := sum_le_sum fun i hi => by
        have := hC i hi
        unfold connBound
        omega
    _ ≤ ∑ i, connBound #{v | C v = i} r :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

end TopComb.TverbergGraphs
