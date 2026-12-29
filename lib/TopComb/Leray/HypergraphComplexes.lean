module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Choose.Central
public import TopComb.Leray.ExclusionSequences
public import TopComb.Leray.SkewSetPairs

/-!
# Collapsibility of complexes of hypergraphs

Let `H` be a finite hypergraph of rank at most `r`, that is, a finite family of finite sets with at
most `r` elements. The subfamilies of `H` with covering number at most `p` form a simplicial complex
on the set `H` of vertices, and so do the subfamilies whose members have pairwise a common element.
This file contains the bounds of A. Lew for the collapsibility of these complexes. They follow from
the theorem on exclusion sequences and the skew version of Bollobás's theorem on set pairs.

* `TopComb.Leray.isCollapsible_coverComplex`: the complex of the subfamilies with covering number at
  most `p` is `(C(r + p, r) - 1)`-collapsible;
* `TopComb.Leray.isCollapsible_intersectingComplex`: the complex of the pairwise intersecting
  subfamilies is `C(2r, r) / 2`-collapsible;
* `TopComb.Leray.isCollapsible_coverComplex_iff`,
  `TopComb.Leray.isCollapsible_intersectingComplex_iff`: both bounds are sharp, for the family of
  all sets with `r` elements in a set with `r + p` or `2r` elements;
* `TopComb.Leray.isCollapsible_indepSets`, `TopComb.Leray.isCollapsible_indepSets_half`: bounds for
  the independence complex of a graph;
* `TopComb.Leray.isCollapsible_intersectingComplex_of_partite`,
  `TopComb.Leray.isCollapsible_intersectingComplex_partite_iff`: for `r`-partite hypergraphs the
  complex of the pairwise intersecting subfamilies is `2 ^ (r - 1)`-collapsible, and this is sharp.

## References

* A. Lew, *Collapsibility of simplicial complexes of hypergraphs*, arXiv:1810.11802.
* L. Lovász, J. Nešetřil, A. Pultr, *On a product dimension of graphs*, J. Combin. Theory Ser. B 29
  (1980), 47–67.
-/

@[expose] public section

open Finset

namespace TopComb.Leray

/-! ### Set pairs -/

/-- **The skew version of Bollobás's theorem** for sets `A i` with at most `a` elements and sets
`B i` with at most `b` elements (P. Frankl, G. Kalai; Lemma 1.5 of arXiv:1810.11802). -/
theorem card_le_choose_of_skew_of_card_le {V I : Type*} [Fintype I] [LinearOrder I]
    {A B : I → Finset V} {a b : ℕ} (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) ≤ b)
    (hdisj : ∀ i, Disjoint (A i) (B i)) (hskew : ∀ i j, i < j → ¬ Disjoint (A i) (B j)) :
    Fintype.card I ≤ (a + b).choose a := by
  refine card_le_choose_of_skew (A := fun i => (A i).disjSum (range (a - #(A i))))
    (B := fun i => (B i).disjSum (∅ : Finset ℕ)) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    fun i j hij => ?_
  · rw [card_disjSum, card_range]
    have := hA i
    omega
  · simpa using hB i
  · rw [disjoint_left]
    rintro (x | n) h1 h2
    · exact disjoint_left.1 (hdisj i) (inl_mem_disjSum.1 h1) (inl_mem_disjSum.1 h2)
    · simp at h2
  · obtain ⟨x, h1, h2⟩ := not_disjoint_iff.1 (hskew i j hij)
    exact not_disjoint_iff.2 ⟨.inl x, inl_mem_disjSum.2 h1, inl_mem_disjSum.2 h2⟩

/-- Functions `f i` that are triangular with respect to evaluation at given points are linearly
independent; so there are at most as many of them as functions that span them. -/
theorem card_le_card_of_triangular {K X I J : Type*} [Field K] [Fintype I] [LinearOrder I]
    [Fintype J] (f : I → X → K) (m : J → X → K) (y : I → X)
    (hf : ∀ i, f i ∈ Submodule.span K (Set.range m)) (h1 : ∀ i, f i (y i) ≠ 0)
    (h2 : ∀ i j, i < j → f j (y i) = 0) : Fintype.card I ≤ Fintype.card J := by
  classical
  have hli : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    by_contra hne
    push Not at hne
    obtain ⟨i, hi, hmin⟩ := (univ.filter fun i => w i ≠ 0).exists_minimal
      (let ⟨i, hi⟩ := hne; ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩)
    have h3 := congrFun hw (y i)
    rw [Finset.sum_apply, Finset.sum_eq_single i] at h3
    · exact (mul_ne_zero (mem_filter.1 hi).2 (h1 i)) h3
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · have : w j = 0 := by
          by_contra hwj
          exact absurd (hmin (mem_filter.2 ⟨mem_univ j, hwj⟩) hlt.le) (not_le.2 hlt)
        rw [Pi.smul_apply, this, zero_smul]
      · rw [Pi.smul_apply, h2 i j hgt, smul_zero]
    · exact fun h => absurd (mem_univ i) h
  have hfin : FiniteDimensional K (Submodule.span K (Set.range m)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range m)
  calc Fintype.card I = Module.finrank K (Submodule.span K (Set.range f)) :=
        (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank K (Submodule.span K (Set.range m)) :=
        Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hf j))
    _ ≤ Fintype.card J := finrank_range_le_card m

/-- **Set pairs in a product** (L. Lovász, J. Nešetřil, A. Pultr; Lemma 5.5 of arXiv:1810.11802).
Let `a i` and `b i` be points of a product of `r` sets, for `i` in a finite linearly ordered set. If
`a i` and `b i` differ in all coordinates and `a i` and `b j` agree in some coordinate for all
`i < j`, then there are at most `2 ^ r` indices. -/
theorem card_le_two_pow_of_skew {V I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    (a b : I → Fin r → V) (h1 : ∀ i k, a i k ≠ b i k) (h2 : ∀ i j, i < j → ∃ k, a i k = b j k) :
    Fintype.card I ≤ 2 ^ r := by
  classical
  -- different rational numbers for the vertices that occur
  let U : Finset V := univ.biUnion fun p : I × Fin r => {a p.1 p.2, b p.1 p.2}
  have haU : ∀ i k, a i k ∈ U := fun i k => mem_biUnion.2 ⟨(i, k), mem_univ _, by simp⟩
  have hbU : ∀ i k, b i k ∈ U := fun i k => mem_biUnion.2 ⟨(i, k), mem_univ _, by simp⟩
  let t : V → ℚ := fun x => if h : x ∈ U then ((U.equivFin ⟨x, h⟩ : ℕ) : ℚ) else 0
  have ht : ∀ x ∈ U, ∀ z ∈ U, t x = t z → x = z := by
    intro x hx z hz h
    simp only [t, hx, hz, dite_true, Nat.cast_inj] at h
    exact congrArg Subtype.val (U.equivFin.injective (Fin.ext h))
  have key := card_le_card_of_triangular (K := ℚ) (J := Finset (Fin r))
    (fun i (x : Fin r → ℚ) => ∏ k, (x k - t (b i k))) (fun S x => ∏ k ∈ S, x k)
    (fun i k => t (a i k)) (fun i => ?_) (fun i => ?_) fun i j hij => ?_
  · simpa using key
  · have : (fun x : Fin r → ℚ => ∏ k, (x k - t (b i k))) = ∑ S : Finset (Fin r),
        (∏ k ∈ univ \ S, (-t (b i k))) • fun x : Fin r → ℚ => ∏ k ∈ S, x k := by
      funext x
      simp only [sub_eq_add_neg, Finset.prod_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        powerset_univ]
      exact Finset.sum_congr rfl fun S _ => mul_comm _ _
    rw [this]
    exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)
  · exact Finset.prod_ne_zero_iff.2 fun k _ h =>
      h1 i k (ht _ (haU i k) _ (hbU i k) (sub_eq_zero.1 h))
  · obtain ⟨k, hk⟩ := h2 i j hij
    exact Finset.prod_eq_zero (mem_univ k) (sub_eq_zero.2 (congrArg t hk))

/-! ### Complexes defined by a relation -/

/-- Let `r` be a symmetric relation. The complex of the subsets of `W` whose elements are pairwise
related is `d`-collapsible if `k ≤ d` for all elements `v₀, …, v_{k-1}` and `u₀, …, u_{k-1}` of `W`
such that the `vᵢ` are pairwise related, `vᵢ` is not related to `uᵢ`, and `vᵢ` is related to `uⱼ`
for `i < j`. The condition on pairs includes pairs of equal elements. -/
theorem isCollapsible_setOf_forall_rel {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a)
    (W : Finset α) {d : ℕ}
    (h : ∀ (k : ℕ) (v u : Fin k → α), (∀ i, v i ∈ W) → (∀ i, u i ∈ W) → (∀ i j, r (v i) (v j)) →
      (∀ i, r (u i) (u i)) → (∀ i, ¬ r (v i) (u i)) → (∀ i j, i < j → r (v i) (u j)) → k ≤ d) :
    IsCollapsible d {s | s ⊆ W ∧ ∀ a ∈ s, ∀ b ∈ s, r a b} := by
  classical
  refine isCollapsible_of_isExclusionSequence_le
    (W.powerset.finite_toSet.subset fun s hs => by simpa using hs.1)
    (fun s t hts hs => ⟨hts.trans hs.1, fun a ha b hb => hs.2 a (hts ha) b (hts hb)⟩)
    fun k v τ hv => ?_
  have hlast : ∀ i, v i ∈ τ (Fin.last k) := fun i => hv.mem i _ (Fin.castSucc_lt_last i)
  have hτ := fun i => (hv.maximal i).prop
  have hu : ∀ i, ∃ u ∈ τ i.castSucc, ¬ r (v i) u := by
    intro i
    by_contra! hcon
    refine hv.notMem i ((hv.maximal i.castSucc).le_of_ge (y := insert (v i) (τ i.castSucc))
      ⟨?_, ?_⟩ (subset_insert _ _) (mem_insert_self _ _))
    · exact insert_subset ((hτ _).1 (hlast i)) (hτ _).1
    · have hvi := (hτ _).2 _ (hlast i) _ (hlast i)
      intro a ha b hb
      rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
      · exact hvi
      · exact hcon b hb
      · exact hr _ _ (hcon a ha)
      · exact (hτ _).2 a ha b hb
  choose u hu hvu using hu
  exact h k v u (fun i => (hτ _).1 (hlast i)) (fun i => (hτ _).1 (hu i))
    (fun i j => (hτ _).2 _ (hlast i) _ (hlast j)) (fun i => (hτ _).2 _ (hu i) _ (hu i)) hvu
    fun i j hij => (hτ _).2 _ (hv.mem i _ (Fin.castSucc_lt_castSucc_iff.2 hij)) _ (hu j)

section Graph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- **Independence complexes** (Proposition 3.3 of arXiv:1810.11802). Suppose that `k ≤ d` for all
vertices `v₀, …, v_{k-1}` and `u₀, …, u_{k-1}` of `G` such that no `vᵢ` and `vⱼ` are adjacent, `vᵢ`
and `uᵢ` are adjacent, and `vᵢ` and `uⱼ` are not adjacent for `i < j`. Then the complex of the
independent sets of `G` is `d`-collapsible. -/
theorem isCollapsible_indepSets {d : ℕ}
    (h : ∀ (k : ℕ) (v u : Fin k → V), (∀ i j, ¬ G.Adj (v i) (v j)) → (∀ i, G.Adj (v i) (u i)) →
      (∀ i j, i < j → ¬ G.Adj (v i) (u j)) → k ≤ d) :
    IsCollapsible d {s : Finset V | G.IsIndepSet s} := by
  convert isCollapsible_setOf_forall_rel (r := fun a b => ¬ G.Adj a b)
    (fun a b hab hba => hab hba.symm) univ fun k v u _ _ h1 _ h2 h3 =>
      h k v u h1 (fun i => not_not.1 (h2 i)) h3 using 1
  ext s
  rw [Set.mem_ofPred_eq, SimpleGraph.isIndepSet_iff, Set.mem_ofPred_eq,
    and_iff_right (subset_univ s)]
  refine ⟨fun hs a ha b hb hab => hs ha hb hab.ne hab, fun hs a ha b hb _ => hs a ha b hb⟩

/-- The independence complex of a graph with `n` vertices is `⌊n / 2⌋`-collapsible (Corollary 3.4 of
arXiv:1810.11802). -/
theorem isCollapsible_indepSets_half :
    IsCollapsible (Fintype.card V / 2) {s : Finset V | G.IsIndepSet s} := by
  refine isCollapsible_indepSets G fun k v u h1 h2 h3 => ?_
  have hne : ∀ i j, v i ≠ u j := fun i j hij => h1 j i (hij ▸ h2 j)
  have hv : Function.Injective v := by
    have key : ∀ i j, i < j → v i ≠ v j := fun i j hij heq => h3 i j hij (heq ▸ h2 j)
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    exacts [absurd hij (key i j hlt), rfl, absurd hij.symm (key j i hgt)]
  have hu : Function.Injective u := by
    have key : ∀ i j, i < j → u i ≠ u j := fun i j hij heq => h3 i j hij (heq ▸ h2 i)
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    exacts [absurd hij (key i j hlt), rfl, absurd hij.symm (key j i hgt)]
  have := Fintype.card_le_of_injective (Sum.elim v u) (hv.sumElim hu hne)
  rw [Fintype.card_sum, Fintype.card_fin] at this
  omega

end Graph

/-! ### Subfamilies with small covering number -/

variable {V : Type*}

/-- The set `C` is a **cover** of the family `F` if it meets every member of `F`. -/
def IsCover (F : Finset (Finset V)) (C : Finset V) : Prop := ∀ A ∈ F, ¬ Disjoint A C

/-- The **covering number** of the family `F`: the least size of a cover, and `⊤` if there is no
cover, that is, if the empty set is a member of `F`. -/
noncomputable def coveringNumber (F : Finset (Finset V)) : ℕ∞ :=
  ⨅ (C : Finset V) (_ : IsCover F C), (#C : ℕ∞)

theorem coveringNumber_le_iff {F : Finset (Finset V)} {p : ℕ} :
    coveringNumber F ≤ p ↔ ∃ C, IsCover F C ∧ #C ≤ p := by
  refine ⟨fun h => ?_, fun ⟨C, hC, hp⟩ => (iInf₂_le C hC).trans (by exact_mod_cast hp)⟩
  by_contra! hcon
  have h1 : ((p + 1 : ℕ) : ℕ∞) ≤ coveringNumber F := le_iInf₂ fun C hC => by
    exact_mod_cast hcon C hC
  have := h1.trans h
  norm_cast at this
  omega

/-- The complex of the subfamilies of `H` with covering number at most `p`. Its vertices are members
of `H`. -/
def coverComplex (H : Finset (Finset V)) (p : ℕ) : Set (Finset (Finset V)) :=
  {F | F ⊆ H ∧ coveringNumber F ≤ p}

theorem mem_coverComplex {H F : Finset (Finset V)} {p : ℕ} :
    F ∈ coverComplex H p ↔ F ⊆ H ∧ ∃ C, IsCover F C ∧ #C ≤ p :=
  and_congr_right fun _ => coveringNumber_le_iff

theorem isLowerSet_coverComplex (H : Finset (Finset V)) (p : ℕ) :
    IsLowerSet (coverComplex H p) := by
  intro F F' hF hFH
  obtain ⟨h1, C, hC, hp⟩ := mem_coverComplex.1 hFH
  exact mem_coverComplex.2 ⟨hF.trans h1, C, fun A hA => hC A (hF hA), hp⟩

/-- **Subfamilies with covering number at most `p`** (Theorem 1.2 of A. Lew, *Collapsibility of
simplicial complexes of hypergraphs*, arXiv:1810.11802). If all members of the finite family `H`
have at most `r` elements, then the complex of the subfamilies of `H` with covering number at most
`p` is `(C(r + p, r) - 1)`-collapsible. -/
theorem isCollapsible_coverComplex {H : Finset (Finset V)} {r : ℕ} (hH : ∀ A ∈ H, #A ≤ r) (p : ℕ) :
    IsCollapsible ((r + p).choose r - 1) (coverComplex H p) := by
  classical
  refine isCollapsible_of_isExclusionSequence_le
    (H.powerset.finite_toSet.subset fun s hs => by simpa using hs.1)
    (isLowerSet_coverComplex H p) fun k A F hA => ?_
  have hF := fun i => mem_coverComplex.1 (hA.maximal i).prop
  choose C hC hCp using fun i => (hF i).2
  have hAH : ∀ i, A i ∈ H := fun i => (hF (Fin.last k)).1 (hA.mem i _ (Fin.castSucc_lt_last i))
  have hdisj : ∀ i : Fin k, Disjoint (A i) (C i.castSucc) := by
    intro i
    by_contra hcon
    refine hA.notMem i ((hA.maximal i.castSucc).le_of_ge (y := insert (A i) (F i.castSucc))
      (mem_coverComplex.2 ⟨insert_subset (hAH i) (hF _).1, C i.castSucc, fun B hB => ?_, hCp _⟩)
      (subset_insert _ _) (mem_insert_self _ _))
    rcases mem_insert.1 hB with rfl | hB
    exacts [hcon, hC _ B hB]
  have key := card_le_choose_of_skew_of_card_le (I := Fin (k + 1)) (a := r) (b := p)
    (A := Fin.snoc (α := fun _ => Finset V) A ∅) (B := C) (fun i => ?_) hCp (fun i => ?_)
    fun i j hij => ?_
  · rw [Fintype.card_fin] at key
    omega
  · cases i using Fin.lastCases with
    | last => simp
    | cast i => simpa using hH _ (hAH i)
  · cases i using Fin.lastCases with
    | last => simp
    | cast i => simpa using hdisj i
  · cases i using Fin.lastCases with
    | last => exact absurd hij (not_lt.2 (Fin.le_last j))
    | cast i => simpa using hC j _ (hA.mem i j hij)

/-- The first step of a collapse: a complex with at least one face that is `d`-collapsible has a
face with at most `d` vertices that is contained in only one maximal face. -/
theorem IsCollapsible.exists_free_face_of_nonempty {α : Type*} {d : ℕ} {X : Set (Finset α)}
    (h : IsCollapsible d X) (hX : X.Nonempty) :
    ∃ σ τ, σ ⊆ τ ∧ τ ∈ X ∧ #σ ≤ d ∧ ∀ ρ ∈ X, σ ⊆ ρ → ρ ⊆ τ := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨X', ⟨σ, τ, h1, h2, h3, h4, -⟩, -⟩
  · exact absurd h hX.ne_empty
  · exact ⟨σ, τ, h1, h2, h3, h4⟩

/-- **The bound for the covering number is sharp** (Section 1 of arXiv:1810.11802). For the family
of all sets with `r` elements in a set with `r + p` elements, the complex of the subfamilies with
covering number at most `p` is the boundary of a simplex; it is `d`-collapsible only for
`d ≥ C(r + p, r) - 1`. -/
theorem isCollapsible_coverComplex_iff (r p d : ℕ) :
    IsCollapsible d (coverComplex (powersetCard r (univ : Finset (Fin (r + p)))) p) ↔
      (r + p).choose r - 1 ≤ d := by
  classical
  refine ⟨fun h => ?_, fun h =>
    (isCollapsible_coverComplex (fun A hA => (mem_powersetCard.1 hA).2.le) p).mono h⟩
  set H := powersetCard r (univ : Finset (Fin (r + p))) with hH
  have hcard : #H = (r + p).choose r := by simp [hH]
  have hface : ∀ F, F ⊂ H → F ∈ coverComplex H p := by
    intro F hF
    obtain ⟨B, hB, hBF⟩ := exists_of_ssubset hF
    have hBr : #B = r := (mem_powersetCard.1 hB).2
    refine mem_coverComplex.2 ⟨hF.1, Bᶜ, fun A hA hdis => hBF ?_, ?_⟩
    · rw [disjoint_compl_right_iff] at hdis
      rwa [← eq_of_subset_of_card_le hdis
        (by rw [hBr, (mem_powersetCard.1 (hF.1 hA)).2])]
    · rw [card_compl, Fintype.card_fin, hBr]
      omega
  have hnot : H ∉ coverComplex H p := by
    intro hcon
    obtain ⟨-, C, hC, hCp⟩ := mem_coverComplex.1 hcon
    obtain ⟨A, hA, hAr⟩ := exists_subset_card_eq (s := Cᶜ) (n := r) (by
      rw [card_compl, Fintype.card_fin]; omega)
    exact hC A (mem_powersetCard.2 ⟨subset_univ _, hAr⟩)
      (disjoint_left.2 fun x hx hx' => mem_compl.1 (hA hx) hx')
  by_contra hlt
  obtain ⟨σ, τ, hστ, hτ, hσ, hu⟩ := h.exists_free_face_of_nonempty
    ⟨∅, mem_coverComplex.2 ⟨empty_subset _, ∅, fun A hA => absurd hA (notMem_empty A), by simp⟩⟩
  obtain ⟨A, hA, hAτ⟩ := not_subset.1
    fun hHτ => hnot (Subset.antisymm hτ.1 hHτ ▸ hτ)
  refine hAτ (hu (insert A σ) (hface _ ⟨insert_subset hA (hστ.trans hτ.1), fun hcon => ?_⟩)
    (subset_insert _ _) (mem_insert_self _ _))
  have h1 := card_le_card hcon
  have h2 := card_insert_le A σ
  omega

/-! ### Pairwise intersecting subfamilies -/

/-- The complex of the subfamilies of `H` whose members have pairwise a common element. The
condition includes pairs of equal members, so the empty set is not a vertex. -/
def intersectingComplex (H : Finset (Finset V)) : Set (Finset (Finset V)) :=
  {F | F ⊆ H ∧ ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B}

theorem isLowerSet_intersectingComplex (H : Finset (Finset V)) :
    IsLowerSet (intersectingComplex H) :=
  fun _ _ h hF => ⟨h.trans hF.1, fun A hA B hB => hF.2 A (h hA) B (h hB)⟩

/-- The set pairs that belong to an exclusion sequence of `intersectingComplex H`: it suffices to
bound the number of the pairs `(A₀, B₀), …, (A_{k-1}, B_{k-1}), (B_{k-1}, A_{k-1}), …, (B₀, A₀)`. -/
theorem isCollapsible_intersectingComplex_of_forall {H : Finset (Finset V)} {d : ℕ}
    (h : ∀ (k : ℕ) (A B : Fin k ⊕ₗ (Fin k)ᵒᵈ → Finset V), (∀ i, A i ∈ H) → (∀ i, B i ∈ H) →
      (∀ i, Disjoint (A i) (B i)) → (∀ i j, i < j → ¬ Disjoint (A i) (B j)) → k ≤ d) :
    IsCollapsible d (intersectingComplex H) := by
  refine isCollapsible_setOf_forall_rel (r := fun A B : Finset V => ¬ Disjoint A B)
    (fun A B hAB hBA => hAB hBA.symm) H fun k A B hA hB h1 _ h2 h3 => ?_
  have h2' := fun i => not_not.1 (h2 i)
  refine h k (fun i => Sum.elim A (fun i => B (OrderDual.ofDual i)) (ofLex i))
    (fun i => Sum.elim B (fun i => A (OrderDual.ofDual i)) (ofLex i)) ?_ ?_ ?_ ?_
  · rintro (i | i)
    exacts [hA i, hB i]
  · rintro (i | i)
    exacts [hB i, hA i]
  · rintro (i | i)
    exacts [h2' i, (h2' i).symm]
  · rintro (i | i) (j | j) hij
    · exact h3 i j (Sum.Lex.inl_lt_inl_iff.1 hij)
    · exact h1 i j
    · exact absurd hij Sum.Lex.not_inr_lt_inl
    · exact fun hdis => h3 (OrderDual.ofDual j) (OrderDual.ofDual i)
        (OrderDual.ofDual_lt_ofDual.2 (Sum.Lex.inr_lt_inr_iff.1 hij)) hdis.symm

/-- **Pairwise intersecting subfamilies** (Theorem 1.3 of A. Lew, *Collapsibility of simplicial
complexes of hypergraphs*, arXiv:1810.11802). If all members of the finite family `H` have at most
`r` elements, then the complex of the pairwise intersecting subfamilies of `H` is
`C(2r, r) / 2`-collapsible. For `r ≥ 1` the number `C(2r, r)` is even
(`Nat.two_dvd_centralBinom_of_one_le`); for `r = 0` the quotient is rounded down to `0`. -/
theorem isCollapsible_intersectingComplex {H : Finset (Finset V)} {r : ℕ}
    (hH : ∀ A ∈ H, #A ≤ r) : IsCollapsible ((2 * r).choose r / 2) (intersectingComplex H) := by
  refine isCollapsible_intersectingComplex_of_forall fun k A B hA hB h1 h2 => ?_
  have := card_le_choose_of_skew_of_card_le (fun i => hH _ (hA i)) (fun i => hH _ (hB i)) h1 h2
  have hc : Fintype.card (Fin k ⊕ₗ (Fin k)ᵒᵈ) = k + k := by
    rw [Fintype.card_congr ofLex, Fintype.card_sum, Fintype.card_orderDual, Fintype.card_fin]
  rw [hc] at this
  rw [two_mul]
  omega

/-- If the family `H` is closed under an operation `c` such that `A` and `c A` are disjoint and
every other member of `H` meets `A`, then the complex of the pairwise intersecting subfamilies is
the boundary of a cross-polytope, and it is not `d`-collapsible for `2 d < |H|`. -/
theorem card_le_two_mul_of_isCollapsible_intersectingComplex {H : Finset (Finset V)}
    (c : Finset V → Finset V) (hne : ∀ A ∈ H, A.Nonempty) (hc : ∀ A ∈ H, c A ∈ H)
    (hdis : ∀ A ∈ H, Disjoint A (c A)) (huniq : ∀ A ∈ H, ∀ B ∈ H, Disjoint A B → B = c A) {d : ℕ}
    (h : IsCollapsible d (intersectingComplex H)) : #H ≤ 2 * d := by
  classical
  have hcc : ∀ A ∈ H, c (c A) = A := fun A hA => (huniq _ (hc A hA) A hA (hdis A hA).symm).symm
  obtain ⟨σ, τ, hστ, hτ, hσ, hu⟩ := h.exists_free_face_of_nonempty ⟨∅, empty_subset _, by simp⟩
  -- a member `A` outside `τ` with `c A ∉ σ` is impossible
  have key : ∀ A ∈ H, A ∉ τ → c A ∈ σ := by
    intro A hA hAτ
    by_contra hcA
    have hmeet : ∀ B ∈ σ, ¬ Disjoint A B := fun B hB hAB =>
      hcA (huniq A hA B (hτ.1 (hστ hB)) hAB ▸ hB)
    refine hAτ (hu (insert A σ) ⟨insert_subset hA (hστ.trans hτ.1), ?_⟩ (subset_insert _ _)
      (mem_insert_self _ _))
    intro B hB C hC
    rw [mem_insert] at hB hC
    rcases hB with rfl | hB <;> rcases hC with rfl | hC
    · exact fun h => (hne _ hA).ne_empty (disjoint_self.1 h)
    · exact hmeet C hC
    · exact fun h => hmeet B hB h.symm
    · exact hτ.2 B (hστ hB) C (hστ hC)
  have hsub : H ⊆ σ ∪ σ.image c := by
    intro A hA
    rw [mem_union, mem_image]
    by_cases hAτ : A ∈ τ
    · refine .inl (hcc A hA ▸ key (c A) (hc A hA) fun hcA => ?_)
      exact hτ.2 A hAτ _ hcA (hdis A hA)
    · exact .inr ⟨c A, key A hA hAτ, hcc A hA⟩
  calc #H ≤ #σ + #(σ.image c) := (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ 2 * d := by have := card_image_le (s := σ) (f := c); omega

/-- **The bound for intersecting families is sharp** (Section 1 of arXiv:1810.11802). For the family
of all sets with `r` elements in a set with `2r` elements, the complex of the pairwise intersecting
subfamilies is the boundary of a cross-polytope; it is `d`-collapsible only for
`d ≥ C(2r, r) / 2`. -/
theorem isCollapsible_intersectingComplex_iff (r d : ℕ) :
    IsCollapsible d (intersectingComplex (powersetCard r (univ : Finset (Fin (2 * r))))) ↔
      (2 * r).choose r / 2 ≤ d := by
  classical
  refine ⟨fun h => ?_, fun h =>
    (isCollapsible_intersectingComplex fun A hA => (mem_powersetCard.1 hA).2.le).mono h⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hmem : ∀ A : Finset (Fin (2 * r)), A ∈ powersetCard r univ ↔ #A = r := fun A => by
    simp [mem_powersetCard]
  have := card_le_two_mul_of_isCollapsible_intersectingComplex (fun A => Aᶜ)
    (fun A hA => card_pos.1 (by rw [(hmem A).1 hA]; exact hr))
    (fun A hA => (hmem _).2 (by rw [card_compl, Fintype.card_fin, (hmem A).1 hA]; omega))
    (fun A _ => disjoint_compl_right) (fun A hA B hB hAB => ?_) h
  · rw [card_powersetCard, card_univ, Fintype.card_fin] at this
    omega
  · refine eq_of_subset_of_card_le
      (fun x hx => mem_compl.2 fun hx' => disjoint_left.1 hAB hx' hx) ?_
    rw [card_compl, Fintype.card_fin, (hmem A).1 hA, (hmem B).1 hB]
    omega

/-! ### Partite hypergraphs -/

/-- **Pairwise intersecting subfamilies of partite hypergraphs** (Theorem 5.4 of arXiv:1810.11802).
Let the vertices be divided into `r ≥ 1` classes by the map `c`, and let every member of the finite
family `H` have exactly one vertex in every class. Then the complex of the pairwise intersecting
subfamilies of `H` is `2 ^ (r - 1)`-collapsible. -/
theorem isCollapsible_intersectingComplex_of_partite {H : Finset (Finset V)} {r : ℕ} (hr : 1 ≤ r)
    (c : V → Fin r) (hH : ∀ A ∈ H, ∀ k, ∃! x, x ∈ A ∧ c x = k) :
    IsCollapsible (2 ^ (r - 1)) (intersectingComplex H) := by
  refine isCollapsible_intersectingComplex_of_forall fun k A B hA hB h1 h2 => ?_
  choose a ha ha' using fun i => hH _ (hA i)
  choose b hb hb' using fun i => hH _ (hB i)
  have := card_le_two_pow_of_skew a b (fun i j hij => ?_) fun i j hij => ?_
  · have hc : Fintype.card (Fin k ⊕ₗ (Fin k)ᵒᵈ) = k + k := by
      rw [Fintype.card_congr ofLex, Fintype.card_sum, Fintype.card_orderDual, Fintype.card_fin]
    rw [hc] at this
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ] at this
    simp only [Nat.add_sub_cancel]
    omega
  · exact disjoint_left.1 (h1 i) (ha i j).1 (hij ▸ (hb i j).1)
  · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 (h2 i j hij)
    exact ⟨c x, (ha' i (c x) x ⟨hx, rfl⟩).symm.trans (hb' j (c x) x ⟨hx', rfl⟩)⟩

/-- **The bound for partite hypergraphs is sharp** (Section 5 of arXiv:1810.11802). For the complete
`r`-partite hypergraph with two vertices in every class, `r ≥ 1`, the complex of the pairwise
intersecting subfamilies is `d`-collapsible only for `d ≥ 2 ^ (r - 1)`. The members of the
hypergraph are the graphs of the functions from `Fin r` to `Bool`. -/
theorem isCollapsible_intersectingComplex_partite_iff {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    IsCollapsible d (intersectingComplex (univ.image fun f : Fin r → Bool =>
      univ.image fun k => (k, f k))) ↔ 2 ^ (r - 1) ≤ d := by
  classical
  set g : (Fin r → Bool) → Finset (Fin r × Bool) := fun f => univ.image fun k => (k, f k) with hg
  have hmem : ∀ f k b, (k, b) ∈ g f ↔ f k = b := fun f k b => by simp [hg]
  have hinj : Function.Injective g := fun f f' h => funext fun k =>
    ((hmem f' k (f k)).1 (h ▸ (hmem f k _).2 rfl)).symm
  refine ⟨fun h => ?_, fun h => (isCollapsible_intersectingComplex_of_partite hr Prod.fst
    fun A hA k => ?_).mono h⟩
  · have hdis : ∀ f f', Disjoint (g f) (g f') ↔ f' = fun k => !f k := by
      intro f f'
      rw [disjoint_left]
      refine ⟨fun h => funext fun k => ?_, ?_⟩
      · have := fun h' => h ((hmem f k _).2 rfl) ((hmem f' k _).2 h')
        cases h1 : f k <;> cases h2 : f' k <;> simp_all
      · rintro rfl ⟨k, b⟩ h1 h2
        rw [hmem] at h1 h2
        simp [h1] at h2
    have hcompl : ∀ f, univ \ g f = g fun k => !f k := by
      rintro f
      ext ⟨k, b⟩
      rw [mem_sdiff, and_iff_right (mem_univ _), hmem, hmem]
      cases f k <;> cases b <;> simp
    have := card_le_two_mul_of_isCollapsible_intersectingComplex (fun A => univ \ A) ?_ ?_ ?_ ?_ h
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] at this
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      rw [pow_succ] at this
      simp only [Nat.add_sub_cancel]
      omega
    · intro A hA
      obtain ⟨f, -, rfl⟩ := mem_image.1 hA
      exact ⟨(⟨0, hr⟩, f ⟨0, hr⟩), (hmem _ _ _).2 rfl⟩
    · intro A hA
      obtain ⟨f, -, rfl⟩ := mem_image.1 hA
      rw [hcompl]
      exact mem_image_of_mem _ (mem_univ _)
    · exact fun A _ => disjoint_sdiff
    · intro A hA B hB hAB
      obtain ⟨f, -, rfl⟩ := mem_image.1 hA
      obtain ⟨f', -, rfl⟩ := mem_image.1 hB
      rw [hcompl, (hdis f f').1 hAB]
  · obtain ⟨f, -, rfl⟩ := mem_image.1 hA
    refine ⟨(k, f k), ⟨(hmem _ _ _).2 rfl, rfl⟩, ?_⟩
    rintro ⟨k', b⟩ ⟨h1, rfl⟩
    rw [hmem] at h1
    rw [h1]

end TopComb.Leray
