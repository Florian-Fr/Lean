module

public import TopComb.Leray.SkewSetPairs
public import TopComb.Leray.Wegner

/-!
# The upper bound theorem for `d`-collapsible complexes and for convex sets

Let `X` be a `d`-collapsible complex on `n` vertices whose faces have at most `d + r` vertices. For
every `e ≥ 0` the number of faces with `d + 1 + e` vertices is at most `∑ j < r, C(j, e) · C(n - 1 -
j, d)` (`TopComb.Leray.IsCollapsible.ncard_faces_le`). For `e = 0` this is `C(n, d + 1) - C(n - r, d
+ 1)` (`TopComb.Leray.IsCollapsible.ncard_faces_succ_add_choose_le`). By Wegner's theorem the bounds
hold for the nerve of `n` convex sets in a real vector space of dimension `d` such that no point
lies in more than `d + r` of the sets (`TopComb.Leray.ncard_faces_nerveFaces_le_of_convex`).

Every `d`-collapse is a sequence of collapses that remove the faces between a face `σ` with exactly
`d` vertices and the facet `τ` that contains it, and of deletions of facets with fewer than `d`
vertices (`TopComb.Leray.IsElementaryCollapse.exists_steps`). The pairs `(σ, τ)` of a collapsing
sequence form a skew system of set pairs `(σ, V ∖ τ)`, and the skew version of Bollobás's theorem
(`TopComb.Leray.card_le_choose_of_skew`) bounds the number of pairs with `|τ| > d + j` by `C(n - 1 -
j, d)`.

## References

* G. Kalai, *Intersection patterns of convex sets*, Israel J. Math. 48 (1984), 161–174.
* J. Eckhoff, *An upper-bound theorem for families of convex sets*, Geom. Dedicata 19 (1985),
  217–227.
* N. Alon, G. Kalai, *A simple proof of the upper bound theorem*, European J. Combin. 6 (1985),
  211–214.
-/

@[expose] public section

noncomputable section

open Finset Module TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*}

/-! ### Refinement of collapses -/

/-- A step of a refined `d`-collapsing sequence: an elementary `d`-collapse at a pair `σ ⊆ τ`, where
`σ` has exactly `d` vertices or `σ = τ` has fewer than `d` vertices. -/
def IsCollapseStep (d : ℕ) (S S' : Set (Finset α)) : Prop :=
  ∃ σ τ, σ ⊆ τ ∧ τ ∈ S ∧ (#σ = d ∨ σ = τ ∧ #σ < d) ∧ (∀ ρ ∈ S, σ ⊆ ρ → ρ ⊆ τ) ∧
    S' = {ρ | ρ ∈ S ∧ ¬ σ ⊆ ρ}

theorem IsCollapseStep.isLowerSet {d : ℕ} {S S' : Set (Finset α)} (h : IsCollapseStep d S S')
    (hS : IsLowerSet S) : IsLowerSet S' := by
  obtain ⟨σ, τ, -, -, -, -, rfl⟩ := h
  exact fun _ _ hba ha => ⟨hS hba ha.1, fun h => ha.2 (h.trans hba)⟩

/-- **Refinement of elementary collapses.** Every elementary `d`-collapse is a sequence of steps
that remove the faces between a face with exactly `d` vertices and its facet, or a facet with fewer
than `d` vertices. -/
theorem IsElementaryCollapse.exists_steps {d : ℕ} {S S' : Set (Finset α)} (hS : IsLowerSet S)
    (h : IsElementaryCollapse d S S') : Relation.ReflTransGen (IsCollapseStep d) S S' := by
  classical
  obtain ⟨σ, τ, hστ, hτ, hc, hu, rfl⟩ := h
  induction hn : #τ - #σ using Nat.strong_induction_on generalizing S σ τ with
  | _ n ih =>
  subst hn
  by_cases hd : #σ = d
  · exact .single ⟨σ, τ, hστ, hτ, .inl hd, hu, rfl⟩
  by_cases heq : σ = τ
  · exact .single ⟨σ, τ, hστ, hτ, .inr ⟨heq, lt_of_le_of_ne hc hd⟩, hu, rfl⟩
  obtain ⟨v, hvτ, hvσ⟩ := exists_of_ssubset (hστ.ssubset_of_ne heq)
  have hσ1 := card_insert_of_notMem hvσ
  have hτ1 := card_erase_of_mem hvτ
  have hlt := card_lt_card (hστ.ssubset_of_ne heq)
  -- first the faces with `v`, then the faces without `v`
  have h1 := ih (#τ - #(insert v σ)) (by omega) hS (insert v σ) τ (insert_subset hvτ hστ) hτ
    (by omega) (fun ρ hρ h => hu ρ hρ ((subset_insert v σ).trans h)) rfl
  have hS1 : IsLowerSet {ρ | ρ ∈ S ∧ ¬ insert v σ ⊆ ρ} := fun _ _ hba ha =>
    ⟨hS hba ha.1, fun h => ha.2 (h.trans hba)⟩
  have hστ' : σ ⊆ τ.erase v := fun x hx => mem_erase.2 ⟨fun h => hvσ (h ▸ hx), hστ hx⟩
  have h2 := ih (#(τ.erase v) - #σ) (by omega) hS1 σ (τ.erase v) hστ'
    ⟨hS (erase_subset v τ) hτ, fun h => notMem_erase v τ (h (mem_insert_self v σ))⟩ hc
    (fun ρ hρ h => fun x hx => mem_erase.2
      ⟨fun hxv => hρ.2 (insert_subset (hxv ▸ hx) h), hu ρ hρ.1 h hx⟩) rfl
  refine h1.trans ?_
  convert h2 using 1
  ext ρ
  exact ⟨fun h => ⟨⟨h.1, fun h' => h.2 ((subset_insert v σ).trans h')⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem IsCollapsible.exists_steps {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    (h : IsCollapsible d S) : Relation.ReflTransGen (IsCollapseStep d) S ∅ := by
  unfold IsCollapsible at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hstep _ ih => exact (hstep.exists_steps hS).trans (ih (hstep.isLowerSet hS))

/-! ### The pairs of a collapsing sequence -/

variable [Fintype α]

theorem finite_faces (X : Set (Finset α)) (n : ℕ) : (faces X n).Finite := Set.toFinite _

theorem ncard_faces_le_choose (X : Set (Finset α)) (n : ℕ) :
    (faces X n).ncard ≤ (Fintype.card α).choose n := by
  rw [← card_univ, ← card_powersetCard, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun s hs => mem_coe.2 (mem_powersetCard.2 ⟨subset_univ s, hs.2⟩))
    (Finset.finite_toSet _)

omit [Fintype α] in
/-- The number of sets with `d + k` elements between a set with `d` elements and `τ`. -/
theorem ncard_between_le {σ τ : Finset α} {d k : ℕ} (hσ : #σ = d) (hστ : σ ⊆ τ) :
    {ρ : Finset α | (σ ⊆ ρ ∧ ρ ⊆ τ) ∧ #ρ = d + k}.ncard ≤ (#τ - d).choose k := by
  classical
  rw [← hσ, ← card_sdiff_of_subset hστ, ← card_powersetCard,
    ← Set.ncard_coe_finset (powersetCard k (τ \ σ))]
  refine Set.ncard_le_ncard_of_injOn (· \ σ) (fun ρ hρ => ?_) (fun ρ hρ ρ' hρ' h => ?_)
    (Finset.finite_toSet _)
  · refine mem_coe.2 (mem_powersetCard.2 ⟨sdiff_subset_sdiff hρ.1.2 (Subset.refl σ), ?_⟩)
    rw [card_sdiff_of_subset hρ.1.1, hρ.2, Nat.add_sub_cancel_left]
  · rw [← sdiff_union_of_subset hρ.1.1, ← sdiff_union_of_subset hρ'.1.1]
    exact congrArg (· ∪ σ) h

/-- **The pairs of a collapsing sequence.** For a `d`-collapsible complex there is a list of pairs
`(σ, τ)` of faces, where `σ ⊆ τ` has `d` vertices, such that a face `σ` is not contained in any of
the later faces `τ`, and such that the number of faces with `d + 1 + e` vertices is at most the sum
of the numbers `C(|τ| - d, e + 1)`. -/
theorem IsCollapsible.exists_list {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    (h : IsCollapsible d S) : ∃ l : List (Finset α × Finset α),
      l.Pairwise (fun p q => ¬ p.1 ⊆ q.2) ∧ (∀ p ∈ l, p.1 ⊆ p.2 ∧ #p.1 = d ∧ p.2 ∈ S) ∧
      ∀ e, (faces S (d + 1 + e)).ncard ≤ (l.map fun p => (#p.2 - d).choose (e + 1)).sum := by
  classical
  replace h := h.exists_steps hS
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨[], List.Pairwise.nil, by simp, fun e => ?_⟩
    have h0 : faces (∅ : Set (Finset α)) (d + 1 + e) = ∅ := by
      ext s
      simp [faces]
    simp [h0]
  | @head S S' hstep _ ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih (hstep.isLowerSet hS)
    obtain ⟨σ, τ, hστ, hτ, hc, hu, rfl⟩ := hstep
    rcases hc with hc | ⟨rfl, hc⟩
    · refine ⟨(σ, τ) :: l, List.pairwise_cons.2 ⟨fun q hq => (h2 q hq).2.2.2, h1⟩, ?_, fun e => ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨hστ, hc, hτ⟩
        · exact ⟨(h2 p hp).1, (h2 p hp).2.1, (h2 p hp).2.2.1⟩
      · rw [List.map_cons, List.sum_cons, add_comm ((#τ - d).choose (e + 1))]
        have hsub : faces S (d + 1 + e) ⊆ faces {ρ | ρ ∈ S ∧ ¬ σ ⊆ ρ} (d + 1 + e) ∪
            {ρ | (σ ⊆ ρ ∧ ρ ⊆ τ) ∧ #ρ = d + (e + 1)} := by
          intro ρ hρ
          by_cases h : σ ⊆ ρ
          · exact .inr ⟨⟨h, hu ρ hρ.1 h⟩, by rw [hρ.2]; omega⟩
          · exact .inl ⟨⟨hρ.1, h⟩, hρ.2⟩
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
          (Nat.add_le_add (h3 e) (ncard_between_le hc hστ)))
    · refine ⟨l, h1, fun p hp => ⟨(h2 p hp).1, (h2 p hp).2.1, (h2 p hp).2.2.1⟩, fun e => ?_⟩
      refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (h3 e)
      intro ρ hρ
      refine ⟨⟨hρ.1, fun h => ?_⟩, hρ.2⟩
      have := card_le_card (hu ρ hρ.1 h)
      have := hρ.2
      omega

/-- The number of pairs `(σ, τ)` of a collapsing sequence such that `τ` has more than `d + j`
elements is at most `C(n - 1 - j, d)`, by the skew version of Bollobás's theorem. -/
theorem length_filter_le_choose {d j : ℕ} {l : List (Finset α × Finset α)}
    (h1 : l.Pairwise fun p q => ¬ p.1 ⊆ q.2) (h2 : ∀ p ∈ l, p.1 ⊆ p.2 ∧ #p.1 = d) :
    (l.filter fun p => decide (j < #p.2 - d)).length ≤ (Fintype.card α - 1 - j).choose d := by
  classical
  set l' := l.filter fun p => decide (j < #p.2 - d) with hl'
  have hmem : ∀ p ∈ l', p ∈ l ∧ j < #p.2 - d := fun p hp => by
    rw [hl', List.mem_filter] at hp
    exact ⟨hp.1, of_decide_eq_true hp.2⟩
  rcases Nat.eq_zero_or_pos l'.length with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hn : d + j + 1 ≤ Fintype.card α := by
    have h3 := (hmem _ (List.getElem_mem hpos)).2
    have h4 := card_le_univ (l'[0]).2
    omega
  have key := card_le_choose_of_skew (I := Fin l'.length) (A := fun i => (l'[i]).1)
    (B := fun i => univ \ (l'[i]).2) (a := d) (b := Fintype.card α - 1 - j - d)
    (fun i => (h2 _ (hmem _ (List.getElem_mem i.2)).1).2) (fun i => ?_) (fun i => ?_)
    fun i k hik hdisj => ?_
  · rwa [Fintype.card_fin, show d + (Fintype.card α - 1 - j - d) = Fintype.card α - 1 - j by
      omega] at key
  · have h3 := (hmem _ (List.getElem_mem i.2)).2
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    change Fintype.card α - #(l'[(i : ℕ)]).2 ≤ _
    omega
  · exact disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2
      ((h2 _ (hmem _ (List.getElem_mem i.2)).1).1 hx)
  · refine List.pairwise_iff_getElem.1 (h1.filter _) i k i.2 k.2 hik fun x hx => ?_
    by_contra hx'
    exact disjoint_left.1 hdisj hx (mem_sdiff.2 ⟨mem_univ x, hx'⟩)

/-- A binomial coefficient as the sum of the binomial coefficients in a column. -/
theorem sum_range_choose_eq (m r e : ℕ) (hm : m ≤ r) :
    ∑ j ∈ range r, (if j < m then j.choose e else 0) = m.choose (e + 1) := by
  rw [← Finset.sum_filter, show (range r).filter (· < m) = range m by
    ext j; simp only [mem_filter, mem_range]; omega]
  clear hm
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

/-! ### The upper bound theorem -/

/-- **The upper bound theorem for `d`-collapsible complexes** (G. Kalai, *Intersection patterns of
convex sets* (1984); J. Eckhoff, *An upper-bound theorem for families of convex sets* (1985)). Let
`S` be a `d`-collapsible complex on `n` vertices whose faces have at most `d + r` vertices. Then for
every `e` the number of faces with `d + 1 + e` vertices is at most `∑ j < r, C(j, e) · C(n - 1 - j,
d)`. -/
theorem IsCollapsible.ncard_faces_le {d r : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    (h : IsCollapsible d S) (hr : ∀ s ∈ S, #s ≤ d + r) (e : ℕ) :
    (faces S (d + 1 + e)).ncard ≤
      ∑ j ∈ range r, j.choose e * (Fintype.card α - 1 - j).choose d := by
  classical
  obtain ⟨l, h1, h2, h3⟩ := h.exists_list hS
  refine (h3 e).trans ?_
  have h4 : ∀ l' : List (Finset α × Finset α), (∀ p ∈ l', #p.2 ≤ d + r) →
      (l'.map fun p => (#p.2 - d).choose (e + 1)).sum =
        ∑ j ∈ range r, j.choose e * (l'.filter fun p => decide (j < #p.2 - d)).length := by
    intro l' hl'
    induction l' with
    | nil => simp
    | cons p l' ih =>
      have h5 := hl' p List.mem_cons_self
      rw [List.map_cons, List.sum_cons, ih fun q hq => hl' q (List.mem_cons_of_mem _ hq),
        ← sum_range_choose_eq (#p.2 - d) r e (by omega), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j < #p.2 - d
      · rw [List.filter_cons_of_pos (by simpa using hj), List.length_cons, ite_eq_left hj]
        ring
      · rw [List.filter_cons_of_neg (by simpa using hj), ite_eq_right hj, zero_add]
  rw [h4 l fun p hp => hr _ (h2 p hp).2.2]
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _
    (length_filter_le_choose h1 fun p hp => ⟨(h2 p hp).1, (h2 p hp).2.1⟩)

/-- **The upper bound theorem for `d`-collapsible complexes**, for the faces with `d + 1` vertices.
A `d`-collapsible complex on `n` vertices whose faces have at most `d + r` vertices has at most
`C(n, d + 1) - C(n - r, d + 1)` faces with `d + 1` vertices. -/
theorem IsCollapsible.ncard_faces_succ_add_choose_le {d r : ℕ} {S : Set (Finset α)}
    (hS : IsLowerSet S) (h : IsCollapsible d S) (hr : ∀ s ∈ S, #s ≤ d + r)
    (hrn : r ≤ Fintype.card α) :
    (faces S (d + 1)).ncard + (Fintype.card α - r).choose (d + 1) ≤
      (Fintype.card α).choose (d + 1) := by
  have h1 := h.ncard_faces_le hS hr 0
  have h2 : ∀ r ≤ Fintype.card α, ∑ j ∈ range r, j.choose 0 * (Fintype.card α - 1 - j).choose d +
      (Fintype.card α - r).choose (d + 1) = (Fintype.card α).choose (d + 1) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← ih (by omega), sum_range_succ, Nat.choose_zero_right, one_mul, add_assoc]
      congr 1
      rw [show Fintype.card α - r = Fintype.card α - 1 - r + 1 by omega, Nat.choose_succ_succ,
        show Fintype.card α - (r + 1) = Fintype.card α - 1 - r by omega]
  rw [← h2 r hrn]
  exact Nat.add_le_add_right h1 _

/-- **The upper bound theorem for families of convex sets** (G. Kalai, *Intersection patterns of
convex sets* (1984); J. Eckhoff, *An upper-bound theorem for families of convex sets* (1985)). Let
`U i` be `n` convex sets in a real vector space of dimension `d` such that no point lies in more
than `d + r` of them. Then for every `e` at most `∑ j < r, C(j, e) · C(n - 1 - j, d)` of the
families of `d + 1 + e` of the sets have a common point. -/
theorem ncard_faces_nerveFaces_le_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {U : ι → Set E} (hU : ∀ i, Convex ℝ (U i))
    {r : ℕ} (hr : ∀ x, {i | x ∈ U i}.ncard ≤ finrank ℝ E + r) (e : ℕ) :
    {s : Finset ι | #s = finrank ℝ E + 1 + e ∧ (⋂ i ∈ s, U i).Nonempty}.ncard ≤
      ∑ j ∈ range r, j.choose e * (Fintype.card ι - 1 - j).choose (finrank ℝ E) := by
  have hset : {s : Finset ι | #s = finrank ℝ E + 1 + e ∧ (⋂ i ∈ s, U i).Nonempty} =
      faces (nerveFaces U) (finrank ℝ E + 1 + e) := by
    ext s
    exact and_comm
  rw [hset]
  refine (isCollapsible_nerveFaces_of_convex hU).ncard_faces_le (isLowerSet_nerveFaces U) ?_ e
  rintro s ⟨x, hx⟩
  refine le_trans ?_ (hr x)
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun i hi => Set.mem_iInter₂.1 hx i hi) (Set.toFinite _)

end TopComb.Leray
