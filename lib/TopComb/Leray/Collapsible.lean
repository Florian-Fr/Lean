module

public import TopComb.Leray.Basic

/-!
# Collapsible complexes are Leray

An *elementary `d`-collapse* of a simplicial complex `S` removes all faces that contain a face `σ`
with at most `d` vertices, where `σ` lies in a unique maximal face `τ`. A complex is `d`-collapsible
if a sequence of elementary `d`-collapses ends with the complex without faces. Here the empty set is
a face, so `σ = ∅` is allowed; it is the last step, from a simplex to the complex without faces, and
the `0`-collapsible complexes are the simplices.

* `TopComb.Leray.IsElementaryCollapse d S S'`, `TopComb.Leray.IsCollapsible d S`;
* `TopComb.Leray.acyc_of_matched`: if the difference of two complexes is closed under adding and
  removing a vertex `v`, then homology vanishes for the larger one where it vanishes for the
  smaller one;
* `TopComb.Leray.IsCollapsible.induced`: induced subcomplexes of `d`-collapsible complexes are
  `d`-collapsible;
* `TopComb.Leray.IsCollapsible.isLeray`: **`d`-collapsible complexes are `d`-Leray** over every
  commutative ring (Wegner).

## References

* G. Wegner, *d-collapsing and nerves of families of convex sets*, Arch. Math. 26 (1975), 317–321.
* M. Tancer, *Intersection patterns of convex sets via simplicial complexes: a survey*,
  arXiv:1102.0417, Section 2.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*}

/-- An elementary `d`-collapse from `S` to `S'`: for a face `σ` with at most `d` vertices and a face
`τ ⊇ σ` that contains every face containing `σ`, all faces containing `σ` are removed. -/
def IsElementaryCollapse (d : ℕ) (S S' : Set (Finset α)) : Prop :=
  ∃ σ τ, σ ⊆ τ ∧ τ ∈ S ∧ #σ ≤ d ∧ (∀ ρ ∈ S, σ ⊆ ρ → ρ ⊆ τ) ∧ S' = {ρ | ρ ∈ S ∧ ¬ σ ⊆ ρ}

/-- A complex is **`d`-collapsible** if a sequence of elementary `d`-collapses ends with the complex
without faces. This is Wegner's notion and differs from `PreAbstractSimplicialComplex.Collapsible`,
the reduction to a point by elementary collapses at free faces. For example, two points without an
edge are `1`-collapsible, and every finite complex whose faces have at most `d` vertices is
`d`-collapsible. -/
def IsCollapsible (d : ℕ) (S : Set (Finset α)) : Prop :=
  Relation.ReflTransGen (IsElementaryCollapse d) S ∅

theorem IsElementaryCollapse.isLowerSet {d : ℕ} {S S' : Set (Finset α)}
    (h : IsElementaryCollapse d S S') (hS : IsLowerSet S) : IsLowerSet S' := by
  obtain ⟨σ, τ, -, -, -, -, rfl⟩ := h
  exact fun _ _ hba ha => ⟨hS hba ha.1, fun h => ha.2 (h.trans hba)⟩

theorem IsElementaryCollapse.mono {d d' : ℕ} (hd : d ≤ d') {S S' : Set (Finset α)}
    (h : IsElementaryCollapse d S S') : IsElementaryCollapse d' S S' := by
  obtain ⟨σ, τ, h1, h2, h3, h4⟩ := h
  exact ⟨σ, τ, h1, h2, h3.trans hd, h4⟩

theorem IsCollapsible.mono {d d' : ℕ} (hd : d ≤ d') {S : Set (Finset α)} (h : IsCollapsible d S) :
    IsCollapsible d' S :=
  Relation.ReflTransGen.mono (r := IsElementaryCollapse d) (p := IsElementaryCollapse d')
    (fun _ _ => IsElementaryCollapse.mono hd) _ _ h

/-- The simplex on `τ` is `d`-collapsible for every `d`. -/
theorem isCollapsible_simplex (d : ℕ) (τ : Finset α) : IsCollapsible d {ρ | ρ ⊆ τ} := by
  refine Relation.ReflTransGen.single ⟨∅, τ, empty_subset τ, Subset.refl τ, by simp,
    fun ρ hρ _ => hρ, ?_⟩
  ext ρ
  simp

/-- A collapse induces a collapse or the identity on every induced subcomplex. -/
theorem IsElementaryCollapse.induced {d : ℕ} {S S' : Set (Finset α)} (hS : IsLowerSet S)
    (h : IsElementaryCollapse d S S') (W : Finset α) :
    IsElementaryCollapse d (induced S W) (Leray.induced S' W) ∨
      Leray.induced S' W = Leray.induced S W := by
  classical
  obtain ⟨σ, τ, hστ, hτ, hc, hu, rfl⟩ := h
  by_cases hW : σ ⊆ W
  · refine .inl ⟨σ, τ ∩ W, subset_inter hστ hW, ⟨hS inter_subset_left hτ, inter_subset_right⟩, hc,
      fun ρ hρ hσρ => subset_inter (hu ρ hρ.1 hσρ) hρ.2, ?_⟩
    ext ρ
    simp only [mem_induced, Set.mem_ofPred_eq]
    tauto
  · refine .inr ?_
    ext ρ
    simp only [mem_induced, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => hW (h'.trans h.2)⟩, h.2⟩⟩

/-- Induced subcomplexes of `d`-collapsible complexes are `d`-collapsible. -/
theorem IsCollapsible.induced {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    (h : IsCollapsible d S) (W : Finset α) : IsCollapsible d (induced S W) := by
  have h0 : Leray.induced (∅ : Set (Finset α)) W = ∅ :=
    Set.eq_empty_of_forall_notMem fun s hs => hs.1
  unfold IsCollapsible at h ⊢
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rw [h0]
  | head hstep _ ih =>
    rcases hstep.induced hS W with h | h
    · exact Relation.ReflTransGen.head h (ih (hstep.isLowerSet hS))
    · rw [← h]
      exact ih (hstep.isLowerSet hS)

variable [LinearOrder α] {R : Type*} [CommRing R]

/-- **Matching with a vertex.** Let `S' ⊆ S` be complexes such that the family `S ∖ S'` is closed
under adding and under removing the vertex `v`. If `S'` has no reduced homology in a degree, then
`S` has none in this degree. -/
theorem acyc_of_matched {S S' : Set (Finset α)} (hS : IsLowerSet S) (hS' : IsLowerSet S')
    (hsub : S' ⊆ S) {v : α}
    (hins : ∀ s ∈ S, s ∉ S' → insert v s ∈ S)
    (hdel : ∀ s, v ∉ s → insert v s ∈ S → insert v s ∉ S' → s ∉ S') {n : ℕ} (h : Acyc R S' n) :
    Acyc R S n := by
  classical
  intro z hz hbz
  have hS'' : ∀ s ∈ S', ∀ t ⊆ s, t ∈ S' := isLowerSet_iff_forall_subset.1 hS'
  obtain ⟨z₀, z₁, rfl, h₀, h₁⟩ := exists_add_cone R v z
  have hz' := (supp_iff R).1 hz
  have hv₀ : Avoids R v z₀ := fun s hs => (h₀ s hs).2
  have hv₁ : Avoids R v z₁ := fun s hs => (h₁ s hs).2
  -- the part `b` of `z₀` outside `S'`
  let b := z₀.filter (· ∉ S')
  have hb : ∀ s, b s ≠ 0 → s ∉ S' ∧ z₀ s ≠ 0 := fun s hs => by
    simp only [b, Finsupp.filter_apply] at hs
    split_ifs at hs with h
    · exact absurd rfl hs
    · exact ⟨h, hs⟩
  let a := z₀ - b
  have ha : ∀ s, a s ≠ 0 → s ∈ S' ∧ z₀ s ≠ 0 := fun s hs => by
    simp only [a, b, Finsupp.sub_apply, Finsupp.filter_apply] at hs
    split_ifs at hs with h
    · exact ⟨h, by simpa using hs⟩
    · exact absurd (sub_self _) hs
  have hab : z₀ = a + b := by simp [a]
  have hvb : Avoids R v b := fun s hs => hv₀ s (hb s hs).2
  have hva : Avoids R v a := fun s hs => hv₀ s (ha s hs).2
  have hsb : supp R S n b := (supp_iff R).2 fun s hs => hz' s (h₀ s (hb s hs).2).1
  have hsa : supp R S' n a := (supp_iff R).2 fun s hs =>
    ⟨(ha s hs).1, (hz' s (h₀ s (ha s hs).2).1).2⟩
  have hcb : supp R S (n + 1) (cone R v b) := (supp_iff R).2 fun s hs => by
    obtain ⟨t, ht, hv, rfl⟩ := exists_of_cone_apply_ne_zero R hs
    obtain ⟨h1, h2⟩ := (supp_iff R).1 hsb t ht
    exact ⟨hins t h1 (hb t ht).1, by rw [card_insert_of_notMem hv, h2]⟩
  -- the cycle `a - v * ∂a` is homologous to `z` and lies in `S'`
  have hbz' : bd R z₀ + z₁ = 0 := by
    rw [bd_add_cone] at hbz
    exact (eq_zero_of_add_cone_eq_zero R (Avoids.add R (avoids_bd R hv₀) hv₁)
      (Avoids.neg R (avoids_bd R hv₁)) hbz).1
  have hz1 : z₁ = -bd R a - bd R b := by
    rw [hab, map_add] at hbz'
    rw [← sub_eq_zero, ← hbz']
    abel
  clear_value a b
  have key : a - cone R v (bd R a) = z₀ + cone R v z₁ - bd R (cone R v b) := by
    simp only [bd_cone_eq, hz1, hab, map_sub, map_neg]
    abel
  have hsupp : supp R S' n (a - cone R v (bd R a)) := by
    rw [supp_iff]
    intro s hs
    have h1 : a s ≠ 0 ∨ cone R v (bd R a) s ≠ 0 := by
      by_contra h2
      push Not at h2
      exact hs (by rw [Finsupp.sub_apply, h2.1, h2.2, sub_zero])
    rcases h1 with h1 | h1
    · exact (supp_iff R).1 hsa s h1
    · obtain ⟨t, ht, hv, rfl⟩ := exists_of_cone_apply_ne_zero R h1
      have h2 : supp R S n (z₀ + cone R v z₁ - bd R (cone R v b)) :=
        supp_sub R hz (supp_bd R (isLowerSet_iff_forall_subset.1 hS) hcb)
      obtain ⟨h3, h4⟩ := (supp_iff R).1 h2 _ (key ▸ hs)
      refine ⟨?_, h4⟩
      by_contra h5
      refine hdel t hv h3 h5 ?_
      cases n with
      | zero => simp at h4
      | succ n => exact ((supp_iff R).1 (supp_bd R hS'' hsa) t ht).1
  obtain ⟨y, hy, hyz⟩ := h _ hsupp (by
    rw [map_sub, bd_cone_eq, bd_bd, map_zero, sub_zero, sub_self])
  refine ⟨y + cone R v b, supp_add R (supp_mono R hsub hy) hcb, ?_⟩
  rw [map_add, hyz, key]
  abel

/-- An elementary `d`-collapse does not create homology in degrees at least `d`. -/
theorem IsElementaryCollapse.acyc {d : ℕ} {S S' : Set (Finset α)} (hS : IsLowerSet S)
    (h : IsElementaryCollapse d S S') {n : ℕ} (hn : d < n) (hA : Acyc R S' n) : Acyc R S n := by
  classical
  have hS' := h.isLowerSet hS
  obtain ⟨σ, τ, hστ, hτ, hc, hu, rfl⟩ := h
  rcases hστ.eq_or_ssubset with rfl | hlt
  · intro z hz hbz
    obtain ⟨y, hy, hyz⟩ := hA z ((supp_iff R).2 fun s hs => by
      obtain ⟨h1, h2⟩ := (supp_iff R).1 hz s hs
      refine ⟨⟨h1, fun h3 => ?_⟩, h2⟩
      have := card_le_card (hu s h1 h3)
      omega) hbz
    exact ⟨y, supp_mono R (Set.sep_subset _ _) hy, hyz⟩
  · obtain ⟨v, hvτ, hvσ⟩ := exists_of_ssubset hlt
    refine acyc_of_matched hS hS' (fun s hs => hs.1) (v := v) (fun s hs hs' => ?_)
      (fun s _ hs hs' h => ?_) hA
    · have h1 : σ ⊆ s := by
        by_contra h1
        exact hs' ⟨hs, h1⟩
      exact hS (insert_subset hvτ (hu s hs h1)) hτ
    · refine hs' ⟨hs, fun h1 => h.2 fun x hx => ?_⟩
      exact (mem_insert.1 (h1 hx)).resolve_left fun h2 => hvσ (h2 ▸ hx)

/-- **Wegner's theorem**: a `d`-collapsible complex is `d`-Leray, over every commutative ring
(G. Wegner, *d-collapsing and nerves of families of convex sets* (1975); see arXiv:1102.0417,
Section 2). -/
theorem IsCollapsible.isLeray {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    (h : IsCollapsible d S) : IsLeray R d S := by
  rw [isLeray_iff_acyc]
  intro W n hn
  have hL := isLowerSet_induced hS W
  replace h := h.induced hS W
  generalize Leray.induced S W = T at h hL
  unfold IsCollapsible at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact acyc_of_card_ne fun s hs => absurd hs (Set.notMem_empty s)
  | head hstep _ ih => exact hstep.acyc hL hn (ih (hstep.isLowerSet hL))

end TopComb.Leray
