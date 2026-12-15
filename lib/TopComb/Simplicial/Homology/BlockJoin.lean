module

public import TopComb.Simplicial.Homology.Join

@[expose] public section

/-!
# Joins of chains on two blocks of a linear order

Chains are the set-indexed chains of `TopComb.SetChain` on a linearly ordered vertex type `β`:
a face `s` stands for the simplex with the vertices of `s` in increasing order.

* `bjoin R x y`: the join `x ⋆ y = ∑_{s, t} x(s) y(t) (s ∪ t)` of two chains, a bilinear map;
* `bd_bjoin`: if every face of `x` has `m` vertices and lies below every face of `y`, then
  `∂(x ⋆ y) = ∂x ⋆ y + (-1)^m x ⋆ ∂y`;
* `bjoin_apply_union`: for chains on two disjoint blocks `A`, `B`, `(x ⋆ y)(s ∪ t) = x(s) y(t)`
  for `s ⊆ A`, `t ⊆ B`;
* `crossChain`: the chain `(b₁ − a₁) ⋆ ⋯ ⋆ (b_k − a_k)` of the boundary of the `k`-dimensional
  cross-polytope, for pairs `a₁ < b₁ < a₂ < ⋯ < b_k`. It is a cycle (`bd_crossChain`), its faces
  are the sets meeting each pair in one vertex (`crossChain_ne_zero`), and its coefficient at
  `{a₁, …, a_k}` is `(-1)^k` (`crossChain_apply_fst`);
* `cmap R f`: the image of a chain under an order embedding `f` of the vertex types, which
  commutes with the boundary (`bd_cmap`);
* `not_hZero_of_maximal`: a cycle of `S` with a nonzero coefficient at a face that lies in no
  larger face of `S` is not a boundary in `S`, so `H̃_k(S; R) ≠ 0`.
-/

noncomputable section

open Finset Finsupp

namespace TopComb.SetChain

variable {β : Type*} [LinearOrder β] (R : Type*) [CommRing R]

/-! ### The join of two chains -/

/-- The join of chains, `x ⋆ y = ∑_{s, t} x(s) y(t) (s ∪ t)`, as a bilinear map. -/
def bjoin : (Finset β →₀ R) →ₗ[R] (Finset β →₀ R) →ₗ[R] (Finset β →₀ R) :=
  linearCombination R fun s => linearCombination R fun t => single (s ∪ t) (1 : R)

theorem bjoin_single_single (s t : Finset β) (a b : R) :
    bjoin R (single s a) (single t b) = single (s ∪ t) (a * b) := by
  simp [bjoin, linearCombination_single, smul_single]

theorem bjoin_eq (x y : Finset β →₀ R) :
    bjoin R x y = ∑ s ∈ x.support, ∑ t ∈ y.support, single (s ∪ t) (x s * y t) := by
  conv_lhs => rw [← sum_single x, ← sum_single y]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, bjoin_single_single]
  exact Finset.sum_comm

/-- The join with the empty face is the identity. -/
theorem bjoin_empty_left (y : Finset β →₀ R) : bjoin R (single ∅ 1) y = y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single t b => rw [bjoin_single_single, empty_union, one_mul]

/-- A face of `x ⋆ y` is the union of a face of `x` and a face of `y`. -/
theorem exists_of_bjoin_ne_zero {x y : Finset β →₀ R} {u : Finset β} (h : bjoin R x y u ≠ 0) :
    ∃ s t, x s ≠ 0 ∧ y t ≠ 0 ∧ s ∪ t = u := by
  rw [bjoin_eq, Finset.sum_apply'] at h
  obtain ⟨s, hs, h⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [Finset.sum_apply'] at h
  obtain ⟨t, ht, h⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [single_apply] at h
  split_ifs at h with hu
  · exact ⟨s, t, mem_support_iff.1 hs, mem_support_iff.1 ht, hu⟩
  · exact absurd rfl h

/-- **The join on two blocks.** For chains `x` on a block `A` and `y` on a disjoint block `B`,
the coefficient of `x ⋆ y` at `s ∪ t` (`s ⊆ A`, `t ⊆ B`) is `x(s) y(t)`. -/
theorem bjoin_apply_union {A B : Set β} (hAB : Disjoint A B) {x y : Finset β →₀ R}
    (hx : ∀ s, x s ≠ 0 → (s : Set β) ⊆ A) (hy : ∀ t, y t ≠ 0 → (t : Set β) ⊆ B)
    {s t : Finset β} (hs : (s : Set β) ⊆ A) (ht : (t : Set β) ⊆ B) :
    bjoin R x y (s ∪ t) = x s * y t := by
  classical
  have hfA : ∀ {s' t' : Finset β}, (s' : Set β) ⊆ A → (t' : Set β) ⊆ B →
      (s' ∪ t').filter (· ∈ A) = s' := by
    intro s' t' hs' ht'
    ext v
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hv | hv, hvA⟩
      · exact hv
      · exact absurd hvA (Set.disjoint_right.1 hAB (ht' hv))
    · exact fun hv => ⟨Or.inl hv, hs' hv⟩
  have hfB : ∀ {s' t' : Finset β}, (s' : Set β) ⊆ A → (t' : Set β) ⊆ B →
      (s' ∪ t').filter (· ∈ B) = t' := by
    intro s' t' hs' ht'
    ext v
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hv | hv, hvB⟩
      · exact absurd hvB (Set.disjoint_left.1 hAB (hs' hv))
      · exact hv
    · exact fun hv => ⟨Or.inr hv, ht' hv⟩
  have key : ∀ s' t', x s' ≠ 0 → y t' ≠ 0 → s' ∪ t' = s ∪ t → s' = s ∧ t' = t := by
    intro s' t' hs' ht' he
    have h1 := hfA (hx s' hs') (hy t' ht')
    have h2 := hfB (hx s' hs') (hy t' ht')
    rw [he, hfA hs ht] at h1
    rw [he, hfB hs ht] at h2
    exact ⟨h1.symm, h2.symm⟩
  rw [bjoin_eq, Finset.sum_apply']
  have hterm : ∀ s' ∈ x.support, (∑ t' ∈ y.support, single (s' ∪ t') (x s' * y t')) (s ∪ t) =
      if s' = s then x s * y t else 0 := by
    intro s' hs'
    rw [Finset.sum_apply']
    have : ∀ t' ∈ y.support, single (s' ∪ t') (x s' * y t') (s ∪ t) =
        if t' = t then (if s' = s then x s * y t else 0) else 0 := by
      intro t' ht'
      rw [single_apply]
      by_cases he : s' ∪ t' = s ∪ t
      · obtain ⟨rfl, rfl⟩ := key s' t' (mem_support_iff.1 hs') (mem_support_iff.1 ht') he
        simp
      · simp only [he, ↓reduceIte]
        split_ifs with h1 h2 <;> first | rfl | (subst h1; subst h2; exact absurd rfl he)
    rw [sum_congr rfl this, Finset.sum_ite_eq']
    split_ifs with h1 h2 h2
    · rfl
    · rfl
    · rw [notMem_support_iff.1 h1, mul_zero]
    · rfl
  rw [sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, zero_mul]

/-! ### The boundary of a join -/

theorem pos_union_left {s t : Finset β} (hst : ∀ a ∈ s, ∀ b ∈ t, a < b) {v : β} (hv : v ∈ s) :
    pos (s ∪ t) v = pos s v := by
  unfold pos
  rw [filter_union, filter_false_of_mem fun b hb => not_lt.2 (hst v hv b hb).le, union_empty]

theorem pos_union_right {s t : Finset β} (hst : ∀ a ∈ s, ∀ b ∈ t, a < b) {v : β} (hv : v ∈ t) :
    pos (s ∪ t) v = s.card + pos t v := by
  unfold pos
  rw [filter_union, filter_true_of_mem fun a ha => hst a ha v hv, card_union_of_disjoint]
  exact disjoint_left.2 fun a ha hat => lt_irrefl a (hst a ha a (mem_filter.1 hat).1)

/-- The boundary of the face `s ∪ t` for `s` below `t`. -/
theorem bdFace_union {s t : Finset β} (hst : ∀ a ∈ s, ∀ b ∈ t, a < b) :
    bdFace R (s ∪ t) = bjoin R (bdFace R s) (single t 1) +
      (-1 : R) ^ s.card • bjoin R (single s 1) (bdFace R t) := by
  have hdisj : Disjoint s t := disjoint_left.2 fun a ha hat => lt_irrefl a (hst a ha a hat)
  rw [bdFace, bdFace, bdFace, sum_union hdisj, map_sum, map_sum, LinearMap.sum_apply,
    Finset.smul_sum]
  congr 1
  · refine sum_congr rfl fun v hv => ?_
    rw [map_smul, LinearMap.smul_apply, bjoin_single_single, sgn, sgn, pos_union_left hst hv,
      erase_union_distrib, erase_eq_of_notMem (disjoint_left.1 hdisj hv), mul_one]
  · refine sum_congr rfl fun v hv => ?_
    rw [map_smul, bjoin_single_single, sgn, sgn, pos_union_right hst hv, pow_add, mul_smul,
      erase_union_distrib, erase_eq_of_notMem (disjoint_right.1 hdisj hv), mul_one]

/-- **The boundary of a join.** If every face of `x` has `m` vertices and every vertex of a face
of `x` lies below every vertex of a face of `y`, then `∂(x ⋆ y) = ∂x ⋆ y + (-1)^m x ⋆ ∂y`. -/
theorem bd_bjoin {m : ℕ} {x y : Finset β →₀ R} (hx : ∀ s, x s ≠ 0 → s.card = m)
    (hxy : ∀ s t, x s ≠ 0 → y t ≠ 0 → ∀ a ∈ s, ∀ b ∈ t, a < b) :
    bd R (bjoin R x y) = bjoin R (bd R x) y + (-1 : R) ^ m • bjoin R x (bd R y) := by
  have key : ∀ s ∈ x.support, ∀ t ∈ y.support,
      bd R (bjoin R (single s (x s)) (single t (y t))) =
        bjoin R (bd R (single s (x s))) (single t (y t)) +
          (-1 : R) ^ m • bjoin R (single s (x s)) (bd R (single t (y t))) := by
    intro s hs t ht
    have hst := hxy s t (mem_support_iff.1 hs) (mem_support_iff.1 ht)
    rw [← hx s (mem_support_iff.1 hs)]
    rw [bjoin_single_single, bd_single, bdFace_union R hst, bd_single, bd_single,
      show single s (x s) = x s • single s (1 : R) by rw [smul_single, smul_eq_mul, mul_one],
      show single t (y t) = y t • single t (1 : R) by rw [smul_single, smul_eq_mul, mul_one]]
    simp only [map_smul, LinearMap.smul_apply, smul_add, smul_smul, mul_comm (y t) (x s)]
    rw [mul_comm ((-1 : R) ^ s.card)]
  conv_lhs => rw [← sum_single x, ← sum_single y]
  conv_rhs => rw [← sum_single x, ← sum_single y]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun s hs => key s hs t ht

/-! ### The boundary of the cross-polytope -/

variable {R}

/-- The vertices of a list of pairs. -/
def pairVerts : List (β × β) → Finset β
  | [] => ∅
  | p :: l => insert p.1 (insert p.2 (pairVerts l))

theorem mem_pairVerts {l : List (β × β)} {v : β} :
    v ∈ pairVerts l ↔ ∃ p ∈ l, v = p.1 ∨ v = p.2 := by
  induction l with
  | nil => simp [pairVerts]
  | cons p l ih =>
    simp only [pairVerts, mem_insert, ih, List.mem_cons, exists_eq_or_imp]
    rw [or_assoc]

/-- A list of pairs `(a₁, b₁), …, (a_k, b_k)` with `a₁ < b₁ < a₂ < b₂ < ⋯ < a_k < b_k`. -/
def PairsSorted (l : List (β × β)) : Prop :=
  (∀ p ∈ l, p.1 < p.2) ∧ l.Pairwise fun p q => p.2 < q.1

theorem PairsSorted.tail {p : β × β} {l : List (β × β)} (h : PairsSorted (p :: l)) :
    PairsSorted l :=
  ⟨fun q hq => h.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.1 h.2).2⟩

theorem PairsSorted.lt_of_mem {p : β × β} {l : List (β × β)} (h : PairsSorted (p :: l))
    {v : β} (hv : v ∈ pairVerts l) : p.1 < v ∧ p.2 < v := by
  obtain ⟨q, hq, hvq⟩ := mem_pairVerts.1 hv
  have h1 := h.1 p (List.mem_cons_self ..)
  have h2 := h.1 q (List.mem_cons_of_mem _ hq)
  have h3 := (List.pairwise_cons.1 h.2).1 q hq
  rcases hvq with rfl | rfl
  · exact ⟨h1.trans h3, h3⟩
  · exact ⟨h1.trans (h3.trans h2), h3.trans h2⟩

variable (R) in
/-- The chain `(b₁ − a₁) ⋆ ⋯ ⋆ (b_k − a_k)` for the list `[(a₁, b₁), …, (a_k, b_k)]`; for
`a₁ < b₁ < ⋯ < b_k` it is the fundamental cycle of the boundary of the cross-polytope with the
antipodal pairs `{aᵢ, bᵢ}`. -/
def crossChain : List (β × β) → (Finset β →₀ R)
  | [] => single ∅ 1
  | p :: l => bjoin R (single {p.2} 1 - single {p.1} 1) (crossChain l)

theorem pair_ne_zero {p : β × β} {s : Finset β}
    (h : (single {p.2} (1 : R) - single {p.1} 1 : Finset β →₀ R) s ≠ 0) :
    s = {p.1} ∨ s = {p.2} := by
  by_cases h1 : s = {p.1}
  · exact Or.inl h1
  by_cases h2 : s = {p.2}
  · exact Or.inr h2
  simp [Ne.symm h1, Ne.symm h2] at h

/-- The faces of the cross-polytope chain: sets of vertices of the pairs, one from each pair. -/
theorem crossChain_ne_zero {l : List (β × β)} (hl : PairsSorted l) {s : Finset β}
    (h : crossChain R l s ≠ 0) :
    s ⊆ pairVerts l ∧ s.card = l.length ∧ ∀ p ∈ l, p.1 ∈ s → p.2 ∉ s := by
  induction l generalizing s with
  | nil =>
    rw [crossChain, single_apply] at h
    split_ifs at h with hs
    · subst hs
      simp
    · exact absurd rfl h
  | cons p l ih =>
    obtain ⟨s₀, t, h₀, ht, rfl⟩ := exists_of_bjoin_ne_zero R h
    obtain ⟨htV, htc, htp⟩ := ih hl.tail ht
    have hlt := fun v hv => hl.lt_of_mem (v := v) hv
    have h1 : p.1 ∉ t := fun h => lt_irrefl _ (hlt _ (htV h)).1
    have h2 : p.2 ∉ t := fun h => lt_irrefl _ (hlt _ (htV h)).2
    have hp := hl.1 p (List.mem_cons_self ..)
    rcases pair_ne_zero h₀ with rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · rw [singleton_union]
        exact insert_subset_insert _ (htV.trans (subset_insert _ _))
      · rw [singleton_union, card_insert_of_notMem h1, htc, List.length_cons]
      · intro q hq hq1 hq2
        rcases List.mem_cons.1 hq with rfl | hq
        · rw [singleton_union, mem_insert] at hq2
          exact hq2.elim (fun h => hp.ne' h) h2
        · have hq1' := hlt q.1 (mem_pairVerts.2 ⟨q, hq, Or.inl rfl⟩)
          have hq2' := hlt q.2 (mem_pairVerts.2 ⟨q, hq, Or.inr rfl⟩)
          rw [singleton_union, mem_insert] at hq1 hq2
          exact htp q hq (hq1.resolve_left hq1'.1.ne') (hq2.resolve_left hq2'.1.ne')
    · refine ⟨?_, ?_, ?_⟩
      · rw [singleton_union]
        exact (insert_subset_insert _ htV).trans (subset_insert _ _)
      · rw [singleton_union, card_insert_of_notMem h2, htc, List.length_cons]
      · intro q hq hq1 hq2
        rcases List.mem_cons.1 hq with rfl | hq
        · rw [singleton_union, mem_insert] at hq1
          exact hq1.elim (fun h => hp.ne h) h1
        · have hq1' := hlt q.1 (mem_pairVerts.2 ⟨q, hq, Or.inl rfl⟩)
          have hq2' := hlt q.2 (mem_pairVerts.2 ⟨q, hq, Or.inr rfl⟩)
          rw [singleton_union, mem_insert] at hq1 hq2
          exact htp q hq (hq1.resolve_left hq1'.2.ne') (hq2.resolve_left hq2'.2.ne')

theorem bd_single_singleton (v : β) : bd R (single {v} (1 : R)) = single ∅ 1 := by
  rw [bd_single_one, bdFace, sum_singleton, erase_singleton,
    show sgn R ({v} : Finset β) v = 1 by simp [sgn, pos, Finset.filter_singleton], one_smul]

/-- The cross-polytope chain is a cycle. -/
theorem bd_crossChain {l : List (β × β)} (hl : PairsSorted l) : bd R (crossChain R l) = 0 := by
  induction l with
  | nil => rw [crossChain, bd_single_one, bdFace, sum_empty]
  | cons p l ih =>
    rw [crossChain, bd_bjoin R (m := 1)]
    · rw [ih hl.tail, map_sub, bd_single_singleton, bd_single_singleton, sub_self, map_zero,
        LinearMap.zero_apply, map_zero, smul_zero, add_zero]
    · intro s hs
      rcases pair_ne_zero hs with rfl | rfl <;> rfl
    · intro s t hs ht a ha b hb
      have hb' := (crossChain_ne_zero hl.tail ht).1 hb
      rcases pair_ne_zero hs with rfl | rfl <;> rw [mem_singleton] at ha <;> subst ha
      · exact (hl.lt_of_mem hb').1
      · exact (hl.lt_of_mem hb').2

/-- The coefficient of the cross-polytope chain at `{a₁, …, a_k}` is `(-1)^k`. -/
theorem crossChain_apply_fst {l : List (β × β)} (hl : PairsSorted l) :
    crossChain R l (l.map Prod.fst).toFinset = (-1) ^ l.length := by
  induction l with
  | nil => simp [crossChain]
  | cons p l ih =>
    have hsub : (l.map Prod.fst).toFinset ⊆ pairVerts l := by
      intro v hv
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
      exact mem_pairVerts.2 ⟨q, hq, Or.inl rfl⟩
    have hdisj : Disjoint ({p.1, p.2} : Set β) (pairVerts l : Set β) := by
      rw [Set.disjoint_left]
      rintro v hv hv'
      have := hl.lt_of_mem (mem_coe.1 hv')
      rcases hv with rfl | rfl
      · exact lt_irrefl _ this.1
      · exact lt_irrefl _ this.2
    rw [List.map_cons, List.toFinset_cons, insert_eq, crossChain,
      bjoin_apply_union R hdisj (s := {p.1})]
    · have hne : ({p.2} : Finset β) ≠ {p.1} := by
        rw [Ne, singleton_inj]
        exact (hl.1 p (List.mem_cons_self ..)).ne'
      simp only [ih hl.tail, Finsupp.sub_apply, single_apply, hne, ↓reduceIte, List.length_cons,
        pow_succ]
      ring
    · intro s hs
      rcases pair_ne_zero hs with rfl | rfl <;> simp
    · intro t ht
      exact_mod_cast (crossChain_ne_zero hl.tail ht).1
    · simp
    · exact_mod_cast hsub

/-! ### Images under order embeddings -/

variable {α : Type*} [LinearOrder α]

variable (R) in
/-- The image of a chain under an order embedding of the vertex types. -/
def cmap (f : α ↪o β) : (Finset α →₀ R) →ₗ[R] (Finset β →₀ R) :=
  lmapDomain R R (Finset.map f.toEmbedding)

theorem cmap_single (f : α ↪o β) (s : Finset α) (a : R) :
    cmap R f (single s a) = single (s.map f.toEmbedding) a :=
  mapDomain_single

theorem cmap_apply_map (f : α ↪o β) (x : Finset α →₀ R) (s : Finset α) :
    cmap R f x (s.map f.toEmbedding) = x s :=
  mapDomain_apply_of_injective (map_injective f.toEmbedding) x s

theorem exists_of_cmap_ne_zero {f : α ↪o β} {x : Finset α →₀ R} {u : Finset β}
    (h : cmap R f x u ≠ 0) : ∃ s, x s ≠ 0 ∧ s.map f.toEmbedding = u := by
  classical
  have hu : u ∈ (cmap R f x).support := mem_support_iff.2 h
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (mapDomain_support hu)
  exact ⟨s, mem_support_iff.1 hs, rfl⟩

theorem pos_map (f : α ↪o β) (s : Finset α) (v : α) :
    pos (s.map f.toEmbedding) (f v) = pos s v := by
  unfold pos
  rw [filter_map, card_map]
  congr 1
  ext a
  simp

theorem bdFace_map (f : α ↪o β) (s : Finset α) :
    bdFace R (s.map f.toEmbedding) = cmap R f (bdFace R s) := by
  rw [bdFace, bdFace, sum_map, map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [map_smul, cmap_single, sgn, sgn, RelEmbedding.coe_toEmbedding, pos_map, map_erase]
  rfl

/-- The image of chains under an order embedding commutes with the boundary. -/
theorem bd_cmap (f : α ↪o β) (x : Finset α →₀ R) : bd R (cmap R f x) = cmap R f (bd R x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single s a => rw [cmap_single, bd_single, bd_single, map_smul, bdFace_map]

/-! ### Cycles that are not boundaries -/

/-- **A cycle with a maximal face is not a boundary.** If `z` is a cycle of `S` with `k + 1`
vertices whose coefficient at a face `F` is nonzero, and `F` lies in no face of `S` with one more
vertex, then `H̃_k(S; R) ≠ 0`. -/
theorem not_hZero_of_maximal [Fintype β] {S : Set (Finset β)} {k : ℕ} {z : Finset β →₀ R}
    (hz : supp R S (k + 1) z) (hbz : bd R z = 0) {F : Finset β} (hF : z F ≠ 0)
    (hmax : ∀ v ∉ F, insert v F ∉ S) : ¬ HZero R S k := by
  intro h
  obtain ⟨y, hy, rfl⟩ := h z hz hbz
  apply hF
  rw [bd_apply]
  refine sum_eq_zero fun v hv => ?_
  have : y (insert v F) = 0 := by
    by_contra hne
    exact hmax v (mem_sdiff.1 hv).2 ((supp_iff R).1 hy _ hne).1
  rw [this, mul_zero]

end TopComb.SetChain
