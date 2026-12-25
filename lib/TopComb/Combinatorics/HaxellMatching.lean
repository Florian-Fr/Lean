module

public import TopComb.Combinatorics.IndependentTransversal
public import TopComb.Combinatorics.MatchingWidth

/-!
# Haxell's condition for matchability in hypergraphs

P. E. Haxell, *A condition for matchability in hypergraphs*, Graphs Combin. 11 (1995), 245–248,
[doi:10.1007/BF01793010](https://doi.org/10.1007/BF01793010).

Let `A` be a set of vertices of a finite hypergraph such that every edge has exactly one vertex in
`A` and at most `r - 1` vertices outside of `A`.

* `TopComb.exists_matching_of_transversal_bound`: if for every nonempty `S ⊆ A` more than
  `(2r - 3) (|S| - 1)` vertices outside of `A` are needed to meet all edges at `S`, then there is a
  matching that covers `A`. For `r = 2` this is Hall's theorem.
* `TopComb.exists_disjoint_representatives_of_transversal_bound`: the same result for a family of
  hypergraphs with edges of size at most `s = r - 1`.
* `TopComb.not_exists_matching_of_transversal_bound_nonstrict`: for every `r ≥ 2` there is a
  hypergraph for which the non-strict inequalities hold and no matching covers `A`.

The edges are the vertices of the clique complex of the disjointness relation. A set of edges costs
the size of its union. If every edge of a set `J` of edges meets another edge of `J`, the union has
at most `(2s - 1) (|J| - 1)` elements, and the bound for domination of bounded cost applies.
-/

@[expose] public section

noncomputable section

open Finset TopologicalSpace

namespace TopComb

open CliqueConn

/-- Let `J` be a set of at least two indices of nonempty sets with at most `s` elements. If one of
the sets meets another one, their union has at most `(2s - 1) (|J| - 1)` elements. -/
private theorem card_biUnion_le_of_meet {V α : Type} [DecidableEq α] [DecidableEq V]
    (B : V → Finset α) {s : ℕ} (hb : ∀ v, #(B v) ≤ s) {J : Finset V} {v w : V} (hv : v ∈ J)
    (hw : w ∈ J) (hvw : v ≠ w) (hi : ¬ Disjoint (B v) (B w)) (hj : 2 ≤ #J) :
    #(J.biUnion B) ≤ (2 * s - 1) * (#J - 1) := by
  obtain ⟨a, hav, haw⟩ := not_disjoint_iff.mp hi
  have hs : 0 < s := (card_pos.mpr ⟨a, hav⟩).trans_le (hb v)
  have hp : 0 < #(B v ∩ (J.erase v).biUnion B) := card_pos.mpr
    ⟨a, mem_inter.mpr ⟨hav, mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hvw.symm, hw⟩, haw⟩⟩⟩
  have hc := card_union_add_card_inter (B v) ((J.erase v).biUnion B)
  rw [show B v ∪ (J.erase v).biUnion B = J.biUnion B by
    rw [← biUnion_insert, insert_erase hv]] at hc
  have hd := card_biUnion_le_card_mul (J.erase v) B s fun i _ => hb i
  rw [card_erase_of_mem hv] at hd
  have hk := Nat.mul_le_mul_left (s - 1) (show 1 ≤ #J - 1 by omega)
  rw [show 2 * s - 1 = s + (s - 1) by omega, Nat.add_mul, Nat.mul_comm s]
  have := hb v
  omega

/-- **Haxell's matching theorem**, for a family of hypergraphs. Let `F i`, `i ∈ ι`, be a finite
family of finite hypergraphs whose edges have at most `s` elements. If for every nonempty set `I`
of indices every set that meets all edges of `F i`, `i ∈ I`, has more than `(2s - 1) (|I| - 1)`
elements, then one can choose pairwise disjoint edges `A i ∈ F i`. -/
theorem exists_disjoint_representatives_of_transversal_bound {ι α : Type} [Finite ι]
    (F : ι → Finset (Finset α)) (s : ℕ) (hb : ∀ i, ∀ e ∈ F i, #e ≤ s)
    (ht : ∀ I : Finset ι, I.Nonempty → ∀ T : Finset α,
      (∀ i ∈ I, ∀ e ∈ F i, ¬ Disjoint e T) → (2 * s - 1) * (#I - 1) < #T) :
    ∃ A : ι → Finset α, (∀ i, A i ∈ F i) ∧ Pairwise fun i j => Disjoint (A i) (A j) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let V := Σ i, ↥(F i)
  let B : V → Finset α := fun v => v.2.1
  have hB : ∀ v, #(B v) ≤ s := fun v => hb v.1 _ v.2.2
  obtain ⟨t, hts, hadj⟩ := exists_rainbow_clique (MatchingWidth.disjGraph B) (fun v : V => v.1)
    fun I hI => by
      let W : Finset V := univ.filter fun v => v.1 ∈ I
      have hW : (fun v : V => v.1) ⁻¹' (I : Set ι) = (W : Set V) := by ext v; simp [W]
      rw [hW]
      refine isConnBelow_cliqueCx_of_cost (fun S => #(S.biUnion B)) (2 * s - 1) (by simp)
        (fun S J => by rw [union_biUnion]; exact card_union_le _ _) W ?_ _ fun S _ hSc => ?_
      · intro J _ hJ2 hJ
        obtain ⟨d, hd⟩ : J.Nonempty := card_pos.mp (by omega)
        obtain ⟨v, hv, hdv, hnadj⟩ := hJ d hd
        exact card_biUnion_le_of_meet B hB hd hv hdv (fun h => hnadj ⟨hdv, h⟩) hJ2
      · -- The union of `S` is too small to meet all edges.
        have hnot : ¬ ∀ i ∈ I, ∀ e ∈ F i, ¬ Disjoint e (S.biUnion B) := fun h =>
          absurd (ht I hI _ h) (not_lt.mpr hSc)
        push Not at hnot
        obtain ⟨i, hi, e, he, hdis⟩ := hnot
        refine ⟨⟨i, e, he⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, fun v hv => ?_⟩
        by_cases hv' : (⟨i, e, he⟩ : V) = v
        · exact Or.inl hv'
        · exact Or.inr ⟨hv', hdis.mono_right (subset_biUnion_of_mem B hv)⟩
  refine ⟨fun i => B (t i), fun i => ?_, fun i j hij => (hadj hij).2⟩
  have h : B (t i) ∈ F (t i).1 := (t i).2.2
  rwa [hts i] at h

/-- **Haxell's condition for matchability in hypergraphs** (P. E. Haxell, *A condition for
matchability in hypergraphs*, 1995). Let `E` be a finite set of edges and `A` a finite set of
vertices such that every edge has at most `r` vertices and exactly one of them in `A`. Suppose that
for every nonempty `S ⊆ A` every set of vertices outside of `A` that meets all edges at `S` has
more than `(2r - 3) (|S| - 1)` elements. Then `E` has a matching `M` that covers `A`. -/
theorem exists_matching_of_transversal_bound {V : Type} [DecidableEq V] (A : Finset V)
    (E : Finset (Finset V)) (r : ℕ) (hr : ∀ e ∈ E, #e ≤ r) (hA : ∀ e ∈ E, #(e ∩ A) = 1)
    (ht : ∀ S ⊆ A, S.Nonempty → ∀ T : Finset V, Disjoint T A →
      (∀ e ∈ E, (e ∩ S).Nonempty → (e ∩ T).Nonempty) → (2 * r - 3) * (#S - 1) < #T) :
    ∃ M ⊆ E, (M : Set (Finset V)).Pairwise Disjoint ∧ ∀ a ∈ A, ∃ e ∈ M, a ∈ e := by
  let F : A → Finset (Finset V) := fun a => (E.filter fun e => a.1 ∈ e).image fun e => e \ A
  have hmem : ∀ a : A, ∀ f ∈ F a, ∃ e ∈ E, a.1 ∈ e ∧ e \ A = f := fun a f hf => by
    obtain ⟨e, he, hef⟩ := mem_image.mp hf
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, hef⟩
  obtain ⟨g, hg, hdis⟩ := exists_disjoint_representatives_of_transversal_bound F (r - 1)
    (fun a f hf => by
      obtain ⟨e, he, -, rfl⟩ := hmem a f hf
      have h1 := card_sdiff_add_card_inter e A
      have h2 := hr e he
      have h3 := hA e he
      omega)
    fun I hI T hT => by
      have h := ht (I.map (Function.Embedding.subtype _)) (fun x hx => by
        obtain ⟨a, -, rfl⟩ := mem_map.mp hx
        exact a.2) (hI.map) (T \ A) sdiff_disjoint fun e he ⟨x, hx⟩ => by
          obtain ⟨hxe, hxI⟩ := mem_inter.mp hx
          obtain ⟨a, ha, rfl⟩ := mem_map.mp hxI
          obtain ⟨y, hy, hyT⟩ := not_disjoint_iff.mp (hT a ha (e \ A)
            (mem_image_of_mem _ (mem_filter.mpr ⟨he, hxe⟩)))
          exact ⟨y, mem_inter.mpr ⟨(mem_sdiff.mp hy).1, mem_sdiff.mpr ⟨hyT, (mem_sdiff.mp hy).2⟩⟩⟩
      rw [card_map] at h
      rw [show 2 * (r - 1) - 1 = 2 * r - 3 by omega]
      exact h.trans_le (card_le_card sdiff_subset)
  choose e he hae heg using fun a => hmem a (g a) (hg a)
  -- The vertex of `e a` in `A` is `a`.
  have huniq : ∀ a : A, ∀ x ∈ e a, x ∈ A → x = a.1 := fun a x hx hxA => by
    obtain ⟨y, hy⟩ := card_eq_one.mp (hA (e a) (he a))
    have h1 : x ∈ e a ∩ A := mem_inter.mpr ⟨hx, hxA⟩
    have h2 : a.1 ∈ e a ∩ A := mem_inter.mpr ⟨hae a, a.2⟩
    rw [hy, mem_singleton] at h1 h2
    rw [h1, h2]
  refine ⟨univ.image e, fun f hf => ?_, ?_, fun a ha => ⟨e ⟨a, ha⟩, mem_image_of_mem _ (mem_univ _),
    hae ⟨a, ha⟩⟩⟩
  · obtain ⟨a, -, rfl⟩ := mem_image.mp hf
    exact he a
  · rintro _ h1 _ h2 hne
    obtain ⟨a, -, rfl⟩ := mem_image.mp (mem_coe.mp h1)
    obtain ⟨b, -, rfl⟩ := mem_image.mp (mem_coe.mp h2)
    have hab : a ≠ b := fun h => hne (congrArg e h)
    refine disjoint_left.mpr fun x hxa hxb => ?_
    by_cases hxA : x ∈ A
    · exact hab (Subtype.ext ((huniq a x hxa hxA).symm.trans (huniq b x hxb hxA)))
    · exact disjoint_left.mp (hdis hab) (heg a ▸ mem_sdiff.mpr ⟨hxa, hxA⟩)
        (heg b ▸ mem_sdiff.mpr ⟨hxb, hxA⟩)

/-- A set that meets all rows of an `s × s` grid and all graphs of functions from rows to columns
has at least `2s - 1` elements: it contains a row and meets every other row. -/
private theorem two_mul_sub_one_le_card_of_meet {s : ℕ} (T : Finset (Fin s × Fin s))
    (hrow : ∀ i, ∃ j, (i, j) ∈ T) (hgraph : ∀ f : Fin s → Fin s, ∃ i, (i, f i) ∈ T) :
    2 * s - 1 ≤ #T := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, ∀ j, (i, j) ∈ T := by
    by_contra! hcon
    choose f hf using hcon
    obtain ⟨i, hi⟩ := hgraph f
    exact hf i hi
  have hmaps : Set.MapsTo Prod.fst (T : Set (Fin s × Fin s)) ((univ : Finset (Fin s)) : Set _) :=
    fun _ _ => mem_coe.mpr (mem_univ _)
  rw [card_eq_sum_card_fiberwise hmaps, ← add_sum_erase _ _ (mem_univ i₀)]
  have h1 : s ≤ #{p ∈ T | p.1 = i₀} := by
    calc s = #((univ : Finset (Fin s)).image fun j => (i₀, j)) := by
          rw [card_image_of_injective _ (Prod.mk_right_injective i₀), card_univ, Fintype.card_fin]
      _ ≤ _ := card_le_card fun p hp => by
          obtain ⟨j, -, rfl⟩ := mem_image.mp hp
          exact mem_filter.mpr ⟨hi₀ j, rfl⟩
  have h2 : s - 1 ≤ ∑ i ∈ univ.erase i₀, #{p ∈ T | p.1 = i} := by
    calc s - 1 = #(univ.erase i₀) • 1 := by simp
      _ ≤ _ := card_nsmul_le_sum _ _ _ fun i _ => card_pos.mpr <| by
          obtain ⟨j, hj⟩ := hrow i
          exact ⟨(i, j), mem_filter.mpr ⟨hj, rfl⟩⟩
  omega

/-- **Haxell's condition is best possible** (P. E. Haxell, *A condition for matchability in
hypergraphs*, 1995). For every `r ≥ 2` there are a set `A` of two vertices and a set `E` of edges
with exactly `r` vertices, one of them in `A`, such that for every nonempty `S ⊆ A` at least
`(2r - 3) (|S| - 1)` vertices outside of `A` are needed to meet all edges at `S`, and `E` has no
matching that covers `A`. The edges at one vertex of `A` are the rows of an
`(r - 1) × (r - 1)` grid, the edges at the other one are the sets with one point in each row. -/
theorem not_exists_matching_of_transversal_bound_nonstrict {r : ℕ} (hr : 2 ≤ r) :
    ∃ (V : Type) (_ : DecidableEq V) (A : Finset V) (E : Finset (Finset V)),
      (∀ e ∈ E, #e = r) ∧ (∀ e ∈ E, #(e ∩ A) = 1) ∧
      (∀ S ⊆ A, S.Nonempty → ∀ T : Finset V, Disjoint T A →
        (∀ e ∈ E, (e ∩ S).Nonempty → (e ∩ T).Nonempty) → (2 * r - 3) * (#S - 1) ≤ #T) ∧
      ¬ ∃ M ⊆ E, (M : Set (Finset V)).Pairwise Disjoint ∧ ∀ a ∈ A, ∃ e ∈ M, a ∈ e := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  let P := Fin s × Fin s
  let row : Fin s → Finset P := fun i => univ.image fun j => (i, j)
  let graph : (Fin s → Fin s) → Finset P := fun f => univ.image fun i => (i, f i)
  let A : Finset (Bool ⊕ P) := univ.disjSum ∅
  let E : Finset (Finset (Bool ⊕ P)) :=
    (univ.image fun i => ({false} : Finset Bool).disjSum (row i)) ∪
      univ.image fun f => ({true} : Finset Bool).disjSum (graph f)
  have hrow : ∀ i, #(row i) = s := fun i => by
    rw [card_image_of_injective _ (Prod.mk_right_injective i), card_univ, Fintype.card_fin]
  have hgraph : ∀ f, #(graph f) = s := fun f => by
    rw [card_image_of_injective _ fun i j h => (Prod.ext_iff.mp h).1, card_univ, Fintype.card_fin]
  have hE : ∀ e ∈ E, ∃ b : Bool, ∃ Q : Finset P, e = ({b} : Finset Bool).disjSum Q ∧ #Q = s ∧
      (b = false → ∃ i, Q = row i) ∧ (b = true → ∃ f, Q = graph f) := fun e he => by
    rcases mem_union.mp he with he | he
    · obtain ⟨i, -, rfl⟩ := mem_image.mp he
      exact ⟨false, _, rfl, hrow i, fun _ => ⟨i, rfl⟩, by simp⟩
    · obtain ⟨f, -, rfl⟩ := mem_image.mp he
      exact ⟨true, _, rfl, hgraph f, by simp, fun _ => ⟨f, rfl⟩⟩
  refine ⟨Bool ⊕ P, inferInstance, A, E, fun e he => ?_, fun e he => ?_,
    fun S hS _ T hT h => ?_, ?_⟩
  · obtain ⟨b, Q, rfl, hQ, -⟩ := hE e he
    rw [card_disjSum, hQ, card_singleton, Nat.add_comm]
  · obtain ⟨b, Q, rfl, hQ, -⟩ := hE e he
    refine card_eq_one.mpr ⟨Sum.inl b, ?_⟩
    ext x
    rcases x with x | x <;> simp [A]
  · have hSA : #S ≤ 2 := (card_le_card hS).trans (by simp [A])
    by_cases hS2 : #S = 2
    swap
    · rw [show #S - 1 = 0 by omega, Nat.mul_zero]; exact Nat.zero_le _
    have hSeq : S = A := eq_of_subset_of_card_le hS (by rw [hS2]; simp [A])
    subst hSeq
    -- The set `T` meets every row and every graph.
    have key : ∀ e ∈ E, ∃ p, Sum.inr p ∈ e ∧ Sum.inr p ∈ T := fun e he => by
      obtain ⟨b, Q, rfl, -⟩ := hE e he
      obtain ⟨x, hx⟩ := h _ he ⟨Sum.inl b, by simp [A]⟩
      rw [mem_inter] at hx
      rcases x with x | x
      · exact absurd (show Sum.inl x ∈ A by simp [A]) (disjoint_left.mp hT hx.2)
      · exact ⟨x, hx⟩
    have hle := two_mul_sub_one_le_card_of_meet T.toRight
      (fun i => by
        obtain ⟨p, hp, hpT⟩ := key _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
        obtain ⟨j, -, rfl⟩ := mem_image.mp (inr_mem_disjSum.mp hp)
        exact ⟨j, mem_toRight.mpr hpT⟩)
      (fun f => by
        obtain ⟨p, hp, hpT⟩ := key _ (mem_union_right _ (mem_image_of_mem _ (mem_univ f)))
        obtain ⟨i, -, rfl⟩ := mem_image.mp (inr_mem_disjSum.mp hp)
        exact ⟨i, mem_toRight.mpr hpT⟩)
    have := T.card_toRight_le
    rw [hS2, show 2 * (s + 1) - 3 = 2 * s - 1 by omega]
    omega
  · rintro ⟨M, hME, hM, hcov⟩
    obtain ⟨e, he, hfe⟩ := hcov (Sum.inl false) (by simp [A])
    obtain ⟨e', he', hte⟩ := hcov (Sum.inl true) (by simp [A])
    obtain ⟨b, Q, rfl, -, hQ, -⟩ := hE e (hME he)
    obtain ⟨b', Q', rfl, -, -, hQ'⟩ := hE e' (hME he')
    obtain rfl : false = b := by simpa using hfe
    obtain rfl : true = b' := by simpa using hte
    obtain ⟨i, rfl⟩ := hQ rfl
    obtain ⟨f, rfl⟩ := hQ' rfl
    have hne : ({false} : Finset Bool).disjSum (row i) ≠ ({true} : Finset Bool).disjSum (graph f) :=
      fun h => by
        have : Sum.inl false ∈ ({true} : Finset Bool).disjSum (graph f) := h ▸ hfe
        simp at this
    have h1 : Sum.inr (i, f i) ∈ ({false} : Finset Bool).disjSum (row i) :=
      inr_mem_disjSum.mpr (mem_image_of_mem _ (mem_univ _))
    exact disjoint_left.mp (hM he he' hne) h1
      (inr_mem_disjSum.mpr (mem_image_of_mem (fun i => (i, f i)) (mem_univ i)))

end TopComb
