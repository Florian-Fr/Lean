module

public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Weak saturation of hypergraphs

A hypergraph on a vertex set `α` is given by its finite set of edges. Let `F` and `H ⊆ G` be
hypergraphs. The hypergraph `H` is *weakly `F`-saturated* in `G` if the edges of `G` that are not in
`H` can be added to `H` one after the other in such a way that every step creates a copy of `F` that
contains the edge added in this step. The least number of edges of a weakly `F`-saturated hypergraph
in `G` is the *weak saturation number* `wsat(G; F)`.

* `TopComb.WeakSaturation.copies F`: the set of the copies of `F` on the vertex set `α`, and
  `TopComb.WeakSaturation.directedCopies a c F`: the set of the *directed* copies, whose vertices
  have prescribed colors.
* `TopComb.WeakSaturation.IsWeaklySaturated 𝒞 G H`: weak saturation with respect to a set `𝒞` of
  hypergraphs on `α`, for example the set of the copies of `F`, or of the copies of the members of
  a family of hypergraphs; `TopComb.WeakSaturation.weakSaturationNumber 𝒞 G`: the least number of
  edges.
* `TopComb.WeakSaturation.isWeaklySaturated_iff`: a criterion that does not mention an order of the
  edges: for every hypergraph `A` with `H ⊆ A ⊂ G` there is an edge of `G` outside `A` whose
  addition to `A` creates a member of `𝒞` that contains it.
* `TopComb.WeakSaturation.IsWeaklySaturated.finrank_span_le_card`: the lower bound of linear
  algebra.

## References

* B. Bollobás, *Weakly `k`-saturated graphs*, in: Beiträge zur Graphentheorie (Kolloquium,
  Manebach, 1967), Teubner, Leipzig (1968), 25–31.
* J. Balogh, B. Bollobás, R. Morris, O. Riordan, *Linear algebra and bootstrap percolation*, J.
  Combin. Theory Ser. A 119 (2012), 1328–1335.
* D. Chakraborti, M. Cho, J. Kim, M. Kim, *Colorful fractional Helly theorem via weak saturation*,
  arXiv:2408.15093.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TopComb.WeakSaturation

variable {α β κ : Type*} [DecidableEq α]

/-- The hypergraph `H` arises from the hypergraph `F` by an injective map of the vertices. -/
def copies (F : Finset (Finset β)) : Set (Finset (Finset α)) :=
  {A | ∃ φ : β ↪ α, A = F.map (mapEmbedding φ).toEmbedding}

/-- The *directed copies* of `F`: the vertices of `F` and the elements of `α` are colored by `a` and
by `c`, and the injective map preserves the colors. -/
def directedCopies (a : β → κ) (c : α → κ) (F : Finset (Finset β)) : Set (Finset (Finset α)) :=
  {A | ∃ φ : β ↪ α, (∀ b, c (φ b) = a b) ∧ A = F.map (mapEmbedding φ).toEmbedding}

/-- The list `l` is a *weak saturation sequence* of `H` in `G`: it consists of the edges of `G` that
are not in `H`, without repetitions, and after the addition of the first edges of the list up to the
edge `e` there is a member of `𝒞` that contains `e`. -/
def IsSaturationSequence (𝒞 : Set (Finset (Finset α))) (G H : Finset (Finset α))
    (l : List (Finset α)) : Prop :=
  l.Nodup ∧ l.toFinset = G \ H ∧ ∀ (k : ℕ) (hk : k < l.length),
    ∃ A ∈ 𝒞, l[k] ∈ A ∧ A ⊆ H ∪ (l.take (k + 1)).toFinset

/-- The hypergraph `H ⊆ G` is **weakly saturated** in `G` with respect to `𝒞`: it has a weak
saturation sequence. -/
def IsWeaklySaturated (𝒞 : Set (Finset (Finset α))) (G H : Finset (Finset α)) : Prop :=
  H ⊆ G ∧ ∃ l, IsSaturationSequence 𝒞 G H l

/-- The **weak saturation number**: the least number of edges of a weakly saturated hypergraph in
`G`. -/
def weakSaturationNumber (𝒞 : Set (Finset (Finset α))) (G : Finset (Finset α)) : ℕ :=
  sInf {n | ∃ H, IsWeaklySaturated 𝒞 G H ∧ #H = n}

variable {𝒞 : Set (Finset (Finset α))} {G H : Finset (Finset α)}

theorem isWeaklySaturated_self (𝒞 : Set (Finset (Finset α))) (G : Finset (Finset α)) :
    IsWeaklySaturated 𝒞 G G :=
  ⟨Subset.rfl, [], List.nodup_nil, by simp, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

theorem IsWeaklySaturated.weakSaturationNumber_le (h : IsWeaklySaturated 𝒞 G H) :
    weakSaturationNumber 𝒞 G ≤ #H := Nat.sInf_le ⟨H, h, rfl⟩

theorem le_weakSaturationNumber {n : ℕ} (h : ∀ H, IsWeaklySaturated 𝒞 G H → n ≤ #H) :
    n ≤ weakSaturationNumber 𝒞 G := by
  refine le_csInf ⟨_, G, isWeaklySaturated_self 𝒞 G, rfl⟩ ?_
  rintro _ ⟨H, hH, rfl⟩
  exact h H hH

/-- The first edge of a weak saturation sequence. -/
theorem IsWeaklySaturated.of_insert {e : Finset α} (heG : e ∈ G) (heH : e ∉ H)
    (hC : ∃ A ∈ 𝒞, e ∈ A ∧ A ⊆ insert e H) (h : IsWeaklySaturated 𝒞 G (insert e H)) :
    IsWeaklySaturated 𝒞 G H := by
  obtain ⟨hG, l, h1, h2, h3⟩ := h
  refine ⟨(subset_insert e H).trans hG, e :: l, List.nodup_cons.2 ⟨fun he => ?_, h1⟩, ?_, ?_⟩
  · rw [← List.mem_toFinset, h2] at he
    exact (mem_sdiff.1 he).2 (mem_insert_self e H)
  · ext s
    rw [List.toFinset_cons, h2]
    by_cases hs : s = e
    · simp [hs, heG, heH]
    · simp [hs]
  · intro k hk
    cases k with
    | zero =>
      obtain ⟨A, hA, he, hAH⟩ := hC
      refine ⟨A, hA, he, hAH.trans ?_⟩
      rw [insert_eq, union_comm]
      simp
    | succ k =>
      obtain ⟨A, hA, he, hAH⟩ := h3 k (by simpa using hk)
      refine ⟨A, hA, he, hAH.trans fun s hs => ?_⟩
      rw [List.take_succ_cons, List.toFinset_cons]
      simp only [mem_union, mem_insert] at hs ⊢
      tauto

/-- **A criterion for weak saturation without an order of the edges.** The hypergraph `H` is weakly
saturated in `G` if and only if for every `A` with `H ⊆ A ⊂ G` there is an edge of `G` outside `A`
whose addition to `A` creates a member of `𝒞` that contains it. -/
theorem isWeaklySaturated_iff : IsWeaklySaturated 𝒞 G H ↔ H ⊆ G ∧
    ∀ A, H ⊆ A → A ⊂ G → ∃ e ∈ G, e ∉ A ∧ ∃ C ∈ 𝒞, e ∈ C ∧ C ⊆ insert e A := by
  constructor
  · rintro ⟨hG, l, -, h2, h3⟩
    refine ⟨hG, fun A hHA hAG => ?_⟩
    obtain ⟨e, heG, heA⟩ := exists_of_ssubset hAG
    have hex : ∃ k, ∃ hk : k < l.length, l[k] ∉ A := by
      have h4 : e ∈ l := by
        rw [← List.mem_toFinset, h2]
        exact mem_sdiff.2 ⟨heG, fun h => heA (hHA h)⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h4
      exact ⟨k, hk, heA⟩
    classical
    obtain ⟨hk, hkA⟩ := Nat.find_spec hex
    obtain ⟨C, hC, heC, hCA⟩ := h3 _ hk
    refine ⟨l[Nat.find hex], ?_, hkA, C, hC, heC, hCA.trans fun s hs => ?_⟩
    · have h4 := List.mem_toFinset.2 (List.getElem_mem hk)
      rw [h2] at h4
      exact (mem_sdiff.1 h4).1
    · rcases mem_union.1 hs with hs | hs
      · exact mem_insert_of_mem (hHA hs)
      · rw [List.mem_toFinset, List.mem_take_iff_getElem] at hs
        obtain ⟨j, hj, rfl⟩ := hs
        rcases Nat.lt_succ_iff_lt_or_eq.1 (lt_min_iff.1 hj).1 with h | h
        · have h4 := Nat.find_min hex h
          push Not at h4
          exact mem_insert_of_mem (h4 (lt_min_iff.1 hj).2)
        · simp [h]
  · rintro ⟨hG, h⟩
    induction hn : #(G \ H) generalizing H with
    | zero =>
      have h1 : H = G := hG.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn))
      rw [h1]
      exact isWeaklySaturated_self 𝒞 G
    | succ n ih =>
      have hne : H ⊂ G := hG.ssubset_of_ne fun h1 => by simp [h1] at hn
      obtain ⟨e, heG, heH, hC⟩ := h H Subset.rfl hne
      refine .of_insert heG heH hC (ih (insert_subset heG hG)
        (fun A hA => h A ((subset_insert e H).trans hA)) ?_)
      have h1 : e ∈ G \ H := mem_sdiff.2 ⟨heG, heH⟩
      rw [sdiff_insert, card_erase_of_mem h1, hn, Nat.add_sub_cancel]

/-- **The lower bound of linear algebra for weakly saturated hypergraphs** (J. Balogh, B. Bollobás,
R. Morris, O. Riordan, *Linear algebra and bootstrap percolation* (2012), Lemma 3; Lemma 3.1 of
arXiv:2408.15093). Let `w e` be vectors, for the edges `e` of `G`, such that for every member `A` of
`𝒞` contained in `G` the vector of every edge of `A` belongs to the span of the vectors of the other
edges of `A`. Then every weakly saturated hypergraph in `G` has at least as many edges as the
dimension of the span of all the vectors. -/
theorem IsWeaklySaturated.finrank_span_le_card {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {w : Finset α → E}
    (hw : ∀ A ∈ 𝒞, A ⊆ G → ∀ e ∈ A, w e ∈ Submodule.span K (w '' (A \ {e} : Finset (Finset α))))
    (h : IsWeaklySaturated 𝒞 G H) : finrank K (Submodule.span K (w '' G)) ≤ #H := by
  classical
  rw [isWeaklySaturated_iff] at h
  let A : Finset (Finset α) := {e ∈ G | w e ∈ Submodule.span K (w '' H)}
  have hA : A = G := by
    by_contra hne
    obtain ⟨e, heG, heA, C, hC, heC, hCA⟩ := h.2 A
      (fun e he => mem_filter.2 ⟨h.1 he, Submodule.subset_span ⟨e, he, rfl⟩⟩)
      ((filter_subset _ G).ssubset_of_ne hne)
    refine heA (mem_filter.2 ⟨heG, Submodule.span_le.2 ?_ (hw C hC ?_ e heC)⟩)
    · rintro _ ⟨f, hf, rfl⟩
      have hf' := mem_sdiff.1 (mem_coe.1 hf)
      exact (mem_filter.1 ((mem_insert.1 (hCA hf'.1)).resolve_left
        fun h => hf'.2 (mem_singleton.2 h))).2
    · exact hCA.trans (insert_subset heG (filter_subset _ G))
  have hle : Submodule.span K (w '' G) ≤ Submodule.span K (w '' H) := by
    rw [Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    rw [← hA] at he
    exact (mem_filter.1 (mem_coe.1 he)).2
  have : FiniteDimensional K (Submodule.span K (w '' H)) :=
    FiniteDimensional.span_of_finite K (H.finite_toSet.image w)
  refine (Submodule.finrank_mono hle).trans ?_
  rw [← coe_image]
  exact (finrank_span_finset_le_card _).trans card_image_le

end TopComb.WeakSaturation
