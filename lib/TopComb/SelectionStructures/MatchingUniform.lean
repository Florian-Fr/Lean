module

public import TopComb.SelectionStructures.Matching
public import TopComb.Combinatorics.MatchingConnectivity

/-!
# Selection structures of matchings in uniform hypergraphs

Let `h : E → Finset α` be the edges of a finite `k`-uniform multi-hypergraph that contains the
complete `k`-uniform hypergraph on a set `A` of `a ≥ k` points.

* `isConnBelow_matchingOn`, `connGE_matchingComplex`: **the matching complex is
  `(⌊(a + 2k - 3) / (2k - 1)⌋ - 2)`-connected.** The edges outside the complete hypergraph are added
  one at a time. Each of them adds a cone over the matching complex of a hypergraph that contains
  the complete hypergraph on at least `a - k` points.
* `isLinkConnected_matchingOn`: the corresponding statement for all links.
* `isSelectionStructure_matchingComplex`: **the selection structure of the matchings** with at most
  `d + 1` edges in the complete `k`-uniform hypergraph on `N` points.

These are Lemma 5 and Theorem 9 of P. Soberón, *KKM theorems and discrete geometry beyond matroids*,
arXiv:2606.16832. The case of the complete hypergraph itself is a theorem of A. Björner, L. Lovász,
S. T. Vrećica and R. T. Živaljević, see `TopComb.Combinatorics.MatchingConnectivity`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopologicalSpace

namespace TopComb.SelectionStructures

variable {E : Type*} {α : Type} [DecidableEq E] [DecidableEq α] [Fintype α] {h : E → Finset α}
  {k : ℕ}

/-- The base case: every edge in `S` is one of the `k`-subsets of `A`, and every `k`-subset of `A`
occurs exactly once. -/
private theorem isConnBelow_matchingOn_of_bijective (hk : 0 < k) {S : Finset E} {A : Finset α}
    (hS : ∀ e ∈ S, h e ∈ powersetCard k A) (hinj : Set.InjOn h S)
    (hA : ∀ X ∈ powersetCard k A, ∃ e ∈ S, h e = X) {c : ℕ} (hkA : k ≤ #A)
    (hc : c * (2 * k - 1) + 2 ≤ #A) : IsConnBelow c (Nerve.Poly (matchingOn h S)) := by
  let f : E → Finset α × Option E := fun e => (h e, if e ∈ S then none else some e)
  let g : Finset α → Finset α × Option E := fun X => (X, none)
  have hf : Function.Injective f := by
    intro e e' he
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 he
    by_cases heS : e ∈ S <;> by_cases heS' : e' ∈ S <;> simp [f, heS, heS'] at h₁ h₂
    · exact hinj heS heS' h₁
    · exact h₂
  have hg : Function.Injective g := fun _ _ h => congrArg Prod.fst h
  have hfS : ∀ e ∈ S, f e = g (h e) := fun e he => by simp [f, g, he]
  have key : (matchingOn h S).map f = (MatchingConnectivity.matchingPre k A).map g := by
    refine SetLike.ext fun τ => ?_
    rw [mem_map_iff, mem_map_iff]
    constructor
    · rintro ⟨σ, ⟨⟨hne, hσ⟩, hσS⟩, rfl⟩
      refine ⟨σ.image h, MatchingConnectivity.mem_matchingPre.2 ⟨hne.image h, fun X hX => ?_, ?_⟩,
        ?_⟩
      · obtain ⟨e, he, rfl⟩ := mem_image.1 hX
        exact mem_powersetCard.1 (hS e (hσS he))
      · rw [coe_image]
        rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ hee'
        exact hσ he he' fun h' => hee' (congrArg h h')
      · rw [image_image]
        exact image_congr fun e he => (hfS e (hσS he)).symm
    · rintro ⟨ρ, hρ, rfl⟩
      obtain ⟨hne, hρA, hρ⟩ := MatchingConnectivity.mem_matchingPre.1 hρ
      have : ∀ X ∈ ρ, ∃ e ∈ S, h e = X := fun X hX => hA X (mem_powersetCard.2 (hρA X hX))
      have hE : Nonempty E := hne.elim fun X hX => ⟨(this X hX).choose⟩
      choose! e he heX using this
      refine ⟨ρ.image e, ⟨⟨hne.image e, ?_⟩, fun x hx => ?_⟩, ?_⟩
      · rw [coe_image]
        rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hXY
        rw [heX X hX, heX Y hY]
        exact hρ hX hY fun h' => hXY (congrArg e h')
      · obtain ⟨X, hX, rfl⟩ := mem_image.1 hx
        exact he X hX
      · rw [image_image]
        exact image_congr fun X hX => by rw [Function.comp_apply, hfS _ (he X hX), heX X hX]
  rw [IsConnBelow.homeomorph_iff (Nerve.relabelHomeomorph (matchingOn h S) ⟨f, hf⟩)]
  change IsConnBelow c (Nerve.Poly ((matchingOn h S).map f))
  rw [key]
  exact (IsConnBelow.homeomorph_iff (Nerve.relabelHomeomorph _ ⟨g, hg⟩) c).1
    (MatchingConnectivity.isConnBelow_matchingPre hk c A hkA hc)

/-- **Hypergraphs that contain a complete uniform hypergraph.** Let `S` be a finite set of edges
with `k` points, and let every `k`-subset of `A` be an edge in `S`. If `A` has at least `k` and at
least `c (2k - 1) + 2` elements, then the matching complex of `S` is `(c - 1)`-connected. -/
theorem isConnBelow_matchingOn (hk : 0 < k) (hcard : ∀ e, #(h e) = k) {S : Finset E} {A : Finset α}
    (hA : ∀ X ∈ powersetCard k A, ∃ e ∈ S, h e = X) {c : ℕ} (hkA : k ≤ #A)
    (hc : c * (2 * k - 1) + 2 ≤ #A) : IsConnBelow c (Nerve.Poly (matchingOn h S)) := by
  have hne : ∀ e, (h e).Nonempty := fun e => card_pos.1 (hcard e ▸ hk)
  induction c generalizing S A with
  | zero =>
    obtain ⟨X, hX⟩ := powersetCard_nonempty.2 hkA
    obtain ⟨e, he, -⟩ := hA X hX
    exact (isConnBelow_zero _).2 (nonempty_poly_matchingOn he)
  | succ c ih =>
    induction hn : #S using Nat.strong_induction_on generalizing S with
    | _ n ihn =>
    by_cases hred : ∃ e₀ ∈ S, ∀ X ∈ powersetCard k A, ∃ e ∈ S.erase e₀, h e = X
    · obtain ⟨e₀, he₀, hA'⟩ := hred
      refine isConnBelow_of_deletion_link (singleton_mem_matchingOn.2 he₀) ?_ ?_
      · rw [deletion_matchingOn]
        exact ihn _ (hn ▸ card_erase_lt_of_mem he₀) hA' rfl
      · rw [link_singleton_matchingOn hne he₀]
        have h₁ := le_card_sdiff (h e₀) A
        rw [hcard] at h₁
        have h₂ : (c + 1) * (2 * k - 1) = c * (2 * k - 1) + (2 * k - 1) := by ring
        refine ih (A := A \ h e₀) (fun X hX => ?_) (by omega) (by omega)
        obtain ⟨hXA, hXk⟩ := mem_powersetCard.1 hX
        obtain ⟨e, he, rfl⟩ := hA X (mem_powersetCard.2 ⟨hXA.trans sdiff_subset, hXk⟩)
        exact ⟨e, mem_filter.2 ⟨he, disjoint_left.2 fun x hx => (mem_sdiff.1 (hXA hx)).2⟩, rfl⟩
    · push Not at hred
      have key : ∀ e ∈ S, h e ∈ powersetCard k A ∧ ∀ e' ∈ S, h e' = h e → e' = e := by
        intro e he
        obtain ⟨X, hX, hXe⟩ := hred e he
        obtain ⟨e', he', rfl⟩ := hA X hX
        have huniq : ∀ f ∈ S, h f = h e' → f = e := fun f hf hfe => by
          by_contra hne'
          exact hXe f (mem_erase.2 ⟨hne', hf⟩) hfe
        obtain rfl := huniq e' he' rfl
        exact ⟨hX, huniq⟩
      exact isConnBelow_matchingOn_of_bijective hk (fun e he => (key e he).1)
        (fun e he e' he' hee' => (key e' he').2 e he hee') hA hkA hc

/-- **Connectivity of matching complexes** (Lemma 5 of arXiv:2606.16832). Let `h e`, `e ∈ E`, be the
edges of a finite `k`-uniform multi-hypergraph that contains the complete `k`-uniform hypergraph on
the set `A` of `a ≥ k` points. Then the matching complex of the hypergraph is `(ν - 2)`-connected
for `ν = ⌊(a + 2k - 3) / (2k - 1)⌋`. -/
theorem connGE_matchingComplex [Finite E] (hk : 0 < k) (hcard : ∀ e, #(h e) = k) {A : Finset α}
    (hA : ∀ X ⊆ A, #X = k → ∃ e, h e = X) (hkA : k ≤ #A) :
    ConnGE (Nerve.Poly (matchingComplex h)) ((((#A + 2 * k - 3) / (2 * k - 1) : ℕ) : ℤ) - 2) := by
  have := Fintype.ofFinite E
  intro c hc
  have hl : c + 1 ≤ (#A + 2 * k - 3) / (2 * k - 1) := by omega
  have hm := (Nat.le_div_iff_mul_le (show 0 < 2 * k - 1 by omega)).1 hl
  rw [Nat.add_mul, one_mul] at hm
  rw [← inducedComplex_univ (matchingComplex h)]
  refine isConnBelow_matchingOn hk hcard (fun X hX => ?_) hkA (by omega)
  obtain ⟨e, he⟩ := hA X (mem_powersetCard.1 hX).1 (mem_powersetCard.1 hX).2
  exact ⟨e, mem_univ e, he⟩

/-- **Links in matching complexes.** Let `S` be a finite set of edges with `k` points that contains
all `k`-subsets of `A`. If `A` has at least `k (d + 1)` and at least `d (2k - 1) + 2` elements, then
the link of every matching `σ` in `S` with at most `d` edges, `σ = ∅` included, is
`(d - 1 - |σ|)`-connected. -/
theorem isLinkConnected_matchingOn (hk : 0 < k) (hcard : ∀ e, #(h e) = k) {S : Finset E}
    {A : Finset α} (hA : ∀ X ∈ powersetCard k A, ∃ e ∈ S, h e = X) {d : ℕ}
    (hkA : k * (d + 1) ≤ #A) (hd : d * (2 * k - 1) + 2 ≤ #A) :
    IsLinkConnected d (matchingOn h S) := by
  intro σ hσ hσd
  rw [link_matchingOn (fun e => card_pos.1 (hcard e ▸ hk)) hσ]
  have h₁ : #(σ.biUnion h) ≤ #σ * k := card_biUnion_le_card_mul _ _ _ fun e _ => (hcard e).le
  have h₂ := le_card_sdiff (σ.biUnion h) A
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hσd
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have h₃ : (#σ + m) * (2 * (l + 1) - 1) = #σ * (l + 1) + #σ * l + m * (2 * (l + 1) - 1) := by
    rw [show 2 * (l + 1) - 1 = 2 * l + 1 by omega]
    ring
  have h₄ : (l + 1) * (#σ + m + 1) = #σ * (l + 1) + (l + 1) * m + (l + 1) := by ring
  rw [Nat.add_sub_cancel_left]
  refine isConnBelow_matchingOn hk hcard (A := A \ σ.biUnion h) (fun X hX => ?_)
    (by omega) (by omega)
  obtain ⟨hXA, hXk⟩ := mem_powersetCard.1 hX
  obtain ⟨e, he, rfl⟩ := hA X (mem_powersetCard.2 ⟨hXA.trans sdiff_subset, hXk⟩)
  refine ⟨e, mem_filter.2 ⟨he, fun f hf => disjoint_left.2 fun x hx hxf => ?_⟩, rfl⟩
  exact (mem_sdiff.1 (hXA hx)).2 (mem_biUnion.2 ⟨f, hf, hxf⟩)

/-- **The selection structure of matchings** (Theorem 9 of arXiv:2606.16832). Let `N`, `a`, `k` and
`d` be natural numbers with `k > 0`, `⌊(a + 2k - 3) / (2k - 1)⌋ ≥ d + 1` and `N ≥ a ≥ k (d + 1)`.
Let `W` be the set of all `k`-subsets of a set with `N` elements. The complex of the matchings with
at most `d + 1` edges and the family of all `U ⊆ W` that contain all `k`-subsets of some set with
`a` elements form a `d`-admissible selection structure. -/
theorem isSelectionStructure_matchingComplex {N a k d : ℕ} (hk : 0 < k)
    (hν : d + 1 ≤ (a + 2 * k - 3) / (2 * k - 1)) (haN : a ≤ N) (ha : k * (d + 1) ≤ a) :
    IsSelectionStructure d
      ((matchingComplex fun e : {X : Finset (Fin N) // #X = k} => e.1).skeleton d)
      {U | ∃ A : Finset (Fin N), #A = a ∧ ∀ e : {X : Finset (Fin N) // #X = k}, e.1 ⊆ A →
        e ∈ U} := by
  refine isSelectionStructure_of_isLinkConnected ⟨univ, ?_⟩ ?_ ?_
  · obtain ⟨A, -, hA⟩ := exists_subset_card_eq
      (show a ≤ #(univ : Finset (Fin N)) by rwa [card_univ, Fintype.card_fin])
    exact ⟨A, hA, fun e _ => mem_univ e⟩
  · rintro U U' hUU' ⟨A, hA, h⟩
    exact ⟨A, hA, fun e he => hUU' (h e he)⟩
  · rintro U ⟨A, rfl, h⟩
    have hm := (Nat.le_div_iff_mul_le (show 0 < 2 * k - 1 by omega)).1 hν
    rw [Nat.add_mul, one_mul] at hm
    refine isLinkConnected_matchingOn hk (fun e => e.2) (A := A) (fun X hX => ?_) ha (by omega)
    obtain ⟨hXA, hXk⟩ := mem_powersetCard.1 hX
    exact ⟨⟨X, hXk⟩, h _ hXA, rfl⟩

end TopComb.SelectionStructures
