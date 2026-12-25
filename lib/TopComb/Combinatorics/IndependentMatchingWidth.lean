module

public import TopComb.Combinatorics.IndependentTransversal
public import TopComb.Combinatorics.MatchingWidth

/-!
# Hall's theorem for hypergraphs

R. Aharoni and P. Haxell, *Hall's theorem for hypergraphs*, J. Graph Theory 35 (2000), 83–88,
[doi:10.1002/1097-0118(200010)35:2<83::AID-JGT2>3.0.CO;2-V](https://doi.org/10.1002/1097-0118%28200010%2935%3A2%3C83%3A%3AAID-JGT2%3E3.0.CO%3B2-V).

A set of edges pins a matching `M` if every edge of `M` meets one of its members. A family of
hypergraphs has a system of disjoint representatives if one can choose an edge in every hypergraph
such that the chosen edges are pairwise disjoint.

* `TopComb.MatchingWidth.exists_disjoint_representatives_of_independent`: the theorem of Aharoni and
  Haxell. If for every nonempty set `I` of hypergraphs of the family their union contains a matching
  that is not pinned by fewer than `|I|` pairwise disjoint edges of the union, then the family has a
  system of disjoint representatives.
* `TopComb.MatchingWidth.exists_disjoint_representatives_of_matching_card`: if the edges have at
  most `r` vertices, it is enough that the union contains a matching of more than `r (|I| - 1)`
  edges.

The matching gives a clique `C` in the graph of disjoint pairs of edges, and every clique with
fewer than `|I|` vertices has a common neighbour in `C`. The connectivity of the clique complex
follows by deleting the vertices outside `C` one at a time: the test sets in the link of a vertex
are cliques to which this vertex can be added.
-/

@[expose] public section

noncomputable section

open Finset TopologicalSpace

namespace TopComb.MatchingWidth

open CliqueConn

variable {V α : Type}

/-- Let `C` be a clique in the graph induced on `W`. If every clique of at most `j` vertices of `W`
has a common neighbour in `C`, then the clique complex on `W` is `(j - 1)`-connected. -/
theorem isConnBelow_cliqueCx_of_clique_of_isClique {Γ : SimpleGraph V} (W : Finset V) (C : Set V)
    (j : ℕ) (hCW : C ⊆ ↑W) (hC : Γ.IsClique C)
    (h : ∀ S ⊆ W, Γ.IsClique (S : Set V) → S.card ≤ j → ∃ u ∈ C, ∀ v ∈ S, Γ.Adj u v) :
    IsConnBelow j (Nerve.Poly (cliqueCx Γ ↑W)) := by
  classical
  induction hn : W.card using Nat.strong_induction_on generalizing W C j with
  | _ n ih =>
  subst hn
  obtain ⟨u, hu, -⟩ := h ∅ (empty_subset _) (by simp) (Nat.zero_le _)
  cases j with
  | zero =>
    rw [isConnBelow_zero]
    exact nonempty_poly_cliqueCx (hCW hu)
  | succ j =>
    by_cases hWC : (↑W : Set V) ⊆ C
    · exact isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _)
        (isCone_cliqueCx (hCW hu) fun _ hx hxu => hC (hWC hx) hu hxu) _
    obtain ⟨v, hvW, hvC⟩ := Set.not_subset.mp hWC
    -- Delete a vertex `v` outside of `C`.
    let A := W.erase v
    have hA : A ⊆ W := erase_subset _ _
    have hlt : A.card < W.card := card_erase_lt_of_mem hvW
    have hvA : v ∉ A := notMem_erase _ _
    have hCA : C ⊆ ↑A := fun x hx => mem_erase.mpr ⟨fun e => hvC (e ▸ hx), hCW hx⟩
    have hdel : IsConnBelow (j + 1) (Nerve.Poly (cliqueCx Γ ↑A)) :=
      ih _ hlt A C (j + 1) hCA hC (fun S hS => h S (hS.trans hA)) rfl
    have heq : (↑W : Set V) = insert v ↑A := by
      rw [← coe_insert, show insert v A = W from insert_erase hvW]
    rw [heq, cliqueCx_insert_eq_sup]
    refine isConnBelow_poly_sup ⊤ hdel ?_ ?_
    · refine isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _)
        (isCone_cliqueCx (A := insert v ↑A ∩ cnbhd Γ v) (d := v)
          ⟨Set.mem_insert v _, (Or.inl rfl : v = v ∨ Γ.Adj v v)⟩ ?_) _
      intro x hx hxv
      exact (show x = v ∨ Γ.Adj x v from hx.2).resolve_left hxv
    -- In the link of `v`, the test cliques are those to which `v` can be added.
    · let B := A.filter fun x => Γ.Adj x v
      have hBA : B ⊆ A := filter_subset _ _
      have hBeq : (↑A : Set V) ∩ (insert v ↑A ∩ cnbhd Γ v) = ↑B := by
        ext x
        simp only [B, coe_filter, Set.mem_inter_iff, Set.mem_insert_iff, mem_coe,
          Set.mem_ofPred_eq, cnbhd]
        constructor
        · rintro ⟨hxA, -, rfl | hadj⟩
          · exact absurd hxA hvA
          · exact ⟨hxA, hadj⟩
        · rintro ⟨hxA, hadj⟩
          exact ⟨hxA, Or.inr hxA, Or.inr hadj⟩
      rw [cliqueCx_inf, hBeq]
      refine ih _ ((card_le_card hBA).trans_lt hlt) B {x ∈ C | Γ.Adj x v} j
        (fun _ hx => mem_filter.mpr ⟨hCA hx.1, hx.2⟩)
        (hC.subset (fun _ hx => hx.1)) ?_ rfl
      intro S hS hScl hc
      have hvS : v ∉ S := fun hs => hvA (hBA (hS hs))
      obtain ⟨w, hwC, hw⟩ := h (insert v S) (insert_subset hvW (hS.trans (hBA.trans hA)))
        (by
          rw [coe_insert]
          exact hScl.insert fun b hb _ => (mem_filter.mp (hS hb)).2.symm)
        (by rw [card_insert_of_notMem hvS]; omega)
      exact ⟨w, ⟨hwC, hw v (mem_insert_self _ _)⟩, fun x hx => hw x (mem_insert_of_mem hx)⟩

/-- There is a matching in `H` that is not pinned by fewer than `k` pairwise disjoint edges of
`H`: for every set of fewer than `k` pairwise disjoint edges of `H`, some edge of the matching is
disjoint from all of them. This says that the independent matching width of `H`, as defined in
R. Aharoni, E. Berger and R. Ziv, arXiv:math/9912134, is at least `k`. -/
def IndependentMatchingWidthGE (H : Finset (Finset α)) (k : ℕ) : Prop :=
  ∃ M ⊆ H, (M : Set (Finset α)).Pairwise Disjoint ∧
    ∀ T ⊆ H, (T : Set (Finset α)).Pairwise Disjoint → T.card < k → ∃ A ∈ M, ∀ B ∈ T, Disjoint A B

/-- The independent matching width is at least the matching width. -/
theorem MatchingWidthGE.independent {H : Finset (Finset α)} {k : ℕ} (h : MatchingWidthGE H k) :
    IndependentMatchingWidthGE H k :=
  let ⟨M, hM, hp, hT⟩ := h
  ⟨M, hM, hp, fun T hTH _ => hT T hTH⟩

/-- The matching complex of a finite indexed family of independent matching width at least `k` is
`(k - 2)`-connected, for `k ≥ 1`. -/
theorem isConnBelow_matching_of_independent [DecidableEq α] (B : V → Finset α) (W : Finset V)
    {k : ℕ} (hk : 1 ≤ k) (h : IndependentMatchingWidthGE (W.image B) k) :
    IsConnBelow (k - 1) (Nerve.Poly (cliqueCx (disjGraph B) ↑W)) := by
  classical
  by_cases hempty : ∃ v ∈ W, B v = ∅
  · obtain ⟨v, hv, hB⟩ := hempty
    exact isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _)
      (isCone_cliqueCx (mem_coe.2 hv) fun x _ hxv =>
        show x ≠ v ∧ Disjoint (B x) (B v) from ⟨hxv, by rw [hB]; exact disjoint_bot_right⟩) _
  have adj : ∀ u ∈ W, ∀ v, Disjoint (B u) (B v) → (disjGraph B).Adj u v := by
    intro u hu v hd
    refine ⟨fun he => ?_, hd⟩
    subst v
    exact hempty ⟨u, hu, disjoint_self.mp hd⟩
  obtain ⟨M, hM, hp, hhit⟩ := h
  have hrep : ∀ A : M, ∃ u ∈ W, B u = A.1 := fun A => mem_image.mp (hM A.2)
  choose r hr hrB using hrep
  refine isConnBelow_cliqueCx_of_clique_of_isClique W (Set.range r) _
    (by rintro _ ⟨A, rfl⟩; exact hr A) ?_ ?_
  · rintro _ ⟨A, rfl⟩ _ ⟨D, rfl⟩ hne
    refine adj (r A) (hr A) (r D) ?_
    rw [hrB, hrB]
    exact hp A.2 D.2 (fun e => hne (congrArg r (Subtype.ext e)))
  · intro S hS hScl hc
    obtain ⟨A, hAM, hA⟩ := hhit (S.image B) (Finset.image_mono B hS)
      (by
        rintro _ hX _ hY hXY
        obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp hX)
        obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_coe.mp hY)
        exact (hScl hx hy fun e => hXY (congrArg B e)).2)
      (card_image_le.trans_lt (by omega))
    let a : M := ⟨A, hAM⟩
    refine ⟨r a, ⟨a, rfl⟩, fun v hv => adj _ (hr a) _ ?_⟩
    rw [hrB]
    exact hA _ (mem_image_of_mem B hv)

/-- **Hall's theorem for hypergraphs** of R. Aharoni and P. Haxell (*Hall's theorem for
hypergraphs*, 2000). Let `F i`, `i ∈ ι`, be a finite family of finite hypergraphs. If for every
nonempty set `I` of indices the union of the hypergraphs `F i`, `i ∈ I`, contains a matching that
is not pinned by fewer than `|I|` pairwise disjoint edges of this union, then one can choose
pairwise disjoint edges `A i ∈ F i`. -/
theorem exists_disjoint_representatives_of_independent {ι : Type} [Finite ι] [DecidableEq α]
    (F : ι → Finset (Finset α))
    (hw : ∀ I : Finset ι, I.Nonempty → IndependentMatchingWidthGE (I.biUnion F) I.card) :
    ∃ A : ι → Finset α, (∀ i, A i ∈ F i) ∧ Pairwise fun i j => Disjoint (A i) (A j) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let V := Σ i, ↥(F i)
  let B : V → Finset α := fun v => v.2.1
  obtain ⟨t, ht, hadj⟩ := exists_rainbow_clique (disjGraph B) (fun v : V => v.1) fun I hI => by
    let W : Finset V := univ.filter fun v => v.1 ∈ I
    have hW : (fun v : V => v.1) ⁻¹' (I : Set ι) = (W : Set V) := by ext v; simp [W]
    have hFam : W.image B = I.biUnion F := by
      ext A
      rw [mem_image, mem_biUnion]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v.1, (mem_filter.mp hv).2, v.2.2⟩
      · rintro ⟨i, hi, hA⟩
        exact ⟨⟨i, A, hA⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
    rw [hW]
    exact isConnBelow_matching_of_independent B W hI.card_pos (hFam ▸ hw I hI)
  refine ⟨fun i => B (t i), fun i => ?_, fun i j hij => (hadj hij).2⟩
  have h : B (t i) ∈ F (t i).1 := (t i).2.2
  rwa [ht i] at h

/-- The criterion of Aharoni and Haxell for hypergraphs of bounded rank. Let `F i`, `i ∈ ι`, be a
finite family of finite hypergraphs whose edges have at most `r` vertices. If for every nonempty
set `I` of indices the union of the hypergraphs `F i`, `i ∈ I`, contains a matching with more than
`r (|I| - 1)` edges, then one can choose pairwise disjoint edges `A i ∈ F i`. -/
theorem exists_disjoint_representatives_of_matching_card {ι : Type} [Finite ι] [DecidableEq α]
    (F : ι → Finset (Finset α)) (r : ℕ) (hr : ∀ i, ∀ A ∈ F i, A.card ≤ r)
    (hw : ∀ I : Finset ι, I.Nonempty → ∃ M ⊆ I.biUnion F,
      (M : Set (Finset α)).Pairwise Disjoint ∧ r * (I.card - 1) < M.card) :
    ∃ A : ι → Finset α, (∀ i, A i ∈ F i) ∧ Pairwise fun i j => Disjoint (A i) (A j) := by
  refine exists_disjoint_representatives_of_independent F fun I hI => ?_
  obtain ⟨M, hM, hp, hcard⟩ := hw I hI
  refine ⟨M, hM, hp, fun T hT _ hTc => ?_⟩
  -- Otherwise every edge of `M` contains a vertex of the union of `T`.
  by_contra! hcon
  have hex : ∀ A ∈ M, ∃ x ∈ T.biUnion id, x ∈ A := fun A hA => by
    obtain ⟨B, hB, hAB⟩ := hcon A hA
    obtain ⟨x, hxA, hxB⟩ := not_disjoint_iff.mp hAB
    exact ⟨x, mem_biUnion.mpr ⟨B, hB, hxB⟩, hxA⟩
  obtain ⟨A₀, hA₀⟩ : M.Nonempty := card_pos.mp (by omega)
  have : Nonempty α := (hex A₀ hA₀).nonempty
  choose! x hx hxA using hex
  have h1 : M.card ≤ (T.biUnion id).card := card_le_card_of_injOn x hx fun A hA B hB hAB => by
    by_contra hne
    exact disjoint_left.mp (hp hA hB hne) (hxA A hA) (hAB ▸ hxA B hB)
  have h2 : (T.biUnion id).card ≤ T.card * r := card_biUnion_le_card_mul _ _ _ fun B hB => by
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp (hT hB)
    exact hr i B hi
  have h3 : T.card * r ≤ (I.card - 1) * r := Nat.mul_le_mul_right r (by omega)
  rw [Nat.mul_comm] at hcard
  omega

end TopComb.MatchingWidth
