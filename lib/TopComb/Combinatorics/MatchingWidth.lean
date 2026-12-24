module

public import TopComb.Connectivity.CliqueDegree
public import TopComb.Index.TopologicalHall

/-!
# Matching width and disjoint representatives

R. Meshulam, *The Clique Complex and Hypergraph Matching*, Combinatorica 21 (2001),
[doi:10.1007/s004930170006](https://doi.org/10.1007/s004930170006).

A family has matching width at least `k` if it has a matching that cannot be met by
fewer than `k` members of the family. The corresponding vertices of the disjointness
graph form a clique in which every set of fewer than `k` vertices of the graph has a
common neighbour. This implies that the matching complex is `(k - 2)`-connected.

In the colored theorem the choice between the matching-width and width hypotheses
can be made separately for each set of colors. Edges are labeled by their colors
before applying the topological Hall theorem. If an empty edge is present then the
corresponding vertex is the apex of a cone, and the connectivity bound holds for every `k`.
-/

@[expose] public section

noncomputable section

open Finset TopologicalSpace

namespace TopComb.MatchingWidth

open CliqueConn

variable {V α : Type}

/-- A clique `C` in the graph induced on `W` contains a common neighbour of each set of
at most `j` vertices of `W`. Then the clique complex on `W` is `(j - 1)`-connected. -/
theorem isConnBelow_cliqueCx_of_clique {Γ : SimpleGraph V} (W : Finset V) (C : Set V)
    (j : ℕ) (hCW : C ⊆ ↑W) (hC : Γ.IsClique C)
    (h : ∀ S ⊆ W, S.card ≤ j → ∃ u ∈ C, ∀ v ∈ S, Γ.Adj u v) :
    IsConnBelow j (Nerve.Poly (cliqueCx Γ ↑W)) := by
  classical
  induction hn : W.card using Nat.strong_induction_on generalizing W C j with
  | _ n ih =>
  subst hn
  obtain ⟨u, hu, -⟩ := h ∅ (empty_subset _) (Nat.zero_le _)
  cases j with
  | zero =>
    rw [isConnBelow_zero]
    exact nonempty_poly_cliqueCx (hCW hu)
  | succ j =>
    by_cases hWC : (↑W : Set V) ⊆ C
    · exact isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _)
        (isCone_cliqueCx (hCW hu) fun _ hx hxu => hC (hWC hx) hu hxu) _
    obtain ⟨v, hvW, hvC⟩ := Set.not_subset.mp hWC
    -- Delete the vertex v outside C. The same clique witnesses the bound on the deletion.
    let A := W.erase v
    have hA : A ⊆ W := erase_subset _ _
    have hlt : A.card < W.card := card_erase_lt_of_mem hvW
    have hvA : v ∉ A := notMem_erase _ _
    have hCA : C ⊆ ↑A := fun x hx =>
      mem_erase.mpr ⟨fun e => hvC (e ▸ hx), hCW hx⟩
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
    -- In the link use the neighbours of v in C, adjoining v to each test set.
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
      intro S hS hc
      have hvS : v ∉ S := fun hs => hvA (hBA (hS hs))
      obtain ⟨w, hwC, hw⟩ := h (insert v S) (insert_subset hvW (hS.trans (hBA.trans hA)))
        (by rw [card_insert_of_notMem hvS]; omega)
      exact ⟨w, ⟨hwC, hw v (mem_insert_self _ _)⟩, fun x hx => hw x (mem_insert_of_mem hx)⟩

/-- No family of fewer than `k` edges meets every edge of `H`. -/
def WidthGE (H : Finset (Finset α)) (k : ℕ) : Prop :=
  ∀ T ⊆ H, T.card < k → ∃ A ∈ H, ∀ B ∈ T, Disjoint A B

/-- There is a matching in `H` that no family of fewer than `k` edges of `H` meets. -/
def MatchingWidthGE (H : Finset (Finset α)) (k : ℕ) : Prop :=
  ∃ M ⊆ H, (M : Set (Finset α)).Pairwise Disjoint ∧
    ∀ T ⊆ H, T.card < k → ∃ A ∈ M, ∀ B ∈ T, Disjoint A B

/-- The disjointness graph of an indexed family, allowing repeated edges. -/
def disjGraph (B : V → Finset α) : SimpleGraph V where
  Adj u v := u ≠ v ∧ Disjoint (B u) (B v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The matching complex of a finite indexed family of matching width at least `k`
or width at least `2k - 1` is `(k - 2)`-connected, for `k ≥ 1`. -/
theorem isConnBelow_matching [DecidableEq α] (B : V → Finset α) (W : Finset V)
    {k : ℕ} (hk : 1 ≤ k)
    (h : MatchingWidthGE (W.image B) k ∨ WidthGE (W.image B) (2 * k - 1)) :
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
  rcases h with ⟨M, hM, hp, hhit⟩ | hw
  · -- Choose a single index for each edge in the matching.
    have hrep : ∀ A : M, ∃ u ∈ W, B u = A.1 := fun A => mem_image.mp (hM A.2)
    choose r hr hrB using hrep
    refine isConnBelow_cliqueCx_of_clique W (Set.range r) _
      (by rintro _ ⟨A, rfl⟩; exact hr A) ?_ ?_
    · rintro _ ⟨A, rfl⟩ _ ⟨D, rfl⟩ hne
      refine adj (r A) (hr A) (r D) ?_
      rw [hrB, hrB]
      exact hp A.2 D.2 (fun e => hne (congrArg r (Subtype.ext e)))
    · intro S hS hc
      obtain ⟨A, hAM, hA⟩ := hhit (S.image B) (Finset.image_mono B hS)
        (card_image_le.trans_lt (by omega))
      let a : M := ⟨A, hAM⟩
      refine ⟨r a, ⟨a, rfl⟩, fun v hv => adj _ (hr a) _ ?_⟩
      rw [hrB]
      exact hA _ (mem_image_of_mem B hv)
  · have hm := isConnBelow_cliqueCx_meshulam (Γ := disjGraph B) (2 * k - 2) W
      fun S hS hc => by
        obtain ⟨A, hAW, hA⟩ := hw (S.image B) (Finset.image_mono B hS)
          (card_image_le.trans_lt (by omega))
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hAW
        exact ⟨u, mem_commonNbhd.mpr ⟨hu, fun v hv => adj _ hu v (hA _ (mem_image_of_mem B hv))⟩⟩
    rwa [show (2 * k - 2) / 2 = k - 1 by omega] at hm

/-- The matching complex on the labels of an indexed family. -/
def matchingComplex (B : V → Finset α) : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ (s : Set V).Pairwise fun u v => Disjoint (B u) (B v)}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hp⟩
    exact ⟨hs, fun t hts ht => ⟨ht, hp.mono (coe_subset.mpr hts)⟩⟩
  singleton_mem v := ⟨singleton_nonempty v, by simp⟩

/-- The matching complex induced on `W` is the clique complex of the disjointness graph on
`W`. -/
theorem fullSub_matchingComplex (B : V → Finset α) (W : Set V) :
    Nerve.fullSub (matchingComplex B).toPreAbstractSimplicialComplex W =
      cliqueCx (disjGraph B) W := by
  refine SetLike.ext fun σ => ?_
  rw [Nerve.mem_fullSub, mem_cliqueCx]
  change ((σ.Nonempty ∧ (σ : Set V).Pairwise (fun u v => Disjoint (B u) (B v))) ∧
    (σ : Set V) ⊆ W) ↔ _
  constructor
  · rintro ⟨⟨hne, hp⟩, hsub⟩
    exact ⟨hne, hsub, fun _ hu _ hv huv => ⟨huv, hp hu hv huv⟩⟩
  · rintro ⟨hne, hsub, hp⟩
    exact ⟨⟨hne, fun _ hu _ hv huv => (hp hu hv huv).2⟩, hsub⟩

/-- **Meshulam's hypergraph matching theorem.** Suppose that for every nonempty set `I`
of colors, the union of the families of these colors has matching width at least
`|I|` or width at least `2|I| - 1`. Then the families have disjoint representatives. -/
theorem exists_disjoint_representatives {ι : Type} [Finite ι] [DecidableEq α]
    (F : ι → Finset (Finset α))
    (hw : ∀ I : Finset ι, I.Nonempty →
      MatchingWidthGE (I.biUnion F) I.card ∨ WidthGE (I.biUnion F) (2 * I.card - 1)) :
    ∃ A : ι → Finset α, (∀ i, A i ∈ F i) ∧ Pairwise fun i j => Disjoint (A i) (A j) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hempty => exact ⟨isEmptyElim, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  | inr hne =>
    have : Fintype ι := Fintype.ofFinite ι
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
    let e : ι ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
    let V := Σ i, ↥(F i)
    let B : V → Finset α := fun v => v.2.1
    let f : V → Fin (m + 1) := fun v => e v.1
    have hall : TopologicalHall.HallCondition (matchingComplex B) f := by
      intro I hI
      let W : Finset V := univ.filter fun v => f v ∈ I
      have hW : (↑W : Set V) = f ⁻¹' (↑I : Set (Fin (m + 1))) := by
        ext v
        simp [W]
      have hFam : W.image B = (I.image e.symm).biUnion F := by
        ext A
        rw [mem_image, mem_biUnion]
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨v.1, mem_image.mpr ⟨f v, (mem_filter.mp hv).2, e.symm_apply_apply v.1⟩,
            v.2.2⟩
        · rintro ⟨i, hi, hA⟩
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
          refine ⟨⟨e.symm j, A, hA⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
          change e (e.symm j) ∈ I
          rwa [e.apply_symm_apply]
      rw [fullSub_matchingComplex, ← hW]
      refine isConnBelow_matching B W hI.card_pos ?_
      have h := hw (I.image e.symm) (hI.image _)
      rw [card_image_of_injective _ e.symm.injective, ← hFam] at h
      exact h
    obtain ⟨σ, hσ, himage⟩ :=
      TopologicalHall.exists_image_eq_univ (matchingComplex B) f hall
    have hrep : ∀ i, ∃ v ∈ σ, f v = e i := by
      intro i
      exact mem_image.mp (show e i ∈ σ.image f by rw [himage]; exact mem_univ _)
    choose v hv hf using hrep
    have hv' : ∀ i, (v i).1 = i := fun i => e.injective (hf i)
    refine ⟨fun i => B (v i), fun i => ?_, fun i j hij => ?_⟩
    · have h : B (v i) ∈ F (v i).1 := (v i).2.2
      rwa [hv' i] at h
    · have hne : v i ≠ v j := fun h => hij (by rw [← hv' i, ← hv' j, h])
      exact hσ.2 (hv i) (hv j) hne

end TopComb.MatchingWidth
