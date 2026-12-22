module

public import FanCovering.TopologicalHall

/-!
# Haxell's transversal bound for matchings

P. E. Haxell, *A condition for matchability in hypergraphs* (1995).
We use the closed star cover of the matching complex. When an intersection of
stars is not a cone, two of the corresponding links meet. This saves one point
in their union.
-/

@[expose] public section

noncomputable section

open TopComb TopologicalSpace TopComb.CliqueConn TopComb.NerveConn

namespace FanCovering

variable {V α : Type} {s : ℕ}

private theorem union_bound [DecidableEq α] [DecidableEq V] (B : V → Finset α)
    (hs : 0 < s) (hb : ∀ v, (B v).card ≤ s) {J : Finset V}
    {v w : V} (hv : v ∈ J) (hw : w ∈ J) (hvw : w ≠ v)
    (hi : ¬Disjoint (B v : Set α) (B w : Set α)) (hj : 2 ≤ J.card) :
    (J.biUnion B).card ≤ (2 * s - 1) * (J.card - 1) := by
  obtain ⟨a, hav, haw⟩ := Set.not_disjoint_iff.mp hi
  have ha : a ∈ B v ∩ (J.erase v).biUnion B :=
    Finset.mem_inter.mpr ⟨hav, Finset.mem_biUnion.mpr ⟨w, Finset.mem_erase.mpr ⟨hvw, hw⟩, haw⟩⟩
  have hp := Finset.card_pos.mpr (show (B v ∩ (J.erase v).biUnion B).Nonempty from ⟨_, ha⟩)
  have hc := Finset.card_union_add_card_inter (B v) ((J.erase v).biUnion B)
  have he : B v ∪ (J.erase v).biUnion B = J.biUnion B := by
    rw [← Finset.biUnion_insert, Finset.insert_erase hv]
  rw [he] at hc
  have hd := Finset.card_biUnion_le_card_mul (J.erase v) B s fun i _ => hb i
  rw [Finset.card_erase_of_mem hv] at hd
  have hk := Nat.mul_le_mul_left (s - 1) (show 1 ≤ J.card - 1 by omega)
  rw [show 2 * s - 1 = s + (s - 1) by omega, Nat.add_mul, Nat.mul_comm s]
  have := hb v
  omega

/-- For nonempty links of size at most s, transversal number greater than (2s − 1)c
gives a (c − 1)-connected matching complex, with nonemptiness at c = 0. -/
theorem matching_connectivity_of_transversals (B : V → Finset α)
    (hs : 0 < s) (hb : ∀ v, (B v).card ≤ s) (hne : ∀ v, (B v).Nonempty)
    (W : Finset V) (c : ℕ)
    (ht : ∀ T : Finset α, (∀ v ∈ W, ∃ a ∈ T, a ∈ B v) → (2*s-1)*c < T.card) :
    IsConnBelow c (Nerve.Poly (cliqueCx (disjGraph (fun v => (B v : Set α))) ↑W)) := by
  classical
  let Γ := disjGraph (fun v => (B v : Set α))
  induction c using Nat.strong_induction_on generalizing W with
  | _ c ih =>
  obtain ⟨v, hv⟩ : W.Nonempty := by
    by_contra h
    have := ht ∅ fun w hw => (h ⟨w, hw⟩).elim
    simp at this
  by_cases h0 : c = 0
  · rw [h0, isConnBelow_zero]
    exact nonempty_poly_cliqueCx (Finset.mem_coe.mpr hv)
  rw [← biSup_cliqueCx_cnbhd]
  refine isConnBelow_poly_biSup_of_antiRel (anti := fun _ _ => False)
    ⟨fun _ _ h => h, fun _ h => h, fun _ _ _ h => h.elim⟩ _ (fun _ _ h => h.elim) c W
    (Or.inl ⟨v, hv, fun _ _ h => h⟩) fun J hJW hJ hJc _ => ?_
  rcases biInf_star_cases W J hJ with ⟨d, -, hcone⟩ | ⟨heq, hnd⟩
  · exact isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _) hcone _
  rw [heq]
  have h2 := two_le_card_of_not_cone hJW hJ hnd
  obtain ⟨i, hi⟩ := hJ
  have hp : ∃ j ∈ J, j ≠ i ∧ ¬Disjoint (B i : Set α) (B j : Set α) := by
    by_contra! h
    apply hnd i hi
    refine Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun hj => ⟨hJW hi, ?_⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr ⟨hij, h j hj (Ne.symm hij)⟩
  obtain ⟨j, hj, hji, hij⟩ := hp
  have hU := union_bound B hs hb hi hj hji hij h2
  refine ih (c+1-J.card) (by omega) (commonNbhd Γ W J) fun T hT => ?_
  have hcov : ∀ x ∈ W, ∃ a ∈ T ∪ J.biUnion B, a ∈ B x := by
    intro x hx
    by_cases h : ∃ y ∈ J, ∃ a ∈ B y, a ∈ B x
    · obtain ⟨y, hy, a, hay, hax⟩ := h
      exact ⟨a, Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨y, hy, hay⟩)), hax⟩
    have hn : x ∈ commonNbhd Γ W J := by
      refine mem_commonNbhd.mpr ⟨hx, fun y hy => ⟨?_, ?_⟩⟩
      · rintro rfl
        obtain ⟨a, ha⟩ := hne x
        exact h ⟨x, hy, a, ha, ha⟩
      · exact Set.disjoint_left.mpr fun a ha hb' => h ⟨y, hy, a, hb', ha⟩
    obtain ⟨a, ha, hax⟩ := hT x hn
    exact ⟨a, Finset.mem_union.mpr (.inl ha), hax⟩
  have hsmall := (ht _ hcov).trans_le (Finset.card_union_le T (J.biUnion B))
  have hsum : (2*s-1)*(c+1-J.card) + (2*s-1)*(J.card-1) = (2*s-1)*c := by
    rw [← Nat.mul_add, show c + 1 - J.card + (J.card - 1) = c by omega]
  omega

/-- Haxell's matching theorem, in link notation. Every edge incident with
the left vertex i consists of i and one of the sets in F i. If each nonempty
subfamily has transversal number greater than (2s − 1)(|I| − 1), there is
a matching saturating the left side. In the r-uniform case s = r − 1. -/
theorem haxell_matching {d : ℕ} (F : Fin d → Finset (Finset α)) (hs : 0 < s)
    (hb : ∀ i, ∀ e ∈ F i, e.card ≤ s) (hne : ∀ i, ∀ e ∈ F i, e.Nonempty)
    (ht : ∀ I : Finset (Fin d), I.Nonempty → ∀ T : Finset α,
      (∀ i ∈ I, ∀ e ∈ F i, ∃ a ∈ T, a ∈ e) → (2*s-1)*(I.card-1) < T.card) :
    ∃ A : Fin d → Finset α, (∀ i, A i ∈ F i) ∧ Pairwise fun i j => Disjoint (A i) (A j) := by
  classical
  rcases d with _ | e
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  -- the labeled sets as vertices
  let V := Σ i : Fin (e + 1), ↥(F i)
  let _ : Fintype V := inferInstanceAs (Fintype (Σ i, ↥(F i)))
  let L : V → Finset α := fun v => v.2.1
  let B : V → Set α := fun v => ↑(L v)
  let f : V → Fin (e + 1) := fun v => v.1
  have hK : ∀ I : Finset (Fin (e + 1)), I.Nonempty → IsConnBelow (I.card - 1)
      (Nerve.Poly (Nerve.fullSub (matchingComplex B).toPreAbstractSimplicialComplex
        (f ⁻¹' I))) := by
    intro I hI
    have hind : Nerve.fullSub (matchingComplex B).toPreAbstractSimplicialComplex (f ⁻¹' I) =
        CliqueConn.cliqueCx (disjGraph B) ↑(Finset.univ.filter fun v => f v ∈ I) := by
      refine SetLike.ext fun t => ?_
      rw [Nerve.mem_fullSub, CliqueConn.mem_cliqueCx]
      change (t ∈ matchingComplex B ∧ _) ↔ _
      rw [mem_matchingComplex]
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, SimpleGraph.IsClique]
      constructor
      · rintro ⟨⟨hne, hp⟩, hsub⟩
        exact ⟨hne, hsub, fun u hu v hv huv => ⟨huv, hp hu hv huv⟩⟩
      · rintro ⟨hne, hsub, hp⟩
        exact ⟨⟨hne, fun u hu v hv huv => (hp hu hv huv).2⟩, hsub⟩
    rw [hind]
    refine matching_connectivity_of_transversals L hs
      (fun v => hb v.1 _ v.2.2) (fun v => hne v.1 _ v.2.2) _ _ ?_
    intro T hT
    exact ht I hI T fun i hi e he =>
      hT ⟨i, e, he⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  obtain ⟨σ, hσ, himage⟩ := theorem_4_4 (matchingComplex B) f hK
  have hrep : ∀ i, ∃ v ∈ σ, f v = i := fun i => by
    have := Finset.mem_univ i
    rw [← himage] at this
    simpa using Finset.mem_image.1 this
  choose v hvσ hvf using hrep
  refine ⟨fun i => L (v i), fun i => ?_, fun i j hij => ?_⟩
  · have key : ∀ w : V, w.1 = i → w.2.1 ∈ F i := by
      rintro ⟨j, A, hA⟩ rfl
      exact hA
    exact key (v i) (hvf i)
  · have hne : v i ≠ v j := fun h => hij (by rw [← hvf i, ← hvf j, h])
    exact Finset.disjoint_left.mpr fun _ hx hy => (Set.disjoint_left.mp
      ((mem_matchingComplex.1 hσ).2 (hvσ i) (hvσ j) hne)) hx hy

end FanCovering
