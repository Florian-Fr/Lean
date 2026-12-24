module

public import TopComb.Connectivity.CliqueConn
public import TopComb.Connectivity.GlueCover
public import TopComb.Index.Conn
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# Connectivity of matching complexes

The matching complex of the complete `k`-uniform hypergraph on `n` vertices has a vertex for
every `k`-set. Its faces are the nonempty families of pairwise disjoint `k`-sets. For
`n ≥ k ≥ 1` the complex is `(⌊(n + 2k - 3)/(2k - 1)⌋ - 2)`-connected. This is Theorem 4.1
of A. Björner, L. Lovász, S. T. Vrećica and R. T. Živaljević, *Chessboard complexes and
matching complexes*, J. London Math. Soc. (2) 49 (1994), 25–39.

We cover the complex by the closed stars of all its vertices. A nonempty family of `t`
stars has conical intersection if one of its vertices is disjoint from the other `t - 1`.
Otherwise the union of the `t` sets has size at most `tk - 1` and their common link is the
matching complex on the remaining points. The connectivity nerve theorem applies by
induction. The path-connectedness case uses exchanges of one element at a time.
-/

@[expose] public section

noncomputable section

open TopologicalSpace Finset

namespace TopComb.MatchingConnectivity

open CliqueConn

/-- Disjointness graph of the finite subsets of `α`. -/
def disjGraph (α : Type) : SimpleGraph (Finset α) where
  Adj X Y := X ≠ Y ∧ Disjoint X Y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {α : Type} {k : ℕ} {U : Finset α}

/-- The matching complex of the complete `k`-uniform hypergraph on `U`, as a precomplex
on the ambient type of all finite subsets. -/
def matchingPre (k : ℕ) (U : Finset α) : PreAbstractSimplicialComplex (Finset α) :=
  cliqueCx (disjGraph α) ↑(powersetCard k U)

theorem mem_matchingPre {σ : Finset (Finset α)} :
    σ ∈ matchingPre k U ↔ σ.Nonempty ∧ (∀ X ∈ σ, X ⊆ U ∧ #X = k) ∧
      (σ : Set (Finset α)).Pairwise Disjoint := by
  rw [matchingPre, mem_cliqueCx]
  constructor
  · rintro ⟨hne, hsub, hcl⟩
    exact ⟨hne, fun X hX => mem_powersetCard.1 (hsub hX),
      fun _ hX _ hY hXY => (hcl hX hY hXY).2⟩
  · rintro ⟨hne, hsub, hdisj⟩
    exact ⟨hne, fun X hX => mem_powersetCard.2 (hsub X hX),
      fun _ hX _ hY hXY => ⟨hXY, hdisj hX hY hXY⟩⟩

private theorem adj_of_disjoint {X Y : Finset α} (hX : 0 < #X) (h : Disjoint X Y) :
    (disjGraph α).Adj X Y := by
  refine ⟨fun heq => ?_, h⟩
  obtain ⟨x, hx⟩ := card_pos.1 hX
  exact disjoint_left.1 h hx (heq ▸ hx)

variable [DecidableEq α]

/-- Exchanging one point of a `k`-set gives a walk of length two in the disjointness
graph, since there are at least `k` points outside the union of the two sets. -/
theorem connected_induce_powersetCard (hk : 0 < k) (hn : 2 * k + 1 ≤ #U) :
    ((disjGraph α).induce ↑(powersetCard k U)).Connected := by
  let V := (↑(powersetCard k U) : Set (Finset α))
  let G := (disjGraph α).induce V
  obtain ⟨X, hX⟩ := powersetCard_nonempty.2 (show k ≤ #U by omega)
  obtain ⟨hXU, hXk⟩ := mem_powersetCard.1 hX
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨X, hX⟩, ?_⟩
  suffices h : ∀ m : ℕ, ∀ Y : V, #(Y.val \ X) = m → G.Reachable ⟨X, hX⟩ Y from
    fun Y => h _ Y rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rintro ⟨Y, hY⟩ hm
  change #(Y \ X) = m at hm
  obtain ⟨hYU, hYk⟩ := mem_powersetCard.1 (show Y ∈ powersetCard k U from hY)
  by_cases heq : X = Y
  · subst Y
    exact SimpleGraph.Reachable.rfl
  obtain ⟨a, haY, haX⟩ := not_subset.1 (show ¬ Y ⊆ X from fun h =>
    heq (eq_of_subset_of_card_le h (by omega)).symm)
  obtain ⟨b, hbX, hbY⟩ := not_subset.1 (show ¬ X ⊆ Y from fun h =>
    heq (eq_of_subset_of_card_le h (by omega)))
  let Z := insert b (Y.erase a)
  have hZk : #Z = k := by
    have hb : b ∉ Y.erase a := fun h => hbY (mem_of_mem_erase h)
    dsimp only [Z]
    rw [card_insert_of_notMem hb, card_erase_of_mem haY]
    omega
  have hZ : Z ∈ V := mem_powersetCard.2
    ⟨insert_subset (hXU hbX) ((erase_subset a Y).trans hYU), hZk⟩
  have hlt : #(Z \ X) < m := by
    rw [← hm]
    refine card_lt_card ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hxZ, hxX⟩ := mem_sdiff.1 hx
      rcases mem_insert.1 hxZ with rfl | hx'
      · exact (hxX hbX).elim
      · exact mem_sdiff.2 ⟨mem_of_mem_erase hx', hxX⟩
    · intro h
      have haZ := (mem_sdiff.1 (h (mem_sdiff.2 ⟨haY, haX⟩))).1
      rcases mem_insert.1 haZ with hab | ha
      · exact haX (hab.symm ▸ hbX)
      · exact notMem_erase a Y ha
  have hroom : k ≤ #(U \ insert b Y) := by
    rw [card_sdiff_of_subset (insert_subset (hXU hbX) hYU), card_insert_of_notMem hbY]
    omega
  obtain ⟨W, hW, hWk⟩ := exists_subset_card_eq hroom
  have hWV : W ∈ V := mem_powersetCard.2 ⟨hW.trans sdiff_subset, hWk⟩
  have hd : Disjoint (insert b Y) W := disjoint_left.2 fun _ hx hw =>
    (mem_sdiff.1 (hW hw)).2 hx
  have hZW : G.Adj ⟨Z, hZ⟩ ⟨W, hWV⟩ :=
    adj_of_disjoint (X := Z) (Y := W) (by omega)
      (hd.mono_left (insert_subset_insert b (erase_subset a Y)))
  have hYW : G.Adj ⟨Y, hY⟩ ⟨W, hWV⟩ :=
    adj_of_disjoint (X := Y) (Y := W) (by omega) (hd.mono_left (subset_insert b Y))
  exact ((ih _ hlt ⟨Z, hZ⟩ rfl).trans hZW.reachable).trans hYW.reachable.symm

/-- The common neighbours of `J` are the `k`-sets avoiding the union of `J`. -/
theorem commonNbhd_eq (hk : 0 < k) (U : Finset α) (J : Finset (Finset α)) :
    commonNbhd (disjGraph α) (powersetCard k U) J =
      powersetCard k (U \ J.biUnion id) := by
  ext X
  rw [mem_commonNbhd, mem_powersetCard, mem_powersetCard]
  constructor
  · rintro ⟨⟨hX, hXk⟩, h⟩
    refine ⟨fun x hx => mem_sdiff.2 ⟨hX hx, fun hmem => ?_⟩, hXk⟩
    obtain ⟨Y, hY, hy⟩ := mem_biUnion.1 hmem
    exact disjoint_left.1 (h Y hY).2 hx hy
  · rintro ⟨hX, hXk⟩
    refine ⟨⟨hX.trans sdiff_subset, hXk⟩, fun Y hY => adj_of_disjoint (by omega) ?_⟩
    exact disjoint_left.2 fun _ hx hy =>
      (mem_sdiff.1 (hX hx)).2 (mem_biUnion.2 ⟨Y, hY, hy⟩)

/-- If no member of `J` lies in the closed stars of all the others, at least one
ground point occurs twice. -/
private theorem card_biUnion_lt {J : Finset (Finset α)}
    (hJU : J ⊆ powersetCard k U) (hJ : J.Nonempty)
    (hnd : ∀ X ∈ J, X ∉ ⋂ Y ∈ J, (↑(powersetCard k U) ∩ cnbhd (disjGraph α) Y)) :
    #(J.biUnion id) < #J * k := by
  obtain ⟨X, hX⟩ := hJ
  have hXk := (mem_powersetCard.1 (hJU hX)).2
  let R := J.erase X
  have hnr : ¬ Disjoint X (R.biUnion id) := by
    intro hd
    refine hnd X hX (Set.mem_iInter₂.2 fun Y hY => ⟨hJU hX, ?_⟩)
    by_cases h : X = Y
    · exact Or.inl h
    · refine Or.inr ⟨h, hd.mono_right ?_⟩
      exact fun _ hy => mem_biUnion.2 ⟨Y, mem_erase.2 ⟨Ne.symm h, hY⟩, hy⟩
  have h1 : #(X ∪ R.biUnion id) < #X + #(R.biUnion id) :=
    lt_of_le_of_ne (card_union_le _ _) (fun h => hnr (card_union_eq_card_add_card.1 h))
  have h2 : #(R.biUnion id) ≤ #R * k := calc
    _ ≤ ∑ Y ∈ R, #(id Y) := card_biUnion_le
    _ = ∑ _Y ∈ R, k := sum_congr rfl fun _ hY =>
      (mem_powersetCard.1 (hJU (mem_of_mem_erase hY))).2
    _ = _ := by simp
  have he : J.biUnion id = X ∪ R.biUnion id := by
    have hi : insert X R = J := insert_erase hX
    exact (congrArg (fun S : Finset (Finset α) => S.biUnion id) hi.symm).trans
      (biUnion_insert (s := R) (a := X) (t := id))
  have hc : #J = #R + 1 := by
    have hcard : #R = #J - 1 := card_erase_of_mem hX
    have := card_pos.2 (show J.Nonempty from ⟨X, hX⟩)
    omega
  rw [he, hc, Nat.add_mul, one_mul]
  omega

/-- The numerical step of the induction. The `t` stars meet in a matching complex on
`n - s` points, where `s < tk`. -/
private theorem remaining_bounds {n c t s : ℕ} (hk : 0 < k) (hc : 2 ≤ c)
    (hn : c * (2 * k - 1) + 2 ≤ n) (ht : 2 ≤ t) (htc : t ≤ c + 1) (hs : s < t * k) :
    k ≤ n - s ∧ (c + 1 - t) * (2 * k - 1) + 2 ≤ n - s := by
  let d := 2 * k - 1
  have hdk : d = k + (k - 1) := by unfold d; omega
  change c * d + 2 ≤ n at hn
  change k ≤ n - s ∧ (c + 1 - t) * d + 2 ≤ n - s
  have hslack : c * k + 2 * (k - 1) ≤ c * d := by
    rw [hdk, Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
  have htk := Nat.mul_le_mul_right k htc
  rw [Nat.add_mul, one_mul] at htk
  have hcost : s ≤ (t - 1) * d := by
    have hsmall := Nat.mul_le_mul_left (t - 2) (show k ≤ d by omega)
    have h1 : t * k = (t - 2) * k + 2 * k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel ht]
    have h2 : (t - 1) * d = (t - 2) * d + d := by
      rw [← Nat.succ_mul, show (t - 2).succ = t - 1 by omega]
    omega
  have he : (c + 1 - t) * d + (t - 1) * d = c * d := by
    rw [← Nat.add_mul, show c + 1 - t + (t - 1) = c by omega]
  omega

variable [Fintype α]

/-- The matching complex is `(c - 1)`-connected when `#U ≥ c(2k - 1) + 2` and `#U ≥ k`. -/
theorem isConnBelow_matchingPre (hk : 0 < k) (c : ℕ) (U : Finset α)
    (hU : k ≤ #U) (hn : c * (2 * k - 1) + 2 ≤ #U) :
    IsConnBelow c (Nerve.Poly (matchingPre k U)) := by
  induction c using Nat.strong_induction_on generalizing U with
  | _ c ih =>
  obtain ⟨X, hX⟩ := powersetCard_nonempty.2 hU
  unfold matchingPre
  by_cases hc0 : c = 0
  · rw [hc0, isConnBelow_zero]
    exact nonempty_poly_cliqueCx (mem_coe.2 hX)
  by_cases hc1 : c = 1
  · rw [hc1]
    rw [hc1, one_mul] at hn
    exact isConnBelow_one_cliqueCx_of_connected
      (connected_induce_powersetCard (U := U) hk (by omega))
  rw [← biSup_cliqueCx_cnbhd]
  refine isConnBelow_poly_biSup ⊤ (show (powersetCard k U).Nonempty from ⟨X, hX⟩)
    fun J hJU hJ hJc => ?_
  rcases biInf_star_cases (Γ := disjGraph α) (powersetCard k U) J hJ with ⟨d, -, hcone⟩ | ⟨heq, hnd⟩
  · exact isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _) hcone _
  rw [heq, commonNbhd_eq hk]
  have ht := two_le_card_of_not_cone hJU hJ hnd
  have hs := card_biUnion_lt hJU hJ hnd
  have ⟨h1, h2⟩ := remaining_bounds hk (by omega) hn ht hJc hs
  have hroom := le_card_sdiff (J.biUnion id) U
  exact ih (c + 1 - #J) (by omega) (U \ J.biUnion id) (h1.trans hroom) (h2.trans hroom)

/-- **Björner–Lovász–Vrećica–Živaljević, Theorem 4.1**. The matching complex of the complete
`k`-uniform hypergraph on `U` is `(⌊(#U + 2k - 3)/(2k - 1)⌋ - 2)`-connected. -/
theorem connGE_matchingPre (hk : 0 < k) (U : Finset α) (hU : k ≤ #U) :
    ConnGE (Nerve.Poly (matchingPre k U)) ((((#U + 2 * k - 3) / (2 * k - 1) : ℕ) : ℤ) - 2) := by
  intro c hc
  have hl : c + 1 ≤ (#U + 2 * k - 3) / (2 * k - 1) := by omega
  have hm := (Nat.le_div_iff_mul_le (show 0 < 2 * k - 1 by omega)).1 hl
  rw [Nat.add_mul, one_mul] at hm
  exact isConnBelow_matchingPre hk c U hU (by omega)

/-- Theorem 4.1 on the ground set `Fin n`. -/
theorem connGE_completeUniform (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    ConnGE (Nerve.Poly (matchingPre k (univ : Finset (Fin n))))
      ((((n + 2 * k - 3) / (2 * k - 1) : ℕ) : ℤ) - 2) := by
  simpa only [card_univ, Fintype.card_fin] using
    connGE_matchingPre hk (univ : Finset (Fin n)) (by simpa using hkn)

end TopComb.MatchingConnectivity
