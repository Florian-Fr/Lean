module

public import TopComb.Carriers.OrderHomotopy
public import TopComb.Connectivity.GlueCover
public import TopComb.Hom.Bridge
public import TopComb.Hom.GrundyNumber
public import TopComb.Index.Conn
public import TopComb.Nerve.RetractionCollapse

/-!
# The connectivity of the complexes `Hom(G, K_n)`

For a finite graph `G`, the complex `Hom(G, K_n)` of the colorings of `G` with `n` colors is
`(n - χ̇(G) - 1)`-connected, where `χ̇(G)` is the Grundy number, the largest number of sets in a
covering of `G` (`TopComb.connGE_hom_completeGraph_of_grundyNumber`, A. Engström). Since `χ̇(G)` is
at most the maximum degree `d` plus one, the complex is `(n - d - 2)`-connected
(`TopComb.connGE_hom_completeGraph`). This was conjectured by E. Babson and D. N. Kozlov and proved
by S. Čukić and D. N. Kozlov.

The proof covers `Hom(G, K_{n+1})` by the subcomplexes in which the last color is used only in a
given maximal independent set. For an independent set `I`, the cells in which the last color is used
only in `I` form a complex that is homotopy equivalent to `Hom(G ∖ I, K_n)`
(`TopComb.nonempty_homotopyEquiv_lastColorIn`).

## References

* A. Engström, *A short proof of a conjecture on the higher connectivity of graph coloring
  complexes*, Proc. Amer. Math. Soc. 134 (2006), 3703–3705, arXiv:math/0505460, Section 2.
* S. Lj. Čukić, D. N. Kozlov, *Higher connectivity of graph coloring complexes*, Int. Math. Res.
  Not. 2005, no. 25, 1543–1562, arXiv:math/0410335.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex TopComb.HomComplex TopComb.Nerve TopologicalSpace
open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

/-- The cells of `Hom(G, K_{n + 1})` in which the last color is used only for vertices in `I`. -/
def lastColorIn (G : SimpleGraph V) (n : ℕ) (I : Set V) :
    Set (HomCell G.Adj (⊤ : SimpleGraph (Fin (n + 1))).Adj) :=
  {η | ∀ v, Fin.last n ∈ (η.1 v).1 → v ∈ I}

private theorem mem_map_castSucc {A : Finset (Fin n)} {j : Fin (n + 1)} :
    j ∈ A.map Fin.castSuccEmb ↔ ∃ i ∈ A, i.castSucc = j := by
  simp

/-- The cell of `Hom(G, K_{n + 1})` in which the vertices of `I` have the last color, and the colors
of the other vertices are given by a cell of `Hom(G ∖ I, K_n)`. -/
private def extendCell {I : Set V} (hI : G.IsIndepSet I) [DecidablePred (· ∈ I)]
    (ζ : HomCell (G.induce Iᶜ).Adj (⊤ : SimpleGraph (Fin n)).Adj) : lastColorIn G n I := by
  refine ⟨⟨fun v => if h : v ∈ I then ⟨{Fin.last n}, singleton_nonempty _⟩ else
    ⟨(ζ.1 ⟨v, h⟩).1.map Fin.castSuccEmb, (ζ.1 ⟨v, h⟩).2.map⟩, ?_⟩, ?_⟩
  · intro a b hab u hu w hw
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
    · exact (hI ha hb hab.ne hab).elim
    · simp only [dite_eq_left ha, dite_eq_right hb, mem_singleton] at hu hw
      obtain ⟨i, -, rfl⟩ := mem_map_castSucc.mp hw
      rw [hu]
      exact (Fin.castSucc_lt_last i).ne'
    · simp only [dite_eq_right ha, dite_eq_left hb, mem_singleton] at hu hw
      obtain ⟨i, -, rfl⟩ := mem_map_castSucc.mp hu
      rw [hw]
      exact (Fin.castSucc_lt_last i).ne
    · simp only [dite_eq_right ha, dite_eq_right hb] at hu hw
      obtain ⟨i, hi, rfl⟩ := mem_map_castSucc.mp hu
      obtain ⟨j, hj, rfl⟩ := mem_map_castSucc.mp hw
      exact fun h => ζ.2 ⟨a, ha⟩ ⟨b, hb⟩ hab i hi j hj (Fin.castSucc_injective n h)
  · intro v hv
    by_contra hvI
    simp only [dite_eq_right hvI] at hv
    obtain ⟨i, -, hi⟩ := mem_map_castSucc.mp hv
    exact (Fin.castSucc_lt_last i).ne hi

private theorem extendCell_of_mem {I : Set V} (hI : G.IsIndepSet I) [DecidablePred (· ∈ I)]
    (ζ : HomCell (G.induce Iᶜ).Adj (⊤ : SimpleGraph (Fin n)).Adj) {v : V} (hv : v ∈ I) :
    ((extendCell hI ζ).1.1 v).1 = {Fin.last n} :=
  congrArg Subtype.val (dite_eq_left hv)

private theorem extendCell_of_notMem {I : Set V} (hI : G.IsIndepSet I) [DecidablePred (· ∈ I)]
    (ζ : HomCell (G.induce Iᶜ).Adj (⊤ : SimpleGraph (Fin n)).Adj) {v : V} (hv : v ∉ I) :
    ((extendCell hI ζ).1.1 v).1 = (ζ.1 ⟨v, hv⟩).1.map Fin.castSuccEmb :=
  congrArg Subtype.val (dite_eq_right hv)

/-- The restriction of a cell to the complement of `I`. -/
private def restrictCell (I : Set V) (η : lastColorIn G n I) :
    HomCell (G.induce Iᶜ).Adj (⊤ : SimpleGraph (Fin n)).Adj := by
  refine ⟨fun v => ⟨univ.filter fun i : Fin n => i.castSucc ∈ (η.1.1 v.1).1, ?_⟩, ?_⟩
  · obtain ⟨j, hj⟩ := (η.1.1 v.1).2
    have hne : j ≠ Fin.last n := fun h => v.2 (η.2 v.1 (h ▸ hj))
    exact ⟨j.castPred hne, by simpa using hj⟩
  · intro a b hab u hu w hw huw
    exact η.1.2 a.1 b.1 hab _ (mem_filter.mp hu).2 _ (mem_filter.mp hw).2
      (congrArg Fin.castSucc huw)

private theorem mem_restrictCell {I : Set V} {η : lastColorIn G n I} {v : (Iᶜ : Set V)}
    {i : Fin n} : i ∈ ((restrictCell I η).1 v).1 ↔ i.castSucc ∈ (η.1.1 v.1).1 :=
  mem_filter.trans (and_iff_right (mem_univ _))

/-- The cell in which the last color is allowed for all vertices of `I`. -/
private def addLast {I : Set V} (hI : G.IsIndepSet I) [DecidablePred (· ∈ I)]
    (η : lastColorIn G n I) : lastColorIn G n I := by
  refine ⟨⟨fun v => if v ∈ I then ⟨insert (Fin.last n) (η.1.1 v).1, insert_nonempty _ _⟩ else
    η.1.1 v, ?_⟩, ?_⟩
  · intro a b hab u hu w hw
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
    · exact (hI ha hb hab.ne hab).elim
    · simp only [ite_eq_left ha, ite_eq_right hb] at hu hw
      rcases mem_insert.mp hu with rfl | hu
      · exact fun h => hb (η.2 b (h ▸ hw))
      · exact η.1.2 a b hab u hu w hw
    · simp only [ite_eq_right ha, ite_eq_left hb] at hu hw
      rcases mem_insert.mp hw with rfl | hw
      · exact fun h => ha (η.2 a (h ▸ hu))
      · exact η.1.2 a b hab u hu w hw
    · simp only [ite_eq_right ha, ite_eq_right hb] at hu hw
      exact η.1.2 a b hab u hu w hw
  · intro v hv
    by_contra hvI
    simp only [ite_eq_right hvI] at hv
    exact hvI (η.2 v hv)

private theorem addLast_of_mem {I : Set V} (hI : G.IsIndepSet I) [DecidablePred (· ∈ I)]
    (η : lastColorIn G n I) {v : V} (hv : v ∈ I) :
    ((addLast hI η).1.1 v).1 = insert (Fin.last n) (η.1.1 v).1 :=
  congrArg Subtype.val (ite_eq_left hv)

private theorem addLast_of_notMem {I : Set V} (hI : G.IsIndepSet I) [DecidablePred (· ∈ I)]
    (η : lastColorIn G n I) {v : V} (hv : v ∉ I) :
    ((addLast hI η).1.1 v).1 = (η.1.1 v).1 :=
  congrArg Subtype.val (ite_eq_right hv)

private theorem cell_ext {I : Set V} {η θ : lastColorIn G n I}
    (h : ∀ v, (η.1.1 v).1 = (θ.1.1 v).1) : η = θ :=
  Subtype.ext (Subtype.ext (funext fun v => Subtype.ext (h v)))

/-- **Lemma 2.1 of arXiv:math/0505460** (A. Engström) for `I' = ∅`, as a homotopy equivalence. For
an independent set `I`, the complex of the cells of `Hom(G, K_{n + 1})` in which the last color is
used only for vertices in `I` is homotopy equivalent to `Hom(G ∖ I, K_n)`. -/
theorem nonempty_homotopyEquiv_lastColorIn [Finite V] {I : Set V} (hI : G.IsIndepSet I) :
    Nonempty ((orderComplex (lastColorIn G n I)).Realization ≃ₕ
      HomSp (G.induce Iᶜ).Adj (⊤ : SimpleGraph (Fin n)).Adj) := by
  classical
  let e : HomCell (G.induce Iᶜ).Adj (⊤ : SimpleGraph (Fin n)).Adj ↪o lastColorIn G n I :=
    OrderEmbedding.ofMapLEIff (extendCell hI) fun ζ ζ' => by
      constructor
      · intro h v w hw
        have h₁ : w.castSucc ∈ ((extendCell hI ζ).1.1 v.1).1 := by
          rw [extendCell_of_notMem hI ζ v.2]
          exact mem_map_castSucc.mpr ⟨w, hw, rfl⟩
        have h₂ := h v.1 h₁
        rw [extendCell_of_notMem hI ζ' v.2] at h₂
        obtain ⟨w', hw', hww⟩ := mem_map_castSucc.mp h₂
        exact Fin.castSucc_injective n hww ▸ hw'
      · intro h v w hw
        by_cases hv : v ∈ I
        · rw [extendCell_of_mem hI _ hv] at hw ⊢
          exact hw
        · rw [extendCell_of_notMem hI _ hv] at hw ⊢
          exact map_subset_map.mpr (h ⟨v, hv⟩) hw
  let ρ : lastColorIn G n I →o HomCell (G.induce Iᶜ).Adj (⊤ : SimpleGraph (Fin n)).Adj :=
    ⟨restrictCell I, fun η θ h v w hw =>
      mem_restrictCell.mpr (h v.1 (mem_restrictCell.mp hw))⟩
  have h : ClosureRetraction e ρ := by
    refine ⟨fun ζ => Subtype.ext (funext fun v => Subtype.ext ?_), ⟨addLast hI, ?_⟩, ?_, ?_, ?_, ?_⟩
    · ext w
      refine mem_restrictCell.trans ?_
      change w.castSucc ∈ ((extendCell hI ζ).1.1 v.1).1 ↔ _
      rw [extendCell_of_notMem hI ζ v.2, mem_map_castSucc]
      simp
    · intro η θ h v w hw
      by_cases hv : v ∈ I
      · rw [addLast_of_mem hI _ hv] at hw ⊢
        exact insert_subset_insert _ (h v) hw
      · rw [addLast_of_notMem hI _ hv] at hw ⊢
        exact h v hw
    · intro η v w hw
      change w ∈ ((addLast hI η).1.1 v).1
      by_cases hv : v ∈ I
      · rw [addLast_of_mem hI _ hv]
        exact mem_insert_of_mem hw
      · rwa [addLast_of_notMem hI _ hv]
    · intro η
      refine cell_ext fun v => ?_
      change ((addLast hI (addLast hI η)).1.1 v).1 = ((addLast hI η).1.1 v).1
      by_cases hv : v ∈ I
      · rw [addLast_of_mem hI _ hv, addLast_of_mem hI _ hv, insert_idem]
      · rw [addLast_of_notMem hI _ hv]
    · intro η v w hw
      change w ∈ ((extendCell hI (restrictCell I η)).1.1 v).1 at hw
      change w ∈ ((addLast hI η).1.1 v).1
      by_cases hv : v ∈ I
      · rw [extendCell_of_mem hI _ hv, mem_singleton] at hw
        rw [addLast_of_mem hI _ hv, hw]
        exact mem_insert_self _ _
      · rw [extendCell_of_notMem hI _ hv] at hw
        obtain ⟨i, hi, rfl⟩ := mem_map_castSucc.mp hw
        rw [addLast_of_notMem hI _ hv]
        exact mem_restrictCell.mp hi
    · intro ζ
      refine cell_ext fun v => ?_
      change ((addLast hI (extendCell hI ζ)).1.1 v).1 = ((extendCell hI ζ).1.1 v).1
      by_cases hv : v ∈ I
      · rw [addLast_of_mem hI _ hv, extendCell_of_mem hI _ hv, insert_eq_of_mem (by simp)]
      · rw [addLast_of_notMem hI _ hv]
  exact ⟨h.homotopyRetraction.homotopyEquiv.trans
    (HomSp.realizationHomeomorph (G.induce Iᶜ).Adj (⊤ : SimpleGraph (Fin n)).Adj).toHomotopyEquiv⟩

/-- **Theorem 2.2 of arXiv:math/0505460** (A. Engström). For every finite graph `G`, the complex
`Hom(G, K_n)` is `(n - χ̇(G) - 1)`-connected, where `χ̇(G)` is the Grundy number. -/
theorem connGE_hom_completeGraph_of_grundyNumber [Finite V] (G : SimpleGraph V) (n : ℕ) :
    ConnGE (HomSp G.Adj (⊤ : SimpleGraph (Fin n)).Adj) ((n : ℤ) - grundyNumber G - 1) := by
  classical
  have hempty : ∀ {V : Type} [Finite V] [IsEmpty V] (G : SimpleGraph V) (n : ℕ),
      ContractibleSpace (HomSp G.Adj (⊤ : SimpleGraph (Fin n)).Adj) := by
    intro V _ _ G n
    have h₁ : Subsingleton (HomSp G.Adj (⊤ : SimpleGraph (Fin n)).Adj) :=
      ⟨fun x y => HomSp.ext (funext isEmptyElim)⟩
    obtain ⟨x, -⟩ := HomSp.cell_surjective (r := G.Adj) (s := (⊤ : SimpleGraph (Fin n)).Adj)
      ⟨isEmptyElim, isEmptyElim⟩
    have : Unique (HomSp G.Adj (⊤ : SimpleGraph (Fin n)).Adj) := ⟨⟨x⟩, fun y => h₁.elim _ _⟩
    infer_instance
  induction n generalizing V with
  | zero =>
    rcases isEmpty_or_nonempty V with hV | hV
    · have := hempty G 0
      exact fun m _ => IsConnBelow.of_contractibleSpace m
    · have := grundyNumber_pos (G := G)
      exact connGE_of_le_neg_two (by omega)
  | succ n ih =>
    rcases isEmpty_or_nonempty V with hV | hV
    · have := hempty G (n + 1)
      exact fun m _ => IsConnBelow.of_contractibleSpace m
    by_cases hn : n + 1 < grundyNumber G
    · exact connGE_of_le_neg_two (by omega)
    obtain ⟨c, hc⟩ : ∃ c, n + 1 = grundyNumber G + c := ⟨n + 1 - grundyNumber G, by omega⟩
    rw [show ((n + 1 : ℕ) : ℤ) - grundyNumber G - 1 = (c : ℤ) - 1 by omega, connGE_sub_one_iff]
    have := Fintype.ofFinite (Set V)
    let P := HomCell G.Adj (⊤ : SimpleGraph (Fin (n + 1))).Adj
    let K := orderComplex P
    let S : Finset (Set V) := {I | Maximal G.IsIndepSet I}
    let A : Set V → PreAbstractSimplicialComplex P := fun I =>
      fullSub K.toPreAbstractSimplicialComplex (lastColorIn G n I)
    have hmax : ∀ J, G.IsIndepSet J → ∃ I ∈ S, J ⊆ I := fun J hJ => by
      obtain ⟨I, hJI, hI⟩ := (Set.toFinite {J | G.IsIndepSet J}).exists_le_maximal hJ
      exact ⟨I, by simpa [S] using hI, hJI⟩
    have hS : S.Nonempty := by
      obtain ⟨I, hI, -⟩ := hmax ∅ (by simp [SimpleGraph.IsIndepSet])
      exact ⟨I, hI⟩
    -- the subcomplexes cover the order complex
    have hcov : ⨆ I ∈ S, A I = K.toPreAbstractSimplicialComplex := by
      refine SetLike.ext fun σ => ?_
      rw [mem_biSup_iff]
      refine ⟨fun ⟨I, _, hI⟩ => hI.1, fun hσ => ?_⟩
      obtain ⟨hne, hchain⟩ := mem_orderComplex_iff.mp hσ
      obtain ⟨η, hη⟩ := σ.exists_maximal hne
      have hle : ∀ θ ∈ σ, θ ≤ η := fun θ hθ =>
        (hchain.total hθ hη.prop).elim id fun h => hη.le_of_ge hθ h
      obtain ⟨I, hI, hsub⟩ := hmax {v | Fin.last n ∈ (η.1 v).1} fun a ha b hb _ hab =>
        η.2 a b hab _ ha _ hb rfl
      exact ⟨I, hI, hσ, fun θ hθ v hv => hsub (hle θ hθ v hv)⟩
    -- the connectivity of the intersections
    have hint : ∀ J, G.IsIndepSet J → ∀ m : ℕ, m + grundyNumber (G.induce Jᶜ) ≤ n →
        IsConnBelow m (poly K (A J)) := by
      intro J hJ m hm
      obtain ⟨e₁⟩ := nonempty_homotopyEquiv_lastColorIn (n := n) hJ
      have e₂ := orderComplexHomeomorph (OrderEmbedding.subtype (· ∈ lastColorIn G n J))
      rw [show Set.range (OrderEmbedding.subtype (· ∈ lastColorIn G n J)) = lastColorIn G n J
        from Subtype.range_coe] at e₂
      have e₃ := Nerve.polyHomeomorph (A J) (K := K) fun _ h => h.1
      have h := ih (G.induce Jᶜ)
      exact ((h.of_homotopyEquiv e₁).of_homeomorph (e₃.symm.trans e₂.symm)) m (by omega)
    have h := isConnBelow_poly_biSup K hS (A := A) (c := c) fun T hT hTne hTc => ?_
    · rw [hcov, isConnBelow_poly_self_iff] at h
      exact (IsConnBelow.homeomorph_iff (HomSp.realizationHomeomorph G.Adj _) c).mp h
    · obtain ⟨I₀, hI₀⟩ := hTne
      have hmem : ∀ I ∈ T, Maximal G.IsIndepSet I := fun I hI => by simpa [S] using hT hI
      have hinf : ⨅ I ∈ T, A I = A (⋂ I ∈ T, I) := by
        refine SetLike.ext fun σ => ?_
        rw [mem_biInf_iff _ ⟨I₀, hI₀⟩]
        constructor
        · intro h
          exact ⟨(h I₀ hI₀).1, fun θ hθ v hv => Set.mem_iInter₂.mpr fun I hI =>
            (h I hI).2 hθ v hv⟩
        · intro h I hI
          exact ⟨h.1, fun θ hθ v hv => Set.mem_iInter₂.mp (h.2 hθ v hv) I hI⟩
      rw [hinf]
      refine hint (⋂ I ∈ T, I)
        ((hmem I₀ hI₀).prop.mono fun v hv => Set.mem_iInter₂.mp hv I₀ hI₀) _ ?_
      by_cases hcard : #T = 1
      · obtain ⟨I, rfl⟩ := card_eq_one.mp hcard
        have := grundyNumber_induce_compl_lt (hmem I (mem_singleton_self I))
        rw [show ⋂ J ∈ ({I} : Finset (Set V)), J = I by simp, card_singleton]
        omega
      · have h₁ := card_pos.mpr ⟨I₀, hI₀⟩
        have h₂ := grundyNumber_induce_le (G := G) (⋂ I ∈ T, I)ᶜ
        omega

/-- **Corollary 2.3 of arXiv:math/0505460** (A. Engström), a theorem of S. Čukić and D. N. Kozlov:
if `d` is the maximum degree of the finite graph `G`, then `Hom(G, K_n)` is `(n - d - 2)`-connected.
-/
theorem connGE_hom_completeGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    ConnGE (HomSp G.Adj (⊤ : SimpleGraph (Fin n)).Adj) ((n : ℤ) - G.maxDegree - 2) :=
  (connGE_hom_completeGraph_of_grundyNumber G n).mono (by
    have := grundyNumber_le_maxDegree_add_one (G := G)
    omega)

end TopComb
