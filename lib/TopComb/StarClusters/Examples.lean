module

public import TopComb.Homology.SuspensionCone
public import TopComb.Nerve.FacetWedgeOperations
public import TopComb.SimplicialTopology.ConesAndSuspensions
public import TopComb.StarClusters.Basic
public import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# Homology and homotopy types of some independence complexes

* `TopComb.free_singularHomology_one_indepComplex`: the first integral homology group of the
  independence complex of a finite triangle-free graph is free abelian. It is enough that some
  vertex lies in no triangle.
* `TopComb.nonempty_homotopyEquiv_indepComplex_kneserGraph_two`: the independence complex of the
  Kneser graph of the pairs in a set with `k + 4` elements is homotopy equivalent to a wedge of
  `(k + 3).choose 3` spheres of dimension `2`.

## References

* J. A. Barmak, *Star clusters in independence complexes of graphs*, arXiv:1007.0418, Sections 3
  and 4.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex TopComb.Nerve AlgebraicTopology CategoryTheory
open scoped ContinuousMap

namespace TopComb

/-! ### The first homology group -/

/-- The polyhedron of the complex `S⁰` consists of two points. -/
def polySphereZeroHomeomorph : Poly sphereZero ≃ₜ Fin 2 :=
  (congrHomeomorph (SetLike.ext fun σ => by
      rw [mem_sphereZero]
      constructor
      · rintro (rfl | rfl) <;> exact (⊥ : AbstractSimplicialComplex Bool).singleton_mem _
      · intro h
        obtain ⟨b, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp h
        cases b <;> simp)).trans
    ((realizationHomeomorph (⊥ : AbstractSimplicialComplex Bool)).symm.trans
      (AbstractSimplicialComplex.realizationBotHomeomorph.trans
        (finTwoEquiv.symm.toHomeomorphOfDiscrete)))

/-- The first integral homology group of a suspension is free abelian. -/
theorem free_singularHomology_one_suspension {W : Type} (L : PreAbstractSimplicialComplex W) :
    Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Poly (suspension L)))) := by
  by_cases hL : L = ⊥
  · subst hL
    have e : Poly (suspension (⊥ : PreAbstractSimplicialComplex W)) ≃ₜ Fin 2 :=
      (botJoinHomeomorph W sphereZero).symm.trans polySphereZeroHomeomorph
    have : TotallyDisconnectedSpace (Poly (suspension (⊥ : PreAbstractSimplicialComplex W))) :=
      e.symm.totallyDisconnectedSpace
    have := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) 1
        (ModuleCat.of ℤ ℤ) (TopCat.of (Poly (suspension (⊥ : PreAbstractSimplicialComplex W))))
        one_ne_zero)
    infer_instance
  · have hS : sphereZero ≠ ⊥ := fun h => by
      have : ({true} : Finset Bool) ∈ sphereZero := mem_sphereZero.mpr (.inr rfl)
      rw [h] at this
      exact this
    obtain ⟨e₁⟩ := nonempty_homeomorph_join hL hS finite_sphereZero
    let e : Poly (suspension L) ≃ₜ TauCeti.UnreducedSuspension (Poly L) :=
      e₁.symm.trans ((QuotientJoin.congr (Homeomorph.refl _) polySphereZeroHomeomorph).trans
        (SimplicialTopology.suspensionHomeomorph (Poly L)).symm)
    obtain ⟨i⟩ := nonempty_reducedHomologySuspensionIso (X := Poly L) (ModuleCat.of ℤ ℤ) 0
    have : Module.Free ℤ ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
        (TopCat.of (Poly (suspension L)))) :=
      .of_equiv ((e.toHomotopyEquiv.reducedSingularHomologyIso (ModuleCat.of ℤ ℤ) 1).trans
        i).toLinearEquiv.symm
    exact ModuleCat.free_singularHomology_of_free_reducedSingularHomology (ModuleCat.of ℤ ℤ) 1

/-- **Corollary 3.6 of arXiv:1007.0418** (J. A. Barmak) for a graph with a vertex in no triangle:
the first integral homology group of the independence complex is free abelian. -/
theorem free_singularHomology_one_indepComplex_of_forall_not_adj {V : Type} [Finite V]
    {G : SimpleGraph V} {v : V} (hv : ∀ a b, G.Adj v a → G.Adj v b → ¬ G.Adj a b) :
    Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Poly (indepComplex G.Adj)))) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨L, -, ⟨e⟩⟩ := exists_homotopyEquiv_suspension hv
  have := free_singularHomology_one_suspension L
  exact .of_equiv (e.singularHomologyIso (ModuleCat.of ℤ ℤ) 1).toLinearEquiv.symm

/-- **Corollary 3.6 of arXiv:1007.0418** (J. A. Barmak). The first integral homology group of the
independence complex of a finite triangle-free graph is free abelian. -/
theorem free_singularHomology_one_indepComplex {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) :
    Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Poly (indepComplex G.Adj)))) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · have : IsEmpty (Poly (indepComplex G.Adj)) :=
      isEmpty_poly_iff.mpr (bot_unique fun σ hσ => hV.elim hσ.1.choose)
    have := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) 1
        (ModuleCat.of ℤ ℤ) (TopCat.of (Poly (indepComplex G.Adj))) one_ne_zero)
    infer_instance
  · exact free_singularHomology_one_indepComplex_of_forall_not_adj (v := v) fun a b ha hb hab =>
      hG {v, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hb, hab⟩)

/-! ### Kneser graphs of pairs -/

section Kneser

variable {n : ℕ}

/-- The vertices of the Kneser graph of the pairs in a set with `n` elements. -/
private abbrev Pair (n : ℕ) : Type := {s : Finset (Fin n) // s.card = 2}

private theorem mem_indep_kneser {σ : Finset (Pair n)} :
    σ ∈ indepComplex (SimpleGraph.kneserGraph (Fin n) 2).Adj ↔
      σ.Nonempty ∧ ∀ s ∈ σ, ∀ t ∈ σ, ¬ Disjoint s.1 t.1 := by
  refine and_congr_right fun _ => forall₂_congr fun s _ => forall₂_congr fun t _ => ?_
  rw [SimpleGraph.kneserGraph_adj_iff_disjoint one_le_two]

private theorem not_disjoint_pair {a b : Fin n} {t : Finset (Fin n)} (h : ¬ Disjoint {a, b} t) :
    a ∈ t ∨ b ∈ t := by
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h
  rcases mem_insert.mp hx with rfl | hx
  · exact Or.inl hx'
  · exact Or.inr (mem_singleton.mp hx ▸ hx')

/-- A pair with a given element outside. -/
private theorem exists_eq_pair {s : Pair n} {a : Fin n} (ha : a ∈ s.1) :
    ∃ b, b ≠ a ∧ s.1 = {a, b} := by
  obtain ⟨x, y, hxy, hs⟩ := card_eq_two.mp s.2
  rw [hs] at ha
  rcases mem_insert.mp ha with rfl | ha
  · exact ⟨y, hxy.symm, hs⟩
  · rw [mem_singleton] at ha
    subst ha
    exact ⟨x, hxy, hs.trans (pair_comm _ _)⟩

/-- The triangle of the three pairs in a set with three elements. -/
private def triangle (T : Finset (Fin n)) : Finset (Pair n) := {s | s.1 ⊆ T}

private theorem mem_triangle {T : Finset (Fin n)} {s : Pair n} : s ∈ triangle T ↔ s.1 ⊆ T := by
  simp [triangle]

private theorem card_triangle (T : Finset (Fin n)) : #(triangle T) = (#T).choose 2 := by
  rw [← card_powersetCard, ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext s
  simp [mem_triangle, mem_powersetCard]

/-- Every element of a set with three elements is avoided by one of the three pairs. -/
private theorem exists_triangle_notMem {T : Finset (Fin n)} (hT : #T = 3) (b : Fin n) :
    ∃ s ∈ triangle T, b ∉ s.1 := by
  have h : 2 ≤ #(T.erase b) := by
    have := pred_card_le_card_erase (s := T) (a := b)
    omega
  obtain ⟨s, hs, hc⟩ := exists_subset_card_eq h
  exact ⟨⟨s, hc⟩, mem_triangle.mpr (hs.trans (erase_subset _ _)), fun hb =>
    (mem_erase.mp (hs hb)).1 rfl⟩

/-- Pairwise intersecting pairs such that for every `b ≠ z` some pair contains neither `z` nor `b`
are the three pairs in a set with three elements, which does not contain `z`. -/
private theorem exists_eq_triangle {σ : Finset (Pair n)} {z z' : Fin n}
    (hint : ∀ s ∈ σ, ∀ t ∈ σ, ¬ Disjoint s.1 t.1)
    (hout : ∀ b, b ≠ z → ∃ s ∈ σ, z ∉ s.1 ∧ b ∉ s.1) (hz' : z' ≠ z) :
    ∃ T : Finset (Fin n), #T = 3 ∧ z ∉ T ∧ σ = triangle T := by
  obtain ⟨s, hs, hs0, -⟩ := hout z' hz'
  obtain ⟨a, b, hab, hsab⟩ := card_eq_two.mp s.2
  have ha0 : a ≠ z := by rintro rfl; exact hs0 (by simp [hsab])
  have hb0 : b ≠ z := by rintro rfl; exact hs0 (by simp [hsab])
  obtain ⟨t, ht, ht0, hat⟩ := hout a ha0
  have hbt : b ∈ t.1 := (not_disjoint_pair (hsab ▸ hint s hs t ht)).resolve_left hat
  obtain ⟨c, hcb, htc⟩ := exists_eq_pair hbt
  have hac : a ≠ c := by rintro rfl; exact hat (by simp [htc])
  have hc0 : c ≠ z := by rintro rfl; exact ht0 (by simp [htc])
  obtain ⟨u, hu, -, hbu⟩ := hout b hb0
  have hau : a ∈ u.1 := (not_disjoint_pair (hsab ▸ hint s hs u hu)).resolve_right hbu
  have hcu : c ∈ u.1 := (not_disjoint_pair (htc ▸ hint t ht u hu)).resolve_left hbu
  have huc : u.1 = {a, c} := (eq_of_subset_of_card_le
    (insert_subset hau (singleton_subset_iff.mpr hcu)) (by rw [u.2, card_pair hac])).symm
  have hT : #{a, b, c} = 3 := card_eq_three.mpr ⟨a, b, c, hab, hac, hcb.symm, rfl⟩
  refine ⟨{a, b, c}, hT, by simp [ha0.symm, hb0.symm, hc0.symm], ?_⟩
  refine subset_antisymm (fun w hw => mem_triangle.mpr ?_) fun w hw => ?_
  · have h₁ := not_disjoint_pair (hsab ▸ hint s hs w hw)
    have h₂ := not_disjoint_pair (htc ▸ hint t ht w hw)
    have h₃ := not_disjoint_pair (huc ▸ hint u hu w hw)
    have h₄ : ∀ x y, x ≠ y → x ∈ w.1 → y ∈ w.1 → ({x, y} : Finset _) = w.1 :=
      fun x y hxy hx hy => eq_of_subset_of_card_le
        (insert_subset hx (singleton_subset_iff.mpr hy)) (by rw [w.2, card_pair hxy])
    have h₅ : ({a, b} : Finset _) = w.1 ∨ ({b, c} : Finset _) = w.1 ∨
        ({a, c} : Finset _) = w.1 := by
      by_cases ha : a ∈ w.1
      · rcases h₂ with hb | hc
        · exact Or.inl (h₄ a b hab ha hb)
        · exact Or.inr (Or.inr (h₄ a c hac ha hc))
      · exact Or.inr (Or.inl (h₄ b c hcb.symm (h₁.resolve_left ha) (h₃.resolve_left ha)))
    rcases h₅ with h | h | h
    · rw [← h]
      simp [insert_subset_iff]
    · rw [← h]
      exact subset_insert _ _
    · rw [← h]
      simp [insert_subset_iff]
  · have hstu : ({s, t, u} : Finset (Pair n)) ⊆ σ := by
      simp [insert_subset_iff, hs, ht, hu]
    have hsub : ({s, t, u} : Finset (Pair n)) ⊆ triangle {a, b, c} := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_triangle, hsab, htc, huc]
      simp
    have h₁ : s ≠ t := by rintro rfl; exact hat (by simp [hsab])
    have h₂ : s ≠ u := by rintro rfl; exact hbu (by simp [hsab])
    have h₃ : t ≠ u := by rintro rfl; exact hbu hbt
    have h₄ := eq_of_subset_of_card_le hsub (by
      rw [card_triangle, hT, card_eq_three.mpr ⟨s, t, u, h₁, h₂, h₃, rfl⟩]; decide)
    exact hstu (h₄ ▸ hw)

/-- **Theorem 4.11 of arXiv:1007.0418** (J. A. Barmak). The independence complex of the Kneser graph
`KG_{2, k}` of the pairs in a set with `k + 4` elements is homotopy equivalent to a wedge of
`(k + 3).choose 3` spheres of dimension `2`. -/
theorem nonempty_homotopyEquiv_indepComplex_kneserGraph_two (k : ℕ) :
    Nonempty (Poly (indepComplex (SimpleGraph.kneserGraph (Fin (k + 4)) 2).Adj) ≃ₕ
      TopCat.sphereWedge.{0} fun _ : Fin ((k + 3).choose 3) => 2) := by
  classical
  set I := indepComplex (SimpleGraph.kneserGraph (Fin (k + 4)) 2).Adj with hI
  have hpair : ∀ b : Fin (k + 4), b ≠ 0 → #{0, b} = 2 := fun b hb => card_pair hb.symm
  let σ₀ : Finset (Pair (k + 4)) := {s | 0 ∈ s.1}
  have hσ₀ : σ₀ ∈ I := mem_indep_kneser.mpr ⟨⟨⟨{0, 1}, hpair 1 (by simp)⟩, by simp [σ₀]⟩,
    fun s hs t ht => not_disjoint_iff.mpr ⟨0, (mem_filter.mp hs).2, (mem_filter.mp ht).2⟩⟩
  let J := {T : Finset (Fin (k + 4)) // T ∈ powersetCard 3 (univ.erase 0)}
  have hJ : ∀ T : J, #T.1 = 3 ∧ 0 ∉ T.1 := fun T =>
    ⟨(mem_powersetCard.mp T.2).2, fun h => by simpa using (mem_powersetCard.mp T.2).1 h⟩
  have hcard : Fintype.card J = (k + 3).choose 3 := by
    rw [Fintype.card_coe, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
    rfl
  -- a face outside the star cluster of `σ₀`
  have hout : ∀ σ ∈ I, σ ∉ starCluster I σ₀ → ∀ b, b ≠ 0 → ∃ s ∈ σ, 0 ∉ s.1 ∧ b ∉ s.1 := by
    intro σ hσ hσ' b hb
    by_contra! hcon
    have hmem := (mem_indep_kneser.mp hσ)
    refine hσ' (mem_starCluster_iff.mpr ⟨hσ.1, ⟨{0, b}, hpair b hb⟩, by simp [σ₀],
      mem_indep_kneser.mpr ⟨insert_nonempty _ _, ?_⟩⟩)
    have h : ∀ s ∈ σ, ¬ Disjoint {0, b} s.1 := fun s hs => by
      by_cases h0 : 0 ∈ s.1
      · exact not_disjoint_iff.mpr ⟨0, by simp, h0⟩
      · exact not_disjoint_iff.mpr ⟨b, by simp, hcon s hs h0⟩
    intro s hs t ht
    rcases mem_insert.mp hs with rfl | hs <;> rcases mem_insert.mp ht with rfl | ht
    · simp
    · exact h t ht
    · exact fun hd => h s hs hd.symm
    · exact hmem.2 s hs t ht
  have hw : IsFacetWedge I fun _ : J => 2 := by
    refine ⟨starCluster I σ₀, fun T => triangle T.1,
      contractibleSpace_starCluster (isFlag_indepComplex _) hσ₀, fun T T' h => ?_, fun T h => ?_,
      fun σ => ⟨fun hσ => ?_, ?_⟩, fun T => by rw [card_triangle, (hJ T).1]; rfl⟩
    · refine Subtype.ext (eq_of_subset_of_card_le (fun a ha => ?_) ?_)
      · obtain ⟨b, hb, hba⟩ := exists_mem_ne (by rw [(hJ T).1]; omega : 1 < #T.1) a
        have h₁ : (⟨{a, b}, card_pair hba.symm⟩ : Pair (k + 4)) ∈ triangle T'.1 :=
          h (mem_triangle.mpr (insert_subset ha (singleton_subset_iff.mpr hb)))
        exact mem_triangle.mp h₁ (mem_insert_self _ _)
      · rw [(hJ T).1, (hJ T').1]
    · obtain ⟨-, s, hs, hs'⟩ := mem_starCluster_iff.mp h
      obtain ⟨b, hb, hsb⟩ := exists_eq_pair (mem_filter.mp hs).2
      obtain ⟨t, ht, hbt⟩ := exists_triangle_notMem (hJ T).1 b
      rcases not_disjoint_pair (hsb ▸ (mem_indep_kneser.mp hs').2 s (mem_insert_self _ _) t
        (mem_insert_of_mem ht)) with h0 | h0
      · exact (hJ T).2 (mem_triangle.mp ht h0)
      · exact hbt h0
    · by_cases hσ' : σ ∈ starCluster I σ₀
      · exact Or.inl hσ'
      right
      have hint := (mem_indep_kneser.mp hσ).2
      obtain ⟨T, hT, hT0, hσT⟩ := exists_eq_triangle hint (hout σ hσ hσ') (z' := 1) (by simp)
      exact ⟨⟨T, mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr
        ⟨fun h => hT0 (h ▸ hx), mem_univ x⟩, hT⟩⟩, hσT⟩
    · rintro (h | ⟨T, rfl⟩)
      · exact starCluster_le _ h
      · refine mem_indep_kneser.mpr ⟨card_pos.mp (by rw [card_triangle, (hJ T).1]; decide), ?_⟩
        intro s hs t ht hd
        have h₁ := card_le_card (union_subset (mem_triangle.mp hs) (mem_triangle.mp ht))
        rw [card_union_of_disjoint hd, s.2, t.2, (hJ T).1] at h₁
        omega
  exact (hw.reindex (Fintype.equivFinOfCardEq hcard).symm).nonempty_homotopyEquiv

end Kneser

end TopComb
