module

public import FreeAbelianPi1.NormalForm
public import TopComb.Simplicial.EdgePathPresentation
public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
import Mathlib.Tactic.Order
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# 3-presentations from simplicial complexes (Lemma 3.3, Proposition 3.5)

Lemma 3.3: if `π₁(|X|) ≅ G` for a simplicial complex `X` on `k` vertices, then `G` has a
3-presentation `⟨S | R⟩` with `|S| ≤ C(k, 2)` and `|R| ≤ C(k, 3)`. The paper quotients `|X|` by a
spanning tree. Here the edge-path group is presented directly by the edges outside a spanning tree
and the triangle relations (`TopComb.edgePresentationEquiv`); each triangle
`a < b < c` gives the relator `x_ab x_bc x_ac⁻¹` with the letters of tree edges omitted
(`triangleWord`), a word of at most three syllables.

Proposition 3.5: with Epstein's bound for `ℤⁿ` this gives `C(n, 2) ≤ |R| ≤ C(k, 3)`, so
`k = Ω(n^{2/3})`.

## Main results

* `FreeAbelianPi1.lemma_3_3`: Lemma 3.3, at a basepoint `v₀` of `X`.
* `FreeAbelianPi1.proposition_3_5`: `C(n, 2) ≤ C(k, 3)` and `3n(n − 1) ≤ k³`.
-/

@[expose] public section

namespace FreeAbelianPi1

open AbstractSimplicialComplex
open TopComb (EdgeReachable EdgeGen IsBfsTreeEdge edgeLetter edgeRels edgePresentationEquiv)

section Words

variable {V : Type} [LinearOrder V] (X : AbstractSimplicialComplex V) (v₀ : V)

open Classical in
/-- The syllables of the letter `x_ab^e` of an edge `ab`, `a < b`: none for tree edges. -/
noncomputable def letterSyl (a b : V) (e : ℤ) : List (EdgeGen X v₀ × ℤ) :=
  if h : a < b ∧ X.IsEdge a b ∧ EdgeReachable X v₀ a ∧ ¬ IsBfsTreeEdge X v₀ a b then
    [(⟨(a, b), h⟩, e)] else []

theorem sylProd_letterSyl (a b : V) (e : ℤ) :
    sylProd (letterSyl X v₀ a b e) = edgeLetter X v₀ a b ^ e := by
  unfold letterSyl edgeLetter
  split_ifs <;> simp

theorem length_letterSyl_le (a b : V) (e : ℤ) : (letterSyl X v₀ a b e).length ≤ 1 := by
  unfold letterSyl
  split_ifs <;> simp

theorem sylProd_append {α : Type*} (l₁ l₂ : List (α × ℤ)) :
    sylProd (l₁ ++ l₂) = sylProd l₁ * sylProd l₂ := by
  simp [sylProd]

/-- The relator `x_ab x_bc x_ac⁻¹` of a triangle `a < b < c`. -/
noncomputable def triangleWord (t : V × V × V) : Word3 (EdgeGen X v₀) :=
  ⟨letterSyl X v₀ t.1 t.2.1 1 ++ letterSyl X v₀ t.2.1 t.2.2 1 ++ letterSyl X v₀ t.1 t.2.2 (-1), by
    have := length_letterSyl_le X v₀ t.1 t.2.1 1
    have := length_letterSyl_le X v₀ t.2.1 t.2.2 1
    have := length_letterSyl_le X v₀ t.1 t.2.2 (-1)
    simp only [List.length_append]
    omega⟩

theorem toFreeGroup_triangleWord (t : V × V × V) :
    (triangleWord X v₀ t).toFreeGroup =
      edgeLetter X v₀ t.1 t.2.1 * edgeLetter X v₀ t.2.1 t.2.2 * (edgeLetter X v₀ t.1 t.2.2)⁻¹ := by
  simp only [triangleWord, Word3.toFreeGroup, sylProd_append, sylProd_letterSyl, zpow_one,
    zpow_neg]

variable [Fintype V]

open Classical in
/-- The triangles `a < b < c` of the component of `v₀`. -/
noncomputable def triangles : Finset (V × V × V) :=
  Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ X.IsTriangle t.1 t.2.1 t.2.2 ∧
    EdgeReachable X v₀ t.1

/-- The relators of the presentation. -/
noncomputable def triangleRels : Finset (Word3 (EdgeGen X v₀)) :=
  (triangles X v₀).image (triangleWord X v₀)

theorem image_triangleRels :
    Word3.toFreeGroup '' (triangleRels X v₀ : Set (Word3 (EdgeGen X v₀))) = edgeRels X v₀ := by
  ext r
  simp only [triangleRels, triangles, Finset.coe_image, Finset.coe_filter, Finset.mem_univ,
    true_and, Set.image_image, Set.mem_image, Set.mem_ofPred_eq, toFreeGroup_triangleWord,
    edgeRels, Prod.exists]
  constructor
  · rintro ⟨a, b, c, ⟨hab, hbc, ht, ha⟩, rfl⟩
    exact ⟨a, b, c, hab, hbc, ht, ha, rfl⟩
  · rintro ⟨a, b, c, hab, hbc, ht, ha, rfl⟩
    exact ⟨a, b, c, ⟨hab, hbc, ht, ha⟩, rfl⟩

/-- Increasing triples are determined by their sets. -/
theorem card_triangles_le : (triangles X v₀).card ≤ (Fintype.card V).choose 3 := by
  classical
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun t => {t.1, t.2.1, t.2.2}) ?_ ?_
  · intro t ht
    simp only [triangles, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem (by simp [ht.1.ne, (ht.1.trans ht.2.1).ne]),
      Finset.card_pair ht.2.1.ne]
  · rintro ⟨a, b, c⟩ ht ⟨a', b', c'⟩ ht' e
    simp only [triangles, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ht'
    simp only at e
    have mem : ∀ x, x ∈ ({a, b, c} : Finset V) ↔ x ∈ ({a', b', c'} : Finset V) := by
      rw [e]; exact fun _ => Iff.rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    have h1 : a = a' := by
      rcases (mem a).mp (by simp) with h | h | h <;>
        rcases (mem a').mpr (by simp) with h' | h' | h' <;>
        first | exact h | exact h'.symm | (exfalso; order)
    have h3 : c = c' := by
      rcases (mem c).mp (by simp) with h | h | h <;>
        rcases (mem c').mpr (by simp) with h' | h' | h' <;>
        first | exact h | exact h'.symm | (exfalso; order)
    have h2 : b = b' := by
      rcases (mem b).mp (by simp) with h | h | h
      · exfalso; order
      · exact h
      · exfalso; order
    rw [h1, h2, h3]

theorem card_edgeGen_le : Nat.card (EdgeGen X v₀) ≤ (Fintype.card V).choose 2 := by
  classical
  rw [← Fintype.card_finset_len, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective
    (fun g => ⟨{g.1.1, g.1.2}, Finset.card_pair g.2.1.ne⟩) ?_
  intro g g' e'
  obtain ⟨⟨a, b⟩, hab, _⟩ := g
  obtain ⟨⟨a', b'⟩, hab', _⟩ := g'
  have e : ({a, b} : Finset V) = {a', b'} := congrArg Subtype.val e'
  have mem : ∀ x, x ∈ ({a, b} : Finset V) ↔ x ∈ ({a', b'} : Finset V) := by
    rw [e]; exact fun _ => Iff.rfl
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  have h1 : a = a' := by
    rcases (mem a).mp (by simp) with h | h <;>
      rcases (mem a').mpr (by simp) with h' | h' <;>
      first | exact h | exact h'.symm | (exfalso; simp only at hab hab'; order)
  have h2 : b = b' := by
    rcases (mem b).mp (by simp) with h | h
    · exfalso; simp only at hab hab'; order
    · exact h
  subst h1 h2
  rfl

/-- The 3-presentation of the edge-path group: generators the edges outside a spanning tree,
relators the triangles. -/
noncomputable def edgeThreePres {G : Type*} [Group G] (e : X.EdgePathGroup v₀ ≃* G) :
    ThreePres G where
  S := EdgeGen X v₀
  fintype := Fintype.ofFinite _
  decEq := inferInstance
  R := triangleRels X v₀
  φ := (image_triangleRels X v₀).symm ▸ (edgePresentationEquiv X v₀).trans e

end Words

/-- **Lemma 3.3 of arXiv:2109.11952.** If `π₁(|X|, v₀) ≅ G` for a simplicial complex `X` on `k`
vertices, then `G` has a 3-presentation `⟨S | R⟩` with `|S| ≤ C(k, 2)` and `|R| ≤ C(k, 3)`. -/
theorem lemma_3_3 {V : Type} [Fintype V] (X : AbstractSimplicialComplex V) (v₀ : V)
    {G : Type*} [Group G] (e : FundamentalGroup (Realization X) (vertex X v₀) ≃* G) :
    ∃ P : ThreePres G, Fintype.card P.S ≤ (Fintype.card V).choose 2 ∧
      P.R.card ≤ (Fintype.card V).choose 3 := by
  let _ : LinearOrder V := LinearOrder.lift' _ (Fintype.equivFin V).injective
  refine ⟨edgeThreePres X v₀ ((X.edgePathGroupMulEquivFundamentalGroup v₀).trans e), ?_, ?_⟩
  · rw [Fintype.card_eq_nat_card]
    exact card_edgeGen_le X v₀
  · exact Finset.card_image_le.trans (card_triangles_le X v₀)

/-- A presentation of `ℤⁿ` by a `ThreePres` has at least `C(n, 2)` relators. -/
theorem ThreePres.choose_two_le_card {n : ℕ} (P : ThreePres (Multiplicative (Fin n → ℤ))) :
    n.choose 2 ≤ P.R.card := by
  classical
  let R : Finset (FreeGroup P.S) := P.R.image Word3.toFreeGroup
  have hR : (R : Set (FreeGroup P.S)) = Word3.toFreeGroup '' (P.R : Set (Word3 P.S)) := by
    simp [R]
  let φ : PresentedGroup (R : Set (FreeGroup P.S)) ≃* Multiplicative (Fin n → ℤ) := hR ▸ P.φ
  have h1 := TopComb.choose_two_add_card_le_card_add R φ
  have h2 := TopComb.le_card R φ
  have h3 : R.card ≤ P.R.card := Finset.card_image_le
  omega

theorem choose_three_mul_six_le (k : ℕ) : k.choose 3 * 6 ≤ k ^ 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose k 3
  have h' := Nat.descFactorial_le_pow k 3
  rw [show Nat.factorial 3 = 6 from rfl] at h
  rw [mul_comm]
  omega

/-- **Proposition 3.5 of arXiv:2109.11952.** A simplicial complex on `k` vertices with
`π₁ ≅ ℤⁿ` has `C(n, 2) ≤ C(k, 3)`; in particular `3n(n − 1) ≤ k³`, so `k = Ω(n^{2/3})`. -/
theorem proposition_3_5 {V : Type} [Fintype V] (X : AbstractSimplicialComplex V) (v₀ : V)
    {n : ℕ} (e : FundamentalGroup (Realization X) (vertex X v₀) ≃* Multiplicative (Fin n → ℤ)) :
    n.choose 2 ≤ (Fintype.card V).choose 3 ∧ 3 * n * (n - 1) ≤ Fintype.card V ^ 3 := by
  obtain ⟨P, -, hR⟩ := lemma_3_3 X v₀ e
  have h := P.choose_two_le_card.trans hR
  refine ⟨h, ?_⟩
  have h2 := Nat.choose_two_right n
  have h3 := choose_three_mul_six_le (Fintype.card V)
  have h4 : n * (n - 1) / 2 * 2 = n * (n - 1) :=
    Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
  nlinarith
