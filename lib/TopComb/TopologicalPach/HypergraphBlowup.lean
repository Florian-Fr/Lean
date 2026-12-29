module

public import TopComb.TopologicalPach.Blowup
public import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.Positivity

/-! # Large blow-ups of a fixed hypergraph

Theorem 1 and Corollary 2 of D. Mubayi, *Large blow-ups of uniform hypergraphs*,
arXiv:2611.33108. A hypergraph with `n` vertices that contains a positive proportion of the possible
copies of a fixed `k`-uniform hypergraph `H` contains a blow-up of `H` whose parts are disjoint and
have at least a constant times `(log n) ^ (1 / (k - 1))` vertices. The parts are found inside the
rows of the arrays of `exists_injective_projection_box`, by the marriage theorem. -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset Real

/-- The copies of the hypergraph `H` in the hypergraph `G`, given by the injective maps between the
vertex sets that map edges to edges. -/
def hypergraphCopies {h n : ℕ} (H : Finset (Finset (Fin h))) (G : Finset (Finset (Fin n))) :
    Finset (Fin h → Fin n) :=
  univ.filter fun a => Function.Injective a ∧ ∀ e ∈ H, e.image a ∈ G

/-- Rows with at least `h * t` distinct entries, `h` in number, contain disjoint sets with `t`
elements. -/
theorem exists_disjoint_subsets {h s t : ℕ} {V : Type*} [DecidableEq V] (v : Fin h → Fin s → V)
    (hv : ∀ i, Function.Injective (v i)) (hst : h * t ≤ s) :
    ∃ P : Fin h → Finset V, (∀ i, #(P i) = t) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      ∀ i, ∀ x ∈ P i, ∃ u, v i u = x := by
  obtain ⟨f, hf, hfm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun x : Fin h × Fin t => univ.image (v x.1))).1 (by
      intro S
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · calc #S ≤ Fintype.card (Fin h × Fin t) := card_le_univ S
          _ ≤ s := by simpa using hst
          _ = #(univ.image (v x.1)) := by simp [card_image_of_injective _ (hv x.1)]
          _ ≤ _ := card_le_card (subset_biUnion_of_mem (fun x : Fin h × Fin t =>
              univ.image (v x.1)) hx))
  refine ⟨fun i => univ.image fun u => f (i, u), fun i => ?_, fun i j hij => ?_, fun i x hx => ?_⟩
  · rw [card_image_of_injective _ fun a b hab => congrArg Prod.snd (hf hab)]
    simp
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u, -, rfl⟩ := mem_image.1 hx
    obtain ⟨w, -, hw⟩ := mem_image.1 hx'
    exact hij (congrArg Prod.fst (hf hw)).symm
  · obtain ⟨u, -, rfl⟩ := mem_image.1 hx
    obtain ⟨w, -, hw⟩ := mem_image.1 (hfm (i, u))
    exact ⟨w, hw⟩

/-- **Corollary 2 of arXiv:2611.33108.** Let `H` be a `k`-uniform hypergraph on `h ≥ 1` vertices,
with `k ≥ 2`. A hypergraph on `n` vertices with at least `δ * n ^ h` copies of `H` contains a
blow-up of `H` with disjoint parts of the same size `t ≥ c * (log n) ^ (1 / (k - 1))`. The constant `c > 0`
depends only on `H` and `δ`. -/
theorem exists_hypergraph_blowup {h k : ℕ} (hh : 0 < h) (hk : 2 ≤ k)
    (H : Finset (Finset (Fin h))) (hH : ∀ e ∈ H, #e = k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n] (G : Finset (Finset (Fin n))),
      δ * (n:ℝ) ^ h ≤ #(hypergraphCopies H G) →
      ∃ t : ℕ, c * (log n) ^ ((k-1:ℕ):ℝ)⁻¹ ≤ t ∧
        ∃ P : Fin h → Finset (Fin n), (∀ i, #(P i) = t) ∧
          (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
          ∀ a : Fin h → Fin n, (∀ i, a i ∈ P i) → ∀ e ∈ H, e.image a ∈ G := by
  classical
  let r := H.equivFin.symm
  let e (j : Fin #H) : Fin k → Fin h := (r j).1.orderEmbOfFin (hH _ (r j).2)
  have he : ∀ j {V : Type} [DecidableEq V] (a : Fin h → V),
      univ.image (fun l => a (e j l)) = (r j).1.image a := by
    intro j V _ a
    rw [← Function.comp_def, ← image_image]
    congr 1
    exact image_orderEmbOfFin_univ _ _
  obtain ⟨c, hc, hbox⟩ := exists_injective_projection_box (q := #H) hh hk hδ
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  refine ⟨c / (2 * h), by positivity, fun n _ G hden => ?_⟩
  let A : Finset (Fin h → Fin n) := univ.filter fun a => ∀ e ∈ H, e.image a ∈ G
  have hsub : hypergraphCopies H G ⊆ A := by
    intro a ha
    simp only [hypergraphCopies, mem_filter, mem_univ, true_and] at ha
    simpa [A] using ha.2
  obtain ⟨s, hs, v, hv, hvA⟩ := hbox n A e
    (fun _ => univ.filter fun f => univ.image f ∈ G) (fun a => by
      simp only [A, mem_filter, mem_univ, true_and, he]
      exact ⟨fun ha j => ha _ (r j).2, fun ha x hx => by
        simpa [r] using ha (H.equivFin ⟨x, hx⟩)⟩)
    (hden.trans (Nat.cast_le.2 (card_le_card hsub)))
  have hlog : c / (2 * h) * (log n) ^ ((k-1:ℕ):ℝ)⁻¹ ≤ s / (2 * h) := by
    rw [div_mul_eq_mul_div]
    gcongr
  rcases lt_or_ge s h with hsh | hsh
  · have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    obtain ⟨a, ha⟩ := card_pos.1 (Nat.cast_pos.1 ((mul_pos hδ (pow_pos hn _)).trans_le hden))
    obtain ⟨-, hai, haG⟩ := mem_filter.1 ha
    refine ⟨1, hlog.trans ?_, fun i => {a i}, fun i => card_singleton _, fun i j hij => ?_,
      fun b hb => ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      have : (s:ℝ) ≤ h := by exact_mod_cast hsh.le
      push_cast
      linarith
    · simpa using hai.ne hij
    · rwa [show b = a from funext fun i => mem_singleton.1 (hb i)]
  · obtain ⟨P, hP, hd, hPv⟩ := exists_disjoint_subsets v hv (Nat.mul_div_le s h)
    refine ⟨s / h, hlog.trans ?_, P, hP, hd, fun a ha => ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      have h₁ : s < h * (s / h) + h := Nat.lt_mul_div_succ s hh
      have h₂ : h ≤ h * (s / h) := Nat.le_mul_of_pos_right h (Nat.div_pos hsh hh)
      have h₃ : s ≤ (s / h) * (2 * h) := by nlinarith
      exact_mod_cast h₃
    · choose b hb using fun i => hPv i (a i) (ha i)
      have := (mem_filter.1 (mem_boxArrays.1 hvA b)).2
      rwa [show (fun i => v i (b i)) = a from funext hb] at this

/-- **Theorem 1 of arXiv:2611.33108.** A hypergraph on `n` vertices that contains at least
`δ * n ^ h` copies of the complete `k`-uniform hypergraph with `h` vertices, `h ≥ k ≥ 2`, contains a
blow-up of it with disjoint parts of the same size `t ≥ c * (log n) ^ (1 / (k - 1))`: for each choice
of one vertex from each part, all sets of `k` chosen vertices are edges. -/
theorem exists_clique_blowup {h k : ℕ} (hk : 2 ≤ k) (hkh : k ≤ h) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n] (G : Finset (Finset (Fin n))),
      δ * (n:ℝ) ^ h ≤ #(hypergraphCopies (powersetCard k (univ : Finset (Fin h))) G) →
      ∃ t : ℕ, c * (log n) ^ ((k-1:ℕ):ℝ)⁻¹ ≤ t ∧
        ∃ P : Fin h → Finset (Fin n), (∀ i, #(P i) = t) ∧
          (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
          ∀ a : Fin h → Fin n, (∀ i, a i ∈ P i) →
            ∀ e : Finset (Fin h), #e = k → e.image a ∈ G := by
  obtain ⟨c, hc, H⟩ := exists_hypergraph_blowup (h := h) (by omega) hk
    (powersetCard k univ) (fun e he => (mem_powersetCard.1 he).2) hδ
  refine ⟨c, hc, fun n _ G hG => ?_⟩
  obtain ⟨t, ht, P, hP, hd, hb⟩ := H n G hG
  exact ⟨t, ht, P, hP, hd, fun a ha e he => hb a ha e (mem_powersetCard.2 ⟨subset_univ _, he⟩)⟩

end TopComb.TopologicalPach
