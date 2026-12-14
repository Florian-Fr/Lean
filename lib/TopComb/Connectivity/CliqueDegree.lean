module

public import TopComb.Connectivity.CliqueConn
public import TopComb.Index.Conn
public import Mathlib.Algebra.Order.Round

@[expose] public section

/-!
# Clique complexes with few non-neighbours

Let `Γ` be a graph and `W` a finite set of vertices in which every vertex has at most `Δ ≥ 1`
non-neighbours (other than itself). Then the clique complex on `W`
(`TopComb.CliqueConn.cliqueCx Γ W`) is `(⌈|W| / (2Δ)⌉ - 2)`-connected
(`TopComb.connGE_cliqueCx_of_nonAdj_card_le`); in the form with natural numbers, it is
`(j - 1)`-connected whenever `2Δj < |W|` (`TopComb.isConnBelow_cliqueCx_of_nonAdj_card_le`).
Equivalently, for the complement graph `H` of maximum degree `Δ`, the independence complex of `H`
is `(⌈|V(H)| / (2Δ)⌉ - 2)`-connected; this is the max-degree form of the bounds of Haxell and of
Aharoni–Haxell, and the bound of Theorem 21 of arXiv:2604.01510 (F. Frick, K. Hosseini,
A. Vasileuski), cited there from Bendersky–Grbić (arXiv:2311.06407).

The proof is by induction on `j` and deletes vertices. Fix `u ∈ W` with non-neighbours
`v₁, …, v_d` (`d ≤ Δ`). Deleting all of them leaves a cone with apex `u`. Adding back `vᵢ` glues
the cone over `vᵢ` (its closed star) along the clique complex of the neighbours of `vᵢ` that are
present, a set of at least `|W| - 2Δ` vertices; by induction it is `(j - 2)`-connected, and the
gluing lemma `TopComb.isConnBelow_poly_sup` keeps `(j - 1)`-connectivity.
-/

noncomputable section

open Finset TopologicalSpace

namespace TopComb

open CliqueConn

variable {β : Type} {Γ : SimpleGraph β}

/-- The clique complex of `A ∪ {v}` is the union of the clique complex of `A` and of the closed
star of `v`, the clique complex of the neighbours of `v` in `A ∪ {v}`. -/
theorem cliqueCx_insert_eq_sup (A : Set β) (v : β) :
    cliqueCx Γ (insert v A) = cliqueCx Γ A ⊔ cliqueCx Γ (insert v A ∩ cnbhd Γ v) := by
  refine SetLike.ext fun σ => ?_
  change σ ∈ cliqueCx Γ (insert v A) ↔ σ ∈ cliqueCx Γ A ∨ σ ∈ cliqueCx Γ (insert v A ∩ cnbhd Γ v)
  simp only [mem_cliqueCx]
  constructor
  · rintro ⟨hne, hsub, hc⟩
    by_cases hv : v ∈ σ
    · refine Or.inr ⟨hne, fun x hx => ⟨hsub hx, ?_⟩, hc⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr (hc hx hv hxv)
    · refine Or.inl ⟨hne, fun x hx => ?_, hc⟩
      rcases hsub hx with h | h
      · exact absurd (h ▸ hx) hv
      · exact h
  · rintro (⟨hne, hsub, hc⟩ | ⟨hne, hsub, hc⟩)
    · exact ⟨hne, hsub.trans (Set.subset_insert v A), hc⟩
    · exact ⟨hne, hsub.trans Set.inter_subset_left, hc⟩

/-- The intersection of two clique complexes is the clique complex of the intersection. -/
theorem cliqueCx_inf (A B : Set β) : cliqueCx Γ A ⊓ cliqueCx Γ B = cliqueCx Γ (A ∩ B) := by
  refine SetLike.ext fun σ => ?_
  change σ ∈ cliqueCx Γ A ∧ σ ∈ cliqueCx Γ B ↔ σ ∈ cliqueCx Γ (A ∩ B)
  simp only [mem_cliqueCx]
  exact ⟨fun ⟨⟨hne, hA, hc⟩, ⟨_, hB, _⟩⟩ => ⟨hne, Set.subset_inter hA hB, hc⟩,
    fun ⟨hne, h, hc⟩ => ⟨⟨hne, h.trans Set.inter_subset_left, hc⟩,
      ⟨hne, h.trans Set.inter_subset_right, hc⟩⟩⟩

variable [DecidableEq β]

open scoped Classical in
/-- The non-neighbours of `v` in `W`, other than `v`. -/
def nonAdjIn (Γ : SimpleGraph β) (W : Finset β) (v : β) : Finset β :=
  (W.erase v).filter fun w => ¬ Γ.Adj v w

open scoped Classical in
theorem mem_nonAdjIn {W : Finset β} {v w : β} :
    w ∈ nonAdjIn Γ W v ↔ w ≠ v ∧ w ∈ W ∧ ¬ Γ.Adj v w := by
  simp [nonAdjIn, and_assoc]

theorem nonAdjIn_mono {W W' : Finset β} (h : W' ⊆ W) (v : β) : nonAdjIn Γ W' v ⊆ nonAdjIn Γ W v :=
  fun w hw => by
    rw [mem_nonAdjIn] at hw ⊢
    exact ⟨hw.1, h hw.2.1, hw.2.2⟩

/-- **Clique complexes with few non-neighbours, natural form.** If every vertex of `W` has at most
`Δ` non-neighbours in `W` other than itself, and `2Δj < |W|`, the clique complex on `W` is
`(j - 1)`-connected. -/
theorem isConnBelow_cliqueCx_of_nonAdj_card_le {Δ : ℕ} (j : ℕ) (W : Finset β)
    (hdeg : ∀ v ∈ W, (nonAdjIn Γ W v).card ≤ Δ) (hW : 2 * Δ * j < W.card) :
    IsConnBelow j (Nerve.Poly (cliqueCx Γ ↑W)) := by
  classical
  induction j generalizing W with
  | zero =>
    obtain ⟨x, hx⟩ := card_pos.1 ((Nat.zero_le _).trans_lt hW)
    rw [isConnBelow_zero]
    exact nonempty_poly_cliqueCx (mem_coe.2 hx)
  | succ j ih =>
    obtain ⟨u, hu⟩ := card_pos.1 ((Nat.zero_le _).trans_lt hW)
    set N := nonAdjIn Γ W u with hN
    have hNW : N ⊆ W := fun w hw => (mem_nonAdjIn.1 hw).2.1
    have hNcard : N.card ≤ Δ := hdeg u hu
    -- `W \ (N \ T)` for `T ⊆ N`: every vertex of `N \ T` deleted
    suffices key : ∀ T ⊆ N, IsConnBelow (j + 1) (Nerve.Poly (cliqueCx Γ ↑(W \ (N \ T)))) by
      have h := key N subset_rfl
      rwa [sdiff_self, bot_eq_empty, sdiff_empty] at h
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      -- a cone with apex `u`
      rw [sdiff_empty]
      refine isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _)
        (isCone_cliqueCx (d := u) (mem_coe.2 (mem_sdiff.2 ⟨hu, fun h => ?_⟩)) ?_) _
      · exact (mem_nonAdjIn.1 h).1 rfl
      · intro x hx hxu
        rw [mem_coe, mem_sdiff] at hx
        by_contra hadj
        exact hx.2 (mem_nonAdjIn.2 ⟨hxu, hx.1, fun h => hadj (Γ.adj_symm h)⟩)
    | insert v T hvT ihT =>
      have hTN : T ⊆ N := (subset_insert v T).trans hT
      have hvN : v ∈ N := hT (mem_insert_self v T)
      set A := W \ (N \ T) with hA
      have hvA : v ∉ A := fun h => (mem_sdiff.1 h).2 (mem_sdiff.2 ⟨hvN, hvT⟩)
      have hAeq : W \ (N \ insert v T) = insert v A := by
        ext x
        simp only [hA, mem_sdiff, mem_insert]
        constructor
        · rintro ⟨hxW, hx⟩
          by_cases hxv : x = v
          · exact Or.inl hxv
          · exact Or.inr ⟨hxW, fun h => hx ⟨h.1, fun h' => h.2 (h'.resolve_left hxv)⟩⟩
        · rintro (rfl | ⟨hxW, hx⟩)
          · exact ⟨hNW hvN, fun h => h.2 (Or.inl rfl)⟩
          · exact ⟨hxW, fun h => hx ⟨h.1, fun h' => h.2 (Or.inr h')⟩⟩
      rw [hAeq, coe_insert, cliqueCx_insert_eq_sup]
      refine isConnBelow_poly_sup ⊤ (ihT hTN) ?_ ?_
      · refine isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _)
          (isCone_cliqueCx (A := insert v ↑A ∩ cnbhd Γ v) (d := v)
            ⟨Set.mem_insert v _, (Or.inl rfl : v = v ∨ Γ.Adj v v)⟩ ?_) _
        intro x hx hxv
        exact (show x = v ∨ Γ.Adj x v from hx.2).resolve_left hxv
      · -- the link of `v`: the clique complex of the neighbours of `v` in `A`
        set B := A.filter fun x => Γ.Adj x v with hB
        have hBeq : (↑A : Set β) ∩ (insert v ↑A ∩ cnbhd Γ v) = ↑B := by
          ext x
          simp only [hB, coe_filter, Set.mem_inter_iff, Set.mem_insert_iff, mem_coe,
            Set.mem_ofPred_eq, cnbhd]
          constructor
          · rintro ⟨hxA, -, rfl | h⟩
            · exact absurd hxA hvA
            · exact ⟨hxA, h⟩
          · rintro ⟨hxA, h⟩
            exact ⟨hxA, Or.inr hxA, Or.inr h⟩
        rw [cliqueCx_inf, hBeq]
        have hBW : B ⊆ W := (filter_subset _ _).trans sdiff_subset
        refine ih B (fun x hx => (card_le_card (nonAdjIn_mono hBW x)).trans (hdeg x (hBW hx))) ?_
        -- `|B| ≥ |A| - Δ ≥ |W| - 2Δ`
        have hAB : A \ B ⊆ nonAdjIn Γ W v := by
          intro x hx
          rw [mem_sdiff, hB, mem_filter] at hx
          refine mem_nonAdjIn.2 ⟨fun h => hvA (h ▸ hx.1), (mem_sdiff.1 hx.1).1,
            fun h => hx.2 ⟨hx.1, Γ.adj_symm h⟩⟩
        have h1 : (A \ B).card ≤ Δ := (card_le_card hAB).trans (hdeg v (hNW hvN))
        have h2 : A.card ≤ (A \ B).card + B.card := by
          rw [← card_sdiff_add_card_inter A B]
          exact Nat.add_le_add_left (card_le_card inter_subset_right) _
        have h3 : W.card ≤ A.card + Δ := by
          have : W ⊆ A ∪ N := fun x hx => by
            by_cases hxN : x ∈ N \ T
            · exact mem_union_right _ (mem_sdiff.1 hxN).1
            · exact mem_union_left _ (mem_sdiff.2 ⟨hx, hxN⟩)
          exact (card_le_card this).trans ((card_union_le _ _).trans (by omega))
        have : 2 * Δ * (j + 1) = 2 * Δ * j + 2 * Δ := by ring
        omega

/-- **Clique complexes with few non-neighbours.** If every vertex of `W` has at most `Δ ≥ 1`
non-neighbours in `W` other than itself, the clique complex on `W` is
`(⌈|W| / (2Δ)⌉ - 2)`-connected. -/
theorem connGE_cliqueCx_of_nonAdj_card_le {Δ : ℕ} (hΔ : 0 < Δ) (W : Finset β)
    (hdeg : ∀ v ∈ W, (nonAdjIn Γ W v).card ≤ Δ) :
    ConnGE (Nerve.Poly (cliqueCx Γ ↑W)) (⌈(W.card : ℝ) / (2 * Δ)⌉ - 2) := by
  intro m hm
  refine isConnBelow_cliqueCx_of_nonAdj_card_le m W hdeg ?_
  have hpos : (0 : ℝ) < 2 * Δ := by positivity
  have h1 : (m : ℝ) < (W.card : ℝ) / (2 * Δ) := by
    have h := Int.ceil_lt_add_one ((W.card : ℝ) / (2 * Δ))
    have hm' : (m : ℤ) ≤ ⌈(W.card : ℝ) / (2 * Δ)⌉ - 1 := by omega
    have hm'' : ((m : ℤ) : ℝ) ≤ ((⌈(W.card : ℝ) / (2 * Δ)⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hm'
    push_cast at hm''
    linarith
  rw [lt_div_iff₀ hpos] at h1
  have h2 : ((2 * Δ * m : ℕ) : ℝ) < W.card := by push_cast; linarith
  exact_mod_cast h2

end TopComb
