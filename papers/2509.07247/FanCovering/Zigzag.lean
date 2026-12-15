module

public import FanCovering.Cyclic
public import FanCovering.Labeling
public import TopComb.Index.KneserBoxComplex

@[expose] public section

/-!
# The zig-zag theorem: Theorem 4.2

The colorability defect `cd(F)` of a set system `F` on `[n]` (`cd`, as printed in Section 4.1 of
arXiv:2509.07247) is the library's `TopComb.colorabilityDefect 2 F` (`cd_eq_colorabilityDefect`).
Remark 4.7 derives Theorem 4.2 (Simonyi–Tardos) from Corollary 4.6(ii): if `cd(F) = c`, there is
an equivariant map `S^{c−1} → B₀(KG(F))` (`TopComb.BoxComplex.coindexGE_kneserGraph`); with the
colors on the moment curve in `ℝ^{c−2}`, Corollary 4.6(ii) gives two vertex sets `σ`, `τ`,
completely joined in `KG(F)`, whose sets of colors `S`, `T` have meeting convex hulls; these
contain `c` colors alternating between `S` and `T` (`exists_strictMono_alternating_index`), and a
vertex of each of these colors in `σ` or `τ` gives the complete bipartite subgraph.
-/

noncomputable section

open Set TopComb TopComb.Examples

namespace FanCovering

/-- The colorability defect `cd(F)` of a set system `F` on `[n]` (Section 4.1 of
arXiv:2509.07247): `n − max{|A ∪ B| : A, B ⊆ [n], F ⊄ A and F ⊄ B for all F ∈ F}`. -/
def cd {n : ℕ} (F : Set (Finset (Fin n))) : ℕ :=
  n - sSup {k | ∃ A B : Finset (Fin n), (∀ S ∈ F, ¬ S ⊆ A ∧ ¬ S ⊆ B) ∧ (A ∪ B).card = k}

/-- For a set system of nonempty sets, `cd(F)` is the library's colorability defect
`TopComb.colorabilityDefect 2 F`, whose two sets `A`, `B` are disjoint. -/
theorem cd_eq_colorabilityDefect {n : ℕ} {F : Set (Finset (Fin n))} (hF : ∅ ∉ F) :
    cd F = colorabilityDefect 2 F := by
  have h := colorabilityDefect_le_card 2 F
  rw [Fintype.card_fin] at h
  have hG := (isGreatest_card_union_colorabilityDefect hF).csSup_eq
  rw [Fintype.card_fin] at hG
  rw [cd, hG]
  omega

/-- Alternating colors from two completely joined vertex sets: if `i 0 < ⋯ < i (c − 1)` are
colors of vertices of `σ` at the even places and of `τ` at the odd places, then vertices `u k`
of the colors `i k` (in `σ` for even `k`, in `τ` for odd `k`) span a complete bipartite subgraph
between the even and the odd places. -/
theorem exists_alternating_vertices {V : Type*} [DecidableEq V] {m c : ℕ} {G : SimpleGraph V}
    {f : V → Fin m} {σ τ : Finset V} (hadj : ∀ u ∈ σ, ∀ w ∈ τ, G.Adj u w)
    {i : Fin c → Fin m} (hi : StrictMono i) (hσ : ∀ k : Fin c, Even (k : ℕ) → i k ∈ σ.image f)
    (hτ : ∀ k : Fin c, ¬ Even (k : ℕ) → i k ∈ τ.image f) :
    ∃ u : Fin c → V, StrictMono (fun k => f (u k)) ∧
      ∀ k l : Fin c, Even (k : ℕ) → ¬ Even (l : ℕ) → G.Adj (u k) (u l) := by
  have h : ∀ k : Fin c, ∃ v, f v = i k ∧ (Even (k : ℕ) → v ∈ σ) ∧ (¬ Even (k : ℕ) → v ∈ τ) := by
    intro k
    by_cases hk : Even (k : ℕ)
    · obtain ⟨v, hv, hfv⟩ := Finset.mem_image.1 (hσ k hk)
      exact ⟨v, hfv, fun _ => hv, fun h => absurd hk h⟩
    · obtain ⟨v, hv, hfv⟩ := Finset.mem_image.1 (hτ k hk)
      exact ⟨v, hfv, fun h => absurd h hk, fun _ => hv⟩
  choose u hfu huσ huτ using h
  refine ⟨u, fun a b hab => ?_, fun k l hk hl => hadj _ (huσ k hk) _ (huτ l hl)⟩
  simp only [hfu]
  exact hi hab

/-- **Theorem 4.2 (Simonyi–Tardos).** Let `m ≥ 1`, and let `F` be a set system of nonempty sets
on `[n]` with `cd(F) = c`. Then for any proper coloring `f` of `KG(F)` with `m` colors there is a
complete bipartite subgraph `K_{⌈c/2⌉,⌊c/2⌋}` such that `c` different colors occur alternating
with respect to their natural order on the two sides: vertices `u 0, …, u (c − 1)` with colors
`f(u 0) < ⋯ < f(u (c − 1))`, each `u k` with `k` even adjacent to each `u l` with `l` odd (the
two sides have `⌈c/2⌉` and `⌊c/2⌋` vertices). Theorem 4.2 of arXiv:2509.07247, derived in
Remark 4.7 from Corollary 4.6(ii). -/
theorem theorem_4_2 {n m c : ℕ} (hm : 1 ≤ m) {F : Set (Finset (Fin n))} (hF : ∅ ∉ F)
    (hc : cd F = c) (f : (kneserGraph F).Coloring (Fin m)) :
    ∃ u : Fin c → F, StrictMono (fun k => f (u k)) ∧
      ∀ k l : Fin c, Even (k : ℕ) → ¬ Even (l : ℕ) → (kneserGraph F).Adj (u k) (u l) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rw [cd_eq_colorabilityDefect hF] at hc
  rcases c with _ | _ | e
  · -- `c = 0`: no vertices
    exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun k => Fin.elim0 k⟩
  · -- `c = 1`: one vertex; `F` is nonempty since `cd(∅) = 0`
    obtain ⟨S, hS⟩ : F.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      have h := (isGreatest_card_union_colorabilityDefect hF).2
        ⟨Finset.univ, Finset.univ, fun S hS => absurd hS (Set.notMem_empty S), rfl⟩
      rw [Finset.union_self, Finset.card_univ] at h
      have := colorabilityDefect_le_card 2 (∅ : Set (Finset (Fin n)))
      omega
    refine ⟨fun _ => ⟨S, hS⟩, fun a b hab => absurd hab (by omega), fun k l hk hl => ?_⟩
    rw [Fin.fin_one_eq_zero k] at hk
    rw [Fin.fin_one_eq_zero l] at hl
    exact absurd hk hl
  · -- `c = e + 2`: Corollary 4.6(ii) with the colors on the moment curve in `ℝᵉ`
    obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
    have hG := BoxComplex.coindexGE_kneserGraph hF (e := e + 1) hc.ge
    obtain ⟨S, T, hST, σ, τ, -, hadj, hmeet, hσ, hτ⟩ :=
      corollary_4_6_ii (kneserGraph F) hG (fun i : Fin (M + 1) => MomentCurve.point e (i : ℕ)) f
    obtain ⟨i, hi, halt⟩ := exists_strictMono_alternating_index hST hmeet
    rcases halt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact exists_alternating_vertices hadj hi (fun k hk => hσ ▸ h1 k hk)
        fun k hk => hτ ▸ h2 k hk
    · exact exists_alternating_vertices (fun u hu w hw => (hadj w hw u hu).symm) hi
        (fun k hk => hτ ▸ h1 k hk) fun k hk => hσ ▸ h2 k hk

end FanCovering
