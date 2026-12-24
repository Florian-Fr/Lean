module

public import Mathlib.Data.Finset.Sort
public import FanCovering.Cyclic
public import FanCovering.Labeling
public import TopComb.Index.KneserBoxComplex

@[expose] public section

/-!
# The zig-zag theorem for graphs and Theorem 4.2

For a finite graph `G` with `coind B₀(G) ≥ t − 1`, the Simonyi–Tardos zig-zag theorem
(`zigzag`) gives a complete bipartite subgraph on `t` alternating colors in every proper
coloring from a linearly ordered palette. Only the order on the finite set of colors
used by the coloring matters.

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

/-- The zig-zag theorem for a finite palette, obtained by putting the colors on the
moment curve in `ℝ^(t - 2)` for `t ≥ 2`. -/
private theorem zigzag_fin {V : Type*} [Fintype V] {m t : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph V) (hG : CoindexGE (BoxComplex.involution G) (t - 1))
    (f : G.Coloring (Fin m)) :
    ∃ u : Fin t → V, StrictMono (fun k => f (u k)) ∧
      ∀ k l : Fin t, Even (k : ℕ) → ¬ Even (l : ℕ) → G.Adj (u k) (u l) := by
  classical
  rcases t with _ | _ | e
  · exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun k => Fin.elim0 k⟩
  · -- A point of the box complex has a nonzero coordinate at some signed vertex.
    obtain ⟨g, -⟩ := hG
    obtain ⟨x⟩ := TopComb.sphere_nonempty 0
    have hsum := (g x).property.1.2
    obtain ⟨l, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    refine ⟨fun _ => Signed.base l, fun a b hab => absurd hab (by omega), fun k j hk hj => ?_⟩
    rw [Fin.fin_one_eq_zero k] at hk
    rw [Fin.fin_one_eq_zero j] at hj
    exact absurd hk hj
  · obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
    change CoindexGE (BoxComplex.involution G) (e + 1) at hG
    obtain ⟨S, T, hST, σ, τ, -, hadj, hmeet, hσ, hτ⟩ :=
      corollary_4_6_ii G hG (fun i : Fin (M + 1) => MomentCurve.point e (i : ℕ)) f
    obtain ⟨i, hi, halt⟩ := exists_strictMono_alternating_index hST hmeet
    rcases halt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact exists_alternating_vertices hadj hi (fun k hk => hσ ▸ h1 k hk)
        fun k hk => hτ ▸ h2 k hk
    · exact exists_alternating_vertices (fun u hu w hw => (hadj w hw u hu).symm) hi
        (fun k hk => hτ ▸ h1 k hk) fun k hk => hσ ▸ h2 k hk

/-- **Simonyi–Tardos zig-zag theorem** (arXiv:math/0407075). In every proper coloring
of a finite graph `G` with `coind B₀(G) ≥ t − 1` by a linearly ordered set of colors,
there are `t` vertices of strictly increasing colors. The even and odd positions span
a complete bipartite subgraph `K_{⌈t/2⌉,⌊t/2⌋}`. -/
theorem zigzag {V C : Type*} [Fintype V] [LinearOrder C] {t : ℕ} (G : SimpleGraph V)
    (hG : CoindexGE (BoxComplex.involution G) (t - 1)) (f : G.Coloring C) :
    ∃ u : Fin t → V, StrictMono (fun k => f (u k)) ∧
      ∀ k l : Fin t, Even (k : ℕ) → ¬ Even (l : ℕ) → G.Adj (u k) (u l) := by
  classical
  let S := Finset.univ.image f
  let c : V → S := fun v => ⟨f v, Finset.mem_image_of_mem f (Finset.mem_univ v)⟩
  let rank : S ≃o Fin S.card := (S.orderIsoOfFin rfl).symm
  -- The extra, unused color lets the finite palette be nonempty even when `V` is empty.
  let g : G.Coloring (Fin (S.card + 1)) := SimpleGraph.Coloring.mk
    (fun v => (rank (c v)).castSucc) fun hvw he =>
      f.valid hvw (congrArg Subtype.val (rank.injective (Fin.castSucc_injective _ he)))
  obtain ⟨u, hu, hadj⟩ := zigzag_fin (Nat.succ_pos S.card) G hG g
  refine ⟨u, fun i j hij => ?_, hadj⟩
  exact rank.lt_iff_lt.mp (Fin.castSucc_lt_castSucc_iff.mp (hu hij))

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
  cases c with
  | zero => exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun k => Fin.elim0 k⟩
  | succ e => exact zigzag_fin hm (kneserGraph F) (BoxComplex.coindexGE_kneserGraph hF hc.ge) f

end FanCovering
