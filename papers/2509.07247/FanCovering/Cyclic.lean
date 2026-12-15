module

public import FanCovering.Main
public import TopComb.Convex.MomentRadon
public import TopComb.Index.BoxComplexRadon

@[expose] public section

/-!
# Points on the moment curve: Theorems 1.1 and 4.3

With the points `x_i` on the moment curve in `ℝ^{d−1}`, the Radon pairs of Theorem 1.2 contain
`d + 1` points alternating along the curve (`TopComb.MomentCurve.exists_strictMono_alternating`).
This gives Fan's theorem (Theorem 1.1 of arXiv:2509.07247). For a graph `G` with an equivariant
map `Sᵈ → B₀(G)` and a proper coloring of `G` with the colors placed on the moment curve, the
same argument for the box complex gives two vertex sets `σ`, `τ`, completely joined in `G`, one
of them with `⌈(d + 1)/2⌉` colors; a vertex of the other sees all of them. This is
Theorem 4.3 (Simonyi–Tardos), derived in Remark 4.7.
-/

noncomputable section

open Set TopComb TopComb.Examples

namespace FanCovering

/-- The parameters of a set of indices on the moment curve. -/
def momentParams {M : ℕ} (S : Finset (Fin (M + 1))) : Finset ℝ :=
  S.image fun i : Fin (M + 1) => ((i : ℕ) : ℝ)

theorem image_point_momentParams {e M : ℕ} (S : Finset (Fin (M + 1))) :
    (fun i : Fin (M + 1) => MomentCurve.point e ((i : ℕ) : ℝ)) '' ↑S =
      MomentCurve.point e '' ↑(momentParams S) := by
  rw [momentParams, Finset.coe_image, Set.image_image]

theorem disjoint_momentParams {M : ℕ} {S T : Finset (Fin (M + 1))} (h : Disjoint S T) :
    Disjoint (momentParams S) (momentParams T) := by
  rw [momentParams, momentParams,
    Finset.disjoint_image (fun i j hij => Fin.ext (by exact_mod_cast hij))]
  exact h

/-- A Radon pair `(S, T)` of the points `γ(0), …, γ(M)` on the moment curve in `ℝᵉ` contains
alternating indices: `i 0 < ⋯ < i (e + 1)` with `i k` in `S` for even `k` and in `T` for odd `k`,
or the other way round (`MomentCurve.exists_strictMono_alternating` for the parameters). -/
theorem exists_strictMono_alternating_index {e M : ℕ} {S T : Finset (Fin (M + 1))}
    (hST : Disjoint S T)
    (hmeet : (convexHull ℝ ((fun i : Fin (M + 1) => MomentCurve.point e ((i : ℕ) : ℝ)) '' ↑S) ∩
      convexHull ℝ ((fun i : Fin (M + 1) => MomentCurve.point e ((i : ℕ) : ℝ)) '' ↑T)).Nonempty) :
    ∃ i : Fin (e + 2) → Fin (M + 1), StrictMono i ∧
      (((∀ k : Fin (e + 2), Even (k : ℕ) → i k ∈ S) ∧
          ∀ k : Fin (e + 2), ¬ Even (k : ℕ) → i k ∈ T) ∨
        ((∀ k : Fin (e + 2), Even (k : ℕ) → i k ∈ T) ∧
          ∀ k : Fin (e + 2), ¬ Even (k : ℕ) → i k ∈ S)) := by
  rw [image_point_momentParams, image_point_momentParams] at hmeet
  obtain ⟨t, ht, halt, -⟩ :=
    MomentCurve.exists_strictMono_alternating (disjoint_momentParams hST) hmeet
  -- each parameter `t k` is an index in `S` or in `T`
  have hidx : ∀ k, ∃ i : Fin (M + 1), ((i : ℕ) : ℝ) = t k ∧
      (t k ∈ momentParams S → i ∈ S) ∧ (t k ∈ momentParams T → i ∈ T) := by
    intro k
    have hk : t k ∈ momentParams S ∨ t k ∈ momentParams T := by
      rcases halt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> by_cases hk : Even (k : ℕ)
      exacts [Or.inl (h1 k hk), Or.inr (h2 k hk), Or.inr (h1 k hk), Or.inl (h2 k hk)]
    have hinj : ∀ i j : Fin (M + 1), ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) → i = j :=
      fun i j h => Fin.ext (by exact_mod_cast h)
    rcases hk with hk | hk
    · obtain ⟨i, hi, hik⟩ := Finset.mem_image.1 hk
      refine ⟨i, hik, fun _ => hi, fun h => ?_⟩
      obtain ⟨j, hj, hjk⟩ := Finset.mem_image.1 h
      exact hinj j i (hjk.trans hik.symm) ▸ hj
    · obtain ⟨i, hi, hik⟩ := Finset.mem_image.1 hk
      refine ⟨i, hik, fun h => ?_, fun _ => hi⟩
      obtain ⟨j, hj, hjk⟩ := Finset.mem_image.1 h
      exact hinj j i (hjk.trans hik.symm) ▸ hj
  choose i hit hiS hiT using hidx
  have hmono : StrictMono i := fun a b hab => by
    have h := ht hab
    rw [← hit a, ← hit b] at h
    exact Fin.lt_def.2 (by exact_mod_cast h)
  refine ⟨i, hmono, ?_⟩
  rcases halt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨fun k hk => hiS k (h1 k hk), fun k hk => hiT k (h2 k hk)⟩
  · exact Or.inr ⟨fun k hk => hiT k (h1 k hk), fun k hk => hiS k (h2 k hk)⟩

/-- Theorem 1.1 for `d = e + 1`, from Theorem 1.2 with the points on the moment curve. -/
private theorem theorem_1_1_succ {e M : ℕ} (C : AntipodalCover (e + 1) M) :
    ∃ i : Fin (e + 2) → Fin (M + 1), StrictMono i ∧
      ∃ y, ∀ j : Fin (e + 2), (if Even (j : ℕ) then -y else y) ∈ C.A (i j) := by
  classical
  obtain ⟨S, T, hST, hmeet, y, hyS, hyT⟩ :=
    theorem_1_2 C fun i => MomentCurve.point e ((i : ℕ) : ℝ)
  obtain ⟨i, hmono, halt⟩ := exists_strictMono_alternating_index hST hmeet
  refine ⟨i, hmono, ?_⟩
  rcases halt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨-y, fun j => ?_⟩
    by_cases hj : Even (j : ℕ)
    · simp only [hj, ↓reduceIte, neg_neg]; exact hyS _ (h1 j hj)
    · simp only [hj, ↓reduceIte]; exact hyT _ (h2 j hj)
  · refine ⟨y, fun j => ?_⟩
    by_cases hj : Even (j : ℕ)
    · simp only [hj, ↓reduceIte]; exact hyT _ (h1 j hj)
    · simp only [hj, ↓reduceIte]; exact hyS _ (h2 j hj)

/-- **Theorem 1.1 (Fan).** Let `A₁, …, A_m ⊆ Sᵈ` be closed with `Aᵢ ∩ (−Aᵢ) = ∅` whose copies
`±Aᵢ` cover `Sᵈ` (here `m = M + 1`). Then there are indices `i₁ < i₂ < ⋯ < i_{d+1}` with
`⋂_{j=1}^{d+1} (−1)ʲ A_{i_j} ≠ ∅`. The indices are `i 0 < ⋯ < i d`, and the point `y` of the
intersection satisfies `−y ∈ A_{i j}` for even `j` and `y ∈ A_{i j}` for odd `j`. Theorem 1.1 of
arXiv:2509.07247. -/
theorem theorem_1_1 {d M : ℕ} (C : AntipodalCover d M) :
    ∃ i : Fin (d + 1) → Fin (M + 1), StrictMono i ∧
      ∃ y, ∀ j : Fin (d + 1), (if Even (j : ℕ) then -y else y) ∈ C.A (i j) := by
  rcases d with _ | e
  · -- `d = 0`: one set containing a point or its antipode
    obtain ⟨y⟩ := sphere_nonempty 0
    obtain ⟨i, hi⟩ := C.cover y
    refine ⟨fun _ => i, fun a b hab => absurd hab (by simp [Fin.lt_def]), ?_⟩
    rcases hi with hi | hi
    · exact ⟨-y, fun j => by
        rw [Fin.fin_one_eq_zero j]; simpa using hi⟩
    · exact ⟨y, fun j => by
        rw [Fin.fin_one_eq_zero j]; simpa using hi⟩
  · exact theorem_1_1_succ C

/-! ### The local chromatic number -/

/-- The local chromatic number `ψ(G)` of Section 4.1 of arXiv:2509.07247: the minimum of
`ℓ(c) + 1` over all proper colorings `c` of `G` (with colors in `ℕ`), where `ℓ(c)` is the largest
number of colors in the neighborhood of a vertex. -/
def localChromaticNumber {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ c : G.Coloring ℕ, ∀ v, (c '' G.neighborSet v).ncard + 1 ≤ k}

/-- For every proper coloring `c` of `G`, some vertex has at least `ψ(G) − 1` colors in its
neighborhood. -/
theorem exists_le_ncard_of_le_localChromaticNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hk : ∀ c : G.Coloring ℕ, ∃ v, k ≤ (c '' G.neighborSet v).ncard) :
    k + 1 ≤ localChromaticNumber G := by
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin V
  let c₀ : G.Coloring ℕ := SimpleGraph.Coloring.mk (fun v => (eqv v : ℕ)) fun {u w} huw h =>
    G.ne_of_adj huw (eqv.injective (Fin.ext h))
  refine le_csInf ⟨Nat.card V + 1, c₀, fun v => Nat.add_le_add_right
    ((Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_card _)) 1⟩ ?_
  rintro b ⟨c, hc⟩
  obtain ⟨v, hv⟩ := hk c
  exact (Nat.add_le_add_right hv 1).trans (hc v)

/-- **Theorem 4.3 (Simonyi–Tardos)**, for colorings: if there is an equivariant map
`Sᵈ → B₀(G)` (`d = e + 1`), then every proper coloring of `G` has a vertex with at least
`⌈(d + 1)/2⌉` colors in its neighborhood. -/
theorem theorem_4_3_coloring {V : Type*} [Fintype V] {e : ℕ} (G : SimpleGraph V)
    (hG : CoindexGE (BoxComplex.involution G) (e + 1)) (c : G.Coloring ℕ) :
    ∃ v, (e + 3) / 2 ≤ (c '' G.neighborSet v).ncard := by
  classical
  obtain ⟨σ, τ, hadj, hmeet⟩ :=
    BoxComplex.exists_complete_convexHull_meet G hG fun v => MomentCurve.point e ((c v : ℕ) : ℝ)
  set A := σ.image fun v => ((c v : ℕ) : ℝ) with hA
  set B := τ.image fun v => ((c v : ℕ) : ℝ) with hB
  have hAB : Disjoint A B := Finset.disjoint_left.2 fun r hrA hrB => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hrA
    obtain ⟨w, hw, hcw⟩ := Finset.mem_image.1 hrB
    exact c.valid (hadj u hu w hw) (by exact_mod_cast hcw.symm)
  have himg : ∀ ρ : Finset V, (fun v => MomentCurve.point e ((c v : ℕ) : ℝ)) '' ↑ρ =
      MomentCurve.point e '' ↑(ρ.image fun v => ((c v : ℕ) : ℝ)) := fun ρ => by
    rw [Finset.coe_image, Set.image_image]
  rw [himg, himg] at hmeet
  obtain ⟨A', hA'A, B', hB'B, hcard, -⟩ := MomentCurve.exists_alternating hAB hmeet
  -- the number of colors on a vertex set
  have hcol : ∀ ρ : Finset V, (c '' ↑ρ).ncard = (ρ.image fun v => ((c v : ℕ) : ℝ)).card := by
    intro ρ
    rw [← Finset.coe_image, Set.ncard_coe_finset,
      show (ρ.image fun v => ((c v : ℕ) : ℝ)) = (ρ.image c).image Nat.cast by
        rw [Finset.image_image]; rfl,
      Finset.card_image_of_injective _ Nat.cast_injective]
  -- a vertex `w` adjacent to all of `ρ` sees all colors of `ρ`
  have hsee : ∀ ρ : Finset V, ∀ w, (∀ u ∈ ρ, G.Adj w u) →
      (c '' ↑ρ).ncard ≤ (c '' G.neighborSet w).ncard := fun ρ w hw =>
    Set.ncard_le_ncard (Set.image_mono fun u hu => hw u hu) (Set.toFinite _)
  rcases hcard with ⟨hA', hB'⟩ | ⟨hA', hB'⟩
  · obtain ⟨r, hr⟩ := Finset.card_pos.1 (by omega : 0 < A'.card)
    obtain ⟨u, hu, -⟩ := Finset.mem_image.1 (hA'A hr)
    refine ⟨u, le_trans ?_ (hsee τ u fun w hw => hadj u hu w hw)⟩
    rw [hcol, ← hB]
    have := Finset.card_le_card hB'B
    omega
  · obtain ⟨r, hr⟩ := Finset.card_pos.1 (by omega : 0 < B'.card)
    obtain ⟨w, hw, -⟩ := Finset.mem_image.1 (hB'B hr)
    refine ⟨w, le_trans ?_ (hsee σ w fun u hu => (hadj u hu w hw).symm)⟩
    rw [hcol, ← hA]
    have := Finset.card_le_card hA'A
    omega

/-- **Theorem 4.3 (Simonyi–Tardos).** If there is an equivariant map `Sᵈ → B₀(G)` (here
`d = e + 1`), then `ψ(G) ≥ ⌈(d + 1)/2⌉ + 1`. Theorem 4.3 of arXiv:2509.07247, derived in
Remark 4.7 from Corollary 4.6(ii) with the colors on the moment curve. -/
theorem theorem_4_3 {V : Type*} [Fintype V] {e : ℕ} (G : SimpleGraph V)
    (hG : CoindexGE (BoxComplex.involution G) (e + 1)) :
    (e + 3) / 2 + 1 ≤ localChromaticNumber G :=
  exists_le_ncard_of_le_localChromaticNumber (theorem_4_3_coloring G hG)

end FanCovering
