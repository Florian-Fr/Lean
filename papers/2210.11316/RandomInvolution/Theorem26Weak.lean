module

public import RandomInvolution.ZHomology
public import RandomInvolution.Theorem17Singular
public import TopComb.Probability.RandomGraph.SmallSubgraphs

/-!
# Theorem 2 (5) and the vanishing of `H_k(Z̃)`, `H_k(Z)` for `k ≥ 3d + 3`

* `theorem_2_5`: Theorem 2 (5) of arXiv:2210.11316 (M. Kahle), `H_k(X; ℤ) = 0` for `k ≥ d + 1`,
  with high probability for the clique complex `X` of `G(n, n^{-α})`, for every `d ≥ 0` and
  `α > 1/(d + 1)`. It is the case `W = V` of `TopComb.RandomGraph.whp_hZero_induced`, which gives
  the same vanishing for every induced subcomplex `X[W]`;
* `hZero_of_hereditary`: if every induced subcomplex `X[W]` has `H̃_q = 0` for `q ≥ d + 1` and the
  cliques of `G` have at most `ω` vertices, then `H̃_k(Z̃(G)) = H̃_k(Z(G)) = 0` for
  `k ≥ ω + d + 1`. For `Z̃(G)` the plus parts of a cycle are reduced to `∅`
  (`TopComb.SetChain.reduce_plus_iter`; the link of a plus part `P` is the induced subcomplex on
  the vertices neither in `P` nor adjacent to it), and the remaining cycle lies in the copy of `X`
  on the minus side. For `Z(G)` induction on the vertices: the link of a vertex `v` is the
  separated join of `X[N(v)]` and `X[V ∖ N[v]]` (`TopComb.SetChain.hZero_sepFaces`);
* `theorem_26_weak`: for `d ≥ 0` and `α > 1/(d + 1)`, with high probability
  `H̃_k(Z̃(G); ℤ) = H̃_k(Z(G); ℤ) = 0` for all `k ≥ 3d + 3`
  (`TopComb.RandomGraph.whp_hZero_induced` and `ω(G) ≤ 2d + 2`);
* `theorem_26_large`: for `d ≥ 1` and `α > max(1/d, 2/(d + 2))`, with high probability
  `H̃_k(Z̃(G); ℤ) = H̃_k(Z(G); ℤ) = 0` for all `k ≥ 2d + 2`
  (`TopComb.RandomGraph.whp_hZero_induced` for `d − 1` and `ω(G) ≤ d + 2`), the conclusion of
  Theorem 26 of arXiv:2210.11316 in this range of `α`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open Finset TopComb TopComb.SetChain TopComb.RandomGraph

namespace RandomInvolution

/-- **Theorem 2 (5)** of arXiv:2210.11316 (M. Kahle), for every `d ≥ 0` and `α > 1/(d + 1)`: with
high probability the clique complex `X` of `G ∼ G(n, n^{-α})` has `H̃_q(X; ℤ) = 0` for all
`q ≥ d + 1`. -/
theorem theorem_2_5 {d : ℕ} {α : ℝ} (hα1 : 1 < α * (d + 1)) :
    WHP (pw α) fun n G => ∀ q, d + 1 ≤ q → HZero ℤ (cliqueFaces G (univ : Finset (Fin n))) q :=
  (whp_hZero_induced hα1).mono fun _ _ h q hq => h univ q hq

/-! ### `Z̃(G)` -/

section Ztilde

variable {V : Type} [Fintype V] [LinearOrder V] {R : Type} [CommRing R]

/-- The link of a clique `P` on the minus side of `Z̃(G)` is the induced subcomplex on the
vertices neither in `P` nor adjacent to a vertex of `P`. -/
theorem linkM_zt_eq_cliqueFaces (G : SimpleGraph V) {P : Finset V} (hP : G.IsClique (P : Set V)) :
    linkM (zt G) P = cliqueFaces G (univ.filter fun v => v ∉ P ∧ ∀ a ∈ P, ¬ G.Adj a v) := by
  ext M
  simp only [linkM, Set.mem_ofPred_eq, jf_mem_zt, cliqueFaces, InZt, Sep]
  constructor
  · rintro ⟨-, hM, hd, hn⟩
    refine ⟨fun v hv => mem_filter.2 ⟨mem_univ _, fun h => disjoint_left.1 hd h hv,
      fun a ha => hn a ha v hv⟩, hM⟩
  · rintro ⟨hMs, hM⟩
    refine ⟨hP, hM, disjoint_right.2 fun v hv => (mem_filter.1 (hMs hv)).2.1,
      fun a ha v hv => (mem_filter.1 (hMs hv)).2.2 a ha⟩

/-- A cycle of a complex on `V ⊕ₗ V` whose faces have empty plus part bounds if the link of `∅`
(the faces `M` with `∅ * M` in the complex) is acyclic in its degree. -/
theorem exists_bd_of_pl_empty {S : Set (Finset (V ⊕ₗ V))} {N : ℕ} {z : Finset (V ⊕ₗ V) →₀ R}
    (hz : Bnd R S N 0 N z) (hbz : bd R z = 0) (hacyc : Acyc R (linkM S ∅) N) :
    ∃ w, supp R S (N + 1) w ∧ bd R w = z := by
  let c : Finset V →₀ R := Finsupp.equivFunOnFinite.symm fun M => z (jf ∅ M)
  have hc : ∀ M, c M = z (jf ∅ M) := fun M => rfl
  have hz0 : ∀ s, (pl s).Nonempty → z s = 0 := fun s hs => by
    by_contra h
    exact hs.ne_empty (card_eq_zero.1 (by have := (hz s h).2.2.1; omega))
  have hcyc : bd R c = 0 := by
    ext M
    have h := congrArg (fun f => f (jf ∅ M)) hbz
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h
    rw [bd_jf] at h
    have h1 : ∑ a ∈ univ \ ∅, sgn R (insert a ∅) a * z (jf (insert a ∅) M) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hz0 _ (by simp), mul_zero]
    rw [h1, zero_add, card_empty, pow_zero, one_mul] at h
    rw [Finsupp.coe_zero, Pi.zero_apply, bd_apply]
    exact h
  have hsupp : supp R (linkM S ∅) N c := by
    rw [supp_iff]
    intro M hM
    obtain ⟨h1, h2, -⟩ := hz _ hM
    refine ⟨h1, ?_⟩
    rw [card_jf, card_empty, zero_add] at h2
    exact h2
  obtain ⟨y, hy, hby⟩ := hacyc c hsupp hcyc
  let w : Finset (V ⊕ₗ V) →₀ R := Finsupp.equivFunOnFinite.symm fun s =>
    if pl s = ∅ then y (mi s) else 0
  have hw : ∀ P M, w (jf P M) = if P = ∅ then y M else 0 := fun P M => by simp [w]
  refine ⟨w, ?_, ?_⟩
  · rw [supp_iff]
    intro s hs
    rw [← jf_pl_mi s, hw] at hs
    split_ifs at hs with h
    · obtain ⟨h1, h2⟩ := (supp_iff R).1 hy (mi s) hs
      rw [← jf_pl_mi s, h]
      exact ⟨h1, by rw [card_jf, card_empty, zero_add, h2]⟩
    · exact absurd rfl hs
  · ext s
    rw [← jf_pl_mi s]
    set P := pl s
    set M := mi s
    rw [bd_jf]
    have h1 : ∑ a ∈ univ \ P, sgn R (insert a P) a * w (jf (insert a P) M) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hw, ite_eq_right (insert_ne_empty a P), mul_zero]
    rw [h1, zero_add]
    by_cases hP : P = ∅
    · rw [hP, card_empty, pow_zero, one_mul, ← hc, ← hby, bd_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hw, ite_eq_left rfl]
    · have h2 : ∑ b ∈ univ \ M, sgn R (insert b M) b * w (jf P (insert b M)) = 0 :=
        Finset.sum_eq_zero fun b _ => by rw [hw, ite_eq_right hP, mul_zero]
      rw [h2, mul_zero, hz0 _ (by rw [pl_jf]; exact nonempty_iff_ne_empty.2 hP)]

/-- `H̃_k(Z̃(G)) = 0` for `k ≥ ω + d + 1` if every induced subcomplex of the clique complex has
`H̃_q = 0` for `q ≥ d + 1` and the cliques have at most `ω` vertices. -/
theorem hZero_zt_of_hereditary {G : SimpleGraph V} {ω d : ℕ}
    (hX : ∀ W : Finset V, ∀ q, d + 1 ≤ q → HZero R (cliqueFaces G W) q)
    (hω : ∀ σ : Finset V, G.IsClique (σ : Set V) → #σ ≤ ω) {k : ℕ} (hk : ω + d + 1 ≤ k) :
    HZero R (zt G) k := by
  intro z hz hbz
  obtain ⟨w, hw, hz'⟩ := reduce_plus_iter (R := R) (zt_down (G := G)) (N := k + 1) (t₀ := 0)
    (b := k + 1) (by omega) (fun t ht0 htk P hP hPS => by
      have hPc : G.IsClique (P : Set V) := (jf_mem_zt.1 hPS).1
      have htω : t ≤ ω := hP ▸ hω P hPc
      rw [linkM_zt_eq_cliqueFaces G hPc, show k + 1 - t = (k - t) + 1 by omega]
      exact hX _ (k - t) (by omega)) (k + 1) (by omega) z
    (by rw [zero_add]; exact bnd_of_supp R hz) hbz
  obtain ⟨w', hw', hbw'⟩ := exists_bd_of_pl_empty hz'
    (by rw [map_sub, hbz, bd_bd, sub_zero])
    (by
      rw [linkM_zt_eq_cliqueFaces G (by simp)]
      exact hX _ k (by omega))
  refine ⟨w + w', supp_add R hw hw', ?_⟩
  rw [map_add, hbw', add_sub_cancel]

end Ztilde

/-! ### `Z(G)` -/

section Z

variable {V : Type} [Fintype V] [LinearOrder V] {R : Type} [CommRing R]

/-- The faces of `Z(G)` inside a vertex set `W`. -/
def zFacesIn (G : SimpleGraph V) (W : Finset V) : Set (Finset V) := {τ | τ ∈ zFaces G ∧ τ ⊆ W}

omit [Fintype V] [LinearOrder V] in
theorem zFacesIn_down (G : SimpleGraph V) (W : Finset V) :
    ∀ s ∈ zFacesIn G W, ∀ t ⊆ s, t ∈ zFacesIn G W :=
  fun _ hs _ ht => ⟨zFaces_down G _ hs.1 _ ht, ht.trans hs.2⟩

omit [Fintype V] in
/-- The link of a vertex `v ∈ W` in `Z(G)` restricted to `W` is the separated join of the induced
subcomplexes on the neighbours and on the non-neighbours of `v` in `W`. -/
theorem link_zFacesIn (G : SimpleGraph V) {W : Finset V} {v : V} (hv : v ∈ W) :
    {s | v ∉ s ∧ insert v s ∈ zFacesIn G W} =
      sepFaces G (W.filter (G.Adj v)) ((W.erase v).filter fun x => ¬ G.Adj v x) := by
  ext τ
  simp only [Set.mem_ofPred_eq, zFacesIn, sepFaces, mem_filter, mem_erase, insert_subset_iff]
  constructor
  · rintro ⟨hvτ, hz, -, hτW⟩
    have hne : insert v τ ≠ ∅ := insert_ne_empty v τ
    obtain ⟨-, τ₁, τ₂, hsp, hu⟩ := (mem_Zfaces_iff G _).1 (hz.resolve_left hne)
    have hmem' : ∀ x ∈ insert v τ, x ∈ τ₁ ∨ x ∈ τ₂ := fun x hx => by
      rw [← hu] at hx; simpa using hx
    have hxv : ∀ x ∈ τ, x ≠ v := fun x hx h => hvτ (h ▸ hx)
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · by_cases h : G.Adj v x
      · exact Or.inl ⟨hτW hx, h⟩
      · exact Or.inr ⟨⟨hxv x hx, hτW hx⟩, h⟩
    · have hvx := hsp.adj_iff (by simpa using hmem' v (mem_insert_self _ _))
        (by simpa using hmem' x (mem_insert_of_mem hx)) (hxv x hx).symm
      have hvy := hsp.adj_iff (by simpa using hmem' v (mem_insert_self _ _))
        (by simpa using hmem' y (mem_insert_of_mem hy)) (hxv y hy).symm
      have hxy' := hsp.adj_iff (by simpa using hmem' x (mem_insert_of_mem hx))
        (by simpa using hmem' y (mem_insert_of_mem hy)) hxy
      simp only [hτW hx, hτW hy, true_and]
      rw [hxy', hvx, hvy]
      by_cases a : v ∈ τ₁ <;> by_cases b : x ∈ τ₁ <;> by_cases c : y ∈ τ₁ <;> simp [a, b, c]
  · rintro ⟨h1, h2⟩
    have hside : ∀ x ∈ τ, (x ∈ W ∧ G.Adj v x ↔ G.Adj v x) := fun x hx => by
      rcases h1 x hx with h | h
      · exact ⟨fun h' => h'.2, fun h' => ⟨h.1, h'⟩⟩
      · exact ⟨fun h' => h'.2, fun h' => absurd h' h.2⟩
    have hτW : τ ⊆ W := fun x hx => by
      rcases h1 x hx with h | h
      · exact h.1
      · exact h.1.2
    have hvτ : v ∉ τ := fun hx => by
      rcases h1 v hx with h | h
      · exact G.irrefl h.2
      · exact h.1.1 rfl
    have hadj : ∀ x ∈ τ, ∀ y ∈ τ, x ≠ y → (G.Adj x y ↔ (G.Adj v x ↔ G.Adj v y)) :=
      fun x hx y hy hxy => by rw [h2 x hx y hy hxy, hside x hx, hside y hy]
    refine ⟨hvτ, ?_, hv, hτW⟩
    have hsplit : IsSplitFace G (insert v (τ.filter (G.Adj v)))
        (τ.filter fun x => ¬ G.Adj v x) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [coe_insert, SimpleGraph.isClique_insert]
        refine ⟨fun x hx y hy hxy => ?_, fun b hb _ => (mem_filter.1 hb).2⟩
        have hx' := mem_filter.1 hx
        have hy' := mem_filter.1 hy
        exact (hadj x hx'.1 y hy'.1 hxy).2 (iff_of_true hx'.2 hy'.2)
      · intro x hx y hy hxy
        have hx' := mem_filter.1 hx
        have hy' := mem_filter.1 hy
        exact (hadj x hx'.1 y hy'.1 hxy).2 (iff_of_false hx'.2 hy'.2)
      · refine disjoint_left.2 fun x hx hx' => ?_
        rcases mem_insert.1 hx with rfl | hx
        · exact hvτ (mem_filter.1 hx').1
        · exact (mem_filter.1 hx').2 (mem_filter.1 hx).2
      · intro a ha b hb hab
        have hb' := mem_filter.1 hb
        rcases mem_insert.1 ha with rfl | ha
        · exact hb'.2 hab
        · have ha' := mem_filter.1 ha
          have hne : a ≠ b := fun h => hb'.2 (h ▸ ha'.2)
          exact hb'.2 (((hadj a ha'.1 b hb'.1 hne).1 hab).1 ha'.2)
    convert mem_zFaces_of_isSplitFace hsplit using 1
    ext x
    simp only [mem_insert, mem_union, mem_filter]
    by_cases h : G.Adj v x <;> simp [h]

/-- `H̃_k(Z(G)) = 0` for `k ≥ ω + d + 1` under the hypotheses of `hZero_zt_of_hereditary`. -/
theorem hZero_zFaces_of_hereditary {G : SimpleGraph V} {ω d : ℕ}
    (hX : ∀ W : Finset V, ∀ q, d + 1 ≤ q → HZero R (cliqueFaces G W) q)
    (hω : ∀ σ : Finset V, G.IsClique (σ : Set V) → #σ ≤ ω) {k : ℕ} (hk : ω + d + 1 ≤ k) :
    HZero R (zFaces G) k := by
  have key : ∀ W : Finset V, HZero R (zFacesIn G W) k := by
    intro W
    induction hn : #W using Nat.strong_induction_on generalizing W with
    | _ n ihn =>
    rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact acyc_of_card_lt R fun s hs => by rw [subset_empty.1 hs.2]; simp
    refine acyc_of_link R (zFacesIn_down G W) v ?_ ?_
    · have : {s | s ∈ zFacesIn G W ∧ v ∉ s} = zFacesIn G (W.erase v) := by
        ext s
        simp only [zFacesIn, Set.mem_ofPred_eq, subset_erase]
        tauto
      rw [this]
      exact ihn _ (by rw [← hn]; exact card_erase_lt_of_mem hv) _ rfl
    · rw [link_zFacesIn G hv]
      have hω1 : 1 ≤ ω := by have := hω {v} (by simp); simpa using this
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      refine hZero_sepFaces R G hX (ω - 1) _ _ ?_ ?_ k' (by omega)
      · exact disjoint_left.2 fun x hx hx' => (mem_filter.1 hx').2 (mem_filter.1 hx).2
      · intro σ hσ hσc
        have hvσ : v ∉ σ := fun h => G.irrefl (mem_filter.1 (hσ h)).2
        have := hω (insert v σ) (by
          rw [coe_insert, SimpleGraph.isClique_insert]
          exact ⟨hσc, fun b hb _ => (mem_filter.1 (hσ hb)).2⟩)
        rw [card_insert_of_notMem hvσ] at this
        omega
  have : zFacesIn G univ = zFaces G := by
    ext s; simp [zFacesIn]
  rw [← this]
  exact key univ

end Z

/-! ### Vanishing in high degrees -/

/-- **Deterministic core of `theorem_26_weak`.** If every induced subcomplex `X[W]` of the clique
complex of `G` has `H̃_q(X[W]; R) = 0` for `q ≥ d + 1` and the cliques of `G` have at most `ω`
vertices, then `H̃_k(Z̃(G); R) = H̃_k(Z(G); R) = 0` for all `k ≥ ω + d + 1`. -/
theorem hZero_of_hereditary {V : Type} [Fintype V] [LinearOrder V] {R : Type} [CommRing R]
    {G : SimpleGraph V} {ω d : ℕ}
    (hX : ∀ W : Finset V, ∀ q, d + 1 ≤ q → HZero R (cliqueFaces G W) q)
    (hω : ∀ σ : Finset V, G.IsClique (σ : Set V) → #σ ≤ ω) {k : ℕ} (hk : ω + d + 1 ≤ k) :
    HZero R (ztFaces G) k ∧ HZero R (zFaces G) k := by
  refine ⟨?_, hZero_zFaces_of_hereditary hX hω hk⟩
  rw [← zt_eq_ztFaces]
  exact hZero_zt_of_hereditary hX hω hk

/-- **Vanishing above `3d + 2`.** For `d ≥ 0` and `α > 1/(d + 1)`, with high probability
`H̃_k(Z̃(G); ℤ) = 0` and `H̃_k(Z(G); ℤ) = 0` for all `k ≥ 3d + 3`, `G ∼ G(n, n^{-α})`. Compare
Theorem 26 of arXiv:2210.11316, which states this for `k ≥ 2d + 2`. -/
theorem theorem_26_weak {d : ℕ} {α : ℝ} (hα1 : 1 < α * (d + 1)) :
    WHP (pw α) fun _ G => ∀ k, 3 * d + 3 ≤ k →
      HZero ℤ (ztFaces G) k ∧ HZero ℤ (zFaces G) k := by
  have h2 : 2 < α * ((2 * d + 2 : ℕ) : ℝ) := by push_cast; linarith
  exact ((whp_hZero_induced hα1).and (whp_isClique_card_le h2)).mono fun _ _ h k hk =>
    hZero_of_hereditary h.1 h.2 (by omega)

/-- **Theorem 26 for large `α`.** For `d ≥ 1` and `α > max(1/d, 2/(d + 2))`, with high
probability `H̃_k(Z̃(G); ℤ) = 0` and `H̃_k(Z(G); ℤ) = 0` for all `k ≥ 2d + 2`,
`G ∼ G(n, n^{-α})`: the conclusion of Theorem 26 of arXiv:2210.11316 in this range of `α`. -/
theorem theorem_26_large {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα1 : 1 < α * d)
    (hα2 : 2 < α * (d + 2)) :
    WHP (pw α) fun _ G => ∀ k, 2 * d + 2 ≤ k →
      HZero ℤ (ztFaces G) k ∧ HZero ℤ (zFaces G) k := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h1 : 1 < α * ((e : ℝ) + 1) := by push_cast at hα1; exact hα1
  have h2 : 2 < α * ((e + 3 : ℕ) : ℝ) := by push_cast at hα2 ⊢; linarith
  exact ((whp_hZero_induced h1).and (whp_isClique_card_le h2)).mono fun _ _ h k hk =>
    hZero_of_hereditary h.1 h.2 (by omega)

end RandomInvolution
