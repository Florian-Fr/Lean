module

public import TopComb.CohenMacaulay.Homology
public import TopComb.ConnectedMaps.Criterion
public import TopComb.Index.Conn
public import TopComb.SimplicialTopology.LowDegreeHomology
public import TopComb.StarClusters.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension

/-!
# Connectivity of independence complexes by star clusters

If every independent set of a graph with at most `r` vertices can be extended to some vertex of a
fixed independent set `σ`, then the star cluster of `σ` contains the `(r - 1)`-skeleton of the
independence complex. Since the star cluster is contractible, the independence complex is
`(r - 1)`-connected (`TopComb.isConnBelow_indepComplex_of_forall_insert_mem`). Applications, all by
J. A. Barmak:

* `TopComb.connGE_indepComplex_of_clawFree`: the independence complex of a claw-free graph, of
  dimension `d`, is `⌊(d - 2) / 2⌋`-connected;
* `TopComb.connGE_graphMatchingComplex`: the same for the matching complex of a graph, since
  line graphs are claw-free (`TopComb.not_isIndContained_lineGraph`);
* `TopComb.connGE_stirlingGraph`: the Stirling complex `Stir_n` is `⌊(n - 4) / 2⌋`-connected;
* `TopComb.connGE_indepComplex_of_edist`, `TopComb.connGE_indepComplex_of_diam`: bounds by the
  number of vertices with pairwise distance at least `3` and by the diameter;
* `TopComb.connGE_indepComplex_of_degree_le`: a bound by the maximum degree and the dimension;
* `TopComb.exists_support_homology_of_clawFree`: the reduced homology of the independence complex of
  a claw-free graph is concentrated in degrees between `⌊n / 2⌋` and `n` for some `n`.

## References

* J. A. Barmak, *Star clusters in independence complexes of graphs*, arXiv:1007.0418, Sections 5
  and 7.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex TopologicalSpace TopComb.Nerve
  TopComb.SimplicialTopology
open scoped SimpleGraph

namespace TopComb

/-! ### Contractible subcomplexes that contain a skeleton -/

/-- If a contractible subcomplex contains all faces with at most `r` vertices, then the complex is
`(r - 1)`-connected. -/
theorem isConnBelow_of_contractible_subcomplex {ι : Type*} (K : AbstractSimplicialComplex ι)
    (P : PreAbstractSimplicialComplex ι) (hP : P ≤ K.toPreAbstractSimplicialComplex)
    [ContractibleSpace (Poly P)] {r : ℕ} (h : ∀ τ ∈ K, #τ ≤ r → τ ∈ P) :
    IsConnBelow r (Poly K.toPreAbstractSimplicialComplex) := by
  have : ContractibleSpace (poly K P) :=
    (Nerve.polyHomeomorph P hP).toHomotopyEquiv.contractibleSpace_iff.mp inferInstance
  refine (IsConnBelow.homeomorph_iff (Nerve.polyHomeomorph K.toPreAbstractSimplicialComplex
    le_rfl) r).mpr ((isConnBelow_poly_self_iff K).mpr ?_)
  rcases r with _ | r
  · exact (isConnBelow_zero _).mpr ((inferInstance : Nonempty (poly K P)).map Subtype.val)
  · -- the inclusion is surjective on the homotopy groups up to degree `r`
    have hf := ConnectedMaps.isNConnected_poly_of_card (K := K) P (n := r) h
    refine ⟨(inferInstance : Nonempty (poly K P)).map Subtype.val, fun y k hk => ?_⟩
    obtain ⟨x, ⟨γ⟩⟩ := hf.exists_joined y
    have hs : Subsingleton (HomotopyGroup (Fin k) K.Realization x.1) :=
      have := (IsConnBelow.of_contractibleSpace (X := poly K P) (k + 1)).2 x k (by omega)
      (hf.surjective k (by omega) x).subsingleton
    exact (TauCeti.homotopyGroupEquivOfPath γ).symm.subsingleton

section Graph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The independence complex of a graph as a complex in which every vertex is a face. -/
private def indepAbstract (G : SimpleGraph V) : AbstractSimplicialComplex V where
  toPreAbstractSimplicialComplex := indepComplex G.Adj
  singleton_mem _ := singleton_mem_indepComplex.mpr G.irrefl

/-- **Proposition 5.13 of arXiv:1007.0418** (J. A. Barmak). If `σ` is an independent set such that
every independent set with at most `r` vertices can be extended to some vertex of `σ`, then the
independence complex is `(r - 1)`-connected. -/
theorem isConnBelow_indepComplex_of_forall_insert_mem {σ : Finset V}
    (hσ : σ ∈ indepComplex G.Adj) {r : ℕ}
    (h : ∀ τ ∈ indepComplex G.Adj, #τ ≤ r → ∃ v ∈ σ, insert v τ ∈ indepComplex G.Adj) :
    IsConnBelow r (Poly (indepComplex G.Adj)) :=
  have : ContractibleSpace
      (Poly (starCluster (indepAbstract G).toPreAbstractSimplicialComplex σ)) :=
    contractibleSpace_starCluster (isFlag_indepComplex G.Adj) hσ
  isConnBelow_of_contractible_subcomplex (indepAbstract G) _ (starCluster_le σ)
    fun τ hτ hc => mem_starCluster_iff.mpr ⟨hτ.1, h τ hτ hc⟩

/-- If every vertex is adjacent to at most `m` vertices of an independent set with more than `mr`
vertices, then the independence complex is `(r - 1)`-connected. -/
theorem isConnBelow_indepComplex_of_card_adj_le [DecidableRel G.Adj] {σ : Finset V}
    (hσ : σ ∈ indepComplex G.Adj) {m r : ℕ} (hm : ∀ t, #{v ∈ σ | G.Adj t v} ≤ m)
    (hr : m * r < #σ) : IsConnBelow r (Poly (indepComplex G.Adj)) := by
  refine isConnBelow_indepComplex_of_forall_insert_mem hσ fun τ hτ hc => ?_
  have hlt : #(τ.biUnion fun t => {v ∈ σ | G.Adj t v}) < #σ :=
    (card_biUnion_le_card_mul _ _ m fun t _ => hm t).trans_lt
      (((Nat.mul_le_mul_right m hc).trans (Nat.mul_comm r m).le).trans_lt hr)
  obtain ⟨v, hv, hv'⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨v, hv, (insert_mem_indepComplex_iff hτ.1).mpr ⟨hτ, fun w hw hvw => hv' ?_⟩⟩
  exact mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨hv, hvw.symm⟩⟩

/-! ### Claw-free graphs -/

omit [DecidableEq V] in
/-- In a claw-free graph, two of any three different neighbors of a vertex are adjacent. -/
theorem adj_of_clawFree (hG : ¬ completeBipartiteGraph (Fin 1) (Fin 3) ⊴ G) {t a b c : V}
    (ha : G.Adj t a) (hb : G.Adj t b) (hc : G.Adj t c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
  by_contra! h
  obtain ⟨h₁, h₂, h₃⟩ := h
  let f : Fin 3 → V := ![a, b, c]
  have hf : ∀ i, G.Adj t (f i) := fun i => by fin_cases i <;> assumption
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hind : ∀ i j, ¬ G.Adj (f i) (f j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all [f, G.adj_comm]
  refine hG ⟨⟨⟨Sum.elim (fun _ => t) f, ?_⟩, ?_⟩⟩
  · rintro (i | i) (j | j) hij
    · exact congrArg _ (Subsingleton.elim i j)
    · exact ((hf j).ne hij).elim
    · exact ((hf i).ne hij.symm).elim
    · exact congrArg _ (hinj hij)
  · rintro (i | i) (j | j)
    · change G.Adj t t ↔ _
      simp
    · change G.Adj t (f j) ↔ _
      simpa using hf j
    · change G.Adj (f i) t ↔ _
      simpa using (hf i).symm
    · change G.Adj (f i) (f j) ↔ _
      simpa using hind i j

/-- **Theorem 5.5 of arXiv:1007.0418** (J. A. Barmak). Let `G` be a claw-free graph whose
independence complex has dimension `d`. Then this complex is `⌊(d - 2) / 2⌋`-connected. -/
theorem connGE_indepComplex_of_clawFree (hG : ¬ completeBipartiteGraph (Fin 1) (Fin 3) ⊴ G)
    {d : ℕ} (hd : (indepComplex G.Adj).dimension = (d : WithBot ℕ∞)) :
    ConnGE (Poly (indepComplex G.Adj)) (((d : ℤ) - 2) / 2) := by
  classical
  obtain ⟨σ, hσ, hc⟩ := exists_face_card_eq_of_dimension_eq hd
  have h := isConnBelow_indepComplex_of_card_adj_le hσ (m := 2) (r := d / 2) (fun t => ?_)
    (by omega)
  · intro m hm
    exact h.mono (by omega)
  · by_contra! hcard
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp hcard
    rw [mem_filter] at ha hb hc
    rcases adj_of_clawFree hG ha.2 hb.2 hc.2 hab hac hbc with h | h | h
    · exact hσ.2 a ha.1 b hb.1 h
    · exact hσ.2 a ha.1 c hc.1 h
    · exact hσ.2 b hb.1 c hc.1 h

/-- The reduced homology in degree `i` vanishes for an `i`-connected complex and for a complex of
dimension less than `i`. -/
theorem subsingleton_simplicialRedHom_of_connGE {W : Type} {K : PreAbstractSimplicialComplex W}
    (R : Type*) [CommRing R] {d : ℕ} {k : ℤ} (hd : K.dimension = (d : WithBot ℕ∞))
    (hk : ConnGE (Poly K) k) {i : ℕ} (hi : (i : ℤ) ≤ k ∨ d < i) :
    Subsingleton (simplicialRedHom R K i) := by
  let _ : LinearOrder W := Classical.choice (exists_linearOrder W)
  rcases hi with hi | hi
  · refine subsingleton_redHom_iff.mpr ?_
    exact isAcyclicBelow_of_isConnBelow (hk (i + 1) (by omega)) _ _ (by omega)
  · refine subsingleton_redHom_of_card_le R fun s hs => ?_
    rcases hs with rfl | hs
    · simp
    · have h := le_dimension hs
      rw [hd] at h
      have h' : #s - 1 ≤ d := by exact_mod_cast h
      omega

/-- **Corollary 5.6 of arXiv:1007.0418** (J. A. Barmak). For a claw-free graph with a finite
nonempty independence complex there is a number `n` such that the reduced homology of the
independence complex vanishes outside the degrees `⌊n / 2⌋, …, n`. -/
theorem exists_support_homology_of_clawFree {W : Type} [Finite W] [Nonempty W]
    {G : SimpleGraph W} (hG : ¬ completeBipartiteGraph (Fin 1) (Fin 3) ⊴ G)
    (R : Type*) [CommRing R] : ∃ n : ℕ, (indepComplex G.Adj).dimension = (n : WithBot ℕ∞) ∧
      ∀ i : ℕ, Nontrivial (simplicialRedHom R (indepComplex G.Adj) i) → n / 2 ≤ i ∧ i ≤ n := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (indepComplex G.Adj).dimension = (d : WithBot ℕ∞) := by
    have hne : (indepComplex G.Adj).dimension ≠ ⊥ := fun h => by
      obtain ⟨w⟩ := ‹Nonempty W›
      have : ({w} : Finset W) ∈ indepComplex G.Adj := singleton_mem_indepComplex.mpr G.irrefl
      rw [dimension_eq_bot_iff.mp h] at this
      exact this
    obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hne
    have hlt : (indepComplex G.Adj).dimension < ⊤ :=
      dimension_lt_top_iff.mpr ⟨Fintype.card W, fun σ _ => card_le_univ σ⟩
    have he' : e ≠ ⊤ := fun h => by
      rw [← he, h] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp he'
    exact ⟨d, he.symm⟩
  refine ⟨d, hd, fun i hi => ?_⟩
  by_contra hcon
  have := subsingleton_simplicialRedHom_of_connGE R hd (connGE_indepComplex_of_clawFree hG hd)
    (i := i) (by omega)
  exact not_subsingleton _ this

/-! ### Matching complexes -/

/-- **Remark 5.8 of arXiv:1007.0418** (J. A. Barmak): line graphs are claw-free. -/
theorem not_isIndContained_lineGraph {W : Type*} (H : SimpleGraph W) :
    ¬ completeBipartiteGraph (Fin 1) (Fin 3) ⊴ H.lineGraph := by
  rintro ⟨f⟩
  have hadj : ∀ i, H.lineGraph.Adj (f (.inl 0)) (f (.inr i)) := fun i =>
    f.map_adj_iff.mpr (by simp)
  have hnot : ∀ i j, i ≠ j → ∀ v, v ∈ (f (.inr i)).1 → v ∉ (f (.inr j)).1 := by
    intro i j hij v hi hj
    have : H.lineGraph.Adj (f (.inr i)) (f (.inr j)) := SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨fun h => hij (Sum.inr_injective (f.injective h)), v, hi, hj⟩
    simpa using f.map_adj_iff.mp this
  choose g hg using fun i => (SimpleGraph.lineGraph_adj_iff_exists.mp (hadj i)).2
  induction h : (f (.inl 0)).1 with
  | h a b =>
    have hab : ∀ i, g i = a ∨ g i = b := fun i => Sym2.mem_iff.mp (h ▸ (hg i).1)
    have hne : ∀ i j, i ≠ j → g i ≠ g j := fun i j hij hgg =>
      hnot i j hij (g i) (hg i).2 (hgg ▸ (hg j).2)
    have h₁ := hne 0 1 (by decide)
    have h₂ := hne 0 2 (by decide)
    have h₃ := hne 1 2 (by decide)
    rcases hab 0 with h0 | h0 <;> rcases hab 1 with h1 | h1 <;> rcases hab 2 with h2 | h2 <;>
      simp_all

/-- The matching complex of a graph `H`: its faces are the nonempty finite sets of pairwise disjoint
edges. It is the independence complex of the line graph. -/
def graphMatchingComplex {W : Type*} (H : SimpleGraph W) : PreAbstractSimplicialComplex H.edgeSet :=
  indepComplex H.lineGraph.Adj

theorem mem_graphMatchingComplex_iff {W : Type*} {H : SimpleGraph W} {σ : Finset H.edgeSet} :
    σ ∈ graphMatchingComplex H ↔ σ.Nonempty ∧
      ∀ e ∈ σ, ∀ f ∈ σ, e ≠ f → ∀ v, v ∈ (e : Sym2 W) → v ∉ (f : Sym2 W) := by
  refine and_congr_right fun _ => forall₂_congr fun e _ => forall₂_congr fun f _ => ?_
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  push Not
  rfl

/-- **Corollary 5.10 of arXiv:1007.0418** (J. A. Barmak). A matching complex of dimension `d` is
`⌊(d - 2) / 2⌋`-connected. -/
theorem connGE_graphMatchingComplex {W : Type*} (H : SimpleGraph W) {d : ℕ}
    (hd : (graphMatchingComplex H).dimension = (d : WithBot ℕ∞)) :
    ConnGE (Poly (graphMatchingComplex H)) (((d : ℤ) - 2) / 2) := by
  classical
  exact connGE_indepComplex_of_clawFree (not_isIndContained_lineGraph H) hd

/-- **Corollary 5.10 of arXiv:1007.0418** (J. A. Barmak), second part. For a finite graph with at
least one edge there is a number `n` such that the reduced homology of the matching complex vanishes
outside the degrees `⌊n / 2⌋, …, n`. -/
theorem exists_support_homology_graphMatchingComplex {W : Type} [Finite W] (H : SimpleGraph W)
    [Nonempty H.edgeSet] (R : Type*) [CommRing R] :
    ∃ n : ℕ, (graphMatchingComplex H).dimension = (n : WithBot ℕ∞) ∧ ∀ i : ℕ,
      Nontrivial (simplicialRedHom R (graphMatchingComplex H) i) → n / 2 ≤ i ∧ i ≤ n :=
  exists_support_homology_of_clawFree (not_isIndContained_lineGraph H) R

/-! ### Distances and degrees -/

/-- **Corollary 5.14 of arXiv:1007.0418** (J. A. Barmak). If any two different elements of `S` have
distance at least `3`, then the independence complex is `(|S| - 2)`-connected. -/
theorem connGE_indepComplex_of_edist {S : Finset V}
    (hS : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → 3 ≤ G.edist v w) :
    ConnGE (Poly (indepComplex G.Adj)) ((#S : ℤ) - 2) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact connGE_of_le_neg_two (by simp)
  have hind : S ∈ indepComplex G.Adj := ⟨hne, fun v hv w hw h => by
    have := hS v hv w hw h.ne
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr h] at this
    exact absurd this (by decide)⟩
  have hpos := hne.card_pos
  have h := isConnBelow_indepComplex_of_card_adj_le hind (m := 1) (r := #S - 1) (fun t => ?_)
    (by omega)
  · intro m hm
    exact h.mono (by omega)
  · refine card_le_one.mpr fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    by_contra hab
    have h₁ := (hS a ha.1 b hb.1 hab).trans (G.edist_triangle (v := t))
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha.2.symm,
      SimpleGraph.edist_eq_one_iff_adj.mpr hb.2] at h₁
    exact absurd h₁ (by decide)

/-- **Corollary 5.15 of arXiv:1007.0418** (J. A. Barmak). The independence complex of a connected
graph of finite diameter `n` is `⌊n / 3 - 1⌋`-connected. -/
theorem connGE_indepComplex_of_diam (hG : G.Connected) {n : ℕ} (hn : G.diam = n) :
    ConnGE (Poly (indepComplex G.Adj)) ((n : ℤ) / 3 - 1) := by
  classical
  have := hG.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  rw [hn] at huv
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  have hdist : ∀ j ≤ n, G.dist u (p.getVert j) = j := fun j hj => by
    have h₁ := G.dist_le (p.take j)
    have h₂ := G.dist_le (p.drop j)
    have h₃ := hG.dist_triangle (u := u) (v := p.getVert j) (w := v)
    rw [SimpleGraph.Walk.take_length] at h₁
    rw [SimpleGraph.Walk.drop_length] at h₂
    omega
  have hinj : Set.InjOn (fun i => p.getVert (3 * i)) (range (n / 3 + 1) : Set ℕ) := by
    intro i hi j hj hij
    rw [coe_range, Set.mem_Iio] at hi hj
    have h₁ := hdist (3 * i) (by omega)
    have h₂ := hdist (3 * j) (by omega)
    simp only at hij
    rw [hij] at h₁
    omega
  have h := connGE_indepComplex_of_edist (G := G)
    (S := (range (n / 3 + 1)).image fun i => p.getVert (3 * i)) ?_
  · rw [card_image_of_injOn hinj, card_range] at h
    exact h.mono (by push_cast; omega)
  · intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    rw [mem_range] at hi hj
    have hij : i ≠ j := fun h => hab (by rw [h])
    rw [← (hG.preconnected _ _).coe_dist_eq_edist]
    have h₁ := hdist (3 * i) (by omega)
    have h₂ := hdist (3 * j) (by omega)
    have h₃ := hG.dist_triangle (u := u) (v := p.getVert (3 * i)) (w := p.getVert (3 * j))
    have h₄ := hG.dist_triangle (u := u) (v := p.getVert (3 * j)) (w := p.getVert (3 * i))
    rw [G.dist_comm (u := p.getVert (3 * j))] at h₄
    exact_mod_cast (by omega : 3 ≤ G.dist (p.getVert (3 * i)) (p.getVert (3 * j)))

/-- **Proposition 7.6 of arXiv:1007.0418** (J. A. Barmak). Let `G` be a graph in which every vertex
has at most `m` neighbors and whose independence complex has dimension `d`. Then this complex is
`⌊d / m - 1⌋`-connected. For `m = 0` the quotient is read as `0`. -/
theorem connGE_indepComplex_of_degree_le [G.LocallyFinite] {m : ℕ}
    (hG : ∀ v, G.degree v ≤ m) {d : ℕ}
    (hd : (indepComplex G.Adj).dimension = (d : WithBot ℕ∞)) :
    ConnGE (Poly (indepComplex G.Adj)) ((d : ℤ) / m - 1) := by
  classical
  obtain ⟨σ, hσ, hc⟩ := exists_face_card_eq_of_dimension_eq hd
  have h := isConnBelow_indepComplex_of_card_adj_le hσ (m := m) (r := d / m) (fun t => ?_)
    (by have := Nat.mul_div_le d m; omega)
  · intro j hj
    have : ((d / m : ℕ) : ℤ) = (d : ℤ) / m := by simp
    exact h.mono (by omega)
  · refine (card_le_card fun v hv => ?_).trans (hG t)
    exact (G.mem_neighborFinset t v).mpr (mem_filter.mp hv).2

/-! ### The Stirling complex -/

/-- The graph of the Stirling complex: the vertices are the pairs `(i, j)` with `i < j`, and
different pairs are adjacent if they agree in the first or in the second coordinate. -/
def stirlingGraph (n : ℕ) : SimpleGraph {p : Fin n × Fin n // p.1 < p.2} where
  Adj p q := p ≠ q ∧ (p.1.1 = q.1.1 ∨ p.1.2 = q.1.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem not_isIndContained_stirlingGraph (n : ℕ) :
    ¬ completeBipartiteGraph (Fin 1) (Fin 3) ⊴ stirlingGraph n := by
  rintro ⟨f⟩
  have hadj : ∀ i, (stirlingGraph n).Adj (f (.inl 0)) (f (.inr i)) := fun i =>
    f.map_adj_iff.mpr (by simp)
  have hnot : ∀ i j, i ≠ j → (f (.inr i)).1.1 ≠ (f (.inr j)).1.1 ∧
      (f (.inr i)).1.2 ≠ (f (.inr j)).1.2 := by
    intro i j hij
    rw [← not_or]
    intro h
    have : (stirlingGraph n).Adj (f (.inr i)) (f (.inr j)) :=
      ⟨fun h => hij (Sum.inr_injective (f.injective h)), h⟩
    simpa using f.map_adj_iff.mp this
  have h₁ := hnot 0 1 (by decide)
  have h₂ := hnot 0 2 (by decide)
  have h₃ := hnot 1 2 (by decide)
  rcases (hadj 0).2 with h0 | h0 <;> rcases (hadj 1).2 with h1 | h1 <;>
    rcases (hadj 2).2 with h2 | h2 <;> simp_all

/-- The Stirling complex `Stir_n` has dimension `n - 2`. -/
theorem dimension_stirlingGraph {n : ℕ} (hn : 2 ≤ n) :
    (indepComplex (stirlingGraph n).Adj).dimension = ((n - 2 : ℕ) : WithBot ℕ∞) := by
  classical
  apply le_antisymm
  · refine dimension_le_iff.mpr fun σ hσ => ?_
    have hinj : Set.InjOn (fun p : {p : Fin n × Fin n // p.1 < p.2} => (p.1.1 : ℕ)) σ :=
      fun p hp q hq hpq => by
        by_contra h
        exact hσ.2 p hp q hq ⟨h, Or.inl (Fin.ext hpq)⟩
    have hc : #σ ≤ #(range (n - 1)) := card_le_card_of_injOn _ (fun p _ => by
      have h₁ : (p.1.1 : ℕ) < p.1.2 := p.2
      have h₂ := p.1.2.2
      simp only [coe_range, Set.mem_Iio]
      omega) hinj
    rw [card_range] at hc
    exact_mod_cast (by omega : #σ - 1 ≤ n - 2)
  · let g : Fin (n - 1) → {p : Fin n × Fin n // p.1 < p.2} := fun i =>
      ⟨(⟨i, by omega⟩, ⟨i + 1, by omega⟩), by simp [Fin.lt_def]⟩
    have hg : Function.Injective g := fun i j h => by
      have := congrArg (fun p => (p.1.1 : ℕ)) h
      exact Fin.ext this
    have hmem : univ.image g ∈ indepComplex (stirlingGraph n).Adj := by
      refine ⟨⟨g ⟨0, by omega⟩, mem_image_of_mem _ (mem_univ _)⟩, fun p hp q hq h => ?_⟩
      obtain ⟨i, -, rfl⟩ := mem_image.mp hp
      obtain ⟨j, -, rfl⟩ := mem_image.mp hq
      refine h.1 ?_
      rcases h.2 with h | h <;> simp only [g, Fin.mk.injEq] at h <;>
        exact congrArg g (Fin.ext (by omega))
    have h := le_dimension hmem
    rwa [card_image_of_injective _ hg, card_univ, Fintype.card_fin,
      show n - 1 - 1 = n - 2 by omega] at h

/-- **Corollary 5.11 of arXiv:1007.0418** (J. A. Barmak). For `n ≥ 2` the Stirling complex `Stir_n`
is `⌊(n - 4) / 2⌋`-connected. -/
theorem connGE_stirlingGraph {n : ℕ} (hn : 2 ≤ n) :
    ConnGE (Poly (indepComplex (stirlingGraph n).Adj)) (((n : ℤ) - 4) / 2) :=
  (connGE_indepComplex_of_clawFree (not_isIndContained_stirlingGraph n)
    (dimension_stirlingGraph hn)).mono (by omega)

end Graph

end TopComb
