module

public import TopComb.Connectivity.CliqueConn
public import TopComb.Index.TopologicalHall
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Independent transversals and list colorings

P. E. Haxell, *A note on vertex list colouring*, Combin. Probab. Comput. 10 (2001), 345–347,
[doi:10.1017/S0963548301004758](https://doi.org/10.1017/S0963548301004758).

Let the vertices of a finite graph `G` be divided into classes. An independent transversal is a
choice of one vertex in every class such that the chosen vertices are pairwise non-adjacent. A set
`S` of vertices totally dominates a set `W` if every vertex of `W` has a neighbour in `S`.

* `TopComb.exists_rainbow_clique`: the topological Hall theorem for clique complexes. If the clique
  complex on the vertices with colors in `I` is `(|I| - 2)`-connected for every nonempty set `I` of
  colors, then there is a clique with one vertex of every color.
* `TopComb.isConnBelow_cliqueCx_of_cost`: a bound for the connectivity of a clique complex by the
  cost of the sets that dominate it in the complement graph.
* `TopComb.isConnBelow_cliqueCx_of_not_totallyDominated`: if no set of at most `m` vertices of `W`
  totally dominates `W` in the complement graph, the clique complex on `W` is
  `(⌊m / 2⌋ - 1)`-connected.
* `TopComb.exists_independentTransversal_of_not_dominated`: there is an independent transversal if
  for every nonempty set `I` of classes no set of at most `2 (|I| - 1)` vertices of these classes
  dominates them by edges between different classes.
* `TopComb.exists_independentTransversal_of_degree_le`: there is an independent transversal if the
  degrees are at most `k ≥ 1` and every class has at least `2k` vertices.
* `TopComb.exists_listColoring_of_colorDegree_le`: a graph has a proper coloring from lists of size
  at least `2k`, `k ≥ 1`, if every color of the list of a vertex is in the lists of at most `k` of
  its neighbours.

The connectivity bounds use the cover of the clique complex by the closed stars of its
vertices. A nonempty intersection of stars that is not a cone belongs to a set `J` of vertices that
dominates itself, and is the clique complex on the vertices that `J` does not dominate.
-/

@[expose] public section

noncomputable section

open Finset TopologicalSpace

namespace TopComb

open CliqueConn NerveConn

variable {V ι : Type}

/-- **The topological Hall theorem for clique complexes.** Let the vertices of a graph `Γ` on a
finite set be colored. If for every nonempty set `I` of colors the clique complex on the vertices
with colors in `I` is `(|I| - 2)`-connected, then `Γ` has a clique with one vertex of every
color. -/
theorem exists_rainbow_clique [Finite V] [Finite ι] (Γ : SimpleGraph V) (c : V → ι)
    (h : ∀ I : Finset ι, I.Nonempty →
      IsConnBelow (I.card - 1) (Nerve.Poly (cliqueCx Γ (c ⁻¹' (I : Set ι))))) :
    ∃ t : ι → V, (∀ i, c (t i) = i) ∧ Pairwise fun i j => Γ.Adj (t i) (t j) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype ι := Fintype.ofFinite ι
  cases isEmpty_or_nonempty ι with
  | inl hempty => exact ⟨isEmptyElim, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  | inr hne =>
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
    let e : ι ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
    let K : AbstractSimplicialComplex V :=
      PreAbstractSimplicialComplex.toAbstractSimplicialComplex V (cliqueCx Γ Set.univ)
        (fun v => ⟨singleton_nonempty v, Set.subset_univ _, by simp⟩)
    let f : V → Fin (m + 1) := fun v => e (c v)
    have hall : TopologicalHall.HallCondition K f := by
      intro I hI
      have hsub : Nerve.fullSub K.toPreAbstractSimplicialComplex (f ⁻¹' (I : Set (Fin (m + 1)))) =
          cliqueCx Γ (c ⁻¹' ((I.image e.symm : Finset ι) : Set ι)) := by
        refine SetLike.ext fun σ => ?_
        rw [Nerve.mem_fullSub, mem_cliqueCx]
        change ((σ.Nonempty ∧ (σ : Set V) ⊆ Set.univ ∧ Γ.IsClique (σ : Set V)) ∧ _) ↔ _
        have : f ⁻¹' (I : Set (Fin (m + 1))) = c ⁻¹' ((I.image e.symm : Finset ι) : Set ι) := by
          ext v
          simp only [f, Set.mem_preimage, mem_coe, mem_image]
          exact ⟨fun hv => ⟨_, hv, e.symm_apply_apply _⟩, by
            rintro ⟨j, hj, hv⟩; rwa [← hv, e.apply_symm_apply]⟩
        rw [this]
        tauto
      rw [hsub]
      have := h (I.image e.symm) (hI.image _)
      rwa [card_image_of_injective _ e.symm.injective] at this
    obtain ⟨σ, hσ, himage⟩ := TopologicalHall.exists_image_eq_univ K f hall
    have hrep : ∀ i, ∃ v ∈ σ, c v = i := by
      intro i
      obtain ⟨v, hv, hvi⟩ := mem_image.mp (show e i ∈ σ.image f by rw [himage]; exact mem_univ _)
      exact ⟨v, hv, e.injective hvi⟩
    choose t ht hc using hrep
    exact ⟨t, hc, fun i j hij => hσ.2.2 (ht i) (ht j) fun he => hij (by rw [← hc i, ← hc j, he])⟩

/-- **Domination of bounded cost and connectivity.** Let `φ` be a subadditive cost on finite sets of
vertices, such that a set `J` of at least two vertices costs at most `K (|J| - 1)` if every vertex
of `J` is not adjacent to some other vertex of `J`. Suppose that for every subset `S` of `W` of
cost at most `K c` some vertex of `W` is adjacent to all vertices of `S` other than itself. Then
the clique complex on `W` is `(c - 1)`-connected. -/
theorem isConnBelow_cliqueCx_of_cost [DecidableEq V] {Γ : SimpleGraph V} (φ : Finset V → ℕ)
    (K : ℕ) (hempty : φ ∅ = 0) (hunion : ∀ S J, φ (S ∪ J) ≤ φ S + φ J) (W : Finset V)
    (hself : ∀ J ⊆ W, 2 ≤ J.card → (∀ d ∈ J, ∃ v ∈ J, d ≠ v ∧ ¬ Γ.Adj d v) →
      φ J ≤ K * (J.card - 1))
    (c : ℕ) (h : ∀ S ⊆ W, φ S ≤ K * c → ∃ x ∈ W, ∀ v ∈ S, x = v ∨ Γ.Adj x v) :
    IsConnBelow c (Nerve.Poly (cliqueCx Γ ↑W)) := by
  induction c using Nat.strong_induction_on generalizing W with
  | _ c ih =>
  obtain ⟨x, hx, -⟩ := h ∅ (empty_subset _) (by omega)
  by_cases hc : c = 0
  · rw [hc, isConnBelow_zero]
    exact nonempty_poly_cliqueCx (mem_coe.2 hx)
  rw [← biSup_cliqueCx_cnbhd]
  refine isConnBelow_poly_biSup_of_antiRel (anti := fun _ _ => False) ⟨fun _ _ h => h, fun _ h => h,
    fun _ _ _ h => h.elim⟩ _ (fun _ _ h => h.elim) c W
    (Or.inl ⟨x, hx, fun _ _ h => h⟩) fun J hJW hJ hJc _ => ?_
  rcases biInf_star_cases W J hJ with ⟨d, -, hcone⟩ | ⟨heq, hnd⟩
  · exact isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _) hcone _
  rw [heq]
  have h2 := two_le_card_of_not_cone hJW hJ hnd
  have hdom : ∀ d ∈ J, ∃ v ∈ J, d ≠ v ∧ ¬ Γ.Adj d v := by
    intro d hd
    by_contra! hcon
    exact hnd d hd <| Set.mem_iInter₂.mpr fun v hv =>
      ⟨hJW hd, or_iff_not_imp_left.mpr fun hdv => hcon v hv hdv⟩
  refine ih (c + 1 - J.card) (by omega) (commonNbhd Γ W J)
    (fun J' hJ' => hself J' (hJ'.trans (commonNbhd_subset _ _))) fun S hS hSc => ?_
  obtain ⟨y, hy, hyS⟩ := h (S ∪ J) (union_subset (hS.trans (commonNbhd_subset _ _)) hJW) (by
    have h3 := hunion S J
    have h4 := hself J hJW h2 hdom
    have h5 : K * (c + 1 - J.card) + K * (J.card - 1) = K * c := by
      rw [← Nat.mul_add, show c + 1 - J.card + (J.card - 1) = c by omega]
    omega)
  -- The vertex `y` is not in `J`, since `J` dominates itself in the complement graph.
  have hyJ : y ∉ J := fun hyJ => by
    obtain ⟨v, hv, hne, hadj⟩ := hdom y hyJ
    exact (hyS v (mem_union_right _ hv)).elim hne hadj
  refine ⟨y, mem_commonNbhd.mpr ⟨hy, fun v hv => ?_⟩, fun v hv => hyS v (mem_union_left _ hv)⟩
  exact (hyS v (mem_union_right _ hv)).resolve_left fun hyv => hyJ (hyv ▸ hv)

/-- **Total domination and connectivity.** Suppose that for every set `S` of at most `m` vertices
of `W` some vertex of `W` is adjacent to all vertices of `S` other than itself. In terms of the
complement graph, no `m` vertices of `W` totally dominate `W`. Then the clique complex on `W` is
`(⌊m / 2⌋ - 1)`-connected. -/
theorem isConnBelow_cliqueCx_of_not_totallyDominated {Γ : SimpleGraph V} (m : ℕ) (W : Finset V)
    (h : ∀ S ⊆ W, S.card ≤ m → ∃ x ∈ W, ∀ v ∈ S, x = v ∨ Γ.Adj x v) :
    IsConnBelow (m / 2) (Nerve.Poly (cliqueCx Γ ↑W)) := by
  classical
  exact isConnBelow_cliqueCx_of_cost card 2 card_empty card_union_le W (fun J _ _ _ => by omega) _
    fun S hS hSc => h S hS (by omega)

/-- **Haxell's domination criterion for independent transversals**, Theorem 3 of P. E. Haxell,
*A note on vertex list colouring* (2001). Let the vertices of a finite graph `G` be divided into
classes, and let `c v` be the class of `v`. Suppose that for every nonempty set `I` of classes and
every set `S` of at most `2 (|I| - 1)` vertices of these classes, some vertex of these classes has
no neighbour in `S` outside of its own class. Then one can choose a vertex in every class such that
the chosen vertices are pairwise non-adjacent. -/
theorem exists_independentTransversal_of_not_dominated [Finite V] [Finite ι] (G : SimpleGraph V)
    (c : V → ι)
    (h : ∀ I : Finset ι, I.Nonempty → ∀ S : Finset V, (∀ v ∈ S, c v ∈ I) →
      S.card ≤ 2 * (I.card - 1) → ∃ x, c x ∈ I ∧ ∀ v ∈ S, c v ≠ c x → ¬ G.Adj x v) :
    ∃ t : ι → V, (∀ i, c (t i) = i) ∧ ∀ i j, ¬ G.Adj (t i) (t j) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  -- Two vertices are adjacent in `Γ` unless they are joined by an edge between different classes.
  let Γ : SimpleGraph V :=
    { Adj := fun u v => u ≠ v ∧ ¬ (c u ≠ c v ∧ G.Adj u v)
      symm := ⟨fun u v h => ⟨h.1.symm, fun h' => h.2 ⟨h'.1.symm, h'.2.symm⟩⟩⟩
      loopless := ⟨fun v h => h.1 rfl⟩ }
  obtain ⟨t, ht, hadj⟩ := exists_rainbow_clique Γ c fun I hI => by
    let W : Finset V := univ.filter fun v => c v ∈ I
    have hW : c ⁻¹' (I : Set ι) = (W : Set V) := by ext v; simp [W]
    rw [hW, show I.card - 1 = 2 * (I.card - 1) / 2 by omega]
    refine isConnBelow_cliqueCx_of_not_totallyDominated _ W fun S hS hSc => ?_
    obtain ⟨x, hx, hxS⟩ := h I hI S (fun v hv => (mem_filter.mp (hS hv)).2) hSc
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, fun v hv => ?_⟩
    by_cases hxv : x = v
    · exact Or.inl hxv
    · exact Or.inr ⟨hxv, fun h' => hxS v hv h'.1.symm h'.2⟩
  refine ⟨t, ht, fun i j hG => ?_⟩
  by_cases hij : i = j
  · subst hij; exact G.loopless.irrefl _ hG
  · exact (hadj hij).2 ⟨by rwa [ht, ht], hG⟩

/-- **Haxell's theorem on independent transversals**, Theorem 2 of P. E. Haxell, *A note on vertex
list colouring* (2001). Let `G` be a finite graph whose degrees are at most `k`, where `k ≥ 1`, and
let its vertices be divided into classes with at least `2k` vertices each. Then one can choose a
vertex in every class such that the chosen vertices are pairwise non-adjacent. -/
theorem exists_independentTransversal_of_degree_le [Fintype V] [Finite ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ι) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ k) (hc : ∀ i, 2 * k ≤ #{v | c v = i}) :
    ∃ t : ι → V, (∀ i, c (t i) = i) ∧ ∀ i j, ¬ G.Adj (t i) (t j) := by
  classical
  refine exists_independentTransversal_of_not_dominated G c fun I hI S _ hSc => ?_
  by_contra! hcon
  have hsub : (univ.filter fun v => c v ∈ I) ⊆ S.biUnion fun v => G.neighborFinset v := by
    intro x hx
    obtain ⟨v, hv, -, hadj⟩ := hcon x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨v, hv, (G.mem_neighborFinset v x).mpr hadj.symm⟩
  have h1 : I.card * (2 * k) ≤ #{v | c v ∈ I} := by
    have hmaps : Set.MapsTo c ↑(univ.filter fun v => c v ∈ I) (I : Set ι) := fun v hv =>
      mem_coe.mpr (mem_filter.mp (mem_coe.mp hv)).2
    rw [card_eq_sum_card_fiberwise hmaps]
    refine card_nsmul_le_sum _ _ _ fun i hi => (hc i).trans (card_le_card fun v hv => ?_)
    have hvi : c v = i := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvi ▸ hi⟩, hvi⟩
  have h2 : #(S.biUnion fun v => G.neighborFinset v) ≤ S.card * k :=
    card_biUnion_le_card_mul _ _ _ fun v _ => (G.card_neighborFinset_eq_degree v).trans_le (hdeg v)
  have h3 := (h1.trans (card_le_card hsub)).trans (h2.trans (Nat.mul_le_mul_right k hSc))
  have h4 : 2 * (I.card - 1) * k < I.card * (2 * k) := by
    rw [show I.card * (2 * k) = 2 * I.card * k by ring]
    exact Nat.mul_lt_mul_of_pos_right (by have := hI.card_pos; omega) hk
  omega

/-- **Haxell's theorem on list colorings**, Corollary 4 of P. E. Haxell, *A note on vertex list
colouring* (2001). Let every vertex `v` of a finite graph `G` have a list `L v` of at least `2k`
colors, where `k ≥ 1`. If every color of `L v` is in the lists of at most `k` neighbours of `v`, for
all `v`, then `G` has a proper coloring that assigns to every vertex a color of its list. -/
theorem exists_listColoring_of_colorDegree_le {C : Type} [Fintype V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) {k : ℕ} (hk : 1 ≤ k)
    (hL : ∀ v, 2 * k ≤ #(L v))
    (hdeg : ∀ v, ∀ a ∈ L v, #{w | G.Adj v w ∧ a ∈ L w} ≤ k) :
    ∃ f : G.Coloring C, ∀ v, f v ∈ L v := by
  classical
  -- Vertices are the pairs of a vertex and a color of its list; edges join equal colors.
  let H : SimpleGraph (Σ v, ↥(L v)) :=
    { Adj := fun x y => G.Adj x.1 y.1 ∧ x.2.1 = y.2.1
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl _ h.1⟩ }
  obtain ⟨t, ht, hind⟩ := exists_independentTransversal_of_degree_le H (fun x => x.1) hk
    (fun x => by
      rw [← H.card_neighborFinset_eq_degree]
      refine le_trans ?_ (hdeg x.1 x.2.1 x.2.2)
      refine card_le_card_of_injOn (fun y => y.1) (fun y hy => ?_) fun y hy z hz hyz => ?_
      · have hy' : H.Adj x y := (H.mem_neighborFinset x y).mp hy
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hy'.1, hy'.2 ▸ y.2.2⟩)
      · have hy' : H.Adj x y := (H.mem_neighborFinset x y).mp hy
        have hz' : H.Adj x z := (H.mem_neighborFinset x z).mp hz
        obtain ⟨y1, y2, hy2⟩ := y
        obtain ⟨z1, z2, hz2⟩ := z
        obtain rfl : y1 = z1 := hyz
        obtain rfl : y2 = z2 := hy'.2.symm.trans hz'.2
        rfl)
    (fun v => (hL v).trans (by
      rw [← card_attach]
      refine card_le_card_of_injOn (fun a => (⟨v, a⟩ : Σ v, ↥(L v)))
        (fun a _ => by simp) fun a _ b _ hab => ?_
      simpa using hab))
  have hmem : ∀ v, (t v).2.1 ∈ L v := fun v => by
    have key : ∀ x : Σ v, ↥(L v), x.1 = v → x.2.1 ∈ L v := by
      rintro x rfl; exact x.2.2
    exact key _ (ht v)
  exact ⟨SimpleGraph.Coloring.mk (fun v => (t v).2.1) fun {v w} hvw heq =>
    hind v w ⟨by rwa [ht, ht], heq⟩, hmem⟩

end TopComb
