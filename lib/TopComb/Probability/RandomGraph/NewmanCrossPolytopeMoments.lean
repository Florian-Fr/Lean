module

public import TopComb.Probability.RandomGraph.NewmanFirstMoment
public import TopComb.Probability.RandomGraph.CollapseCommutation
public import TopComb.Probability.RandomGraph.Janson
public import Mathlib.Analysis.SpecialFunctions.Choose
public import TopComb.Probability.RandomGraph.NewmanPoissonApprox

/-! # Cross-polytope copies at the critical scale

The cross-polytope boundary graph has two signed vertices on each of
`d+1` axes and all edges between distinct axes. We verify its edge
count, strict balance of proper overlaps, and the rare-overlap and
maximal-facet properties of its copies in the actual binomial graph.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory SimpleGraph Finset unitInterval
open scoped Classical

namespace TopComb.RandomGraph

/-- Signed axes of the cross-polytope boundary. -/
abbrev CrossVertex (d : ℕ) := Fin (d+1) × Bool

/-- Graph of the boundary of the `(d+1)`-dimensional cross-polytope. -/
def newmanCrossGraph (d : ℕ) : SimpleGraph (CrossVertex d) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- The prescribed supporting vertices of an embedded boundary. -/
def crossSupport {d : ℕ} {V : Type} (f : CrossVertex d ↪ V) : Finset V := univ.map f

/-- The prescribed edges; a copy need not initially be induced. -/
def crossEdges {d : ℕ} {V : Type} (f : CrossVertex d ↪ V) : Finset (Sym2 V) :=
  (newmanCrossGraph d).edgeFinset.map f.sym2Map

/-- The required edges of an embedded copy are present. -/
def CrossCopy {d : ℕ} {V : Type} (G : SimpleGraph V) (f : CrossVertex d ↪ V) : Prop :=
  ∀ e ∈ crossEdges f, e ∈ G.edgeSet

theorem crossSupport_card {d : ℕ} {V : Type} (f : CrossVertex d ↪ V) :
    (crossSupport f).card = 2*(d+1) := by
  simp [crossSupport, Fintype.card_prod, mul_comm]

theorem newmanCrossGraph_adj (d : ℕ) (x y : CrossVertex d) :
    (newmanCrossGraph d).Adj x y ↔ x.1 ≠ y.1 := Iff.rfl

theorem mem_crossEdges_iff {d : ℕ} {V : Type} (f : CrossVertex d ↪ V) (a b : V) :
    s(a,b) ∈ crossEdges f ↔ ∃ x y : CrossVertex d, x.1 ≠ y.1 ∧
      ((f x = a ∧ f y = b) ∨ (f x = b ∧ f y = a)) := by
  constructor
  · rintro h
    obtain ⟨e,he,he'⟩ := mem_map.1 h
    induction e using Sym2.ind with
    | _ x y =>
      refine ⟨x,y,?_,?_⟩
      · exact (newmanCrossGraph_adj d x y).1 (mem_edgeFinset.1 he)
      · exact Sym2.eq_iff.1 he'
  · rintro ⟨x,y,hxy,h⟩
    exact mem_map.2 ⟨s(x,y),mem_edgeFinset.2 ((newmanCrossGraph_adj d x y).2 hxy),
      Sym2.eq_iff.2 h⟩

theorem crossEdges_subset_pairsIn {d : ℕ} {V : Type} (f : CrossVertex d ↪ V) :
    crossEdges f ⊆ pairsIn (crossSupport f) := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨x,y,hxy,h⟩ := (mem_crossEdges_iff f a b).1 he
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact mk_mem_pairsIn.2 ⟨mem_map_of_mem _ (mem_univ _),
        mem_map_of_mem _ (mem_univ _), f.injective.ne (fun h => hxy (congrArg Prod.fst h))⟩
    · exact mk_mem_pairsIn.2 ⟨mem_map_of_mem _ (mem_univ _),
        mem_map_of_mem _ (mem_univ _), f.injective.ne (fun h => hxy (congrArg Prod.fst h).symm)⟩

theorem antipodal_not_mem_crossEdges {d : ℕ} {V : Type} (f : CrossVertex d ↪ V)
    (i : Fin (d+1)) :
    s(f (i,false), f (i,true)) ∉ crossEdges f := by
  intro h
  obtain ⟨x,y,hxy,h⟩ := (mem_crossEdges_iff f (f (i,false)) (f (i,true))).1 h
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact hxy (by rw [f.injective hx, f.injective hy])
  · exact hxy (by rw [f.injective hx, f.injective hy])

private theorem choose_two_aux (j : ℕ) : 2 * j.choose 2 + j = j*j := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd]
  cases j with
  | zero => rfl
  | succ j => simp only [Nat.add_sub_cancel]; ring

/-- Nonedges of the signed-axis graph are exactly the antipodal pairs. -/
def antipodalPairs (d : ℕ) : Finset (Sym2 (CrossVertex d)) :=
  univ.image (fun i : Fin (d+1) => s((i,false),(i,true)))

theorem antipodalPairs_card (d : ℕ) : (antipodalPairs d).card = d+1 := by
  rw [antipodalPairs, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j h
  rcases Sym2.eq_iff.1 h with ⟨h,-⟩ | ⟨h,-⟩ <;> exact congrArg Prod.fst h

theorem newmanCrossGraph_edgeFinset (d : ℕ) :
    (newmanCrossGraph d).edgeFinset = pairsIn (univ : Finset (CrossVertex d)) \ antipodalPairs d := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeFinset, mem_edgeSet, newmanCrossGraph_adj]
    simp only [Finset.mem_sdiff, mk_mem_pairsIn, mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun he => h (congrArg Prod.fst he), ?_⟩
      rintro hm
      obtain ⟨i,_,hi⟩ := mem_image.1 hm
      rcases Sym2.eq_iff.1 hi with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> exact h (by rw [← hx, ← hy])
    · rintro ⟨hne,hm⟩ hx
      obtain ⟨i,b⟩ := x
      obtain ⟨j,c⟩ := y
      change i = j at hx
      subst j
      cases b <;> cases c
      · exact hne rfl
      · exact hm (mem_image.2 ⟨i,mem_univ _,rfl⟩)
      · exact hm (mem_image.2 ⟨i,mem_univ _,Sym2.eq_iff.2 (Or.inr ⟨rfl,rfl⟩)⟩)
      · exact hne rfl

theorem newmanCrossGraph_card_edges (d : ℕ) :
    (newmanCrossGraph d).edgeFinset.card = d*(2*(d+1)) := by
  have hs : antipodalPairs d ⊆ pairsIn (univ : Finset (CrossVertex d)) := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.1 he
    exact mk_mem_pairsIn.2 ⟨mem_univ _,mem_univ _,fun h => Bool.false_ne_true (congrArg Prod.snd h)⟩
  rw [newmanCrossGraph_edgeFinset, card_sdiff_of_subset hs, card_pairsIn,
    antipodalPairs_card, card_univ]
  have hv : Fintype.card (CrossVertex d) = 2*(d+1) := by
    simp [Fintype.card_prod,mul_comm]
  rw [hv]
  have hC : (2*(d+1)).choose 2 = d*(2*(d+1))+(d+1) := by
    nlinarith only [choose_two_aux (2*(d+1))]
  rw [hC, Nat.add_sub_cancel]

theorem crossEdges_card {d : ℕ} {V : Type} (f : CrossVertex d ↪ V) :
    (crossEdges f).card = d*(2*(d+1)) := by
  rw [crossEdges,card_map,newmanCrossGraph_card_edges]

/-- Any `2d+1` vertices from a cross-polytope support contain both ends of
an antipodal pair. -/
theorem exists_antipodal_pair_of_large_subset {d : ℕ} {V : Type}
    (f : CrossVertex d ↪ V) (W : Finset V) (hW : W ⊆ crossSupport f)
    (hd : 0 < d) (hc : W.card = 2*d+1) :
    ∃ i : Fin (d+1), f (i,false) ∈ W ∧ f (i,true) ∈ W := by
  classical
  let U : Finset (CrossVertex d) := univ.filter fun x => f x ∈ W
  have hmap : U.map f = W := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := mem_map.1 hv
      exact (mem_filter.1 hx).2
    · intro hv
      obtain ⟨x,_,rfl⟩ := mem_map.1 (hW hv)
      exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _,hv⟩)
  have hcard : U.card = W.card := by rw [← hmap,card_map]
  by_contra h
  push Not at h
  have hinj : Set.InjOn (Prod.fst : CrossVertex d → Fin (d+1)) ↑U := by
    rintro ⟨i,b⟩ hx ⟨j,c⟩ hy hxy
    change i = j at hxy
    subst j
    have hxW := (mem_filter.1 hx).2
    have hyW := (mem_filter.1 hy).2
    cases b <;> cases c
    · rfl
    · exact (h i hxW hyW).elim
    · exact (h i hyW hxW).elim
    · rfl
  have hc' : U.card ≤ d+1 := by
    calc U.card = (U.image Prod.fst).card := (card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin (d+1)) := card_le_univ _
      _ = d+1 := Fintype.card_fin _
  omega

/-- A proper nonempty vertex subset of a cross-polytope support spans
strictly fewer than `d` times its cardinality in required edges. -/
theorem crossEdges_strict_subset {d : ℕ} {V : Type} (f : CrossVertex d ↪ V)
    (W : Finset V) (F : Finset (Sym2 V)) (hd : 0 < d)
    (hW : W ⊆ crossSupport f) (hW0 : 0 < W.card) (hWp : W.card < 2*(d+1))
    (hF : F ⊆ crossEdges f) (hFp : F ⊆ pairsIn W) :
    F.card < d*W.card := by
  have hb := card_le_card hFp
  rw [card_pairsIn] at hb
  by_cases hsmall : W.card ≤ 2*d
  · have hm := Nat.mul_le_mul_right W.card hsmall
    nlinarith only [hm,hW0,choose_two_aux W.card,hb]
  · have heq : W.card = 2*d+1 := by omega
    obtain ⟨i,hi₀,hi₁⟩ := exists_antipodal_pair_of_large_subset f W hW hd heq
    have hm : s(f (i,false),f (i,true)) ∈ pairsIn W := mk_mem_pairsIn.2
      ⟨hi₀,hi₁,f.injective.ne (fun h => Bool.false_ne_true (congrArg Prod.snd h))⟩
    have hn : s(f (i,false),f (i,true)) ∉ F := fun h =>
      antipodal_not_mem_crossEdges f i (hF h)
    have hlt : F.card < (pairsIn W).card := by
      apply card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hFp,fun h => hn (h ▸ hm)⟩
    rw [card_pairsIn] at hlt
    have hh : W.card.choose 2 = d*W.card := by
      rw [heq]
      nlinarith only [choose_two_aux (2*d+1)]
    omega


/-- All finite supports up to a fixed size have at most `d` edges per
vertex with high probability at the critical scale. -/
theorem whp_small_support_density_critical {a : ℝ} {d L : ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) (hL : 0 < L) :
    WHP (criticalEdgeProb a d) (fun _ G => ∀ W : Finset _, ∀ F : Finset (Sym2 _),
      0 < W.card → W.card ≤ L → F ⊆ pairsIn W →
      (∀ e ∈ F, e ∈ G.edgeSet) → F.card ≤ d*W.card) := by
  have hB : Subpower (fun _ => L) := by
    intro ε hε
    exact ((tendsto_rpow_atTop hε).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (L : ℝ)
  apply (whp_no_dense_support_rational_critical (l := L) ha hd hL hB).mono
  intro n G h W F hW0 hWL hF hE
  by_contra hc
  have hlt : d*W.card+1 ≤ F.card := by omega
  have hmul : (L*d+1)*W.card ≤ L*F.card := by
    calc (L*d+1)*W.card = L*(d*W.card)+W.card := by ring
      _ ≤ L*(d*W.card)+L := Nat.add_le_add_left hWL _
      _ = L*(d*W.card+1) := by ring
      _ ≤ L*F.card := Nat.mul_le_mul_left L hlt
  exact h ⟨W.card,F.card,hW0,hWL,hmul,W,rfl,F,hF,rfl,hE⟩

/-- Distinct required-edge copies with a nonempty vertex intersection
span strictly greater than critical density on their union. -/
theorem cross_overlap_surplus {d : ℕ} {V : Type}
    (f g : CrossVertex d ↪ V) (hd : 0 < d)
    (hne : crossEdges f ≠ crossEdges g)
    (hW0 : 0 < (crossSupport f ∩ crossSupport g).card) :
    d*(crossSupport f ∪ crossSupport g).card < (crossEdges f ∪ crossEdges g).card := by
  let W := crossSupport f ∩ crossSupport g
  let F := crossEdges f ∩ crossEdges g
  have hWle : W.card ≤ 2*(d+1) := by
    rw [← crossSupport_card f]
    exact card_le_card inter_subset_left
  have hFp : F ⊆ pairsIn W := by
    change crossEdges f ∩ crossEdges g ⊆ pairsIn (crossSupport f ∩ crossSupport g)
    rw [← pairsIn_inter]
    exact inter_subset_inter (crossEdges_subset_pairsIn f) (crossEdges_subset_pairsIn g)
  have hstrict : F.card < d*W.card := by
    rcases lt_or_eq_of_le hWle with hlt | heq
    · exact crossEdges_strict_subset f W F hd inter_subset_left hW0 hlt
        inter_subset_left hFp
    · rw [heq, ← crossEdges_card f]
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,?_⟩
      intro h
      have hsub : crossEdges f ⊆ crossEdges g := by
        rw [← h]; exact inter_subset_right
      exact hne (eq_of_subset_of_card_le hsub (by rw [crossEdges_card f,crossEdges_card g]))
  have hv := card_union_add_card_inter (crossSupport f) (crossSupport g)
  have he := card_union_add_card_inter (crossEdges f) (crossEdges g)
  rw [crossSupport_card,crossSupport_card] at hv
  rw [crossEdges_card,crossEdges_card] at he
  change (crossSupport f ∪ crossSupport g).card + W.card = _ at hv
  change (crossEdges f ∪ crossEdges g).card + F.card = _ at he
  have hv' := congrArg (fun x : ℕ => d*x) hv
  rw [Nat.mul_add, Nat.mul_add] at hv'
  nlinarith only [hv',he,hstrict]

/-- Deterministic consequence of the small-density event: different
embedded cross-polytope edge sets have disjoint vertex supports. -/
theorem cross_disjoint_of_small_density {d : ℕ} {V : Type}
    (G : SimpleGraph V) (hd : 0 < d)
    (hsmall : ∀ W : Finset V, ∀ F : Finset (Sym2 V), 0 < W.card →
      W.card ≤ 4*(d+1) → F ⊆ pairsIn W →
      (∀ e ∈ F, e ∈ G.edgeSet) → F.card ≤ d*W.card)
    (f g : CrossVertex d ↪ V) (hf : CrossCopy G f) (hg : CrossCopy G g)
    (hne : crossEdges f ≠ crossEdges g) :
    Disjoint (crossSupport f) (crossSupport g) := by
  by_contra h
  have hW0 : 0 < (crossSupport f ∩ crossSupport g).card :=
    card_pos.mpr (nonempty_iff_ne_empty.mpr (fun he => h (disjoint_iff_inter_eq_empty.mpr he)))
  have hWle : (crossSupport f ∪ crossSupport g).card ≤ 4*(d+1) := by
    calc (crossSupport f ∪ crossSupport g).card ≤
        (crossSupport f).card + (crossSupport g).card := card_union_le _ _
      _ = 4*(d+1) := by rw [crossSupport_card,crossSupport_card]; ring
  have hWpos : 0 < (crossSupport f ∪ crossSupport g).card := by
    have hh := card_le_card (inter_subset_left.trans subset_union_left :
      crossSupport f ∩ crossSupport g ⊆ crossSupport f ∪ crossSupport g)
    omega
  have hFp : crossEdges f ∪ crossEdges g ⊆ pairsIn (crossSupport f ∪ crossSupport g) :=
    union_subset ((crossEdges_subset_pairsIn f).trans (pairsIn_mono subset_union_left))
      ((crossEdges_subset_pairsIn g).trans (pairsIn_mono subset_union_right))
  have hb := hsmall _ _ hWpos hWle hFp
    (fun e he => (mem_union.1 he).elim (hf e) (hg e))
  exact (not_lt_of_ge hb) (cross_overlap_surplus f g hd hne hW0)


/-- All required-edge copies are induced on their supports on the same
small-density event. -/
theorem cross_induced_of_small_density {d : ℕ} {V : Type}
    (G : SimpleGraph V) (hd : 0 < d)
    (hsmall : ∀ W : Finset V, ∀ F : Finset (Sym2 V), 0 < W.card →
      W.card ≤ 4*(d+1) → F ⊆ pairsIn W →
      (∀ e ∈ F, e ∈ G.edgeSet) → F.card ≤ d*W.card)
    (f : CrossVertex d ↪ V) (hf : CrossCopy G f) :
    ∀ e ∈ pairsIn (crossSupport f), e ∈ G.edgeSet → e ∈ crossEdges f := by
  intro e he hG
  by_contra hn
  have hb := hsmall (crossSupport f) (insert e (crossEdges f))
    (by rw [crossSupport_card]; omega) (by rw [crossSupport_card]; omega)
    (insert_subset he (crossEdges_subset_pairsIn f))
    (fun x hx => (mem_insert.1 hx).elim (fun h => h ▸ hG) (hf x))
  rw [card_insert_of_notMem hn,crossEdges_card,crossSupport_card] at hb
  omega

/-- The edges from an outside vertex to one chosen boundary facet. -/
def crossFacetStar {d : ℕ} {V : Type} (f : CrossVertex d ↪ V)
    (c : Fin (d+1) → Bool) (w : V) : Finset (Sym2 V) :=
  univ.image fun i => s(w, f (i,c i))

theorem crossFacetStar_card {d : ℕ} {V : Type} (f : CrossVertex d ↪ V)
    (c : Fin (d+1) → Bool) (w : V) :
    (crossFacetStar f c w).card = d+1 := by
  rw [crossFacetStar,card_image_of_injective,card_univ,Fintype.card_fin]
  intro i j h
  rcases Sym2.eq_iff.1 h with ⟨_,h⟩ | ⟨h₁,h₂⟩
  · exact congrArg Prod.fst (f.injective h)
  · exact congrArg Prod.fst (f.injective (h₂.trans h₁))

theorem crossFacetStar_disjoint {d : ℕ} {V : Type} (f : CrossVertex d ↪ V)
    (c : Fin (d+1) → Bool) (w : V) (hw : w ∉ crossSupport f) :
    Disjoint (crossEdges f) (crossFacetStar f c w) := by
  rw [Finset.disjoint_left]
  intro e he hs
  obtain ⟨i,_,rfl⟩ := mem_image.1 hs
  exact hw ((mk_mem_pairsIn.1 (crossEdges_subset_pairsIn f he)).1)

theorem crossFacetStar_subset_pairsIn {d : ℕ} {V : Type} (f : CrossVertex d ↪ V)
    (c : Fin (d+1) → Bool) (w : V) (hw : w ∉ crossSupport f) :
    crossFacetStar f c w ⊆ pairsIn (insert w (crossSupport f)) := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.1 he
  refine mk_mem_pairsIn.2 ⟨mem_insert_self _ _,mem_insert_of_mem
    (mem_map_of_mem _ (mem_univ _)),?_⟩
  intro h
  exact hw (h ▸ mem_map_of_mem _ (mem_univ _))

/-- No outside vertex can extend a facet of a cross-polytope copy. -/
theorem cross_no_outside_extension_of_small_density {d : ℕ} {V : Type}
    (G : SimpleGraph V) (hd : 0 < d)
    (hsmall : ∀ W : Finset V, ∀ F : Finset (Sym2 V), 0 < W.card →
      W.card ≤ 4*(d+1) → F ⊆ pairsIn W →
      (∀ e ∈ F, e ∈ G.edgeSet) → F.card ≤ d*W.card)
    (f : CrossVertex d ↪ V) (hf : CrossCopy G f) (c : Fin (d+1) → Bool)
    (w : V) (hw : w ∉ crossSupport f) :
    ¬ ∀ i : Fin (d+1), G.Adj w (f (i,c i)) := by
  intro h
  have hWcard : (insert w (crossSupport f)).card = 2*(d+1)+1 := by
    rw [card_insert_of_notMem hw,crossSupport_card]
  have hb := hsmall (insert w (crossSupport f)) (crossEdges f ∪ crossFacetStar f c w)
    (by rw [hWcard]; omega) (by rw [hWcard]; omega)
    (union_subset ((crossEdges_subset_pairsIn f).trans (pairsIn_mono (subset_insert _ _)))
      (crossFacetStar_subset_pairsIn f c w hw))
    (fun e he => (mem_union.1 he).elim (hf e) (fun hs => by
      obtain ⟨i,_,rfl⟩ := mem_image.1 hs
      exact (mem_edgeSet G).2 (h i)))
  rw [card_union_of_disjoint (crossFacetStar_disjoint f c w hw),
    crossEdges_card,crossFacetStar_card,hWcard] at hb
  nlinarith

/-- Any facet of a copy is a clique. -/
theorem crossCopy_facet_isClique {d : ℕ} {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {f : CrossVertex d ↪ V} (hf : CrossCopy G f) (c : Fin (d+1) → Bool) :
    G.IsClique (crosspolytopeFacet f c : Set V) := by
  intro x hx y hy hne
  obtain ⟨i,_,rfl⟩ := mem_image.1 (show x ∈ crosspolytopeFacet f c from hx)
  obtain ⟨j,_,rfl⟩ := mem_image.1 (show y ∈ crosspolytopeFacet f c from hy)
  apply (mem_edgeSet G).1
  exact hf _ ((mem_crossEdges_iff f _ _).2
    ⟨(i,c i),(j,c j),fun h => hne (by change i = j at h; subst j; rfl),Or.inl ⟨rfl,rfl⟩⟩)

/-- A facet has no extending vertex even inside the supporting copy. -/
theorem cross_facet_maximal_of_small_density {d : ℕ} {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (hd : 0 < d)
    (hsmall : ∀ W : Finset V, ∀ F : Finset (Sym2 V), 0 < W.card →
      W.card ≤ 4*(d+1) → F ⊆ pairsIn W →
      (∀ e ∈ F, e ∈ G.edgeSet) → F.card ≤ d*W.card)
    (f : CrossVertex d ↪ V) (hf : CrossCopy G f) (c : Fin (d+1) → Bool)
    (w : V) (hw : w ∉ crosspolytopeFacet f c) :
    ¬ ∀ u ∈ crosspolytopeFacet f c, G.Adj w u := by
  intro h
  by_cases hs : w ∈ crossSupport f
  · obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_map.1 hs
    have hi : f (i,c i) ∈ crosspolytopeFacet f c := mem_image.2 ⟨i,mem_univ _,rfl⟩
    have hb : b ≠ c i := fun he => hw (by rw [he]; exact hi)
    have hP : s(f (i,b), f (i,c i)) ∈ pairsIn (crossSupport f) := mk_mem_pairsIn.2
      ⟨mem_map_of_mem _ (mem_univ _),mem_map_of_mem _ (mem_univ _),
      f.injective.ne (fun he => hb (congrArg Prod.snd he))⟩
    have hE := cross_induced_of_small_density G hd hsmall f hf _ hP ((mem_edgeSet G).2 (h _ hi))
    obtain ⟨x,y,hxy,h⟩ := (mem_crossEdges_iff f _ _).1 hE
    rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> exact hxy (by rw [f.injective hx,f.injective hy])
  · exact cross_no_outside_extension_of_small_density G hd hsmall f hf c w hs
      (fun i => h _ (mem_image.2 ⟨i,mem_univ _,rfl⟩))

/-- With high probability all embedded cross-polytope edge copies are
induced, are vertex-disjoint unless their required edge sets coincide,
and every facet is maximal. -/
theorem whp_cross_copies_clean_critical {a : ℝ} {d : ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) :
    WHP (criticalEdgeProb a d) (fun n G =>
      (∀ f g : CrossVertex d ↪ Fin n, CrossCopy G f → CrossCopy G g →
        crossEdges f ≠ crossEdges g → Disjoint (crossSupport f) (crossSupport g)) ∧
      (∀ f : CrossVertex d ↪ Fin n, CrossCopy G f →
        ∀ e ∈ pairsIn (crossSupport f), e ∈ G.edgeSet → e ∈ crossEdges f) ∧
      (∀ f : CrossVertex d ↪ Fin n, CrossCopy G f → ∀ c w,
        w ∉ crosspolytopeFacet f c → ¬ ∀ u ∈ crosspolytopeFacet f c, G.Adj w u)) := by
  apply (whp_small_support_density_critical (L := 4*(d+1)) ha hd (by omega)).mono
  intro n G h
  exact ⟨fun f g hf hg hne => cross_disjoint_of_small_density G hd h f g hf hg hne,
    fun f hf => cross_induced_of_small_density G hd h f hf,
    fun f hf c w hw => cross_facet_maximal_of_small_density G hd h f hf c w hw⟩


/-- The support is recovered from the required edges for `d>0`. -/
theorem crossSupport_eq_of_crossEdges_eq {d : ℕ} {V : Type}
    (hd : 0 < d) (f g : CrossVertex d ↪ V) (h : crossEdges f = crossEdges g) :
    crossSupport f = crossSupport g := by
  have hsub (f g : CrossVertex d ↪ V) (h : crossEdges f = crossEdges g) :
      crossSupport f ⊆ crossSupport g := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_map.1 hv
    obtain ⟨j,hj⟩ : ∃ j : Fin (d+1), x.1 ≠ j := by
      let j₀ : Fin (d+1) := ⟨0,by omega⟩
      let j₁ : Fin (d+1) := ⟨1,by omega⟩
      by_cases he : x.1 = j₀
      · exact ⟨j₁,fun he' => (by change 0 ≠ 1; decide : j₀.val ≠ j₁.val) (congrArg Fin.val (he.symm.trans he'))⟩
      · exact ⟨j₀,he⟩
    have hm := (mem_crossEdges_iff f (f x) (f (j,false))).2
      ⟨x,(j,false),hj,Or.inl ⟨rfl,rfl⟩⟩
    rw [h] at hm
    exact (mk_mem_pairsIn.1 (crossEdges_subset_pairsIn g hm)).1
  exact Subset.antisymm (hsub f g h) (hsub g f h.symm)

/-- The labelled copy count, counted once per signed-axis embedding. -/
def labelledCrossCount (d : ℕ) {V : Type} [Fintype V]
    (G : SimpleGraph V) : ℝ :=
  evCount (fun f : CrossVertex d ↪ V => crossEdges f) univ G

theorem labelledCrossCount_eq_card {d : ℕ} {V : Type} [Fintype V]
    (G : SimpleGraph V) :
    labelledCrossCount d G =
      (((univ : Finset (CrossVertex d ↪ V)).filter (CrossCopy G)).card : ℝ) := by
  unfold labelledCrossCount evCount CrossCopy
  rw [card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro f hf
  by_cases h : ∀ e ∈ crossEdges f, e ∈ G.edgeSet <;> simp [Set.indicator_apply,h]

theorem integral_labelledCrossCount {d : ℕ} {V : Type} [Fintype V]
    (p : I) :
    ∫ G, labelledCrossCount d G ∂(G(V,p)) =
      ((Fintype.card V).descFactorial (2*(d+1)) : ℝ) * (p : ℝ)^(d*(2*(d+1))) := by
  unfold labelledCrossCount
  rw [integral_evCount _ _ _ (fun f _ e he =>
      not_isDiag_of_mem_pairsIn (crossEdges_subset_pairsIn f he))]
  simp only [evMean, crossEdges_card, sum_const, card_univ,nsmul_eq_mul,
    Fintype.card_embedding_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [Nat.mul_comm (d+1) 2]

/-- The expected labelled copy count tends to `a^{2(d+1)}`. -/
theorem tendsto_integral_labelledCrossCount {a : ℝ} {d : ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) :
    Tendsto (fun n : ℕ => ∫ G, labelledCrossCount d G ∂(G(Fin n,criticalEdgeProb a d n)))
      atTop (𝓝 (a^(2*(d+1)))) := by
  simp_rw [integral_labelledCrossCount, Fintype.card_fin]
  have heqv := (isEquivalent_descFactorial (2*(d+1))).mul
    (Asymptotics.IsEquivalent.refl (u := fun n : ℕ =>
      (criticalEdgeProb a d n : ℝ)^(d*(2*(d+1)))) (l := atTop))
  exact heqv.symm.tendsto_nhds (tendsto_critical_monomial_eq ha hd rfl)


theorem mk_mem_crossEdges_pair {d : ℕ} {V : Type} (f : CrossVertex d ↪ V)
    (x y : CrossVertex d) :
    s(f x,f y) ∈ crossEdges f ↔ x.1 ≠ y.1 := by
  constructor
  · intro h
    obtain ⟨u,v,huv,h⟩ := (mem_crossEdges_iff f _ _).1 h
    rcases h with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · simpa [f.injective hu,f.injective hv] using huv
    · simpa [f.injective hu,f.injective hv,ne_comm] using huv
  · intro h
    exact (mem_crossEdges_iff f _ _).2 ⟨x,y,h,Or.inl ⟨rfl,rfl⟩⟩

/-- Permute axes and independently reverse the sign on each axis. -/
def signedAxisPerm {d : ℕ} (perm : Equiv.Perm (Fin (d+1)))
    (b : Fin (d+1) → Bool) : Equiv.Perm (CrossVertex d) where
  toFun x := (perm x.1, x.2 ^^ b x.1)
  invFun y := (perm.symm y.1, y.2 ^^ b (perm.symm y.1))
  left_inv x := by
    obtain ⟨i,t⟩ := x
    change (perm.symm (perm i),Bool.xor (Bool.xor t (b i)) (b (perm.symm (perm i)))) = (i,t)
    rw [Equiv.symm_apply_apply]
    cases t <;> cases b i <;> rfl
  right_inv y := by
    obtain ⟨i,t⟩ := y
    change (perm (perm.symm i),Bool.xor (Bool.xor t (b (perm.symm i))) (b (perm.symm i))) = (i,t)
    rw [Equiv.apply_symm_apply]
    cases t <;> cases b (perm.symm i) <;> rfl

theorem signedAxisPerm_preserves {d : ℕ} (perm : Equiv.Perm (Fin (d+1)))
    (b : Fin (d+1) → Bool) (x y : CrossVertex d) :
    (signedAxisPerm perm b x).1 ≠ (signedAxisPerm perm b y).1 ↔ x.1 ≠ y.1 := by
  change perm x.1 ≠ perm y.1 ↔ x.1 ≠ y.1
  exact not_congr perm.injective.eq_iff

/-- Reindexing a copy by a signed-axis permutation does not change its
required edge set. -/
theorem crossEdges_signed_reindex {d : ℕ} {V : Type} (f : CrossVertex d ↪ V)
    (perm : Equiv.Perm (Fin (d+1))) (b : Fin (d+1) → Bool) :
    crossEdges ((signedAxisPerm perm b).toEmbedding.trans f) = crossEdges f := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_crossEdges_iff,mem_crossEdges_iff]
    constructor
    · rintro ⟨x,y,hxy,h⟩
      exact ⟨signedAxisPerm perm b x,signedAxisPerm perm b y,
        (signedAxisPerm_preserves perm b x y).2 hxy,h⟩
    · rintro ⟨x,y,hxy,h⟩
      let r := signedAxisPerm perm b
      refine ⟨r.symm x,r.symm y,?_ ,?_⟩
      · apply (signedAxisPerm_preserves perm b (r.symm x) (r.symm y)).1
        change (r (r.symm x)).1 ≠ (r (r.symm y)).1
        simpa using hxy
      · change (f (r (r.symm x)) = u ∧ f (r (r.symm y)) = v) ∨
          (f (r (r.symm x)) = v ∧ f (r (r.symm y)) = u)
        simpa using h

/-- The automorphism count of the cross-polytope graph. -/
def crossAutCount (d : ℕ) : ℕ := 2^(d+1)*(d+1).factorial

theorem crossAutCount_pos (d : ℕ) : 0 < crossAutCount d := by
  unfold crossAutCount
  exact Nat.mul_pos (pow_pos (by decide) _) (Nat.factorial_pos _)

/-- Each required-edge copy has exactly the signed-axis reindexings
as its labelled embeddings. -/
def crossEdgesFiberEquiv {d : ℕ} {V : Type} (hd : 0 < d)
    (f : CrossVertex d ↪ V) :
    (Equiv.Perm (Fin (d+1)) × (Fin (d+1) → Bool)) ≃
      {g : CrossVertex d ↪ V // crossEdges g = crossEdges f} :=
  Equiv.ofBijective
    (fun q => ⟨(signedAxisPerm q.1 q.2).toEmbedding.trans f,
      crossEdges_signed_reindex f q.1 q.2⟩)
    (by
      constructor
      · intro ⟨perm,b⟩ ⟨perm₂,c⟩ h
        have hh (i : Fin (d+1)) : (perm i,b i) = (perm₂ i,c i) := by
          have hh' := congrArg (fun g : {g : CrossVertex d ↪ V //
            crossEdges g = crossEdges f} => g.val (i,false)) h
          apply f.injective
          simpa [signedAxisPerm] using hh'
        exact Prod.ext (Equiv.ext fun i => congrArg Prod.fst (hh i))
          (funext fun i => congrArg Prod.snd (hh i))
      · rintro ⟨g,hg⟩
        have hs := crossSupport_eq_of_crossEdges_eq hd g f hg
        have hex (x : CrossVertex d) : ∃ y : CrossVertex d, f y = g x := by
          have hmem : g x ∈ crossSupport g := mem_map_of_mem _ (mem_univ _)
          rw [hs] at hmem
          obtain ⟨y,_,hy⟩ := mem_map.1 hmem
          exact ⟨y,hy⟩
        choose r hr using hex
        have hri : Function.Injective r := fun x y hxy =>
          g.injective (by rw [← hr x,← hr y,hxy])
        have haxis (x y : CrossVertex d) :
            (r x).1 ≠ (r y).1 ↔ x.1 ≠ y.1 := by
          rw [← mk_mem_crossEdges_pair f,hr x,hr y,← hg,mk_mem_crossEdges_pair g]
        let permfun : Fin (d+1) → Fin (d+1) := fun i => (r (i,false)).1
        have hperm : Function.Injective permfun := by
          intro i j h
          by_contra hn
          exact ((haxis (i,false) (j,false)).2 hn) h
        let perm := Equiv.ofBijective permfun (Finite.injective_iff_bijective.1 hperm)
        let b : Fin (d+1) → Bool := fun i => (r (i,false)).2
        have hfirst (i : Fin (d+1)) (t : Bool) : (r (i,t)).1 = perm i := by
          by_contra he
          exact ((haxis (i,t) (i,false)).1 he) rfl
        have hsecond (i : Fin (d+1)) :
            (r (i,true)).2 = !(b i) := by
          have hn : (r (i,true)).2 ≠ (r (i,false)).2 := by
            intro h
            have hh : r (i,true) = r (i,false) :=
              Prod.ext ((hfirst i true).trans (hfirst i false).symm) h
            exact (by decide : true ≠ false) (congrArg Prod.snd (hri hh))
          dsimp [b]
          cases h₁ : (r (i,true)).2 <;> cases h₂ : (r (i,false)).2 <;>
            simp_all
        refine ⟨(perm,b),Subtype.ext (Function.Embedding.ext fun x => ?_)⟩
        obtain ⟨i,t⟩ := x
        change f (signedAxisPerm perm b (i,t)) = g (i,t)
        rw [← hr (i,t)]
        apply congrArg f
        apply Prod.ext
        · exact (hfirst i t).symm
        · change Bool.xor t (b i) = (r (i,t)).2
          cases t
          · simp [b]
          · rw [Bool.true_xor,hsecond])

set_option maxHeartbeats 800000 in
theorem crossEdges_fiber_card {d : ℕ} {V : Type} [Fintype V] (hd : 0 < d)
    (f : CrossVertex d ↪ V) :
    ((univ : Finset (CrossVertex d ↪ V)).filter
      (fun g => crossEdges g = crossEdges f)).card = crossAutCount d := by
  calc
    ((univ : Finset (CrossVertex d ↪ V)).filter
      (fun g => crossEdges g = crossEdges f)).card =
      Fintype.card {g : CrossVertex d ↪ V // crossEdges g = crossEdges f} :=
        (Fintype.card_ofFinset (p := {g : CrossVertex d ↪ V | crossEdges g = crossEdges f})
          ((univ : Finset (CrossVertex d ↪ V)).filter
            (fun g => crossEdges g = crossEdges f)) (fun g => by simp)).symm
    _ = Fintype.card (Equiv.Perm (Fin (d+1)) × (Fin (d+1) → Bool)) :=
      Fintype.card_congr (crossEdgesFiberEquiv hd f).symm
    _ = crossAutCount d := by
      simp [crossAutCount,Fintype.card_prod,Fintype.card_perm,
        Nat.mul_comm]


/-- One element per unlabelled edge copy present in the graph. -/
def crossCopies (d : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) :=
  ((univ : Finset (CrossVertex d ↪ V)).filter (CrossCopy G)).image crossEdges

/-- The actual unlabelled cross-polytope count. -/
def crossCount (d : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (crossCopies d G).card

theorem labelledCrossCount_eq_aut_mul {d : ℕ} {V : Type} [Fintype V]
    (hd : 0 < d) (G : SimpleGraph V) :
    labelledCrossCount d G = (crossAutCount d : ℝ)*(crossCount d G : ℝ) := by
  let S := (univ : Finset (CrossVertex d ↪ V)).filter (CrossCopy G)
  have hcard : S.card = crossAutCount d * (crossCopies d G).card := by
    have hfib := card_eq_sum_card_fiberwise
      (f := fun f : CrossVertex d ↪ V => crossEdges f)
      (s := S) (t := crossCopies d G)
      (show Set.MapsTo (fun f : CrossVertex d ↪ V => crossEdges f) (S : Set _)
        (crossCopies d G : Set _) from fun f hf => mem_image_of_mem _ hf)
    rw [hfib]
    have hconst (E : Finset (Sym2 V)) (hE : E ∈ crossCopies d G) :
        (S.filter fun f => crossEdges f = E).card = crossAutCount d := by
      obtain ⟨f,hf,rfl⟩ := mem_image.1 hE
      have hf' : CrossCopy G f := (mem_filter.1 hf).2
      have heq : S.filter (fun g => crossEdges g = crossEdges f) =
          univ.filter (fun g => crossEdges g = crossEdges f) := by
        ext g
        simp only [S,mem_filter,mem_univ,true_and]
        constructor
        · exact And.right
        · intro hg
          exact ⟨fun e he => hf' e (hg ▸ he),hg⟩
      rw [heq,crossEdges_fiber_card hd]
    rw [sum_congr rfl hconst,sum_const,nsmul_eq_mul,Nat.mul_comm]
    simp
  rw [labelledCrossCount_eq_card]
  change (S.card : ℝ) = (crossAutCount d : ℝ)*((crossCopies d G).card : ℝ)
  exact_mod_cast hcard

/-- Exact finite expected value of the unlabelled copy count. -/
theorem integral_crossCount {d : ℕ} {V : Type} [Fintype V]
    (hd : 0 < d) (p : I) :
    ∫ G, (crossCount d G : ℝ) ∂(G(V,p)) =
      ((Fintype.card V).descFactorial (2*(d+1)) : ℝ) *
        (p : ℝ)^(d*(2*(d+1))) / crossAutCount d := by
  have hpos : 0 < (crossAutCount d : ℝ) := by exact_mod_cast crossAutCount_pos d
  have heq (G : SimpleGraph V) : (crossCount d G : ℝ) =
      labelledCrossCount d G / crossAutCount d := by
    rw [labelledCrossCount_eq_aut_mul hd]
    field_simp
  simp_rw [heq]
  rw [integral_div,integral_labelledCrossCount]

/-- The limiting Poisson parameter of the cross-polytope count. -/
def crossPoissonMean (a : ℝ) (d : ℕ) : ℝ :=
  a^(2*(d+1)) / (2^(d+1)*(d+1).factorial : ℕ)

theorem tendsto_integral_crossCount {a : ℝ} {d : ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) :
    Tendsto (fun n : ℕ => ∫ G, (crossCount d G : ℝ) ∂(G(Fin n,criticalEdgeProb a d n)))
      atTop (𝓝 (crossPoissonMean a d)) := by
  simp_rw [integral_crossCount hd, Fintype.card_fin]
  have h := tendsto_integral_labelledCrossCount ha hd
  simp_rw [integral_labelledCrossCount, Fintype.card_fin] at h
  exact h.div_const (crossAutCount d : ℝ)


/-- The deterministic index set of all possible unlabelled cross-polytope
edge sets on the given finite vertex set. -/
def crossCandidates (d : ℕ) (V : Type) [Fintype V] : Finset (Finset (Sym2 V)) :=
  (univ : Finset (CrossVertex d ↪ V)).image crossEdges

theorem mem_crossCandidates_iff {d : ℕ} {V : Type} [Fintype V]
    (E : Finset (Sym2 V)) :
    E ∈ crossCandidates d V ↔ ∃ f : CrossVertex d ↪ V, crossEdges f = E := by
  simp [crossCandidates]

theorem mem_crossCopies_iff {d : ℕ} {V : Type} [Fintype V] (G : SimpleGraph V)
    (E : Finset (Sym2 V)) :
    E ∈ crossCopies d G ↔ ∃ f : CrossVertex d ↪ V, CrossCopy G f ∧ crossEdges f = E := by
  simp [crossCopies]

theorem graphEventCount_crossCandidates {d : ℕ} {V : Type} [Fintype V]
    (G : SimpleGraph V) :
    graphEventCount id (crossCandidates d V) G = crossCount d G := by
  unfold graphEventCount crossCount
  congr 1
  ext E
  rw [mem_filter,mem_crossCandidates_iff,mem_crossCopies_iff]
  constructor
  · rintro ⟨⟨f,rfl⟩,h⟩
    exact ⟨f,h,rfl⟩
  · rintro ⟨f,h,rfl⟩
    exact ⟨⟨f,rfl⟩,h⟩

theorem crossCandidates_nondiag {d : ℕ} {V : Type} [Fintype V]
    {E : Finset (Sym2 V)} (hE : E ∈ crossCandidates d V) :
    ∀ e ∈ E, ¬ e.IsDiag := by
  obtain ⟨f,rfl⟩ := (mem_crossCandidates_iff E).1 hE
  exact fun e he => not_isDiag_of_mem_pairsIn (crossEdges_subset_pairsIn f he)

theorem evMean_crossCandidates_eq_integral {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (p : I) :
    evMean p id (crossCandidates d V) = ∫ G, (crossCount d G : ℝ) ∂(G(V,p)) := by
  rw [← graphExpectation_count p id (crossCandidates d V)
    (fun E hE => crossCandidates_nondiag hE)]
  simp_rw [graphEventCount_crossCandidates,graphExpectation_eq_integral]

/-- The sum of joint probabilities of distinct cross-polytope candidates
which share a read edge. -/
def crossBadOverlapSum (p : I) (d : ℕ) (V : Type) [Fintype V] [DecidableEq V] : ℝ :=
  ∑ E ∈ crossCandidates d V,
    ∑ F ∈ (graphEventNeighborhood id (crossCandidates d V) E).erase E,
      (p : ℝ)^(E ∪ F).card

/-- Every pair in the overlap sum lies on a support with bounded size
and a one-edge surplus above critical density. -/
theorem cross_bad_pair_support {d : ℕ} {V : Type} [Fintype V] [decV : DecidableEq V]
    (hd : 0 < d) {E F : Finset (Sym2 V)} (hE : E ∈ crossCandidates d V)
    (hF : F ∈ (graphEventNeighborhood id (crossCandidates d V) E).erase E) :
    ∃ W : Finset V, W.card ≤ 4*(d+1) ∧ E ⊆ pairsIn W ∧ F ⊆ pairsIn W ∧
      d*W.card+1 ≤ (E∪F).card := by
  have hinst : decV = Classical.decEq V := Subsingleton.elim _ _
  subst decV
  have hne : F ≠ E := (mem_erase.1 hF).1
  have hF' := mem_filter.1 (mem_erase.1 hF).2
  have hnot : ¬ Disjoint E F := hF'.2.resolve_left hne
  obtain ⟨f,rfl⟩ := (mem_crossCandidates_iff E).1 hE
  obtain ⟨g,rfl⟩ := (mem_crossCandidates_iff F).1 hF'.1
  obtain ⟨e,he,hg⟩ := Finset.not_disjoint_iff.1 hnot
  have he' : e ∈ pairsIn (crossSupport f ∩ crossSupport g) := by
    rw [← pairsIn_inter]
    exact mem_inter.2 ⟨crossEdges_subset_pairsIn f he,crossEdges_subset_pairsIn g hg⟩
  have hW0 : 0 < (crossSupport f ∩ crossSupport g).card := by
    induction e using Sym2.ind with
    | _ x y => exact card_pos.2 ⟨x,(mk_mem_pairsIn.1 he').1⟩
  refine ⟨crossSupport f ∪ crossSupport g,?_,?_,?_,?_⟩
  · calc (crossSupport f ∪ crossSupport g).card ≤
      (crossSupport f).card+(crossSupport g).card := card_union_le _ _
    _ = 4*(d+1) := by rw [crossSupport_card,crossSupport_card]; ring
  · exact (crossEdges_subset_pairsIn f).trans (pairsIn_mono subset_union_left)
  · exact (crossEdges_subset_pairsIn g).trans (pairsIn_mono subset_union_right)
  · exact cross_overlap_surplus f g hd hne.symm hW0

/-- Uniform finite bound for the distinct-overlap sum. Each fixed support
admits at most the square of the number of subsets of its internal pairs. -/
theorem crossBadOverlapSum_le (p : I) {d : ℕ} (hd : 0 < d) (V : Type) [Fintype V] [decV : DecidableEq V] :
    crossBadOverlapSum p d V ≤
      ∑ v ∈ range (4*(d+1)+1),
        ((2 : ℝ)^(v.choose 2))^2 * (Fintype.card V : ℝ)^v * (p : ℝ)^(d*v+1) := by
  have hinst : decV = Classical.decEq V := Subsingleton.elim _ _
  subst decV
  classical
  let S := crossCandidates d V
  let R := range (4*(d+1)+1)
  let Wset := fun v => powersetCard v (univ : Finset V)
  let Q := fun (E F : Finset (Sym2 V)) (v : ℕ) (W : Finset V) =>
    if E ⊆ pairsIn W ∧ F ⊆ pairsIn W then (p : ℝ)^(d*v+1) else 0
  let T := fun (E F : Finset (Sym2 V)) => ∑ v ∈ R, ∑ W ∈ Wset v, Q E F v W
  have hQ0 (E F : Finset (Sym2 V)) (v : ℕ) (W : Finset V) : 0 ≤ Q E F v W := by
    dsimp [Q]; split
    · exact pow_nonneg p.2.1 _
    · exact le_refl _
  have hT0 (E F : Finset (Sym2 V)) : 0 ≤ T E F :=
    sum_nonneg fun v _ => sum_nonneg fun W _ => hQ0 E F v W
  have hterm (E F : Finset (Sym2 V)) (hE : E ∈ S)
      (hF : F ∈ (graphEventNeighborhood id S E).erase E) :
      (p : ℝ)^(E∪F).card ≤ T E F := by
    obtain ⟨W,hW,hEW,hFW,hD⟩ := cross_bad_pair_support hd hE hF
    calc (p : ℝ)^(E∪F).card ≤ (p : ℝ)^(d*W.card+1) :=
      pow_le_pow_of_le_one p.2.1 p.2.2 hD
      _ = Q E F W.card W := by simp [Q,hEW,hFW]
      _ ≤ ∑ W' ∈ Wset W.card, Q E F W.card W' := single_le_sum
        (fun W' _ => hQ0 E F W.card W')
        (mem_powersetCard.2 ⟨subset_univ _,rfl⟩)
      _ ≤ T E F := single_le_sum
        (fun v _ => sum_nonneg fun W' _ => hQ0 E F v W')
        (mem_range.2 (by omega))
  have htermSum : crossBadOverlapSum p d V ≤ ∑ E ∈ S, ∑ F ∈ S, T E F := by
    unfold crossBadOverlapSum
    apply sum_le_sum
    intro E hE
    refine (sum_le_sum (hterm E · hE ·)).trans ?_
    apply sum_le_sum_of_subset_of_nonneg
    · exact (erase_subset _ _).trans (filter_subset _ _)
    · exact fun F _ _ => hT0 E F
  refine htermSum.trans ?_
  have hswap : (∑ E ∈ S, ∑ F ∈ S, T E F) =
      ∑ v ∈ R, ∑ W ∈ Wset v, ∑ E ∈ S, ∑ F ∈ S, Q E F v W := by
    calc (∑ E ∈ S, ∑ F ∈ S, T E F) =
        ∑ E ∈ S, ∑ v ∈ R, ∑ W ∈ Wset v, ∑ F ∈ S, Q E F v W := by
          dsimp [T]
          apply sum_congr rfl
          intro E hE
          rw [sum_comm (s := S) (t := R)]
          apply sum_congr rfl
          intro v hv
          rw [sum_comm (s := S) (t := Wset v)]
      _ = ∑ v ∈ R, ∑ W ∈ Wset v, ∑ E ∈ S, ∑ F ∈ S, Q E F v W := by
          rw [sum_comm (s := S) (t := R)]
          apply sum_congr rfl
          intro v hv
          rw [sum_comm (s := S) (t := Wset v)]
  rw [hswap]
  apply sum_le_sum
  intro v hv
  let C : ℝ := ((2 : ℝ)^(v.choose 2))^2 * (p : ℝ)^(d*v+1)
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) (pow_nonneg p.2.1 _)
  have hfixed (W : Finset V) (hW : W ∈ Wset v) :
      ∑ E ∈ S, ∑ F ∈ S, Q E F v W ≤ C := by
    let U := S.filter fun E => E ⊆ pairsIn W
    have hU : U ⊆ (pairsIn W).powerset := fun E hE => mem_powerset.2 (mem_filter.1 hE).2
    have hcard : U.card ≤ 2^(v.choose 2) := by
      have h := card_le_card hU
      rw [card_powerset,card_pairsIn,(mem_powersetCard.1 hW).2] at h
      exact h
    have hfib (E : Finset (Sym2 V)) :
        ∑ F ∈ S, Q E F v W =
          if E ⊆ pairsIn W then (U.card : ℝ)*(p : ℝ)^(d*v+1) else 0 := by
      by_cases hE : E ⊆ pairsIn W
      · simp only [Q,hE,true_and,ite_true]
        rw [← sum_filter,sum_const,nsmul_eq_mul]
      · simp [Q,hE]
    rw [sum_congr rfl (fun E _ => hfib E),← sum_filter,sum_const,nsmul_eq_mul]
    change (U.card : ℝ) * ((U.card : ℝ)*(p : ℝ)^(d*v+1)) ≤ C
    have hcard' : (U.card : ℝ) ≤ (2 : ℝ)^(v.choose 2) := by exact_mod_cast hcard
    dsimp [C]
    rw [pow_two,mul_assoc]
    exact mul_le_mul hcard' (mul_le_mul_of_nonneg_right hcard' (pow_nonneg p.2.1 _))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _)) (by positivity)
  calc ∑ W ∈ Wset v, ∑ E ∈ S, ∑ F ∈ S, Q E F v W ≤
        ∑ _W ∈ Wset v, C := sum_le_sum hfixed
    _ = ((Fintype.card V).choose v : ℝ)*C := by simp [Wset,nsmul_eq_mul]
    _ ≤ (Fintype.card V : ℝ)^v*C := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_pow (Fintype.card V) v) hC0
    _ = _ := by dsimp [C]; ring


/-- Distinct overlapping pairs have vanishing total joint probability. -/
theorem tendsto_crossBadOverlapSum_zero {a : ℝ} {d : ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) :
    Tendsto (fun n : ℕ => crossBadOverlapSum (criticalEdgeProb a d n) d (Fin n))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ∑ v ∈ range (4*(d+1)+1),
      ((2 : ℝ)^(v.choose 2))^2 * ((n : ℝ)^v * (criticalEdgeProb a d n : ℝ)^(d*v+1)))
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum (range (4*(d+1)+1)) (fun v _ =>
      (tendsto_critical_monomial_zero (k := v) (e := d*v+1) ha hd (by omega)).const_mul
        (((2 : ℝ)^(v.choose 2))^2))
    simpa using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun n => sum_nonneg fun E _ => sum_nonneg fun F _ =>
      pow_nonneg (criticalEdgeProb a d n).2.1 _
  · refine Eventually.of_forall fun n => ?_
    have h := crossBadOverlapSum_le (criticalEdgeProb a d n) hd (Fin n)
    simpa [Fintype.card_fin,mul_assoc] using h

/-- The full dependency error is bounded by twice the distinct-pair
overlap sum and the self-pair product estimate. -/
theorem crossDependencyError_le (p : I) (d : ℕ) (V : Type) [Fintype V] [decV : DecidableEq V] :
    graphEventDependencyError p id (crossCandidates d V) ≤
      2*crossBadOverlapSum p d V +
        (Fintype.card V : ℝ)^(2*(d+1)) * (p : ℝ)^(2*(d*(2*(d+1)))) := by
  have hinst : decV = Classical.decEq V := Subsingleton.elim _ _
  subst decV
  let S := crossCandidates d V
  let v₀ := 2*(d+1)
  let e₀ := d*v₀
  have hcard (E : Finset (Sym2 V)) (hE : E ∈ S) : E.card = e₀ := by
    obtain ⟨f,rfl⟩ := (mem_crossCandidates_iff E).1 hE
    exact crossEdges_card f
  have hS : S.card ≤ (Fintype.card V)^v₀ := by
    calc S.card ≤ (univ : Finset (CrossVertex d ↪ V)).card := card_image_le
      _ = (Fintype.card V).descFactorial v₀ := by
        simp [v₀,Fintype.card_embedding_eq,Fintype.card_prod,mul_comm]
      _ ≤ _ := Nat.descFactorial_le_pow _ _
  have hprod (E : Finset (Sym2 V)) (hE : E ∈ S) :
      (p : ℝ)^E.card * (∑ F ∈ graphEventNeighborhood id S E, (p : ℝ)^F.card) ≤
      (∑ F ∈ (graphEventNeighborhood id S E).erase E, (p : ℝ)^(E∪F).card) +
        (p : ℝ)^(2*e₀) := by
    let N := graphEventNeighborhood id S E
    have hEN : E ∈ N := mem_filter.2 ⟨hE,Or.inl rfl⟩
    rw [mul_sum, ← sum_erase_add N (fun F => (p : ℝ)^E.card*(p : ℝ)^F.card) hEN]
    apply add_le_add
    · apply sum_le_sum
      intro F hF
      rw [← pow_add]
      exact pow_le_pow_of_le_one p.2.1 p.2.2 (card_union_le E F)
    · rw [hcard E hE,← pow_add,show e₀+e₀=2*e₀ by omega]
  unfold graphEventDependencyError
  change (∑ E ∈ S,
      ((∑ F ∈ (graphEventNeighborhood id S E).erase E, (p : ℝ)^(E∪F).card) +
        (p : ℝ)^E.card * ∑ F ∈ graphEventNeighborhood id S E, (p : ℝ)^F.card)) ≤ _
  calc (∑ E ∈ S,
      ((∑ F ∈ (graphEventNeighborhood id S E).erase E, (p : ℝ)^(E∪F).card) +
        (p : ℝ)^E.card * ∑ F ∈ graphEventNeighborhood id S E, (p : ℝ)^F.card))
      ≤ ∑ E ∈ S, (2 * (∑ F ∈ (graphEventNeighborhood id S E).erase E,
        (p : ℝ)^(E∪F).card) + (p : ℝ)^(2*e₀)) := by
          apply sum_le_sum
          intro E hE
          linarith [hprod E hE]
    _ = 2*crossBadOverlapSum p d V + (S.card : ℝ)*(p : ℝ)^(2*e₀) := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      rfl
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (pow_nonneg p.2.1 _))

set_option maxHeartbeats 1000000 in
/-- The dependency error tends to zero at the critical edge probability. -/
theorem tendsto_crossDependencyError_zero {a : ℝ} {d : ℕ} (ha : 0 ≤ a) (hd : 0 < d) :
    Tendsto (fun n : ℕ => graphEventDependencyError (criticalEdgeProb a d n) id
      (crossCandidates d (Fin n))) atTop (𝓝 0) := by
  have hne : d*(2*(d+1)) < 2*(d*(2*(d+1))) := by
    have hp := Nat.mul_pos hd (show 0 < 2*(d+1) by omega)
    omega
  have hlim : Tendsto (fun n : ℕ =>
      2*crossBadOverlapSum (criticalEdgeProb a d n) d (Fin n) +
      (n : ℝ)^(2*(d+1))*(criticalEdgeProb a d n : ℝ)^(2*(d*(2*(d+1))))) atTop (𝓝 0) := by
    simpa using ((tendsto_crossBadOverlapSum_zero ha hd).const_mul (2 : ℝ)).add
      (tendsto_critical_monomial_zero ha hd hne)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · refine Eventually.of_forall fun n => ?_
    unfold graphEventDependencyError
    apply sum_nonneg
    intro E hE
    exact add_nonneg (sum_nonneg fun F _ => pow_nonneg (criticalEdgeProb a d n).2.1 _)
      (mul_nonneg (pow_nonneg (criticalEdgeProb a d n).2.1 _)
        (sum_nonneg fun F _ => pow_nonneg (criticalEdgeProb a d n).2.1 _))
  · exact Eventually.of_forall fun n => by
      have h := crossDependencyError_le (criticalEdgeProb a d n) d (Fin n)
      rw [Fintype.card_fin] at h
      exact h

set_option maxHeartbeats 1000000 in
/-- The unlabelled cross-polytope count has Poisson point-mass limits
with the exact mean `a^{2(d+1)}/(2^{d+1}(d+1)!)`. -/
theorem tendsto_crossCount_poisson_mass {a : ℝ} {d : ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) (k : ℕ) :
    Tendsto (fun n : ℕ => (G(Fin n,criticalEdgeProb a d n)).real
      {G | crossCount d G = k}) atTop
      (𝓝 (Real.exp (-crossPoissonMean a d) * (crossPoissonMean a d)^k/k.factorial)) := by
  have hmean : Tendsto (fun n : ℕ => evMean (criticalEdgeProb a d n) id
      (crossCandidates d (Fin n))) atTop (𝓝 (crossPoissonMean a d)) := by
    simp_rw [evMean_crossCandidates_eq_integral]
    exact tendsto_integral_crossCount ha hd
  have h := tendsto_graphCountMass_poisson (p := criticalEdgeProb a d)
    (fun _ => id) (fun n => crossCandidates d (Fin n))
    (fun _ E hE => crossCandidates_nondiag hE) hmean
    (tendsto_crossDependencyError_zero ha hd) k
  simpa [graphCountMass,graphEventCount_crossCandidates] using h


theorem crossPoissonMean_nonneg {a : ℝ} (ha : 0 ≤ a) (d : ℕ) :
    0 ≤ crossPoissonMean a d := div_nonneg (pow_nonneg ha _) (Nat.cast_nonneg _)

/-- Equivalently, convergence of every point probability to Mathlib's
Poisson measure on the natural numbers. -/
theorem tendsto_crossCount_poissonMeasure_mass {a : ℝ} {d : ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) (k : ℕ) :
    Tendsto (fun n : ℕ => (G(Fin n,criticalEdgeProb a d n)).real
      {G | crossCount d G = k}) atTop
      (𝓝 ((ProbabilityTheory.poissonMeasure
        (⟨crossPoissonMean a d,crossPoissonMean_nonneg ha d⟩ : NNReal)).real {k})) := by
  have h := ProbabilityTheory.poissonMeasure_real_singleton
    (⟨crossPoissonMean a d,crossPoissonMean_nonneg ha d⟩ : NNReal) k
  rw [h]
  exact tendsto_crossCount_poisson_mass ha hd k

end TopComb.RandomGraph
