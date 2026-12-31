import TopComb.Planar.SimpleDeltaWye
import TopComb.BannerComplexes.PseudomanifoldGraphs
import TopComb.Combinatorics.Pseudomanifold.Sphere
import Mathlib.Tactic

open TopComb Set
noncomputable section

namespace RandomThresholds.RootedWitnessBalance

variable {V : Type*} (G : SimpleGraph V)

/-- Contract a connected external set to an apex adjacent to a specified
    collection of retained vertices. -/
def coneGraph (S : Set V) (N : S → Prop) : SimpleGraph (Option S) where
  Adj a b := match a,b with
    | none, none => False
    | none, some v => N v
    | some v, none => N v
    | some v, some w => G.Adj v.1 w.1
  symm := ⟨by intro a b h; cases a <;> cases b <;> first | exact h | exact h.symm⟩
  loopless := ⟨by intro a h; cases a <;> first | exact h | exact h.ne rfl⟩

theorem coneGraph_minor (S C : Set V) (N : S → Prop)
    (hC : (G.induce C).Connected) (hdis : Disjoint S C)
    (hN : ∀ v : S, N v → ∃ c ∈ C, G.Adj v c) :
    IsMinorOf (coneGraph G S N) G := by
  let B : Option S → Set V := fun v => match v with
    | none => C
    | some v => {v.1}
  refine ⟨B, ?_, ?_, ?_⟩
  · intro v
    cases v
    · exact hC
    · exact connected_induce_singleton _
  · intro a b hab
    cases a <;> cases b
    · exact (hab rfl).elim
    · rename_i v
      exact disjoint_singleton_right.mpr fun h => disjoint_left.mp hdis v.2 h
    · rename_i v
      exact disjoint_singleton_left.mpr fun h => disjoint_left.mp hdis v.2 h
    · exact disjoint_singleton.mpr fun h => hab (congrArg some (Subtype.ext h))
  · intro a b h
    cases a <;> cases b
    · exact h.elim
    · obtain ⟨c,hc,hadj⟩ := hN _ h
      exact ⟨c,hc,_,rfl,hadj.symm⟩
    · obtain ⟨c,hc,hadj⟩ := hN _ h
      exact ⟨_,rfl,c,hc,hadj⟩
    · exact ⟨_,rfl,_,rfl,h⟩

theorem coneGraph_edge_lower [Finite V] (S : Set V) (N : S → Prop) :
    (G.induce S).edgeSet.ncard + ({v : S | N v} : Set S).ncard ≤
      (coneGraph G S N).edgeSet.ncard := by
  classical
  let f : (G.induce S).edgeSet ⊕ {v : S // N v} → (coneGraph G S N).edgeSet :=
    fun x => match x with
      | Sum.inl e => ⟨Sym2.map some e.1, by
          obtain ⟨⟨a,b⟩,hab⟩ := e
          exact hab⟩
      | Sum.inr v => ⟨s(none,some v.1),v.2⟩
  have hfi : Function.Injective f := by
    intro x y h
    cases x with
    | inl e =>
      cases y with
      | inl e' =>
        apply congrArg Sum.inl
        apply Subtype.ext
        exact Sym2.map.injective (f := some) (Option.some_injective _) (congrArg Subtype.val h)
      | inr v =>
        obtain ⟨⟨a,b⟩,hab⟩ := e
        have he : s(some a,some b) = s(none,some v.1) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at he
        rcases he with h | h <;> simp_all
    | inr v =>
      cases y with
      | inl e =>
        obtain ⟨⟨a,b⟩,hab⟩ := e
        have he : s(none,some v.1) = s(some a,some b) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at he
        rcases he with h | h <;> simp_all
      | inr v' =>
        have he : s(none,some v.1) = s(none,some v'.1) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at he
        rcases he with he | he
        · exact congrArg Sum.inr (Subtype.ext (Option.some_injective _ he.2))
        · simp at he
  have h := Nat.card_le_card_of_injective f hfi
  rw [Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
  exact h

/-- A connected subset of the complement has its full external neighborhood
    inside the retained set, and this neighborhood has at least four vertices
    under genuine four-vertex connectivity. -/
theorem external_component_neighbors [Finite V] (hG : G.IsVertexConnected 4)
    (S : Set V) (hS : 4 ≤ S.ncard) (hne : S ≠ univ) :
    ∃ C : Set V, (G.induce C).Connected ∧ Disjoint S C ∧
      4 ≤ ({v : S | ∃ c ∈ C, G.Adj v c} : Set S).ncard := by
  classical
  obtain ⟨u,hu⟩ : ∃ u, u ∉ S := by
    by_contra! h
    exact hne (eq_univ_of_forall h)
  let u0 : (Sᶜ : Set V) := ⟨u,hu⟩
  let C : Set V := {x | ∃ hx : x ∈ Sᶜ, (G.induce Sᶜ).Reachable u0 ⟨x,hx⟩}
  have hC : (G.induce C).Connected := by
    refine connected_induce_iff.2 ⟨⟨u,hu,.refl _⟩, fun x hx R hxR hR z hz => ?_⟩
    obtain ⟨hxS,hx⟩ := hx
    obtain ⟨hzS,hz⟩ := hz
    refine (mem_of_reachable (hx.symm.trans hz) (X := {y | y.1 ∈ C ∧ y.1 ∈ R}) ?_
      ⟨⟨hxS,hx⟩,hxR⟩).2
    rintro a ⟨⟨haS,ha⟩,haR⟩ b hab
    have hb : b.1 ∈ C := ⟨b.2,ha.trans (SimpleGraph.Adj.reachable hab)⟩
    exact ⟨hb,hR a ⟨haS,ha⟩ haR b hb hab⟩
  let N : Set V := {x | x ∈ S ∧ ∃ c ∈ C,G.Adj x c}
  have hNS : N ⊆ S := fun x hx => hx.1
  have hNcount : N.ncard = ({v : S | ∃ c ∈ C,G.Adj v c} : Set S).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun v := ⟨⟨v.1,v.2.1⟩,v.2.2⟩
        invFun v := ⟨v.1.1,v.1.2,v.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
  refine ⟨C,hC,disjoint_left.mpr fun x hx hcx => hcx.1 hx,?_⟩
  rw [← hNcount]
  by_contra! hsmall
  have hNsmall : N.encard < 4 := by
    rw [← (toFinite N).cast_ncard_eq]
    exact_mod_cast hsmall
  have hall := mem_or_mem_of_isVertexConnected hG (S := N) (X := C) hNsmall ⟨u,hu,.refl _⟩
    (disjoint_left.mpr fun x hx hxN => hx.1 hxN.1) (by
      rintro x ⟨hxS,hx⟩ y hxy
      by_cases hy : y ∈ S
      · exact Or.inr ⟨hy,x,⟨hxS,hx⟩,hxy.symm⟩
      · exact Or.inl ⟨hy,hx.trans (SimpleGraph.Adj.reachable (G := G.induce Sᶜ) hxy)⟩)
  have hSN : S ⊆ N := fun x hx => (hall x).resolve_left fun hc => hc.1 hx
  exact (not_le_of_gt hsmall) (hS.trans (Set.ncard_le_ncard hSN))

/-- Every proper vertex-induced subgraph on at least four vertices of a
    four-connected planar graph is strictly below the maximal planar edge
    count.  The proof contracts an outside component with at least four
    neighbors; the augmented induced graph is a genuine minor. -/
theorem strict_induced_planar [Finite V] (hplan : IsPlanarGraph G) (hconn : G.IsVertexConnected 4)
    (S : Set V) (hS : 4 ≤ S.ncard) (hne : S ≠ univ) :
    (G.induce S).edgeSet.ncard + 7 ≤ 3 * S.ncard := by
  classical
  obtain ⟨C,hC,hdis,hN⟩ := external_component_neighbors G hconn S hS hne
  let N : S → Prop := fun v => ∃ c ∈ C,G.Adj v c
  have hm := coneGraph_minor G S C N hC hdis (fun _ h => h)
  let := Fintype.ofFinite S
  have hc : Nat.card (Option S) = S.ncard + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hbound := hplan.ncard_edgeSet_minor_add_six_le hm (by omega)
  have he := coneGraph_edge_lower G S N
  rw [hc] at hbound
  change 4 ≤ ({v : S | N v} : Set S).ncard at hN
  omega


/-- Exact rooted balance with a concrete partition of the chosen graph edges
    into exposed and unexposed tests.  Three fixed vertices are the two poles
    and starting state; their exposed triangle includes the auxiliary pole
    diagonal in the augmented planar graph. -/
theorem rooted_balance_from_edge_partition [Finite V]
    (hplan : IsPlanarGraph G) (hconn : G.IsVertexConnected 4)
    (S : Set V) (hS : 3 ≤ S.ncard)
    (X U : Set (Sym2 S))
    (hX : X ⊆ (G.induce S).edgeSet) (hU : U ⊆ (G.induce S).edgeSet)
    (hd : Disjoint X U)
    (hroot : S.ncard = 3 → 3 ≤ X.ncard) :
    (U.ncard : ℤ) ≤ 3 * (S.ncard : ℤ) - 6 - (X.ncard : ℤ) ∧
      ((U.ncard : ℤ) = 3 * (S.ncard : ℤ) - 6 - (X.ncard : ℤ) →
        (S.ncard = 3 ∧ U = ∅) ∨ (S = univ ∧ X ∪ U = (G.induce S).edgeSet)) := by
  have hE : (X ∪ U).ncard ≤ (G.induce S).edgeSet.ncard :=
    Set.ncard_le_ncard (union_subset hX hU)
  rw [Set.ncard_union_eq hd] at hE
  have hb := hplan.ncard_edgeSet_minor_add_six_le (isMinorOf_induce (G := G) S)
    (Nat.card_coe_set_eq S ▸ hS)
  rw [Nat.card_coe_set_eq] at hb
  constructor
  · omega
  · intro heq
    by_cases h3 : S.ncard = 3
    · left
      refine ⟨h3,?_⟩
      have hh := hroot h3
      have hU0 : U.ncard = 0 := by omega
      exact (Set.ncard_eq_zero (toFinite U)).mp hU0
    · right
      have h4 : 4 ≤ S.ncard := by omega
      have hfull : S = univ := by
        by_contra hne
        have hstrict := strict_induced_planar G hplan hconn S h4 hne
        omega
      refine ⟨hfull,?_⟩
      apply Set.eq_of_subset_of_ncard_le (union_subset hX hU)
      rw [Set.ncard_union_eq hd]
      omega

section Exposure

open Finset BigOperators

variable {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v x z : W)

def freeVertices : Finset W := Finset.univ.filter fun u => u ≠ v ∧ u ≠ x ∧ u ≠ z

def rootEdges : Finset (Sym2 W) := {s(v,x), s(v,z), s(x,z)}

def exposureFrom (p : W) : Finset (Sym2 W) :=
  ((freeVertices v x z).filter (H.Adj p)).image fun u => s(p,u)

def exposedEdges : Finset (Sym2 W) :=
  rootEdges v x z ∪ exposureFrom H v x z v ∪ exposureFrom H v x z x

def freeWeight : ℤ := ∑ u ∈ freeVertices v x z,
  (3 - (if H.Adj v u then 1 else 0) - (if H.Adj x u then 1 else 0) : ℤ)

theorem card_freeVertices (hvx : v ≠ x) (hvz : v ≠ z) (hxz : x ≠ z) :
    (freeVertices v x z).card + 3 = Fintype.card W := by
  classical
  have hh : freeVertices v x z = Finset.univ \ {v,x,z} := by
    ext u
    simp [freeVertices, not_or]
  rw [hh, card_sdiff_of_subset (Finset.subset_univ _)]
  have hcard : ({v,x,z} : Finset W).card = 3 := by simp [hvx,hvz,hxz]
  rw [hcard, card_univ]
  have hle := Finset.card_le_card (Finset.subset_univ ({v,x,z} : Finset W))
  rw [hcard, card_univ] at hle
  omega

omit [Fintype W] in theorem card_rootEdges (hvx : v ≠ x) (hvz : v ≠ z) (hxz : x ≠ z) :
    (rootEdges v x z).card = 3 := by
  classical
  have h1 : s(v,x) ≠ s(v,z) := by
    rw [ne_eq, Sym2.eq_iff]; simp [hvz,hxz,Ne.symm hvx]
  have h2 : s(v,x) ≠ s(x,z) := by
    rw [ne_eq, Sym2.eq_iff]; simp [hvx,hvz,hxz]
  have h3 : s(v,z) ≠ s(x,z) := by
    rw [ne_eq, Sym2.eq_iff]; simp [hvx,hvz,Ne.symm hxz]
  simp [rootEdges,h1,h2,h3]

theorem card_exposureFrom (p : W) :
    (exposureFrom H v x z p).card =
      ((freeVertices v x z).filter (H.Adj p)).card := by
  classical
  unfold exposureFrom
  apply Finset.card_image_of_injective
  intro a b h
  rcases Sym2.eq_iff.mp h with h | h
  · exact h.2
  · exact h.2.trans h.1

theorem disjoint_root_exposure (p : W) :
    Disjoint (rootEdges v x z) (exposureFrom H v x z p) := by
  classical
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he'
  have hne : u ≠ v ∧ u ≠ x ∧ u ≠ z := by simpa [freeVertices] using (Finset.mem_filter.mp hu).1
  have hmem : s(p,u) = s(v,x) ∨ s(p,u) = s(v,z) ∨ s(p,u) = s(x,z) := by
    simpa [rootEdges] using he
  rcases hmem with h | h | h
  all_goals
    rcases Sym2.eq_iff.mp h with h | h <;>
      first | exact hne.1 h.2 | exact hne.2.1 h.2 | exact hne.2.2 h.2

theorem disjoint_exposure (hvx : v ≠ x) :
    Disjoint (exposureFrom H v x z v) (exposureFrom H v x z x) := by
  classical
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨w,hw,heq⟩ := Finset.mem_image.mp he'
  have hne : u ≠ v ∧ u ≠ x ∧ u ≠ z := by simpa [freeVertices] using (Finset.mem_filter.mp hu).1
  rcases Sym2.eq_iff.mp heq with h | h
  · exact hvx h.1.symm
  · exact hne.2.1 h.1.symm

theorem card_exposedEdges (hvx : v ≠ x) (hvz : v ≠ z) (hxz : x ≠ z) :
    (exposedEdges H v x z).card = 3 +
      ((freeVertices v x z).filter (H.Adj v)).card +
      ((freeVertices v x z).filter (H.Adj x)).card := by
  unfold exposedEdges
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨disjoint_root_exposure H v x z x, disjoint_exposure H v x z hvx⟩),
    card_union_of_disjoint (disjoint_root_exposure H v x z v),
    card_rootEdges v x z hvx hvz hxz, card_exposureFrom, card_exposureFrom]

theorem freeWeight_eq (hvx : v ≠ x) (hvz : v ≠ z) (hxz : x ≠ z) :
    freeWeight H v x z = 3 * (Fintype.card W : ℤ) - 6 -
       ((exposedEdges H v x z).card : ℤ) := by
  classical
  have hc := card_freeVertices v x z hvx hvz hxz
  rw [card_exposedEdges H v x z hvx hvz hxz]
  unfold freeWeight
  rw [sum_sub_distrib, sum_sub_distrib, sum_const]
  have h1 : (∑ u ∈ freeVertices v x z, if H.Adj v u then (1:ℤ) else 0) =
      (((freeVertices v x z).filter (H.Adj v)).card : ℤ) := by
    rw [← sum_filter]
    simp
  have h2 : (∑ u ∈ freeVertices v x z, if H.Adj x u then (1:ℤ) else 0) =
      (((freeVertices v x z).filter (H.Adj x)).card : ℤ) := by
    rw [← sum_filter]
    simp
  rw [h1,h2]
  simp only [nsmul_eq_mul]
  push_cast
  omega

theorem exposed_subset_edges (hvx : H.Adj v x) (hvz : H.Adj v z) (hxz : H.Adj x z) :
    (↑(exposedEdges H v x z) : Set (Sym2 W)) ⊆ H.edgeSet := by
  classical
  intro e he
  simp only [Finset.mem_coe, exposedEdges, Finset.mem_union] at he
  rcases he with (he | he) | he
  · simp only [rootEdges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> assumption
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hu).2
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hu).2


end Exposure

/-- The full rooted strict-balance inequality for vertex-overlaps in the
    augmented capped graph, with actual exposed-edge set and sum of
    the vertex weights 3 minus the number of pole adjacencies. -/
theorem rooted_overlap_balance [Finite V]
    (hplan : IsPlanarGraph G) (hconn : G.IsVertexConnected 4)
    (S : Set V) [Fintype S] [DecidableEq S] [DecidableRel (G.induce S).Adj]
    (v x z : S) (hvx : (G.induce S).Adj v x)
    (hvz : (G.induce S).Adj v z) (hxz : (G.induce S).Adj x z)
    (U : Set (Sym2 S)) (hU : U ⊆ (G.induce S).edgeSet)
    (hd : Disjoint (↑(exposedEdges (G.induce S) v x z) : Set (Sym2 S)) U) :
    (U.ncard : ℤ) ≤ freeWeight (G.induce S) v x z ∧
      ((U.ncard : ℤ) = freeWeight (G.induce S) v x z →
        (S.ncard = 3 ∧ U = ∅) ∨
        (S = univ ∧ (↑(exposedEdges (G.induce S) v x z) : Set (Sym2 S)) ∪ U =
          (G.induce S).edgeSet)) := by
  have h := card_freeVertices v x z hvx.ne hvz.ne hxz.ne
  have hc : Fintype.card S = S.ncard := (Nat.card_eq_fintype_card (α := S)).symm.trans (Nat.card_coe_set_eq S)
  have hS : 3 ≤ S.ncard := by omega
  rw [freeWeight_eq _ _ _ _ hvx.ne hvz.ne hxz.ne, hc, ← Set.ncard_coe_finset]
  apply rooted_balance_from_edge_partition G hplan hconn S hS _ U
    (exposed_subset_edges _ _ _ _ hvx hvz hxz) hU hd
  intro _
  rw [Set.ncard_coe_finset,card_exposedEdges _ _ _ _ hvx.ne hvz.ne hxz.ne]
  omega



section SphereConnectivity

open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.BannerComplexes

variable {ι : Type*} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)

/-- A triangulated two-sphere on at least five vertices, all of whose
    three-cliques are faces, has a genuinely four-connected graph.
    We use the verified banner pseudomanifold connectivity theorem; the
    excluded tetrahedral sphere is the only obstruction to the banner
    condition after the missing-triangle hypothesis. -/
theorem four_connected_sphere_of_no_missing_triangles
    (hK : K.IsCombinatorialSphere 2)
    (hV : 4 < (Rigidity.vertices K).ncard)
    (htri : ∀ T : Finset ι, T.card = 3 →
      (∀ a ∈ T, ∀ b ∈ T, ({a,b} : Finset ι) ∈ K) → T ∈ K) :
    (K.oneSkeleton.induce (Rigidity.vertices K)).IsVertexConnected 4 := by
  have hb : IsPureBanner K 2 := by
    refine ⟨fun W hW _ hcard => htri W hcard hW, ?_⟩
    intro T hT hle
    have htet : (simplexBoundary T).IsCombinatorialSphere 2 :=
      isCombinatorialSphere_simplexBoundary hT
    have heq : simplexBoundary T = K :=
      eq_of_le_of_isCombinatorialSphere hle htet hK
    have hvT : Rigidity.vertices K ⊆ (T : Set ι) := by
      intro a ha
      have h : ({a} : Finset ι) ∈ K := ha
      rw [← heq] at h
      exact (mem_simplexBoundary.mp h).2.1 (Finset.mem_singleton_self a)
    have hle := Set.ncard_le_ncard hvT T.finite_toSet
    rw [Set.ncard_coe_finset,hT] at hle
    omega
  have h := isVertexConnected_of_isPseudomanifold (K := K) (n := 2) (by decide)
    hK.finite_faces hK.isPseudomanifold
    (isClosedWeakPseudomanifold_iff.mp hK.isClosedWeakPseudomanifold).2 hK.ne_bot
  have h0 := (pureBannerNumber_eq_zero_iff (card_le_of_isPure hK.isPure)).mpr (Or.inl hb)
  rw [h0] at h
  exact h


section Quadrangle

open Finset

variable (D : PreAbstractSimplicialComplex ι) (v x z w : ι)

/-- Closing the quadrangular boundary by the exterior pole diagonal and its
    two incident exterior triangles. -/
def cappedQuadrangle : PreAbstractSimplicialComplex ι :=
  D ⊔ simplex {v,x,z} ⊔ simplex {v,x,w}

theorem capped_mem_iff (F : Finset ι) :
    F ∈ cappedQuadrangle D v x z w ↔
      F ∈ D ∨ (F.Nonempty ∧ F ⊆ {v,x,z}) ∨ (F.Nonempty ∧ F ⊆ {v,x,w}) := by
  simp [cappedQuadrangle, mem_sup, mem_simplex, or_assoc]

/-- No missing triangle is created by capping an irreducible undecomposable
    quadrangle.  The only new edge is the pole diagonal, and the only vertices
    joined to both poles in the old disk are the two other boundary vertices. -/
theorem capped_no_missing_triangles
    (hvz : ({v,z} : Finset ι) ∈ D) (hxz : ({x,z} : Finset ι) ∈ D)
    (hvw : ({v,w} : Finset ι) ∈ D) (hxw : ({x,w} : Finset ι) ∈ D)
    (hNoBoth : ∀ y, ({v,y} : Finset ι) ∈ D → ({x,y} : Finset ι) ∈ D → y=z ∨ y=w)
    (htri : ∀ T : Finset ι, T.card = 3 →
      (∀ a ∈ T, ∀ b ∈ T, ({a,b} : Finset ι) ∈ D) → T ∈ D)
    (hvx : v ≠ x)
    (T : Finset ι) (hT : T.card = 3)
    (hclique : ∀ a ∈ T, ∀ b ∈ T, ({a,b} : Finset ι) ∈ cappedQuadrangle D v x z w) :
    T ∈ cappedQuadrangle D v x z w := by
  classical
  by_cases hv : v ∈ T
  · by_cases hx : x ∈ T
    · have hpair : ({v,x} : Finset ι) ⊆ T := Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hx)
      have hproper : ({v,x} : Finset ι) ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hpair,?_⟩
        intro he
        have hc := congrArg Finset.card he
        simp [hvx,hT] at hc
      obtain ⟨y,hy,hy'⟩ := Finset.exists_of_ssubset hproper
      have hyv : y ≠ v := fun he => hy' (by simp [he])
      have hyx : y ≠ x := fun he => hy' (by simp [he])
      have hY : ({v,x,y} : Finset ι) = T := by
        apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hv (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)))
        rw [hT]
        simp [hvx,Ne.symm hyv,Ne.symm hyx]
      by_cases hyz : y=z
      · exact (capped_mem_iff D v x z w T).mpr (Or.inr (Or.inl
          ⟨Finset.card_pos.mp (by omega), by rw [← hY,hyz]⟩))
      by_cases hyw : y=w
      · exact (capped_mem_iff D v x z w T).mpr (Or.inr (Or.inr
          ⟨Finset.card_pos.mp (by omega), by rw [← hY,hyw]⟩))
      have hvy : ({v,y} : Finset ι) ∈ D := by
        rcases (capped_mem_iff D v x z w _).mp (hclique v hv y hy) with h | h | h
        · exact h
        · have hh := h.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self y)))
          simp [hyv,hyx,hyz] at hh
        · have hh := h.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self y)))
          simp [hyv,hyx,hyw] at hh
      have hxy : ({x,y} : Finset ι) ∈ D := by
        rcases (capped_mem_iff D v x z w _).mp (hclique x hx y hy) with h | h | h
        · exact h
        · have hh := h.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self y)))
          simp [hyv,hyx,hyz] at hh
        · have hh := h.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self y)))
          simp [hyv,hyx,hyw] at hh
      exact ((hNoBoth y hvy hxy).elim hyz hyw).elim
    · apply (capped_mem_iff D v x z w T).mpr
      left
      apply htri T hT
      intro a ha b hb
      rcases (capped_mem_iff D v x z w _).mp (hclique a ha b hb) with h | h | h
      · exact h
      · refine (D.isRelLowerSet_faces hvz).2 (fun u hu => ?_) h.1
        have huT : u ∈ T := (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hu
        have hh := h.2 hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
        rcases hh with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hx huT)
        · exact Or.inr rfl
      · refine (D.isRelLowerSet_faces hvw).2 (fun u hu => ?_) h.1
        have huT : u ∈ T := (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hu
        have hh := h.2 hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
        rcases hh with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hx huT)
        · exact Or.inr rfl
  · apply (capped_mem_iff D v x z w T).mpr
    left
    apply htri T hT
    intro a ha b hb
    rcases (capped_mem_iff D v x z w _).mp (hclique a ha b hb) with h | h | h
    · exact h
    · refine (D.isRelLowerSet_faces hxz).2 (fun u hu => ?_) h.1
      have huT : u ∈ T := (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hu
      have hh := h.2 hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
      rcases hh with rfl | rfl | rfl
      · exact False.elim (hv huT)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · refine (D.isRelLowerSet_faces hxw).2 (fun u hu => ?_) h.1
      have huT : u ∈ T := (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hu
      have hh := h.2 hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
      rcases hh with rfl | rfl | rfl
      · exact False.elim (hv huT)
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem capped_four_connected
    (hSphere : (cappedQuadrangle D v x z w).IsCombinatorialSphere 2)
    (hV : 4 < (Rigidity.vertices (cappedQuadrangle D v x z w)).ncard)
    (hvz : ({v,z} : Finset ι) ∈ D) (hxz : ({x,z} : Finset ι) ∈ D)
    (hvw : ({v,w} : Finset ι) ∈ D) (hxw : ({x,w} : Finset ι) ∈ D)
    (hNoBoth : ∀ y, ({v,y} : Finset ι) ∈ D → ({x,y} : Finset ι) ∈ D → y=z ∨ y=w)
    (htri : ∀ T : Finset ι, T.card = 3 →
      (∀ a ∈ T, ∀ b ∈ T, ({a,b} : Finset ι) ∈ D) → T ∈ D)
    (hvx : v ≠ x) :
    ((cappedQuadrangle D v x z w).oneSkeleton.induce
      (Rigidity.vertices (cappedQuadrangle D v x z w))).IsVertexConnected 4 :=
  four_connected_sphere_of_no_missing_triangles _ hSphere hV
    (capped_no_missing_triangles D v x z w hvz hxz hvw hxw hNoBoth htri hvx)

end Quadrangle
end SphereConnectivity

end RandomThresholds.RootedWitnessBalance
