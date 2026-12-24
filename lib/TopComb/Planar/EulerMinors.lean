module

public import TopComb.Planar.Faces
public import TopComb.Planar.EulerForests

@[expose] public section

/-!
# The number of edges of minors of plane graphs

Let a finite multigraph be drawn in a plane without self-intersections, and let the simple graph
`H` with `v ≥ 1` vertices and `e` edges be a minor of its underlying simple graph.

* `TopComb.GraphDrawing.ncard_edgeSet_of_isMinorOf`: if `H` has no cycle of length less than `g`,
  then `e < v` or `g (e + 2) ≤ 2 e + g v`, that is, `(g - 2) e ≤ g (v - 2)`.
* `TopComb.GraphDrawing.ncard_edgeSet_add_six_le`: `e ≤ 3 v - 6` for `v ≥ 3`.
* `TopComb.GraphDrawing.ncard_edgeSet_add_four_le`: `e ≤ 2 v - 4` for `v ≥ 3` if `H` has no
  triangles.

**Proof.** No contraction is carried out in the plane. Let `T` be a forest of `G` that spans the
branch sets of `H`, and `Y` a set of edges of `G` with one edge for each edge of `H`. The drawing of
the edges `T ∪ Y` has `f = e - v + 1 + c` regions, `c` the number of components of `H`. A set of
fewer than `g` edges of `Y` forms with `T` a forest, so that each region is bordered by at least `g`
edges of `Y` if there are two regions or more; and every edge borders at most two regions
(`TopComb.GraphDrawing.mul_ncard_regions_le`).
-/

noncomputable section

open Set Topology

namespace TopComb

universe u v w

/-- Every graph is a minor of itself. -/
theorem isMinorOf_refl {V : Type*} (G : SimpleGraph V) : IsMinorOf G G := by
  refine ⟨fun v => {v}, fun v => ?_, fun v v' h => disjoint_singleton.2 h, fun v v' h =>
    ⟨v, rfl, v', rfl, h⟩⟩
  have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
  exact ⟨fun x y => Subsingleton.elim x y ▸ .refl _⟩

variable {V : Type u} {E : Type v} {ends : E → Sym2 V}

/-- Vertices of a set that induces a connected subgraph are joined by any set of edges that joins
the ends of all edges inside the set. -/
theorem reachable_of_induce_connected {B : Set V} {T : Set E}
    (hB : ((edgeGraph ends univ).induce B).Connected)
    (hT : ∀ e, (∀ v ∈ ends e, v ∈ B) → ∀ x ∈ ends e, ∀ y ∈ ends e,
      (edgeGraph ends T).Reachable x y) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    (edgeGraph ends T).Reachable x y := by
  obtain ⟨p⟩ := hB.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  suffices ∀ a b : B, ((edgeGraph ends univ).induce B).Walk a b →
      (edgeGraph ends T).Reachable a.1 b.1 from this _ _ p
  intro a b p
  induction p with
  | nil => exact .refl _
  | @cons a c b h p ih =>
    obtain ⟨⟨e, -, he⟩, -⟩ := edgeGraph_adj.1 h
    refine (hT e ?_ _ (he ▸ Sym2.mem_mk_left _ _) _ (he ▸ Sym2.mem_mk_right _ _)).trans ih
    rw [he]
    intro v hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    exacts [a.2, c.2]

namespace GraphDrawing

variable {X : Type w} [TopologicalSpace X] {S : Set E} [Finite V]

/-- A finite drawing in the plane has at least one region. -/
theorem one_le_ncard_regions (h : X ≃ₜ ℂ) (D : GraphDrawing ends X) (hS : S.Finite) :
    1 ≤ (D.regions S).ncard := by
  refine (ncard_pos (D.ncard_regions h hS).1).2 (Nonempty.image _ ?_)
  rw [nonempty_compl]
  intro hu
  have := isCompact_univ_iff.1 (hu ▸ D.isCompact_support hS)
  have := h.compactSpace
  exact noncompact_univ ℂ isCompact_univ

/-- **The number of edges of a minor of a plane graph.** Let a finite multigraph be drawn in a plane
without self-intersections, and let `H` be a simple graph with `v ≥ 1` vertices and `e` edges that
is a minor of its underlying simple graph and has no cycle of length less than `g`. Then `e < v` or
`g (e + 2) ≤ 2 e + g v`. -/
theorem ncard_edgeSet_of_isMinorOf [Finite E] (h : X ≃ₜ ℂ) (D : GraphDrawing ends X)
    {W : Type*} [Finite W] [Nonempty W] {H : SimpleGraph W}
    (hH : IsMinorOf H (edgeGraph ends univ)) {g : ℕ} (hg : (g : ℕ∞) ≤ H.egirth) :
    H.edgeSet.ncard < Nat.card W ∨
      g * (H.edgeSet.ncard + 2) ≤ 2 * H.edgeSet.ncard + g * Nat.card W := by
  classical
  obtain ⟨B, hBc, hBd, hBe⟩ := hH
  have hBu {v : V} {w w' : W} (hv : v ∈ B w) (hv' : v ∈ B w') : w = w' := by
    by_contra hne
    exact disjoint_left.1 (hBd hne) hv hv'
  -- the vertices outside of the branch sets
  let Out : Set V := {v | ∀ w, v ∉ B w}
  -- the label of a vertex: its branch set, or the vertex itself
  let lab : V → W ⊕ V := fun v => if hv : ∃ w, v ∈ B w then .inl hv.choose else .inr v
  have hlab {v : V} {w : W} : lab v = .inl w ↔ v ∈ B w := by
    by_cases hv : ∃ w, v ∈ B w
    · simp only [lab, dite_eq_left hv, Sum.inl.injEq]
      exact ⟨fun h => h ▸ hv.choose_spec, fun h => hBu hv.choose_spec h⟩
    · simp only [lab, dite_eq_right hv, reduceCtorEq, false_iff]
      exact fun h => hv ⟨w, h⟩
  have hlabOut {v : V} (hv : v ∈ Out) : lab v = .inr v :=
    dite_eq_right fun ⟨w, hw⟩ => hv w hw
  let b : W → V := fun w => (hBc w).nonempty.some
  have hb (w : W) : b w ∈ B w := (hBc w).nonempty.some.2
  -- a forest that spans the branch sets
  obtain ⟨T, hTS, hTf, hTr⟩ :=
    exists_spanning_forest (ends := ends) {e | ∃ w, ∀ v ∈ ends e, v ∈ B w}
  have hTB {w : W} {x y : V} (hx : x ∈ B w) (hy : y ∈ B w) : (edgeGraph ends T).Reachable x y :=
    reachable_of_induce_connected (hBc w) (fun e he => hTr e ⟨w, he⟩) hx hy
  have hTlab {x y : V} (hxy : (edgeGraph ends T).Reachable x y) : lab x = lab y :=
    rel_of_reachable (Setoid.ker lab) (fun e he x hx y hy => by
      obtain ⟨w, hw⟩ := hTS he
      exact (hlab.2 (hw x hx)).trans (hlab.2 (hw y hy)).symm) hxy
  have hcT : numComponents ends T = Nat.card W + Out.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_sum]
    refine (Nat.card_congr (Equiv.ofBijective (fun q : W ⊕ Out =>
      (edgeGraph ends T).connectedComponentMk (q.elim b Subtype.val)) ⟨?_, ?_⟩)).symm
    · intro q q' hq
      have hq := hTlab (SimpleGraph.ConnectedComponent.eq.1 hq)
      rcases q with w | v <;> rcases q' with w' | v' <;>
        simp only [Sum.elim_inl, Sum.elim_inr, hlab.2 (hb _), hlabOut (Subtype.prop _),
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hq
      · rw [hq]
      · rw [Subtype.ext hq]
    · refine fun c => c.ind fun v => ?_
      by_cases hv : ∃ w, v ∈ B w
      · obtain ⟨w, hw⟩ := hv
        exact ⟨.inl w, SimpleGraph.ConnectedComponent.eq.2 (hTB (hb w) hw)⟩
      · exact ⟨.inr ⟨v, fun w hw => hv ⟨w, hw⟩⟩, rfl⟩
  -- one edge for every edge of `H`
  have hφ (x : H.edgeSet) : ∃ e, (ends e).map lab = x.1.map .inl := by
    obtain ⟨⟨w, w'⟩, hx⟩ := x
    obtain ⟨v, hv, v', hv', ha⟩ := hBe w w' hx
    obtain ⟨⟨e, -, he⟩, -⟩ := edgeGraph_adj.1 ha
    refine ⟨e, ?_⟩
    rw [he, Sym2.map_mk, hlab.2 hv, hlab.2 hv']
    rfl
  choose φ hφ using hφ
  have hφinj : Function.Injective φ := fun x y hxy =>
    Subtype.ext (Sym2.map.injective Sum.inl_injective ((hφ x).symm.trans (hxy ▸ hφ y)))
  have hφend {x : H.edgeSet} {w : W} (hw : w ∈ x.1) : ∃ v ∈ ends (φ x), v ∈ B w := by
    have : (.inl w : W ⊕ V) ∈ (ends (φ x)).map lab := by
      rw [hφ]
      exact Sym2.mem_map.2 ⟨w, hw, rfl⟩
    obtain ⟨v, hv, hv'⟩ := Sym2.mem_map.1 this
    exact ⟨v, hv, hlab.1 hv'⟩
  have hφend' {x : H.edgeSet} {v : V} (hv : v ∈ ends (φ x)) : ∃ w, v ∈ B w := by
    have : lab v ∈ x.1.map (.inl : W → W ⊕ V) := hφ x ▸ Sym2.mem_map.2 ⟨v, hv, rfl⟩
    obtain ⟨w, -, hw⟩ := Sym2.mem_map.1 this
    exact ⟨w, hlab.1 hw.symm⟩
  have hφT (x : H.edgeSet) : φ x ∉ T := fun hx => by
    obtain ⟨w, hw⟩ := hTS hx
    have hall : ∀ w' ∈ x.1, w' = w := fun w' hw' => by
      obtain ⟨v, hv, hv'⟩ := hφend hw'
      exact hBu hv' (hw v hv)
    obtain ⟨⟨a, c⟩, hac⟩ := x
    exact H.ne_of_adj hac ((hall a (Sym2.mem_mk_left _ _)).trans
      (hall c (Sym2.mem_mk_right _ _)).symm)
  set Y := range φ
  have hYT : Disjoint Y T := disjoint_left.2 (by rintro _ ⟨x, rfl⟩; exact hφT x)
  have hYcard : Y.ncard = H.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_range_of_injective hφinj
  have hSY : (T ∪ Y) \ T = Y := by
    rw [union_sdiff_left, hYT.sdiff_eq_left]
  have hScard : (T ∪ Y).ncard = T.ncard + Y.ncard := ncard_union_eq hYT.symm
  -- few edges of `Y` form a forest with `T`
  have hforest : ∀ Z ⊆ (T ∪ Y) \ T, Z.ncard < g →
      (T ∪ Z).ncard + numComponents ends (T ∪ Z) ≤ Nat.card V := by
    intro Z hZ hlt
    rw [hSY] at hZ
    have hZ'card : (φ ⁻¹' Z).ncard = Z.ncard := ncard_preimage_of_injective_subset_range hφinj hZ
    have h₁ := ncard_add_card_components_le_of_lt_egirth (G := H) (Z := φ ⁻¹' Z)
      (lt_of_lt_of_le (by rw [hZ'card]; exact_mod_cast hlt) hg)
    set G' := edgeGraph (Subtype.val : H.edgeSet → Sym2 W) (φ ⁻¹' Z)
    have hbr {w w' : W} (hw : G'.Reachable w w') :
        (edgeGraph ends (T ∪ Z)).Reachable (b w) (b w') :=
      rel_of_reachable ((edgeGraph ends (T ∪ Z)).reachableSetoid.comap b)
        (fun x hx w hw w' hw' => by
          obtain ⟨v, hv, hvw⟩ := hφend hw
          obtain ⟨v', hv', hvw'⟩ := hφend hw'
          have hle := edgeGraph_mono (ends := ends) (subset_union_left : T ⊆ T ∪ Z)
          exact ((hTB (hb w) hvw).mono hle).trans ((reachable_of_mem_ends
            (Or.inr hx : φ x ∈ T ∪ Z) hv hv').trans ((hTB hvw' (hb w')).mono hle))) hw
    have h₂ : numComponents ends (T ∪ Z) ≤ Nat.card G'.ConnectedComponent + Out.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_sum]
      refine Nat.card_le_card_of_surjective (fun q : G'.ConnectedComponent ⊕ Out =>
        (edgeGraph ends (T ∪ Z)).connectedComponentMk
          (q.elim (fun κ => b κ.nonempty_supp.some) Subtype.val)) fun c => c.ind fun v => ?_
      by_cases hv : ∃ w, v ∈ B w
      · obtain ⟨w, hw⟩ := hv
        refine ⟨.inl (G'.connectedComponentMk w), SimpleGraph.ConnectedComponent.eq.2 ?_⟩
        refine (hbr (SimpleGraph.ConnectedComponent.eq.1
          (G'.connectedComponentMk w).nonempty_supp.some_mem)).trans ?_
        exact (hTB (hb w) hw).mono (edgeGraph_mono subset_union_left)
      · exact ⟨.inr ⟨v, fun w hw => hv ⟨w, hw⟩⟩, rfl⟩
    have h₃ := ncard_union_le T Z
    have h₁ : (φ ⁻¹' Z).ncard + Nat.card G'.ConnectedComponent ≤ Nat.card W := h₁
    lia
  -- the components of the chosen subgraph
  have hcS : Out.ncard + 1 ≤ numComponents ends (T ∪ Y) := by
    let l : V → Option V := fun v => if v ∈ Out then some v else none
    have hl {x y : V} (hxy : (edgeGraph ends (T ∪ Y)).Reachable x y) : l x = l y := by
      refine rel_of_reachable (Setoid.ker l) (fun e he x hx y hy => ?_) hxy
      have hnone {v : V} (hv : v ∈ ends e) : l v = none := by
        refine ite_eq_right fun hv' => ?_
        rcases he with he | ⟨x, rfl⟩
        · obtain ⟨w, hw⟩ := hTS he
          exact hv' w (hw v hv)
        · obtain ⟨w, hw⟩ := hφend' hv
          exact hv' w hw
      exact (hnone hx).trans (hnone hy).symm
    obtain ⟨w₀⟩ := ‹Nonempty W›
    rw [← Nat.card_coe_set_eq, ← Finite.card_option]
    refine Nat.card_le_card_of_injective (fun q : Option Out =>
      (edgeGraph ends (T ∪ Y)).connectedComponentMk (q.elim (b w₀) Subtype.val)) fun q q' hq => ?_
    have hq := hl (SimpleGraph.ConnectedComponent.eq.1 hq)
    have h₀ : l (b w₀) = none := ite_eq_right fun h => h w₀ (hb w₀)
    have h₁ (v : Out) : l v = some v.1 := ite_eq_left v.2
    rcases q with _ | v <;> rcases q' with _ | v' <;>
      simp only [Option.elim_none, Option.elim_some, h₀, h₁, Option.some.injEq,
        reduceCtorEq] at hq
    · rfl
    · rw [Subtype.ext hq]
  -- Euler's formula
  have e₁ := (D.ncard_regions h (S := T) (toFinite _)).2
  have e₂ := (D.ncard_regions h (S := T ∪ Y) (toFinite _)).2
  have e₃ := D.one_le_ncard_regions h (S := T) (toFinite _)
  have hcT : Nat.card (edgeGraph ends T).ConnectedComponent = Nat.card W + Out.ncard := hcT
  have hcS : Out.ncard + 1 ≤ Nat.card (edgeGraph ends (T ∪ Y)).ConnectedComponent := hcS
  rw [← hYcard]
  by_cases hf : 2 ≤ (D.regions (T ∪ Y)).ncard
  · right
    have h₁ := (D.mul_ncard_regions_le h (toFinite _) subset_union_left hforest hf).2
    rw [hSY] at h₁
    have h₂ : Y.ncard + 2 ≤ (D.regions (T ∪ Y)).ncard + Nat.card W := by lia
    calc g * (Y.ncard + 2) ≤ g * ((D.regions (T ∪ Y)).ncard + Nat.card W) :=
          Nat.mul_le_mul_left g h₂
      _ ≤ 2 * Y.ncard + g * Nat.card W := by rw [mul_add]; lia
  · left
    lia

variable [Finite E] {W : Type*} [Finite W] {H : SimpleGraph W}

/-- **`e ≤ 3 v - 6`** for a simple graph with `v ≥ 3` vertices and `e` edges that is a minor of a
finite multigraph drawn in the plane without self-intersections. -/
theorem ncard_edgeSet_add_six_le (h : X ≃ₜ ℂ) (D : GraphDrawing ends X)
    (hH : IsMinorOf H (edgeGraph ends univ)) (hW : 3 ≤ Nat.card W) :
    H.edgeSet.ncard + 6 ≤ 3 * Nat.card W := by
  have : Nonempty W := (Nat.card_pos_iff.1 (by lia)).1
  have := D.ncard_edgeSet_of_isMinorOf h hH (g := 3) SimpleGraph.three_le_egirth
  lia

/-- **`e ≤ 2 v - 4`** for a simple graph with `v ≥ 3` vertices, `e` edges and without triangles that
is a minor of a finite multigraph drawn in the plane without self-intersections. -/
theorem ncard_edgeSet_add_four_le (h : X ≃ₜ ℂ) (D : GraphDrawing ends X)
    (hH : IsMinorOf H (edgeGraph ends univ)) (hg : 4 ≤ H.egirth) (hW : 3 ≤ Nat.card W) :
    H.edgeSet.ncard + 4 ≤ 2 * Nat.card W := by
  have : Nonempty W := (Nat.card_pos_iff.1 (by lia)).1
  have := D.ncard_edgeSet_of_isMinorOf h hH (g := 4) hg
  lia

end GraphDrawing

end TopComb
