module

public import TopComb.Planar.EulerComplement
public import TopComb.Planar.EulerArcs
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# Euler's formula for graphs drawn in the plane

Let a finite multigraph, loops allowed, be drawn in the plane without self-intersections
(`TopComb.GraphDrawing`; the edges are arbitrary continuous arcs). If the multigraph has `v`
vertices, `e` edges and `c` components, then the drawing divides the plane into `f` regions with

`v + f = e + c + 1`

(`TopComb.GraphDrawing.ncard_regions_complex` in `ℂ`, `TopComb.GraphDrawing.ncard_regions` in a
space homeomorphic to `ℂ`); for a connected graph this is `v + f - e = 2`. The statement is proved
for the subgraph of all vertices and a set `S` of edges, since the consequences compare the
drawings of different subgraphs.

**Proof.** The union `K` of the points and arcs is compact, `f = rank Ȟ¹(K; ℤ) + 1` by Alexander
duality (`TopComb.ncard_components_compl`), and `rank Ȟ¹(K; ℤ) = e - v + c`
(`TopComb.finrank_cohomology_one_arcs`). The components of `K` are those of the graph
(`TopComb.GraphDrawing.isConnected_fibre_componentMap`).
-/

noncomputable section

open Set Topology unitInterval

namespace TopComb

universe u v w

variable {V : Type u} {E : Type v} {ends : E → Sym2 V}

namespace GraphDrawing

variable {X : Type w} [TopologicalSpace X] {D : GraphDrawing ends X} {S : Set E}

/-! ### The components of the support -/

variable (D S) in
/-- The vertex `v` belongs to the point `x` of the support: `x` is the point of `v`, or `x` is on
the curve of an edge of `S` with the end `v`. -/
def Belongs (x : X) (v : V) : Prop :=
  x = D.point v ∨ ∃ e ∈ S, v ∈ ends e ∧ x ∈ range (D.arc e)

theorem exists_belongs {x : X} (hx : x ∈ D.support S) : ∃ v, D.Belongs S x v := by
  rcases hx with ⟨v, rfl⟩ | h
  · exact ⟨v, Or.inl rfl⟩
  · obtain ⟨e, he, h⟩ := mem_iUnion₂.1 h
    exact ⟨_, Or.inr ⟨e, he, (ends e).out_fst_mem, h⟩⟩

/-- All vertices that belong to a vertex point are in the component of the vertex. -/
theorem Belongs.reachable_point {v v' : V} (h : D.Belongs S (D.point v) v') :
    (edgeGraph ends S).Reachable v v' := by
  rcases h with h | ⟨e, he, hv', t, ht⟩
  · rw [D.point_injective h]
  · exact reachable_of_mem_ends he (mem_ends_of_arc_eq ht) hv'

/-- All vertices that belong to a point of the support are in one component. -/
theorem Belongs.reachable {x : X} {v v' : V} (h : D.Belongs S x v) (h' : D.Belongs S x v') :
    (edgeGraph ends S).Reachable v v' := by
  rcases h with rfl | ⟨e, he, hv, t, rfl⟩
  · exact h'.reachable_point
  · rcases mem_Ioo_or t with ht | ht
    · rcases h' with h' | ⟨e', he', hv', t', h'⟩
      · exact (D.arc_ne_point e t ht v' h').elim
      · rcases mem_Ioo_or t' with ht' | ht'
        · obtain rfl : e = e' := by
            by_contra hne
            exact D.arc_ne_arc e e' hne t ht t' ht' h'.symm
          exact reachable_of_mem_ends he hv hv'
        · obtain ⟨w, -, hw⟩ := D.exists_mem_ends e' ht'
          exact (D.arc_ne_point e t ht w (h'.symm.trans hw.symm)).elim
    · obtain ⟨w, hw, hw'⟩ := D.exists_mem_ends e ht
      rw [← hw'] at h'
      exact (reachable_of_mem_ends he hv hw).trans h'.reachable_point

variable (D S) in
/-- The map of the support to the components of the graph. -/
def componentMap (x : D.support S) : (edgeGraph ends S).ConnectedComponent :=
  (edgeGraph ends S).connectedComponentMk (exists_belongs x.2).choose

theorem componentMap_eq_of_belongs {x : D.support S} {v : V} (h : D.Belongs S x v) :
    D.componentMap S x = (edgeGraph ends S).connectedComponentMk v :=
  SimpleGraph.ConnectedComponent.eq.2 ((exists_belongs x.2).choose_spec.reachable h)

theorem componentMap_point (v : V) :
    D.componentMap S ⟨D.point v, point_mem_support v⟩ =
      (edgeGraph ends S).connectedComponentMk v :=
  componentMap_eq_of_belongs (Or.inl rfl)

/-- The fibres of the map to the components are closed. -/
theorem isClosed_fibre_componentMap [T2Space X] [Finite V] (hS : S.Finite)
    (κ : (edgeGraph ends S).ConnectedComponent) : IsClosed (D.componentMap S ⁻¹' {κ}) := by
  have h : D.componentMap S ⁻¹' {κ} = Subtype.val ⁻¹'
      (D.point '' κ.supp ∪ ⋃ e ∈ {e ∈ S | ∃ v ∈ ends e, v ∈ κ.supp}, range (D.arc e)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv⟩ := exists_belongs x.2
      have hvκ : v ∈ κ.supp := (componentMap_eq_of_belongs hv).symm.trans hx
      rcases hv with hv | ⟨e, he, hve, hx⟩
      · exact Or.inl ⟨v, hvκ, hv.symm⟩
      · exact Or.inr (mem_biUnion ⟨he, v, hve, hvκ⟩ hx)
    · rintro (⟨v, hv, hx⟩ | h)
      · exact (componentMap_eq_of_belongs (Or.inl hx.symm)).trans hv
      · obtain ⟨e, ⟨he, v, hve, hv⟩, hx⟩ := mem_iUnion₂.1 h
        exact (componentMap_eq_of_belongs (Or.inr ⟨e, he, hve, hx⟩)).trans hv
  rw [h]
  refine IsClosed.preimage continuous_subtype_val (((toFinite _).isCompact.union
    ((hS.subset (sep_subset _ _)).isCompact_biUnion fun e _ => ?_)).isClosed)
  exact isCompact_range (D.arc e).continuous

/-- **The fibres of the map to the components are connected.** -/
theorem isConnected_fibre_componentMap (κ : (edgeGraph ends S).ConnectedComponent) :
    IsConnected (D.componentMap S ⁻¹' {κ}) := by
  set F := D.componentMap S ⁻¹' {κ} with hF
  have key {e : E} (he : e ∈ S) {v : V} (hv : v ∈ ends e) (hvκ : v ∈ κ.supp) {x y : D.support S}
      (hx : (x : X) ∈ range (D.arc e)) (hy : (y : X) ∈ range (D.arc e)) : JoinedIn F x y := by
    let γ : I → D.support S := fun t => ⟨D.arc e t, arc_mem_support he t⟩
    have hγ : Continuous γ := (D.arc e).continuous.subtype_mk _
    have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
    have h (z : D.support S) (hz : (z : X) ∈ range (D.arc e)) : z ∈ range γ := by
      obtain ⟨t, ht⟩ := hz
      exact ⟨t, Subtype.ext ht⟩
    refine ((isPathConnected_range hγ).joinedIn x (h x hx) y (h y hy)).mono ?_
    rintro _ ⟨t, rfl⟩
    exact (componentMap_eq_of_belongs (Or.inr ⟨e, he, hv, mem_range_self t⟩)).trans hvκ
  obtain ⟨v₀, hv₀⟩ := κ.nonempty_supp
  have hv (v : V) (h : (edgeGraph ends S).Reachable v₀ v) :
      JoinedIn F ⟨D.point v₀, point_mem_support v₀⟩ ⟨D.point v, point_mem_support v⟩ := by
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact JoinedIn.refl ((componentMap_point _).trans hv₀)
    | cons h p ih =>
      obtain ⟨⟨e, he, hee⟩, -⟩ := edgeGraph_adj.1 h
      have hu := hee ▸ Sym2.mem_mk_left _ _
      have hw := hee ▸ Sym2.mem_mk_right _ _
      exact (key he hu hv₀ (point_mem_range_arc hu) (point_mem_range_arc hw)).trans
        (ih ((SimpleGraph.ConnectedComponent.eq.2 h.reachable).symm.trans hv₀))
  refine IsPathConnected.isConnected ⟨_, (componentMap_point v₀).trans hv₀, fun {x} hx => ?_⟩
  obtain ⟨v, hxv⟩ := exists_belongs x.2
  have hvκ : v ∈ κ.supp := (componentMap_eq_of_belongs hxv).symm.trans hx
  refine (hv v (SimpleGraph.ConnectedComponent.eq.1 (hv₀.trans hvκ.symm))).trans ?_
  rcases hxv with h | ⟨e, he, hve, hx⟩
  · obtain rfl : x = ⟨D.point v, point_mem_support v⟩ := Subtype.ext h
    exact JoinedIn.refl hx
  · exact key he hve hvκ (point_mem_range_arc hve) hx

/-! ### Euler's formula -/

/-- **Euler's formula in `ℂ`**: if the drawing has `v` vertices, the edges in the finite set `S`,
and `c` components, then it divides the plane into finitely many regions, and their number `f`
satisfies `v + f = |S| + c + 1`. -/
theorem ncard_regions_complex [Finite V] (D : GraphDrawing ends ℂ) (hS : S.Finite) :
    (D.regions S).Finite ∧ Nat.card V + (D.regions S).ncard =
      S.ncard + Nat.card (edgeGraph ends S).ConnectedComponent + 1 := by
  have hK := D.isCompact_support hS
  have := isCompact_iff_compactSpace.1 hK
  let P : Set (D.support S) := range fun v => ⟨D.point v, point_mem_support v⟩
  have hPmem (x : D.support S) : x ∈ P ↔ ∃ v, D.point v = x :=
    exists_congr fun v => Subtype.ext_iff
  have hPcard : P.ncard = Nat.card V := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_range_of_injective fun v w h => D.point_injective (congrArg Subtype.val h)
  have : Finite S := hS
  let ρ := (Finite.equivFin S).symm
  let g : Fin (Nat.card S) × I → D.support S := fun p =>
    ⟨D.arc (ρ p.1) p.2, arc_mem_support (ρ p.1).2 p.2⟩
  have hg : Continuous g :=
    (continuous_prod_of_discrete_left.2 fun i => (D.arc (ρ i)).continuous).subtype_mk _
  have hgP : g ⁻¹' P = arcEnds (Nat.card S) := by
    ext ⟨i, t⟩
    rw [mem_preimage, hPmem, arcEnds, mem_prod]
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨mem_univ _, (mem_Ioo_or t).resolve_left fun ht => D.arc_ne_point _ t ht v hv.symm⟩
    · rintro ⟨-, ht⟩
      obtain ⟨v, -, hv⟩ := D.exists_mem_ends (ρ i) ht
      exact ⟨v, hv⟩
  have hcov : range g ∪ P = univ := eq_univ_of_forall fun x => by
    rcases x.2 with ⟨v, hv⟩ | h
    · exact Or.inr ((hPmem x).2 ⟨v, hv⟩)
    · obtain ⟨e, he, t, ht⟩ := mem_iUnion₂.1 h
      refine Or.inl ⟨(ρ.symm ⟨e, he⟩, t), Subtype.ext ?_⟩
      exact (congrArg (fun a : S => D.arc a t) (ρ.apply_symm_apply ⟨e, he⟩)).trans ht
  have hinj : InjOn g (arcEnds (Nat.card S))ᶜ := by
    rintro ⟨i, t⟩ hi ⟨j, s⟩ hj h
    have ht : t ∈ Ioo (0 : I) 1 := (mem_Ioo_or t).resolve_right fun h => hi ⟨mem_univ _, h⟩
    have hs : s ∈ Ioo (0 : I) 1 := (mem_Ioo_or s).resolve_right fun h => hj ⟨mem_univ _, h⟩
    have h : D.arc (ρ i) t = D.arc (ρ j) s := congrArg Subtype.val h
    obtain rfl : i = j := by
      by_contra hij
      exact D.arc_ne_arc _ _ (fun h => hij (ρ.injective (Subtype.ext h))) t ht s hs h
    rw [D.arc_injOn _ ht hs h]
  let τ := Finite.equivFin (edgeGraph ends S).ConnectedComponent
  have hfib (i) : (τ ∘ D.componentMap S) ⁻¹' {i} = D.componentMap S ⁻¹' {τ.symm i} := by
    ext x
    exact τ.eq_symm_apply.symm
  have hf : Continuous (τ ∘ D.componentMap S) := by
    refine continuous_iff_isClosed.2 fun s _ => ?_
    rw [← biUnion_of_singleton s, preimage_iUnion₂]
    refine (toFinite s).isClosed_biUnion fun i _ => ?_
    rw [hfib]
    exact isClosed_fibre_componentMap hS _
  obtain ⟨h₁, h₂⟩ := finrank_cohomology_one_arcs (finite_range _) hg hgP hcov hinj hf fun i => by
    rw [hfib]
    exact isConnected_fibre_componentMap _
  obtain ⟨h₃, h₄⟩ := ncard_components_compl hK
  refine ⟨h₃, ?_⟩
  rw [regions, h₄, ← hPcard, ← Nat.card_coe_set_eq S]
  lia

variable [Finite V]

/-- **Euler's formula**: a finite multigraph, loops allowed, with `v` vertices, the edges in the
finite set `S`, and `c` components, is drawn in a plane `X ≃ ℂ` without self-intersections. Then
the drawing divides the plane into finitely many regions, and their number `f` satisfies
`v + f = |S| + c + 1`. -/
theorem ncard_regions (h : X ≃ₜ ℂ) (D : GraphDrawing ends X) (hS : S.Finite) :
    (D.regions S).Finite ∧ Nat.card V + (D.regions S).ncard =
      S.ncard + Nat.card (edgeGraph ends S).ConnectedComponent + 1 := by
  have hinj : Function.Injective (h '' ·) := h.injective.image_injective
  have := (D.map (h : C(X, ℂ)) h.injective).ncard_regions_complex hS
  rwa [regions_map, finite_image_iff hinj.injOn, ncard_image_of_injective _ hinj] at this

/-- **Euler's formula for a connected graph**: `|V| + |R| = |E| + 2` for a finite connected
multigraph with vertices `V` and edges `E`, drawn in the plane with the set `R` of regions. -/
theorem ncard_regions_of_connected [Finite E] (h : X ≃ₜ ℂ) (D : GraphDrawing ends X)
    (hG : (edgeGraph ends univ).Connected) :
    (D.regions univ).Finite ∧ Nat.card V + (D.regions univ).ncard = Nat.card E + 2 := by
  obtain ⟨h₁, h₂⟩ := D.ncard_regions h (S := univ) finite_univ
  rw [SimpleGraph.card_connectedComponent_eq_one_iff.2 hG, ncard_univ] at h₂
  exact ⟨h₁, h₂⟩

end GraphDrawing

end TopComb
