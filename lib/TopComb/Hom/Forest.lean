module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.Homotopy.Contractible
public import TopComb.Graph.Fold
public import TopComb.Hom.Action
public import TopComb.Index.HomComplexConn

/-!
# Hom complexes of trees and forests

Let `T` be a finite tree and `i : K₂ → T` an edge. The restriction `Hom(T, s) → Hom(K₂, s)` along
`i` is a homotopy equivalence for every relation `s` on a finite set, because `T` folds to the edge.
For `s = K_{m+1}` the space `Hom(K₂, K_{m+1})` is a sphere of dimension `m - 1`.

* `HomSp.exists_homotopyEquiv_comap_of_foldRetraction`, `HomSp.exists_homotopyEquiv_comap_incl`: the
  restriction to a fold, and to the last graph of a sequence of folds, is a homotopy equivalence of
  the spaces. The homotopy moves each point along a segment.
* `HomSp.exists_homotopyEquiv_comap_of_isTree`: the restriction from a tree to an edge.
* `HomSp.componentHomeomorph`: `Hom(G, s)` is the product of the spaces `Hom(C, s)` for the
  connected components `C` of `G`.
* `HomSp.nonempty_homotopyEquiv_sphere_of_isTree`, `HomSp.nonempty_homotopyEquiv_of_isAcyclic`: for
  a tree with an edge, `Hom(T, K_{m+1}) ≃ S^{m-1}`; for a forest, `Hom(F, K_{m+1})` is homotopy
  equivalent to the product of the spheres `S^{m-1}`, one for each component with at least two
  vertices. For `m = 0` the sphere is empty.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Corollary 18.23, p. 324.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ContinuousMap

namespace TopComb.HomComplex.HomSp

/-! ### Folds -/

section Fold

variable {V V' W : Type} [Fintype W] {r : V → V → Prop} {r' : V' → V' → Prop} {s : W → W → Prop}

/-- **Folds and spaces of Hom complexes.** The restriction along the inclusion of a fold is a
homotopy equivalence `Hom(r, s) → Hom(r', s)`; its inverse is induced by the retraction. -/
theorem exists_homotopyEquiv_comap_of_foldRetraction {i : r' →r r} {f : r →r r'}
    (h : FoldRetraction i f) (s : W → W → Prop) :
    ∃ e : HomSp r s ≃ₕ HomSp r' s, e.toFun = comap i := by
  refine ⟨⟨comap i, comap f, ?_, ?_⟩, rfl⟩
  · refine homotopic_of_joined _ _ fun x a b hab u w hu hw => ?_
    rcases hu with hu | hu <;> rcases hw with hw | hw
    · exact x.rel (h.rel_left _ _ (h.rel_right _ _ hab)) hu hw
    · exact x.rel (h.rel_left _ _ hab) hu hw
    · exact x.rel (h.rel_right _ _ hab) hu hw
    · exact x.rel hab hu hw
  · rw [show (comap (s := s) i).comp (comap f) = ContinuousMap.id _ from
      ContinuousMap.ext fun x => ext (funext fun v => congrArg x.pt (h.left_inv v))]

/-- The restriction to the last graph of a sequence of folds is a homotopy equivalence. -/
theorem exists_homotopyEquiv_comap_incl {S T : Set V} (h : FoldsTo r S T) (s : W → W → Prop) :
    ∃ e : HomSp (inducedRel r S) s ≃ₕ HomSp (inducedRel r T) s,
      e.toFun = comap (inducedRel.incl r h.subset) := by
  induction h with
  | refl => exact ⟨.refl _, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨g, hg⟩ := hstep.exists_retraction
    obtain ⟨e', he'⟩ := exists_homotopyEquiv_comap_of_foldRetraction hg s
    refine ⟨e.trans e', ?_⟩
    change e'.toFun.comp e.toFun = _
    rw [he, he']
    rfl

/-- An isomorphism of the first argument induces a homotopy equivalence, given by restriction. -/
theorem exists_homotopyEquiv_comap_relIso (e : r' ≃r r) (s : W → W → Prop) :
    ∃ E : HomSp r s ≃ₕ HomSp r' s, E.toFun = comap e.toRelEmbedding.toRelHom :=
  exists_homotopyEquiv_comap_of_foldRetraction (f := e.symm.toRelEmbedding.toRelHom)
    ⟨e.symm_apply_apply, fun a b h => by
      change r (e (e.symm a)) b
      rwa [e.apply_symm_apply], fun a b h => by
      change r a (e (e.symm b))
      rwa [e.apply_symm_apply]⟩ s

end Fold

/-! ### Trees -/

section Tree

variable {V W : Type} [Fintype W] {T : SimpleGraph V}

/-- **Trees.** For a finite tree `T` and a homomorphism `i : K₂ → T`, that is, an edge of `T`, the
restriction `Hom(T, s) → Hom(K₂, s)` along `i` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_comap_of_isTree [Finite V] (hT : T.IsTree)
    (i : (⊤ : SimpleGraph (Fin 2)).Adj →r T.Adj) (s : W → W → Prop) :
    ∃ e : HomSp T.Adj s ≃ₕ HomSp (⊤ : SimpleGraph (Fin 2)).Adj s, e.toFun = comap i := by
  have hab : T.Adj (i 0) (i 1) := i.map_rel (by simp)
  have hfold := foldsTo_edge_of_isTree hT hab
  -- the edge as an induced subgraph
  let g : Fin 2 → ({i 0, i 1} : Set V) := fun j => ⟨i j, by fin_cases j <;> simp⟩
  have hg : Function.Bijective g := by
    constructor
    · intro j k hjk
      by_contra hne
      exact (i.map_rel (a := j) (b := k) hne).ne (congrArg Subtype.val hjk)
    · rintro ⟨x, rfl | rfl⟩
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  let ε : (⊤ : SimpleGraph (Fin 2)).Adj ≃r inducedRel T.Adj {i 0, i 1} :=
    ⟨Equiv.ofBijective g hg, fun {j k} =>
      ⟨fun h hjk => h.ne (congrArg (fun j => (g j).1) hjk), fun h => i.map_rel h⟩⟩
  obtain ⟨e₁, he₁⟩ := exists_homotopyEquiv_comap_relIso (inducedRel.univIso T.Adj) s
  obtain ⟨e₂, he₂⟩ := exists_homotopyEquiv_comap_incl hfold s
  obtain ⟨e₃, he₃⟩ := exists_homotopyEquiv_comap_relIso ε s
  refine ⟨(e₁.trans e₂).trans e₃, ?_⟩
  change e₃.toFun.comp (e₂.toFun.comp e₁.toFun) = _
  rw [he₁, he₂, he₃]
  rfl

end Tree

/-! ### Connected components -/

section Components

variable {V W : Type} [Fintype W] (G : SimpleGraph V) (s : W → W → Prop)

/-- The inclusion of a connected component. -/
def componentHom (c : G.ConnectedComponent) : c.toSimpleGraph.Adj →r G.Adj := ⟨Subtype.val, id⟩

/-- **Components.** The space `Hom(G, s)` is the product of the spaces `Hom(C, s)` for the connected
components `C` of `G`, by the restrictions. -/
def componentHomeomorph :
    HomSp G.Adj s ≃ₜ ∀ c : G.ConnectedComponent, HomSp c.toSimpleGraph.Adj s where
  toFun x c := comap (componentHom G c) x
  invFun y := mk (fun v => (y (G.connectedComponentMk v)).pt ⟨v, rfl⟩)
    ⟨fun _ _ => pt_nonneg _ _ _, fun _ => sum_pt _ _, fun a b hab u w hu hw => by
      have key : ∀ (c : G.ConnectedComponent) (hc : G.connectedComponentMk b = c),
          (y (G.connectedComponentMk b)).pt ⟨b, rfl⟩ = (y c).pt ⟨b, hc⟩ := by
        rintro _ rfl
        rfl
      have hb : G.connectedComponentMk b = G.connectedComponentMk a :=
        SimpleGraph.ConnectedComponent.sound hab.symm.reachable
      have hw' : (y (G.connectedComponentMk a)).pt ⟨b, hb⟩ w ≠ 0 := fun h =>
        hw ((congrFun (key _ hb) w).trans h)
      exact (y (G.connectedComponentMk a)).rel (a := ⟨a, rfl⟩) (b := ⟨b, hb⟩) hab hu hw'⟩
  left_inv _ := rfl
  right_inv y := funext fun c => ext <| funext fun ⟨v, hv⟩ => by
    obtain rfl : G.connectedComponentMk v = c := hv
    rfl
  continuous_toFun := continuous_pi fun _ => (comap _).continuous
  continuous_invFun := continuous_of_continuous_pt <| continuous_pi fun v => by
    have h₁ := continuous_apply (A := fun c : G.ConnectedComponent => HomSp c.toSimpleGraph.Adj s)
      (G.connectedComponentMk v)
    have h₂ := continuous_pt_apply (r := (G.connectedComponentMk v).toSimpleGraph.Adj) (s := s)
      ⟨v, rfl⟩
    exact h₂.comp h₁

/-- If `r` relates no two elements and `W` is not empty, the space `Hom(r, s)` is a product of
simplices, hence contractible. -/
theorem contractibleSpace_of_forall_not [Nonempty W] {r : V → V → Prop} (hr : ∀ a b, ¬ r a b) :
    ContractibleSpace (HomSp r s) := by
  classical
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have : Nonempty (HomSp r s) :=
    nonempty_iff.2 ⟨⟨fun _ => w₀, fun {a b} h => (hr a b h).elim⟩⟩
  obtain ⟨x₀⟩ := this
  refine (contractible_iff_id_nullhomotopic _).2 ⟨x₀, ?_⟩
  exact homotopic_of_joined _ _ fun x a b hab => (hr a b hab).elim

end Components

/-! ### Complete graphs -/

section Complete

open Examples

/-- **`Hom(K₂, K_{m+1})` is the unit sphere of `ℝ^m`**, which is empty for `m = 0`. -/
theorem nonempty_homeomorph_sphere (m : ℕ) :
    Nonempty (HomSp (⊤ : SimpleGraph (Fin 2)).Adj (⊤ : SimpleGraph (Fin (m + 1))).Adj ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  cases m with
  | zero =>
    have h₁ : IsEmpty (HomSp (⊤ : SimpleGraph (Fin 2)).Adj (⊤ : SimpleGraph (Fin (0 + 1))).Adj) :=
      ⟨fun x => by
        obtain ⟨f⟩ := x.exists_relHom
        exact (f.map_rel (a := 0) (b := 1) (by simp)).ne (Fin.ext (by omega))⟩
    have h₂ : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := ⟨fun x => by
      have h := mem_sphere_zero_iff_norm.1 x.2
      rw [Subsingleton.elim x.1 0, norm_zero] at h
      exact zero_ne_one h⟩
    exact ⟨Homeomorph.empty⟩
  | succ d => exact ⟨HomK.sphereHomeomorph d⟩

variable {V : Type} [Finite V]

/-- **Trees and complete graphs.** For a finite tree `T` with at least two vertices, the space
`Hom(T, K_{m+1})` is homotopy equivalent to the unit sphere of `ℝ^m`. -/
theorem nonempty_homotopyEquiv_sphere_of_isTree [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree)
    (m : ℕ) : Nonempty (HomSp T.Adj (⊤ : SimpleGraph (Fin (m + 1))).Adj ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  obtain ⟨a⟩ := hT.connected.nonempty
  obtain ⟨b, hab⟩ := hT.connected.preconnected.exists_adj_of_nontrivial a
  let i : (⊤ : SimpleGraph (Fin 2)).Adj →r T.Adj := ⟨![a, b], by
    intro j k hjk
    fin_cases j <;> fin_cases k
    exacts [(hjk.ne rfl).elim, hab, hab.symm, (hjk.ne rfl).elim]⟩
  obtain ⟨e, -⟩ := exists_homotopyEquiv_comap_of_isTree hT i (⊤ : SimpleGraph (Fin (m + 1))).Adj
  obtain ⟨h⟩ := nonempty_homeomorph_sphere m
  exact ⟨e.trans h.toHomotopyEquiv⟩

/-- **Forests and complete graphs.** For a finite forest `F`, the space `Hom(F, K_{m+1})` is
homotopy equivalent to the product of the unit spheres of `ℝ^m`, one for each connected component of
`F` with at least two vertices. -/
theorem nonempty_homotopyEquiv_of_isAcyclic {F : SimpleGraph V} (hF : F.IsAcyclic) (m : ℕ) :
    Nonempty (HomSp F.Adj (⊤ : SimpleGraph (Fin (m + 1))).Adj ≃ₕ
      ({c : F.ConnectedComponent // c.supp.Nontrivial} →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)) := by
  classical
  let Y (c : F.ConnectedComponent) := HomSp c.toSimpleGraph.Adj (⊤ : SimpleGraph (Fin (m + 1))).Adj
  -- the components with one vertex
  have h₁ (c : {c : F.ConnectedComponent // ¬ c.supp.Nontrivial}) : ContractibleSpace (Y c.1) := by
    have hc (a b : c.1) : ¬ c.1.toSimpleGraph.Adj a b := fun hab =>
      c.2 ⟨a.1, a.2, b.1, b.2, fun h => hab.ne (Subtype.ext h)⟩
    exact contractibleSpace_of_forall_not (⊤ : SimpleGraph (Fin (m + 1))).Adj hc
  -- the other components
  have h₂ (c : {c : F.ConnectedComponent // c.supp.Nontrivial}) :
      Nonempty (Y c.1 ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    have : Nontrivial c.1 := c.2.coe_sort
    exact nonempty_homotopyEquiv_sphere_of_isTree (hF.isTree_connectedComponent c.1) m
  let e₁ (c : {c : F.ConnectedComponent // ¬ c.supp.Nontrivial}) : Y c.1 ≃ₕ Unit :=
    (h₁ c).hequiv_unit.some
  let E := (ContinuousMap.HomotopyEquiv.piCongrRight fun c => (h₂ c).some).prodCongr
    (ContinuousMap.HomotopyEquiv.piCongrRight e₁)
  exact ⟨(((componentHomeomorph F _).trans (Homeomorph.piEquivPiSubtypeProd
    (fun c : F.ConnectedComponent => c.supp.Nontrivial) Y)).toHomotopyEquiv.trans E).trans
      (Homeomorph.prodUnique _ _).toHomotopyEquiv⟩

end Complete

end TopComb.HomComplex.HomSp
