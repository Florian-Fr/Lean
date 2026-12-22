module

public import NeuralCodes.Basic
import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# Simple connectivity depends only on the two-skeleton

Every path between vertices is homotopic to an edge path. The elementary
homotopies of these paths use only edges and triangles. Thus complexes with
the same two-skeleton have the same simple connectivity, even when some of
the ambient labels are unused.
-/

@[expose] public section

namespace NeuralCodes.Cells

open AbstractSimplicialComplex TopComb

section

variable {α : Type} {K L : AbstractSimplicialComplex α}

private def TwoLe (K L : AbstractSimplicialComplex α) : Prop :=
  ∀ s : Finset α, s.card ≤ 3 → s ∈ K → s ∈ L

private theorem TwoLe.triangle (h : TwoLe K L) {u v w : α} (ht : K.IsTriangle u v w) :
    L.IsTriangle u v w := by
  classical
  obtain ⟨s, hs, hu, hv, hw⟩ := (K.isTriangle_iff).mp ht
  apply (L.isTriangle_iff).mpr
  refine ⟨{u, v, w}, h _ Finset.card_le_three ?_, by simp, by simp, by simp⟩
  have hsub : ({u, v, w} : Finset α) ⊆ s := Finset.insert_subset_iff.mpr
    ⟨hu, Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hw⟩⟩
  exact (K.isRelLowerSet_faces hs).2 hsub (Finset.insert_nonempty _ _)

private theorem TwoLe.edge (h : TwoLe K L) {u v : α} (he : K.IsEdge u v) : L.IsEdge u v :=
  (h.triangle he.isTriangle_right).isEdge₁₂

private def copyPath (h : TwoLe K L) {u v : α} : K.EdgePath u v → L.EdgePath u v
  | .nil => .nil
  | .cons he p => .cons (h.edge he) (copyPath h p)

private theorem copyPath_append (h : TwoLe K L) {u v w : α}
    (p : K.EdgePath u v) (q : K.EdgePath v w) :
    copyPath h (p.append q) = (copyPath h p).append (copyPath h q) := by
  induction p with
  | nil => simp only [copyPath, EdgePath.nil_append]
  | cons _ _ ih => simp only [EdgePath.cons_append, copyPath, ih]

private theorem copyPath_back (h : TwoLe K L) (g : TwoLe L K)
    {u v : α} (p : K.EdgePath u v) : copyPath g (copyPath h p) = p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [copyPath, ih]

private theorem copyPath_step (h : TwoLe K L) {u v : α}
    {p q : K.EdgePath u v} (hs : K.EdgePathStep p q) :
    L.EdgePathStep (copyPath h p) (copyPath h q) := by
  cases hs <;> simp only [copyPath_append, copyPath]
  · exact .loop_del _ _ _
  · exact .loop_ins _ _ _
  · exact .triangle_contract _ _ _ _ (h.triangle (by assumption)) _
  · exact .triangle_expand _ _ _ _ (h.triangle (by assumption)) _

private theorem copyPath_homotopic (h : TwoLe K L) {u v : α}
    {p q : K.EdgePath u v} (hp : K.EdgePathHomotopic p q) :
    L.EdgePathHomotopic (copyPath h p) (copyPath h q) := by
  rw [edgePathHomotopic_iff] at hp
  induction hp with
  | refl => exact .refl _
  | tail _ hs ih => exact ih.trans (.single (copyPath_step h hs))

private theorem simple_of_twoLe (h : TwoLe K L) (g : TwoLe L K)
    (hs : SimplyConnectedSpace K.Realization) : SimplyConnectedSpace L.Realization := by
  obtain ⟨x⟩ := (inferInstance : Nonempty K.Realization)
  obtain ⟨v, _⟩ := (K.isRelLowerSet_faces (K.support_mem x)).1
  have : PathConnectedSpace L.Realization :=
    L.pathConnectedSpace_realization_of_edgePath v fun w =>
      (K.nonempty_edgePath_of_pathConnectedSpace_realization v w).map (copyPath h)
  have : Subsingleton (K.EdgePathGroup v) :=
    (K.edgePathGroupMulEquivFundamentalGroup v).toEquiv.subsingleton
  have : Subsingleton (L.EdgePathGroup v) := by
    refine ⟨fun a b => ?_⟩
    induction a, b using EdgePathClass.ind₂ with
    | hmk p q =>
      have hp : K.EdgePathHomotopic (copyPath g p) (copyPath g q) :=
        EdgePathClass.exact (Subsingleton.elim _ _)
      apply EdgePathClass.sound
      simpa only [copyPath_back] using copyPath_homotopic h hp
  have : Subsingleton (FundamentalGroup L.Realization (vertex L v)) :=
    (L.edgePathGroupMulEquivFundamentalGroup v).symm.toEquiv.subsingleton
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup (vertex L v)

end

/-- Use a common vertex type for two precomplexes with the same singleton faces. -/
private def onVertices (K : PreAbstractSimplicialComplex ℕ) (p : ℕ → Prop)
    (hp : ∀ i, p i ↔ {i} ∈ K) : AbstractSimplicialComplex (Subtype p) where
  toPreAbstractSimplicialComplex := Nerve.comap (Function.Embedding.subtype p) K
  singleton_mem v := by
    change {v} ∈ Nerve.comap (Function.Embedding.subtype p) K
    rw [Nerve.mem_comap, Finset.map_singleton]
    exact (hp v).mp v.property

private theorem simple_onVertices (K : PreAbstractSimplicialComplex ℕ) (p : ℕ → Prop)
    (hp : ∀ i, p i ↔ {i} ∈ K) :
    SimplyConnectedSpace (Nerve.Poly K) ↔
      SimplyConnectedSpace (onVertices K p hp).Realization := by
  have he : p = fun i => {i} ∈ K := funext fun i => propext (hp i)
  subst p
  let e := PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K)
  exact e.toHomotopyEquiv.simplyConnectedSpace_iff.symm

/-- Equality of two-skeleta preserves simple connectivity of the polyhedra. -/
theorem simple_skeleton {K L : PreAbstractSimplicialComplex ℕ}
    (h : ∀ s : Finset ℕ, s.card ≤ 3 → (s ∈ K ↔ s ∈ L)) :
    SimplyConnectedSpace (Nerve.Poly K) ↔ SimplyConnectedSpace (Nerve.Poly L) := by
  let p := fun i : ℕ => {i} ∈ K
  have hk : ∀ i, p i ↔ {i} ∈ K := fun _ => Iff.rfl
  have hl : ∀ i, p i ↔ {i} ∈ L := fun i => h {i} (by simp)
  rw [simple_onVertices K p hk, simple_onVertices L p hl]
  have he (s : Finset (Subtype p)) (hs : s.card ≤ 3) :
      s ∈ onVertices K p hk ↔ s ∈ onVertices L p hl :=
    h (s.map (Function.Embedding.subtype p)) (by simpa using hs)
  have f : TwoLe (onVertices K p hk) (onVertices L p hl) := fun s hs => (he s hs).mp
  have g : TwoLe (onVertices L p hl) (onVertices K p hk) := fun s hs => (he s hs).mpr
  exact ⟨simple_of_twoLe f g, simple_of_twoLe g f⟩

end NeuralCodes.Cells
