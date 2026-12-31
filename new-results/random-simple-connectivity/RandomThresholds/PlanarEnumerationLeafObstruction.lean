import RandomThresholds.PlanarEnumerationCleanMarks
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
variable {V : Type} [LinearOrder V]

mutual
theorem leaves_hit_of_every_leaf (M : Finset (Finset V)) (T : BlockTree V)
    (h : ∀ b, LeafIn b T → ∃ f∈M, f∈b.sphere ∧ f.card=3) :
    LeavesHit M T := by
  cases T with
  | node b m ch =>
    cases ch with
    | nil => exact h b rfl
    | cons x t ch =>
      exact ⟨leaves_hit_of_every_leaf M t (fun c hc => h c (Or.inl hc)),
        forest_leaves_hit_of_every_leaf M ch (fun c hc => h c (Or.inr hc))⟩
theorem forest_leaves_hit_of_every_leaf (M : Finset (Finset V)) (ch : BlockForest V)
    (h : ∀ b, ForestLeafIn b ch → ∃ f∈M, f∈b.sphere ∧ f.card=3) :
    ForestLeavesHit M ch := by
  cases ch with
  | nil => trivial
  | cons x t ch =>
    exact ⟨leaves_hit_of_every_leaf M t (fun c hc => h c (Or.inl hc)),
      forest_leaves_hit_of_every_leaf M ch (fun c hc => h c (Or.inr hc))⟩
end

variable [Fintype V] {n : ℕ} {G : SimpleGraph (Fin n)}
variable {S : PC V} {r : Finset V} {T : BlockTree V}
variable {M : Finset (Finset V)} {lab : V→Fin n}

/-- The recovered patch is not an arbitrary embedding: it uses the exact
prescribed original vertex, edge and face identities. -/
structure CleanLabelledPatch (G : SimpleGraph (Fin n)) (K : PC V) (lab : V→Fin n) where
  labels : SimplicialPatchLabels (actualFlagTriComplex G) K
  vertex_inj : Function.Injective labels.vertex
  edge_inj : Function.Injective labels.edge
  face_inj : Function.Injective labels.face
  vertex_exact : ∀ v, labels.vertex v=lab v.val
  edge_exact : ∀ e, originalEdgeSet G.cliqueComplex (labels.edge e)=e.val.image lab
  face_exact : ∀ f, originalTriangleTest G.cliqueComplex (labels.face f)=f.val.image lab

noncomputable def recoveredCleanLabelledPatch (hS : S.IsCombinatorialSphere 2)
    (h : Represents S r T) {b : IrredBlock V} (hb : LeafIn b T)
    (roles : CleanLeafRoles G.cliqueComplex S M lab)
    (hc : ∀ f∈b.sphere, f.card=3 → f∉M) :
    CleanLabelledPatch G b.sphere lab := by
  have hh := clean_leaf_roles hS h hb roles hc
  have hF : ∀ f∈b.sphere, f.card=3 → f.image lab∈G.cliqueComplex := by
    intro f hf hcard
    by_cases hn : f=b.root
    · rw [hn]; exact clean_flag_leaf_cap G roles hS h hb hc
    · exact hh.2.2 f hf hcard hn
  let P := cleanPatchLabels G.cliqueComplex b.sphere lab hh.1 hh.2.1 hF
  exact ⟨P,fun a b h => Subtype.ext (hh.1 a.property b.property h),
    cleanEdge_inj G.cliqueComplex b.sphere lab hh.1 hh.2.1,cleanFace_inj G.cliqueComplex b.sphere lab hh.1 hF,fun _ => rfl,
    cleanEdge_spec G.cliqueComplex b.sphere lab hh.1 hh.2.1,cleanFace_spec G.cliqueComplex b.sphere lab hh.1 hF⟩

omit [Fintype V] in
/-- No actual genuine capped leaf with the prescribed labels implies the marked tree condition. -/
theorem leaves_hit_of_no_clean_patch (hS : S.IsCombinatorialSphere 2)
    (h : Represents S r T) (roles : CleanLeafRoles G.cliqueComplex S M lab)
    (hno : ∀ b, LeafIn b T → (∀ f∈b.sphere, f.card=3 → f∉M) → ¬ Nonempty (CleanLabelledPatch G b.sphere lab)) :
    LeavesHit M T := by
  apply leaves_hit_of_every_leaf M T
  intro b hb
  by_contra hnot
  have hc : ∀ f∈b.sphere, f.card=3 → f∉M := by
    intro f hf hcard hm
    exact hnot ⟨f,hm,hf,hcard⟩
  exact hno b hb hc ⟨recoveredCleanLabelledPatch hS h hb roles hc⟩

/-- A geometric no-clean-leaf argument gives an actual marked catalogue
object, with no assumed abstract tree-count representation. -/
noncomputable def markedGeometry_of_no_clean_patch
    (C : RootedSphereClass V) (J : ℕ) (lab : V→Fin n)
    (M : Finset (Finset V)) (hmark : ∀ f∈M, f∈C.out.rooted.sphere ∧ f.card=3)
    (hbudget : M.card≤J)
    (roles : CleanLeafRoles G.cliqueComplex C.out.rooted.sphere M lab)
    (hno : ∀ b, LeafIn b (decompose C.out.rooted) →
      (∀ f∈b.sphere, f.card=3 → f∉M) → ¬ Nonempty (CleanLabelledPatch G b.sphere lab)) :
    MarkedGeometry C J where
  tree := decompose C.out.rooted
  marks := M
  represents := decompose_represents C.out.rooted
  marks_original := hmark
  mark_budget := hbudget
  leaves_hit := leaves_hit_of_no_clean_patch C.out.rooted.isSphere
    (decompose_represents C.out.rooted) roles hno

#print axioms leaves_hit_of_no_clean_patch
#print axioms markedGeometry_of_no_clean_patch
end RandomThresholds.PlanarEnumeration
