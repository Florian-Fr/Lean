module

public import TopComb.BorelDiagonal.Gram.Manifold

/-!
# Anchored parity on a clique of a larger complex

A set `B` of vertices of a face family `U` is a `k`-clique if every subset of `B` with at most
`k + 1` elements is a face of `U`. Restricting a map defined on the chains of `U` to the chains of
`B` preserves the chain-map, grading, disjointness and vertex conditions, so the anchored parity of
the complete skeleton applies to every `k`-clique with `2k + 3` vertices
(`TopComb.BorelDiagonal.Gram.clique_C2`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.Gram
variable {V W : Type*} [LinearOrder V] [DecidableEq W]

/-- The linear map of chains induced by an embedding of vertex sets. -/
def mapLabels (f : V ↪ W) : Chains V→ₗ[F] Chains W :=
 Finsupp.linearCombination F (fun s=>e (s.map f))

omit [LinearOrder V] [DecidableEq W] in
@[simp] theorem mapLabels_e (f : V ↪ W) (s : Finset V) :
 mapLabels f (e s)=e (s.map f) := by simp [mapLabels,e]

theorem mapLabels_chain (f : V ↪ W) (s : Finset V) :
 chainBd (mapLabels f (e s))=mapLabels f (chainBd (e s)) := by
 rw [mapLabels_e,chainBd_e,chainBd_e,map_sum]
 rw [sum_map]
 apply sum_congr rfl
 intro x hx
 rw [mapLabels_e,Finset.map_erase]

variable {X : Type*} [LinearOrder X]
variable {T : Set (Finset W)} {U : Set (Finset X)}
variable (B : Finset X)
/-- The restriction of a linear map of chains to the chains of the vertices in `B`. -/
def restrictMap (a : Chains X→ₗ[F] Chains W) : Chains (↥B)→ₗ[F] Chains W :=
 a.comp (mapLabels (Function.Embedding.subtype _))

/-- Every subset of `B` with at most `k + 1` elements is a face of `U`. -/
abbrev Clique (U : Set (Finset X)) (B : Finset X) (k : ℕ) : Prop :=
 ∀ s⊆B, s.card≤k+1 → s∈U

omit [LinearOrder X] in
theorem restrictMap_source (k : ℕ) (hB : Clique U B k) (s : Finset (↥B))
 (hs : s∈skeleton k) : s.map (Function.Embedding.subtype _)∈U := by
 apply hB
 · intro x hx
   obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
   exact y.property
 · simpa [skeleton] using hs

theorem restrictMap_chain (k : ℕ) (hB : Clique U B k) {a : Chains X→ₗ[F] Chains W}
 (ha : ChainMapOn U a) : ChainMapOn (skeleton k) (restrictMap B a) := by
 intro s hs
 unfold restrictMap
 rw [LinearMap.comp_apply,mapLabels_e,ha _ (restrictMap_source B k hB s hs),
     LinearMap.comp_apply,← mapLabels_chain (Function.Embedding.subtype _) s,mapLabels_e]

omit [DecidableEq W] [LinearOrder X] in
theorem restrictMap_graded (k : ℕ) (hB : Clique U B k) {a : Chains X→ₗ[F] Chains W}
 (ha : GradedMap U T a) : GradedMap (skeleton k) T (restrictMap B a) := by
 intro s hs
 unfold restrictMap
 rw [LinearMap.comp_apply,mapLabels_e]
 simpa using ha _ (restrictMap_source B k hB s hs)

omit [DecidableEq W] [LinearOrder X] in
theorem restrictMap_disjoint (k : ℕ) (hB : Clique U B k) {a : Chains X→ₗ[F] Chains W}
 (ha : DisjointMapOn U a) : DisjointMapOn (skeleton k) (restrictMap B a) := by
 intro s hs t ht hd s' hs' t' ht'
 simp only [restrictMap,LinearMap.comp_apply,mapLabels_e] at hs' ht'
 exact ha _ (restrictMap_source B k hB s hs) _ (restrictMap_source B k hB t ht)
   (by
     apply disjoint_left.mpr
     intro x hx hy
     obtain ⟨x',hx',rfl⟩ := mem_map.mp hx
     obtain ⟨y',hy',hy''⟩ := mem_map.mp hy
     have hxy : y'=x' := (Function.Embedding.subtype _).injective hy''
     subst y'
     exact disjoint_left.mp hd hx' hy') _ hs' _ ht'

omit [DecidableEq W] [LinearOrder X] in
theorem restrictMap_aug {a : Chains X→ₗ[F] Chains W} (ha : AugmentedVertices a) :
 AugmentedVertices (restrictMap B a) := by
 intro v
 simpa [restrictMap] using ha v.val

/-- Actual clique-local C2, without requiring the whole source to be a
complete skeleton. This is precisely the parity used in the robust-conicity
rank argument on a larger complex. -/
theorem clique_C2 (k : ℕ) (hk : 0<k) (hcard : B.card=2*k+3)
 (hB : Clique U B k) (a : Chains X→ₗ[F] Chains W) (v : ↥B)
 (ha : ChainMapOn U a) (hg : GradedMap U T a) (hd : DisjointMapOn U a)
 (hv : AugmentedVertices a) {u : ℕ→Cochain W}
 (hu : PartialLift T (2*k) (2*k) u) (hdiag : DiagonalData T u (2*k)) :
 anchoredParity v k (restrictMap B a) (u 0)=1 := by
 apply complete_skeleton_C2 v k hk (by simpa using hcard) (restrictMap_chain B k hB ha)
   (restrictMap_graded B k hB hg) (restrictMap_disjoint B k hB hd) (restrictMap_aug B hv) hu hdiag

end TopComb.BorelDiagonal.Gram
