import RandomThresholds.RootedCertificates
import RandomThresholds.TopologyInverse
import RandomThresholds.TopologyMonodromy
import RandomThresholds.TopologyMod2Fill
import TopComb.Probability.RandomGraph.TorsionRandomModel

set_option autoImplicit false
noncomputable section
open Finset SimpleGraph
open scoped BigOperators Classical
namespace RandomThresholds
open AbstractSimplicialComplex

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- Unique original edge identities, canonically oriented by label order. -/
abbrev OriginalEdge := {uv : Fin n × Fin n // uv.1 < uv.2 ∧ K.IsEdge uv.1 uv.2}

/-- Unique original triangle identities, canonically ordered by label order. -/
abbrev OriginalTriangle := {uvw : Fin n × Fin n × Fin n //
  uvw.1 < uvw.2.1 ∧ uvw.2.1 < uvw.2.2 ∧ K.IsTriangle uvw.1 uvw.2.1 uvw.2.2}

def originalEndpoint (e : OriginalEdge K) (b : Bool) : Fin n :=
  if b then e.val.2 else e.val.1

def originalBoundary (f : OriginalTriangle K) (i : Fin 3) : Dart (OriginalEdge K) :=
  ![(⟨(f.val.1,f.val.2.1),f.property.1,f.property.2.2.isEdge₁₂⟩,false),
    (⟨(f.val.2.1,f.val.2.2),f.property.2.1,f.property.2.2.isEdge₂₃⟩,false),
    (⟨(f.val.1,f.val.2.2),f.property.1.trans f.property.2.1,f.property.2.2.isEdge₁₃⟩,true)] i

/-- Genuine 2-skeleton of the original simplicial complex as a regular
triangular-cell model, with no duplicate edge or face identities. -/
def originalTriComplex : TriComplex (Fin n) (OriginalEdge K) (OriginalTriangle K) where
  endpoint := originalEndpoint K
  endpoint_ne := fun e => e.property.1.ne
  boundary := originalBoundary K
  cyclic f i := by fin_cases i <;> rfl
  edge_inj f := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | have H := congrArg (fun e : OriginalEdge K => e.val.1) h
        exfalso
        exact f.property.1.ne H
      | have H := congrArg (fun e : OriginalEdge K => e.val.1) h
        exfalso
        exact f.property.1.ne H.symm
      | have H := congrArg (fun e : OriginalEdge K => e.val.2) h
        exfalso
        exact f.property.2.1.ne H
      | have H := congrArg (fun e : OriginalEdge K => e.val.2) h
        exfalso
        exact f.property.2.1.ne H.symm
  corner_inj f := by
    intro i j h
    have h1 := f.property.1
    have h2 := f.property.2.1
    fin_cases i <;> fin_cases j
    all_goals first | rfl | (simp [originalEndpoint,originalBoundary] at h; omega)

def originalEdgeTest (e : OriginalEdge K) : Sym2 (Fin n) := s(e.val.1,e.val.2)
def originalTriangleTest (f : OriginalTriangle K) : Finset (Fin n) := {f.val.1,f.val.2.1,f.val.2.2}

theorem originalEdgeTest_injective : Function.Injective (originalEdgeTest K) := by
  intro e e' h
  obtain he | he := Sym2.eq_iff.mp h
  · exact Subtype.ext (Prod.ext he.1 he.2)
  · exact False.elim (e.property.1.not_gt (by rw [he.1,he.2]; exact e'.property.1))

theorem originalEdgeTest_notDiag (e : OriginalEdge K) : ¬ (originalEdgeTest K e).IsDiag :=
  fun h => e.property.1.ne (Sym2.mk_isDiag_iff.mp h)

theorem originalTriangleTest_card (f : OriginalTriangle K) : (originalTriangleTest K f).card=3 := by
  simp [originalTriangleTest,f.property.1.ne,f.property.2.1.ne,(f.property.1.trans f.property.2.1).ne]

theorem originalTriangleTest_injective : Function.Injective (originalTriangleTest K) := by
  intro f g h
  have h1 : f.val.1 ∈ originalTriangleTest K g := h ▸ (by simp [originalTriangleTest])
  have h2 : g.val.1 ∈ originalTriangleTest K f := h.symm ▸ (by simp [originalTriangleTest])
  have ha : f.val.1=g.val.1 := by
    simp only [originalTriangleTest,mem_insert,mem_singleton] at h1 h2
    rcases h1 with h1|h1|h1 <;> rcases h2 with h2|h2|h2
    all_goals first | assumption | omega
  have h3 : f.val.2.1 ∈ originalTriangleTest K g := h ▸ (by simp [originalTriangleTest])
  have h4 : g.val.2.1 ∈ originalTriangleTest K f := h.symm ▸ (by simp [originalTriangleTest])
  have hb : f.val.2.1=g.val.2.1 := by
    simp only [originalTriangleTest,mem_insert,mem_singleton] at h3 h4
    rcases h3 with h3|h3|h3 <;> rcases h4 with h4|h4|h4
    all_goals first | assumption | omega
  have h5 : f.val.2.2 ∈ originalTriangleTest K g := h ▸ (by simp [originalTriangleTest])
  have hc : f.val.2.2=g.val.2.2 := by
    simp only [originalTriangleTest,mem_insert,mem_singleton] at h5
    rcases h5 with h5|h5|h5
    all_goals first | assumption | omega
  exact Subtype.ext (Prod.ext ha (Prod.ext hb hc))

/-- Original graph test and face test membership are exact. -/
theorem originalTriangleTest_mem (f : OriginalTriangle K) : originalTriangleTest K f ∈ K := by
  obtain ⟨s,hs,h1,h2,h3⟩ := f.property.2.2
  exact K.isRelLowerSet_faces hs |>.2 (by simp [originalTriangleTest,Finset.insert_subset_iff,h1,h2,h3]) (by simp [originalTriangleTest])

def actualFlagTriComplex (G : SimpleGraph (Fin n)) :=
  originalTriComplex G.cliqueComplex

def actualLMTriComplex (Y : Set (Finset (Fin n))) :=
  originalTriComplex (TopComb.LinialMeshulam.lmSimplicial 2 Y)

theorem flag_originalEdgeTest_present (G : SimpleGraph (Fin n)) (e : OriginalEdge G.cliqueComplex) :
    originalEdgeTest G.cliqueComplex e ∈ G.edgeSet :=
  (mem_edgeSet G).mpr (((clique_isEdge_iff G).mp e.property.2).resolve_left e.property.1.ne)

theorem lm_originalTriangleTest_present (Y : Set (Finset (Fin n)))
    (f : OriginalTriangle (TopComb.LinialMeshulam.lmSimplicial 2 Y)) :
    originalTriangleTest (TopComb.LinialMeshulam.lmSimplicial 2 Y) f ∈ Y := by
  have h := originalTriangleTest_mem (TopComb.LinialMeshulam.lmSimplicial 2 Y) f
  have hc := originalTriangleTest_card (TopComb.LinialMeshulam.lmSimplicial 2 Y) f
  rw [TopComb.LinialMeshulam.mem_lmSimplicial (by norm_num)] at h
  rcases h.2 with h | h
  · omega
  · exact h.2

end RandomThresholds
