import RandomThresholds.LocalGlobalWeakCircleLoop
import RandomThresholds.TopologyGroupoid

/-! A small actual drawn disk touches at most three times its area
many vertices, and projected compatible word classes have trivial
boundary in the actual fundamental groupoid. Neither step relies
on a mod-two filling or a homological surrogate. -/
namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex RandomThresholds.TriComplex
noncomputable section

namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

theorem card_vertices_le_three_area : D.n≤3*D.area := by
  classical
  have h : D.incidence.faces.biUnion id=univ := by
    ext v
    simp only [mem_biUnion,mem_univ,iff_true, id_eq]
    exact D.disk_vertex_in_triangle v
  have hc := card_biUnion_le (s:=D.incidence.faces) (t:=id)
  rw [h,card_univ,Fintype.card_fin] at hc
  have hsum : ∑ t∈D.incidence.faces, t.card = 3*D.area := by
    rw [show ∑ t∈D.incidence.faces, t.card = ∑ t∈D.incidence.faces, 3 from
      sum_congr rfl (fun t ht => ((mem_sizeFaces _ _).mp ht).2)]
    simp [Nat.mul_comm]
  exact hc.trans_eq hsum

theorem edgeLoop_null (γ : WeakDrawnCircle D.complex b) :
    EdgePathGroup.mk γ.edgeLoop=1 := by
  let := D.realization_contractible
  let : SimplyConnectedSpace D.complex.Realization := inferInstance
  have : Subsingleton (D.complex.EdgePathGroup (γ.vertex 0)) :=
    (D.complex.edgePathGroupMulEquivFundamentalGroup (γ.vertex 0)).injective.subsingleton
  exact Subsingleton.elim _ _

def boundaryCircle : WeakDrawnCircle D.complex b where
  vertex := D.boundaryVertex
  edge := D.boundary_isEdge

end DiskDomain

namespace WeakDrawnDisk
variable {ι A : Type*} {K : AbstractSimplicialComplex ι} {b : ℕ}
  {γ : WeakDrawnCircle K b} (d : WeakDrawnDisk γ)

def supportUnion (s : ι → Finset A) [DecidableEq A] : Finset A :=
  univ.biUnion (s ∘ d.vertexMap)

theorem supportUnion_contains [DecidableEq A] (s : ι → Finset A) (v : Fin d.domain.n) :
    s (d.vertexMap v) ⊆ d.supportUnion s := by
  intro x hx
  exact mem_biUnion.mpr ⟨v,mem_univ _,hx⟩

theorem supportUnion_card [DecidableEq A] (s : ι → Finset A) (B : ℕ) (hs : ∀ v,(s (d.vertexMap v)).card≤B) :
    (d.supportUnion s).card≤3*d.domain.area*B := by
  have h := card_biUnion_le (s:=(univ : Finset (Fin d.domain.n))) (t:=s ∘ d.vertexMap)
  apply h.trans
  calc
    _ ≤ ∑ v : Fin d.domain.n,B := sum_le_sum (fun v _ => hs v)
    _ = d.domain.n*B := by simp
    _ ≤ 3*d.domain.area*B := Nat.mul_le_mul_right _ d.domain.card_vertices_le_three_area

end WeakDrawnDisk

/-- A path-class projection into an actual triangular-cell groupoid.
Only the local triangle identities and constant-edge identity are
needed to transport an actual null loop. -/
structure WordProjection {ι V E F : Type*} (K : AbstractSimplicialComplex ι)
    (X : TriComplex V E F) where
  vertex : ι → V
  edge : ∀ {a b : ι}, K.IsEdge a b → X.WordClass (vertex a) (vertex b)
  loop : ∀ a (h : K.IsEdge a a), edge h=WordClass.id (vertex a)
  triangle : ∀ {a b c : ι} (hab : K.IsEdge a b) (hbc : K.IsEdge b c) (hac : K.IsEdge a c),
    K.IsTriangle a b c → (edge hab).comp (edge hbc)=edge hac

namespace WordProjection
variable {ι V E F : Type*} {K : AbstractSimplicialComplex ι} {X : TriComplex V E F}
  (P : WordProjection K X)

def path : ∀ {a b : ι}, K.EdgePath a b → X.WordClass (P.vertex a) (P.vertex b)
  | _,_,.nil => WordClass.id _
  | _,_,.cons h p => (P.edge h).comp (path p)

@[simp] theorem path_nil (a : ι) : P.path (.nil : K.EdgePath a a)=WordClass.id (P.vertex a) := rfl

@[simp] theorem path_cons {a b c : ι} (h : K.IsEdge a b) (p : K.EdgePath b c) :
    P.path (.cons h p)=(P.edge h).comp (P.path p) := rfl

theorem path_append {a b c : ι} (p : K.EdgePath a b) (q : K.EdgePath b c) :
    P.path (p.append q)=(P.path p).comp (P.path q) := by
  induction p with
  | nil => exact (WordClass.id_comp _).symm
  | cons h p ih =>
    rw [EdgePath.cons_append,path_cons,ih,path_cons,WordClass.comp_assoc]

theorem path_step {a b : ι} {p q : K.EdgePath a b} (h : K.EdgePathStep p q) :
    P.path p=P.path q := by
  cases h with
  | loop_del p ha q => rw [P.path_append,P.path_cons,P.loop,WordClass.id_comp,P.path_append]
  | loop_ins p ha q => rw [P.path_append,P.path_append,P.path_cons,P.loop,WordClass.id_comp]
  | triangle_contract p hab hbc hac ht q =>
    rw [P.path_append,P.path_append,P.path_cons,P.path_cons,P.path_cons,
      ← WordClass.comp_assoc (P.edge hab),P.triangle hab hbc hac ht]
  | triangle_expand p hab hbc hac ht q =>
    rw [P.path_append,P.path_append,P.path_cons,P.path_cons,P.path_cons,
      ← WordClass.comp_assoc (P.edge hab),P.triangle hab hbc hac ht]

theorem path_homotopic {a b : ι} {p q : K.EdgePath a b} (h : K.EdgePathHomotopic p q) :
    P.path p=P.path q := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (P.path_step hstep)

theorem path_null {a : ι} (p : K.EdgePath a a) (h : EdgePathGroup.mk p=1) :
    P.path p=WordClass.id (P.vertex a) := by
  have hh : K.EdgePathHomotopic p (.nil : K.EdgePath a a) :=
    EdgePathClass.exact (by rw [← EdgePathGroup.mk_def,← EdgePathGroup.mk_def,EdgePathGroup.mk_nil,h])
  exact P.path_homotopic hh

theorem boundary_path_null {b : ℕ} (D : DiskDomain b) (P : WordProjection D.complex X) :
    P.path D.boundaryCircle.edgeLoop=WordClass.id (P.vertex (D.boundaryVertex 0)) :=
  P.path_null _ (D.edgeLoop_null D.boundaryCircle)

end WordProjection

end
end RandomThresholds.LocalGlobal
