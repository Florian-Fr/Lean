module

public import TopologicalFLM.Failure
public import TopComb.Homotopy.Truncated
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Neighborhood
open TopComb
open AbstractSimplicialComplex TauCeti.SetLike Topology
open scoped Classical
variable {I V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)

open ContinuousMap
variable (L : AbstractSimplicialComplex V) {T : Type*} [TopologicalSpace T]
def into (h : ∀ s, s ∈ L → s ∈ K) : C(L.Realization,K.Realization) :=
  lift K (coord L) (coord_prob L) (fun x => .inr (by rw [supp_coord];exact h _ (L.support_mem x)))
theorem coord_ext {x y : K.Realization} (he : coord K x = coord K y) : x = y :=
  (K.isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding.injective he

local instance : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
abbrev points (K : AbstractSimplicialComplex V) := (Set.univ : Set K.Realization)
local instance : CWComplex (Set.univ : Set K.Realization) := K.realizationCWComplex
abbrev skeleton (r) := Truncated.sk (points K) r
theorem mem_skeleton (x : K.Realization) (r) : x ∈ skeleton K r ↔ x.val.support.card ≤ r+1 := by
  change x ∈ (Topology.RelCWComplex.skeletonLT (Set.univ : Set K.Realization) (↑(r+1) : ℕ∞) : Set _) ↔ _
  rw [skeletonLT_realizationCWComplex]
  exact ENat.natCast_le_natCast

def wrap : C(K.Realization,points K) := ⟨fun x => ⟨x,Set.mem_univ x⟩,by fun_prop⟩
def unwrap : C(points K,K.Realization) := ⟨Subtype.val,continuous_subtype_val⟩
theorem extension {r : ℕ} (ht : Truncated.IsType T r) (f : C(L.Realization,T))
    (h : ∀ s, s ∈ L → s ∈ K) (he : ∀ s, s ∈ K → s.card ≤ r+2 → s ∈ L) :
    ∃ g : C(K.Realization,T), (g.comp (into K L h)).Homotopic f := by
  let u : C(skeleton K (r+1),K.Realization) := ⟨Subtype.val,continuous_subtype_val⟩
  have hu (x : skeleton K (r+1)) : Good L (supp (coord K x.val)) := by
    rw [supp_coord];exact .inr (he _ (K.support_mem x.val) ((mem_skeleton K _ _).mp x.property))
  let v := lift L ((coord K).comp u) (fun x => coord_prob K x.val) hu
  obtain ⟨b,hb⟩ := Truncated.extend_sk (points K) ht (f.comp v)
  let g := b.comp (wrap K)
  let a := into K L h
  have ha (x : L.Realization) : coord K (a x) = coord L x := rfl
  have hg (x : L.Realization) (hx : x ∈ skeleton L r) : g (a x) = f x := by
    have hx' : a x ∈ skeleton K (r+1) := by
      rw [mem_skeleton,←supp_coord,ha,supp_coord]
      exact Nat.le_succ_of_le ((mem_skeleton L _ _).mp hx)
    let y : skeleton K (r+1) := ⟨a x,hx'⟩
    have hh := DFunLike.congr_fun hb y
    exact hh.trans (congrArg f (coord_ext L (x := v y) (y := x) rfl))
  have hh : ((g.comp a).comp (unwrap L)).Homotopic (f.comp (unwrap L)) := by
    apply Truncated.detect_sk (points L) ht
    have eq : ((g.comp a).comp (unwrap L)).comp (Truncated.inc (points L) r) =
        (f.comp (unwrap L)).comp (Truncated.inc (points L) r) := ContinuousMap.ext fun x => hg _ x.2
    rw [eq]
  exact ⟨g,hh.comp (Homotopic.refl (wrap L))⟩

/-- If every output lies in the carrier of its input, the straight segment
is a homotopy in the realization. -/
theorem carried (f : C(K.Realization,K.Realization))
    (h : ∀ x, supp (coord K (f x)) ⊆ supp (coord K x)) : f.Homotopic (ContinuousMap.id _) := by
  let w : C(unitInterval × K.Realization,V → ℝ) :=
    ⟨fun z => (1-z.1.val) • coord K (f z.2) + z.1.val • coord K z.2,by fun_prop⟩
  have hw (z) : w z ∈ simplex V := by
    have a := coord_prob K (f z.2)
    have b := coord_prob K z.2
    refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr z.1.2.2) (a.1 i)) (mul_nonneg z.1.2.1 (b.1 i)),?_⟩
    change ∑ i,((1-z.1.val)*coord K (f z.2) i+z.1.val*coord K z.2 i) = 1
    simp [sum_add_distrib,←mul_sum,a.2,b.2]
  have hz (z) : Good K (supp (w z)) := by
    have hd : Good K (supp (coord K z.2)) := .inr (by rw [supp_coord];exact K.support_mem _)
    refine hd.sub (fun i hi => ?_)
    by_contra hn
    have hn' : i ∉ supp (coord K (f z.2)) := fun e => hn (h _ e)
    simp only [mem_supp,not_not] at hn hn'
    exact mem_supp.mp hi (by simp [w,hn,hn'])
  let H := lift K w hw hz
  refine ⟨⟨H,fun x => coord_ext K ?_,fun x => coord_ext K ?_⟩⟩
  · change w (0,x) = coord K (f x);simp [w]
  · change w (1,x) = coord K x;simp [w]
end TopologicalFLM.Neighborhood
