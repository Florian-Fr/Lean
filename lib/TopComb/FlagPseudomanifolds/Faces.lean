module

public import TopComb.FlagPseudomanifolds.Induction
public import TopComb.ManifoldFaceNumbers.HomologyManifold

/-! # Connectivity of graphs of higher-dimensional faces

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical

open ManifoldFaceNumbers Pseudomanifold
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {n d : ℕ} {T S : Finset ι}

/-- The graph on `m`-element faces. Distinct such faces belong to a common
`(m+1)`-element face exactly when their union is a face of size at most `m+1`. -/
def faceGraph (K : PreAbstractSimplicialComplex ι) (m : ℕ) :
    SimpleGraph (supers K ∅ m) where
  Adj s t := s.val ≠ t.val ∧ s.val ∪ t.val ∈ K ∧ #(s.val ∪ t.val) ≤ m+1
  symm := by
    constructor
    intro x y h
    rw [union_comm]
    exact ⟨h.1.symm,h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem normal_connected {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hk : IsNormalPseudomanifold K (m+q-1)) (hf : K.IsFlag) :
    (faceGraph K m).IsVertexConnected ((2*m*q : ℕ) : ℕ∞) := by
  rw [SimpleGraph.isVertexConnected_iff]
  constructor
  · have h := normal_data (by omega) hk hf
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m+q)] at h
    have h' := incidence_lower h (S := ∅) (.inl rfl)
      (m := m) (by simpa) (by omega)
    rw [card_empty,Nat.sub_zero,Nat.add_sub_cancel_left,Nat.mul_add,Nat.mul_one] at h'
    rw [ENat.card_eq_coe_natCard,Nat.card_eq_fintype_card,Fintype.card_coe]
    exact_mod_cast (by omega : 2*m*q+1 ≤ #(supers K ∅ m))
  intro A hA x y
  let F := (Set.toFinite A).toFinset.image Subtype.val
  have hF : #F < 2*m*q := by
    rw [← (Set.toFinite _).cast_ncard_eq] at hA
    unfold F
    rw [card_image_of_injective _ Subtype.val_injective,← Set.ncard_eq_toFinset_card]
    exact Nat.cast_lt.mp hA
  have hmF (s) (hs : s ∈ F) : #s = m := by
    obtain ⟨s,_,rfl⟩ := mem_image.mp hs
    exact (mem_supers.mp s.property).2.2
  have hnode (z : (Aᶜ : Set _)) : Node K m F z.val.val := by
    obtain ⟨hz,_,he⟩ := (mem_supers_pos hm).mp z.val.property
    refine ⟨hz,he,fun h => z.property ?_⟩
    obtain ⟨w,hw,hwz⟩ := mem_image.mp h
    rw [← Subtype.ext hwz]
    exact (Set.toFinite A).mem_toFinset.mp hw
  have hex (s) (hs : Node K m F s) : ∃ z : (Aᶜ : Set _), z.val.val = s := by
    let v : supers K ∅ m := ⟨s,(mem_supers_pos hm).mpr ⟨hs.1,empty_subset _,hs.2.1⟩⟩
    exact ⟨⟨v,fun hv => hs.2.2
      (mem_image.mpr ⟨v,(Set.toFinite A).mem_toFinset.mpr hv,rfl⟩)⟩,rfl⟩
  let G := (faceGraph K m).induce Aᶜ
  let c (s) := ∃ z, G.Reachable x z ∧ z.val.val = s
  have hstep (s t) (_ : Node K m F s) (ht : Node K m F t)
      (hu : s ∪ t ∈ K) (hc : #(s ∪ t) ≤ m+1) : c s → c t := by
    by_cases he : s = t
    · rw [he]
      exact id
    rintro ⟨z,hz,rfl⟩
    obtain ⟨w,rfl⟩ := hex t ht
    have hadj : G.Adj z w := ⟨he,hu,hc⟩
    exact ⟨w,hz.trans hadj.reachable,rfl⟩
  have hloc : Local K m F c := fun s t hs ht hu hc =>
    ⟨hstep s t hs ht hu hc,hstep t s ht hs (by rwa [union_comm]) (by rwa [union_comm])⟩
  obtain ⟨z,hz,hzy⟩ := (noCut_normal hm hq hk hf F hmF hF c hloc _ _
    (hnode x) (hnode y)).mp ⟨x,.refl _,rfl⟩
  rwa [← show z = y from Subtype.ext (Subtype.ext hzy)]

theorem normal_of_manifold {k : Type*} [Field k] (hn : 1 ≤ n)
    (hm : IsHomologyManifold k K n) (hc : IsConnectedComplex K) :
    IsNormalPseudomanifold K n := by
  have h2 (s) (hs : K.IsRidge n s) : (K.incidentFacets n s).encard = 2 := by
    rw [← (Set.toFinite _).cast_ncard_eq,incidentFacets_def]
    obtain ⟨hs,hs'⟩ := isRidge_iff.mp hs
    exact_mod_cast hm.ncard_facets (by omega) (.inr hs) hs'
  refine ⟨isClosedWeakPseudomanifold_iff.mpr ⟨isWeakPseudomanifold_iff.mpr
    ⟨hm.isPure,fun s hs => (h2 s hs).le⟩,pseudomanifoldBoundary_eq_bot_iff.mpr
      fun s hs => ?_⟩,hc,fun s hs hcs => ?_⟩
  · obtain ⟨hr,he⟩ := isBoundaryRidge_iff.mp hs
    exact absurd ((h2 s hr).symm.trans he) (by decide)
  · exact isAcyclicBelow_two_iff.mp ((hm.2 s hs).1.mono (by omega))

/-- Theorem 5.1. The graph `G_k` has nodes of size `k+1`. -/
theorem skeleton {R : Type*} [Field R] (hm : IsHomologyManifold R K n)
    (hc : IsConnectedComplex K) (hf : K.IsFlag) {k : ℕ} (hk : k < n) :
    (faceGraph K (k+1)).IsVertexConnected ((2*(k+1)*(n-k) : ℕ) : ℕ∞) := by
  apply normal_connected (by omega) (by omega) _ hf
  rw [show k+1+(n-k)-1=n by omega]
  exact normal_of_manifold (by omega) hm hc

end TopComb.FlagPseudomanifolds
