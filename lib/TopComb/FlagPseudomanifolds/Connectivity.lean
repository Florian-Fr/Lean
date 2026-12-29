module

public import TopComb.FlagPseudomanifolds.Cuts
public import TopComb.BannerComplexes.PseudomanifoldGraphs

/-! # Vertex connectivity and cuts of the face graph

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical

open BannerComplexes Pseudomanifold
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {n d : ℕ} {T S : Finset ι}

/-- Theorem 1.1, with `n = d−1`. No normality assumption. -/
theorem connected (hn : 1 ≤ n) (hK : K.IsPseudomanifold n)
    (hb : K.pseudomanifoldBoundary n = ⊥) (hne : K ≠ ⊥) (hf : K.IsFlag) :
    (vertexGraph K).IsVertexConnected ((2*n : ℕ) : ℕ∞) :=
  isVertexConnected_two_mul_of_isFlag hn (Set.toFinite _) hK hb hne hf

omit [Fintype ι] in
theorem flag_link (hf : K.IsFlag) {v : ι} (hv : {v} ∈ K) : (link K {v}).IsFlag := by
  apply isFlag_iff.mpr
  intro S hs h
  have hS : S ∈ K := isFlag_iff.mp hf hs fun _ ht hts hc => link_le (h ht hts hc)
  have h' (x) (hx : x ∈ S) : {x} ∈ link K {v} :=
    h (singleton_nonempty x) (singleton_subset_iff.mpr hx) (by simp)
  apply mem_link.mpr
  refine ⟨hS,disjoint_singleton_right.mpr (fun hx => ?_),?_⟩
  · exact notMem_of_mem_link_singleton (h' v hx) (mem_singleton_self v)
  · rw [union_comm,← insert_eq]
    exact insert_flag hf hS hv (fun x hx => insert_mem_link_singleton (h' x hx))

theorem propagate (hn : 1 ≤ n) (hK : IsNormalPseudomanifold K n) (hf : K.IsFlag)
    (hc : #S < 2*n) (c : ι → Prop)
    (he : ∀ x y, x ∉ S → y ∉ S → x ≠ y → {x,y} ∈ K → (c x ↔ c y))
    {v w : ι} (hv : {v} ∈ K) (hw : {w} ∈ K) (hvs : v ∉ S) (hws : w ∉ S) :
    c v ↔ c w := by
  let T : Set (Rigidity.vertices K) := {x | x.val ∈ S}
  have hT : T.encard < ((2*n : ℕ) : ℕ∞) := by
    have h' : T.ncard ≤ #S := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h => h) Subtype.val_injective.injOn
    rw [← (Set.toFinite T).cast_ncard_eq]
    exact Nat.cast_lt.mpr (h'.trans_lt hc)
  have hg := isVertexConnected_of_isPureBanner hn (Set.toFinite _) hK
    (isPureBanner_of_isFlag hn (card_le_of_isPure hK.isWeakPseudomanifold.isPure) hf)
  have hpath := (SimpleGraph.isVertexConnected_iff.mp hg).2 hT
    ⟨⟨v,hv⟩,hvs⟩ ⟨⟨w,hw⟩,hws⟩
  suffices ∀ a b, ((vertexGraph K).induce Tᶜ).Reachable a b → (c a.val.val ↔ c b.val.val) from
    this _ _ hpath
  rintro a b ⟨p⟩
  induction p with
  | nil => rfl
  | @cons a b z e _ ih =>
    obtain ⟨hne,he'⟩ := oneSkeleton_adj.mp (show K.oneSkeleton.Adj a.val.val b.val.val from e)
    exact (he _ _ a.property b.property hne he').trans ih

theorem noCut_one (hn : 1 ≤ n) (hK : IsNormalPseudomanifold K n) (hf : K.IsFlag) :
    NoCut K 1 n := by
  intro F _ hF c he s t hs ht
  obtain ⟨v,rfl⟩ := card_eq_one.mp hs.2.1
  obtain ⟨w,rfl⟩ := card_eq_one.mp ht.2.1
  let B := univ.filter fun x => {x} ∈ F
  have hb : #B < 2*n := by
    have h : #B ≤ #F := card_le_card_of_injOn (fun x => {x}) (fun _ hx =>
      (mem_filter.mp hx).2) singleton_injective.injOn
    simpa using h.trans_lt hF
  apply propagate hn hK hf hb (fun x => c {x}) _ hs.1 ht.1
    (fun hx => hs.2.2 (mem_filter.mp hx).2) (fun hx => ht.2.2 (mem_filter.mp hx).2)
  intro x y hx hy _ hxy
  exact he {x} {y} ⟨vertex_of_mem hxy (by simp),card_singleton _,
    fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)⟩ ⟨vertex_of_mem hxy (by simp),card_singleton _,
    fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩)⟩ (by simpa) (by
      simpa using (card_le_two (a := x) (b := y)))

end TopComb.FlagPseudomanifolds
