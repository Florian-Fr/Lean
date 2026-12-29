module

public import TopComb.ShellabilityObstructions.Families
public import TopComb.CohenMacaulay.Shellable

/-!
# Pure skeleta and sequential Cohen–Macaulayness

In arXiv:0810.0311, §1.1, the pure skeleton of dimension `r-1` is the complex generated
by the faces of size `r`. The empty face is implicit in the precomplex convention.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex
open TopComb.ShellabilityObstructions

namespace TopComb.FlagObstructions

variable {V : Type} {K : PreAbstractSimplicialComplex V} {n : ℕ} {v : V}

/-- The faces contained in a face of cardinality `n`. -/
def layer (K : PreAbstractSimplicialComplex V) (n : ℕ) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ t ∈ K, #t = n ∧ s ⊆ t}
  isRelLowerSet_faces := by
    rintro s ⟨h,t,ht,he,hs⟩
    exact ⟨h,fun u hu hne => ⟨hne,t,ht,he,hu.trans hs⟩⟩

theorem layer_le (K : PreAbstractSimplicialComplex V) (n : ℕ) : layer K n ≤ K := by
  rintro s ⟨hne,_,ht,_,hs⟩
  exact mem_of_subset ht hs hne

theorem layer_pure (K : PreAbstractSimplicialComplex V) (n : ℕ) :
    (layer K n).IsPure (n-1) := by
  refine isPure_iff.mpr ?_
  rintro s ⟨_,t,ht,he,hs⟩
  have h := card_pos.mpr (face_nonempty ht)
  exact ⟨t,⟨face_nonempty ht,t,ht,he,Subset.rfl⟩,hs,by omega⟩

/-- The top pure skeleton of a shellable complex is shellable.
This is the filter lemma for shellable families applied to the facets. -/
theorem shellable_layer_of_top (h : IsNonpureShellable K) (hn : ∀ s ∈ K, #s ≤ n) :
    IsNonpureShellable (layer K n) := by
  classical
  obtain ⟨T,hT,hK⟩ := isNonpureShellable_iff_exists_family.mp h
  have hmem (s) (hs : s ∈ T) := (hK s).mpr ⟨hT.nonempty hs,s,hs,Subset.rfl⟩
  refine isNonpureShellable_iff_exists_family.mpr
    ⟨_,hT.filter_card (n := n) (fun s hs => hn _ (hmem s hs)),fun s => ?_⟩
  constructor
  · rintro ⟨hne,t,ht,he,hs⟩
    obtain ⟨u,hu,htu⟩ := ((hK t).mp ht).2
    obtain rfl := eq_of_subset_of_card_le htu ((hn u (hmem u hu)).trans_eq he.symm)
    exact ⟨hne,_,mem_filter.mpr ⟨hu,he⟩,hs⟩
  · rintro ⟨hne,t,ht,he⟩
    obtain ⟨ht,hc⟩ := mem_filter.mp ht
    exact ⟨hne,t,hmem t ht,hc,he⟩

variable [DecidableEq V] {R : Type*} [CommRing R]

/-- Sequential Cohen–Macaulayness over `R`, as in arXiv:0810.0311, §1.1. -/
def Sequential (R : Type*) [CommRing R] (K : PreAbstractSimplicialComplex V) : Prop :=
  ∀ n : ℕ, IsCohenMacaulay R (layer K n)

theorem cm_layer_of_shellable (h : IsNonpureShellable (layer K n)) :
    IsCohenMacaulay R (layer K n) :=
  isCohenMacaulay_of_isShellable (isShellable_iff_isNonpureShellable.mpr ⟨h,layer_pure _ _⟩)

omit [DecidableEq V] in
theorem mem_deletionOn {s : Finset V} :
    s ∈ subcomplexOn K {v}ᶜ ↔ s ∈ K ∧ v ∉ s := by
  rw [mem_subcomplexOn]
  exact and_congr_right fun _ => ⟨fun h hx => h hx rfl,
    fun h _ hx e => h (Set.mem_singleton_iff.mp e ▸ hx)⟩

theorem layer_link (K : PreAbstractSimplicialComplex V) (v : V) (n : ℕ) :
    link (layer K n) {v} = layer (link K {v}) (n-1) := by
  refine SetLike.ext fun s => ?_
  rw [mem_link_nonempty,disjoint_singleton_right,union_comm,← insert_eq]
  constructor
  · rintro ⟨hne,hv,_,t,ht,hc,hs⟩
    have hsub : s ⊆ t.erase v := subset_erase.mpr ⟨(insert_subset_iff.mp hs).2,hv⟩
    have hvt := (insert_subset_iff.mp hs).1
    refine ⟨hne,_,?_,by rw [card_erase_of_mem hvt,hc],hsub⟩
    rw [mem_link_nonempty,disjoint_singleton_right,union_comm,← insert_eq,insert_erase hvt]
    exact ⟨hne.mono hsub,notMem_erase _ _,ht⟩
  · rintro ⟨hne,t,ht,hc,hs⟩
    rw [mem_link_nonempty,disjoint_singleton_right,union_comm,← insert_eq] at ht
    have h' := card_pos.mpr ht.1
    refine ⟨hne,fun e => ht.2.1 (hs e),insert_nonempty _ _,_,ht.2.2,?_,insert_subset_insert _ hs⟩
    rw [card_insert_of_notMem ht.2.1]
    omega

theorem Sequential.link_vertex (h : Sequential R K) (v : V) :
    Sequential R (link K {v}) := by
  intro n
  simpa only [layer_link,Nat.add_sub_cancel] using (h (n+1)).link {v}

/-- If a vertex in every face of size `n` can be replaced, the pure skeleton can be
shelled from the pure skeleta of its deletion and its link. -/
theorem shellable_layer (hd : IsNonpureShellable (layer (subcomplexOn K {v}ᶜ) n))
    (hl : IsNonpureShellable (layer (link K {v}) (n-1)))
    (hr : ∀ t ∈ K, #t = n → v ∈ t →
      ∃ u ∈ K, #u = n ∧ v ∉ u ∧ t.erase v ⊆ u) :
    IsNonpureShellable (layer K n) := by
  have he : subcomplexOn (layer K n) {v}ᶜ = layer (subcomplexOn K {v}ᶜ) n := by
    refine SetLike.ext fun s => ?_
    rw [mem_deletionOn]
    constructor
    · rintro ⟨⟨hne,t,ht,hc,hs⟩,hv⟩
      by_cases hvt : v ∈ t
      · obtain ⟨u,hu,hcu,hvu,htu⟩ := hr _ ht hc hvt
        exact ⟨hne,u,mem_deletionOn.mpr ⟨hu,hvu⟩,hcu,
          (subset_erase.mpr ⟨hs,hv⟩).trans htu⟩
      exact ⟨hne,t,mem_deletionOn.mpr ⟨ht,hvt⟩,hc,hs⟩
    · rintro ⟨hne,t,ht,hc,hs⟩
      obtain ⟨ht,hv⟩ := mem_deletionOn.mp ht
      exact ⟨⟨hne,t,ht,hc,hs⟩,fun e => hv (hs e)⟩
  apply isNonpureShellable_of_link (v := v)
  · rwa [isNonpureShellable_restrict_iff_subcomplexOn,he]
  · rwa [layer_link]
  intro s hs hmax
  have ht : s ∈ link (layer K n) {v} := hs.1
  rw [mem_link_nonempty,disjoint_singleton_right,union_comm,← insert_eq] at ht
  obtain ⟨-,hv,-,t,ht,hc,hsub⟩ := ht
  obtain ⟨hvt,hst⟩ := insert_subset_iff.mp hsub
  obtain ⟨u,hu,hcu,hvu,htu⟩ := hr _ ht hc hvt
  have hsu : s ⊆ u := (subset_erase.mpr ⟨hst,hv⟩).trans htu
  have hum : u ∈ subcomplexOn (layer K n) {v}ᶜ :=
    mem_deletionOn.mpr ⟨⟨face_nonempty hu,u,hu,hcu,Subset.rfl⟩,hvu⟩
  have hcard := card_le_card (show u ⊆ s from hmax.2 hum hsu)
  have hlt := card_le_card hsub
  rw [card_insert_of_notMem hv] at hlt
  omega

end TopComb.FlagObstructions
