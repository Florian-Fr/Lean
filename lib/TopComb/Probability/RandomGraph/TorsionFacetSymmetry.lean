module

public import TopComb.Probability.RandomGraph.TorsionPivotal
public import TopComb.Simplicial.OrientedChains
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Boundaries of facets in a random complex with complete lower skeleton

A random family of sets with `d + 1` elements on a finite linearly ordered vertex set retains each
set independently with probability `p`. The boundary of a given facet lies outside the span of the
boundaries of the retained facets with probability at most `(d + 1) / (p (n - d))`, where `n` is the
number of vertices, over every field (`outsideSpanProb_facetBoundary`). The proof compares the
expected number of essential columns with the number of sets with `d` elements, and uses that vertex
permutations act transitively on facets and change boundaries only by nonzero scalars.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain Submodule Set
open scoped BigOperators Classical

namespace TopComb.LinialMeshulam

open TopComb.RandomGraph

universe u

variable {α : Type u} [LinearOrder α] [Fintype α]
variable {K : Type u} [Field K]

/-- The sets with `k` elements in a finite type. -/
abbrev SizeFaces (α : Type*) (k : ℕ) :=
  {s : Finset α // s.card = k}

/-- Chains supported on the sets with `d` elements. -/
abbrev ridgeSpace (K : Type*) [Field K] (α : Type*) [LinearOrder α] (d : ℕ) :=
  Finsupp.supported K K (faces (Set.univ : Set (Finset α)) d)

omit [LinearOrder α] in
theorem card_sizeFaces (d : ℕ) : Fintype.card (SizeFaces α d) =
    (Fintype.card α).choose d := by
  let e : SizeFaces α d ≃ ↥((univ : Finset α).powersetCard d) :=
    Equiv.subtypeEquivRight (fun s => by simp)
  rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_univ]

theorem ridgeSpace_finrank (d : ℕ) : Module.finrank K (ridgeSpace K α d) =
    (Fintype.card α).choose d := by
  have h := (Finsupp.supportedEquivFinsupp (R := K) (M := K)
    (faces (Set.univ : Set (Finset α)) d)).finrank_eq
  classical
  let : Fintype ↥(faces (Set.univ : Set (Finset α)) d) := Fintype.ofFinite _
  calc
    _ = _ := h
    _ = Fintype.card ↥(faces (Set.univ : Set (Finset α)) d) * Module.finrank K K :=
      Module.finrank_finsupp K K
    _ = _ := by
      rw [Module.finrank_self, mul_one]
      let e : ↥(faces (Set.univ : Set (Finset α)) d) ≃ SizeFaces α d :=
        Equiv.subtypeEquivRight (fun s => by simp [faces])
      rw [Fintype.card_congr e, card_sizeFaces]

/-- The boundary of a set with `d + 1` elements, as a chain on sets with `d` elements. -/
def facetBoundary (d : ℕ) (s : SizeFaces α (d+1)) : ridgeSpace K α d :=
  ⟨bdFace K s.val, by
    change supp K Set.univ d (bdFace K s.val)
    rw [← bd_single_one]
    apply supp_bd K (by simp)
    rw [supp_iff]
    intro t ht
    have he : t = s.val := by
      by_contra h
      exact ht (Finsupp.single_eq_of_ne h)
    subst t
    exact ⟨Set.mem_univ _, s.property⟩⟩

/-- The action of a vertex permutation on the sets with `k` elements. -/
def facePerm (k : ℕ) (e : Equiv.Perm α) : Equiv.Perm (SizeFaces α k) where
  toFun s := ⟨s.val.image e, (card_image_of_injective _ e.injective).trans s.property⟩
  invFun s := ⟨s.val.image e.symm, (card_image_of_injective _ e.symm.injective).trans s.property⟩
  left_inv s := by apply Subtype.ext; ext x; simp
  right_inv s := by apply Subtype.ext; ext x; simp

theorem exists_facePerm (k : ℕ) (s t : SizeFaces α k) :
    ∃ e : Equiv.Perm α, facePerm k e s = t := by
  classical
  let es : ↥s.val ≃ ↥t.val := Finset.equivOfCardEq (s.property.trans t.property.symm)
  let ec : {a // a ∉ s.val} ≃ {a // a ∉ t.val} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
      simp [s.property,t.property])
  let e := (Equiv.sumCompl (· ∈ s.val)).symm.trans ((Equiv.sumCongr es ec).trans
    (Equiv.sumCompl (· ∈ t.val)))
  refine ⟨e, Subtype.ext ?_⟩
  change s.val.image e = t.val
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have he : (Equiv.sumCompl (· ∈ s.val)).symm v = Sum.inl ⟨v,hv⟩ :=
      (Equiv.symm_apply_eq _).2 rfl
    change e v ∈ t.val
    simp [e,he, (es ⟨v,hv⟩).property]
  · intro hx
    let v := es.symm ⟨x,hx⟩
    have hv : (v.val : α) ∈ s.val := v.property
    refine mem_image.mpr ⟨v.val,hv,?_⟩
    have he : (Equiv.sumCompl (· ∈ s.val)).symm v.val = Sum.inl v :=
      (Equiv.symm_apply_eq _).2 rfl
    simp [e,he,v]


omit [Fintype α] in
/-- The oriented image of a basis simplex under a vertex permutation is a
nonzero scalar multiple of the image simplex. -/
theorem chainMap_single_perm (e : Equiv.Perm α) (s : Finset α) :
    ∃ a : K, a ≠ 0 ∧ chainMap K e (Finsupp.single s 1) =
      a • Finsupp.single (s.image e) 1 := by
  rw [chainMap_single, one_smul]
  have hset : ((s.sort (· ≤ ·)).map e).toFinset = s.image e := by
    ext v
    simp
  refine ⟨oriented K ((s.sort (· ≤ ·)).map e) ((s.sort (· ≤ ·)).map e).toFinset, ?_, ?_⟩
  · have h := oriented_eq_smul K ((s.sort (· ≤ ·)).map e)
    -- scalar is forced nonzero by the inverse vertex map
    intro hz
    have hz' : oriented K ((s.sort (· ≤ ·)).map e) = 0 := by
      rw [h, hz, zero_smul]
    have hzero : chainMap K e (Finsupp.single s 1) = 0 := by
      simpa [chainMap_single] using hz'
    have hcomp := chainMap_comp K e e.symm (Finsupp.single s (1 : K))
    rw [hzero,map_zero] at hcomp
    have he : e.symm ∘ e = id := by ext x; simp
    rw [he,chainMap_id] at hcomp
    exact (one_ne_zero (α := K))
      (by simpa using (congrArg (fun c : Finset α →₀ K => c s) hcomp).symm)
  · exact (oriented_eq_smul K ((s.sort (· ≤ ·)).map e)).trans (by rw [hset])

omit [Fintype α] in
/-- A vertex permutation changes boundaries by nonzero scalars. -/
theorem chainMap_boundary_perm (e : Equiv.Perm α) (s : Finset α) :
    ∃ a : K, a ≠ 0 ∧ chainMap K e (bdFace K s) =
      a • bdFace K (s.image e) := by
  obtain ⟨a,ha,h⟩ := chainMap_single_perm (K := K) e s
  refine ⟨a,ha,?_⟩
  rw [← bd_single_one, ← bd_chainMap K e.injective, h, map_smul, bd_single_one]

/-- The span of the boundaries of a family of facets, in the space of all chains. -/
def ambientBoundarySpan (d : ℕ) (S : Finset (SizeFaces α (d+1))) :
    Submodule K (Finset α →₀ K) :=
  columnSpan (K := K) (fun s : SizeFaces α (d+1) => bdFace K s.val) S

omit [Fintype α] in
theorem facetBoundary_mem_span_iff (d : ℕ) (s : SizeFaces α (d+1))
    (S : Finset (SizeFaces α (d+1))) :
    facetBoundary (K:=K) d s ∈ columnSpan (K:=K) (facetBoundary (K:=K) d) S ↔
      bdFace K s.val ∈ ambientBoundarySpan (K:=K) d S := by
  unfold ambientBoundarySpan columnSpan
  have h := Submodule.apply_mem_span_image_iff_mem_span
    (f := (ridgeSpace K α d).subtype) (x := facetBoundary (K:=K) d s)
    (s := (facetBoundary (K:=K) d) '' (S : Set (SizeFaces α (d+1))))
    (Submodule.subtype_injective _)
  rw [Set.image_image] at h
  exact h.symm

omit [Fintype α] in
theorem ambientBoundarySpan_perm_forward (d : ℕ)
    (e : Equiv.Perm α) (s : SizeFaces α (d+1))
    (S : Finset (SizeFaces α (d+1))) :
    bdFace K s.val ∈ ambientBoundarySpan (K:=K) d S →
    bdFace K ((facePerm (d+1) e) s).val ∈
      ambientBoundarySpan (K:=K) d (S.map (facePerm (d+1) e).toEmbedding) := by
  intro h
  let target := ambientBoundarySpan (K:=K) d (S.map (facePerm (d+1) e).toEmbedding)
  have hmap : ambientBoundarySpan (K:=K) d S ≤ target.comap (chainMap K e) := by
    apply Submodule.span_le.mpr
    rintro x ⟨j,hj,rfl⟩
    obtain ⟨a,ha,hb⟩ := chainMap_boundary_perm (K:=K) e j.val
    change chainMap K e (bdFace K j.val) ∈ target
    rw [hb]
    apply target.smul_mem
    change bdFace K (j.val.image e) ∈ Submodule.span K _
    apply Submodule.subset_span
    exact ⟨facePerm (d+1) e j,Finset.mem_map_of_mem _ hj,rfl⟩
  have hs := hmap h
  change chainMap K e (bdFace K s.val) ∈ target at hs
  obtain ⟨a,ha,hb⟩ := chainMap_boundary_perm (K:=K) e s.val
  rw [hb] at hs
  have hh := target.smul_mem a⁻¹ hs
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at hh
  exact hh

omit [Fintype α] in
theorem facePerm_symm (k : ℕ) (e : Equiv.Perm α) :
    facePerm k e.symm = (facePerm k e).symm := by
  ext s : 1
  rfl

omit [Fintype α] in
theorem facetBoundary_span_perm (d : ℕ) (e : Equiv.Perm α)
    (s : SizeFaces α (d+1)) (S : Finset (SizeFaces α (d+1))) :
    facetBoundary (K:=K) d s ∈ columnSpan (K:=K) (facetBoundary (K:=K) d) S ↔
      facetBoundary (K:=K) d ((facePerm (d+1) e) s) ∈
        columnSpan (K:=K) (facetBoundary (K:=K) d) (S.map (facePerm (d+1) e).toEmbedding) := by
  rw [facetBoundary_mem_span_iff,facetBoundary_mem_span_iff]
  constructor
  · exact ambientBoundarySpan_perm_forward d e s S
  · intro h
    have h' := ambientBoundarySpan_perm_forward d e.symm ((facePerm (d+1) e) s)
      (S.map (facePerm (d+1) e).toEmbedding) h
    rw [facePerm_symm, Equiv.symm_apply_apply] at h'
    have he : (S.map (facePerm (d+1) e).toEmbedding).map
        (facePerm (d+1) e).symm.toEmbedding = S := by
      ext x
      simp
    rwa [he] at h'

/-- **The boundary of a facet is filled.** The boundary of a fixed set with `d + 1` elements lies
outside the span of the boundaries of the retained sets with probability at most
`(d + 1) / (p (n - d))`. -/
theorem outsideSpanProb_facetBoundary (d : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (s : SizeFaces α (d+1)) :
    outsideSpanProb (K:=K) p (facetBoundary (K:=K) d) s ≤
      (d+1 : ℝ) / (p * (Fintype.card α - d : ℕ)) := by
  have h := outsideSpanProb_le_rank_div_of_equal (K:=K) hp hp'
    (facetBoundary (K:=K) d) s (fun j => by
      obtain ⟨e,he⟩ := exists_facePerm (d+1) j s
      simpa [he] using outsideSpanProb_eq_of_perm (K:=K) p (facetBoundary (K:=K) d)
        j (facePerm (d+1) e) (facetBoundary_span_perm d e j))
  rw [ridgeSpace_finrank, card_sizeFaces] at h
  apply h.trans
  have hd : d+1 ≤ Fintype.card α := by
    simpa [s.property] using card_le_univ s.val
  have ha : 0 < Fintype.card α - d := by omega
  have hc : 0 < (Fintype.card α).choose (d+1) := Nat.choose_pos hd
  apply (div_le_div_iff₀ (mul_pos hp (by exact_mod_cast hc))
    (mul_pos hp (by exact_mod_cast ha))).mpr
  have hchoose := Nat.choose_mul (n:=Fintype.card α) (k:=d+1) (s:=d) (by omega)
  rw [Nat.choose_succ_self_right, show d+1-d=1 by omega, Nat.choose_one_right] at hchoose
  have heq := congrArg (fun z : ℕ => (z : ℝ)) hchoose
  push_cast at heq
  nlinarith

end TopComb.LinialMeshulam
