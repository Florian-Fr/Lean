module

public import TopComb.Index.SarkariaInequality
public import TopComb.Index.EmbeddingTest
public import TopComb.Kneser.Complex
public import TopComb.Kneser.Family

@[expose] public section

/-!
# Kneser colorings and the index of deleted joins

Section 5.8 of J. Matoušek, *Using the Borsuk–Ulam Theorem*.

* `Sarkaria.deletedJoinCx W`: the deleted join `(σ^W)^{*2}_Δ` of the simplex with vertex set `W`
  as a simplicial `ℤ₂`-complex on `Fin 2 × W` (`Sarkaria.DJVertex W`), with the exchange of the
  two copies; for `K : Cx N`, `Sarkaria.deletedJoinSub K` is the subcomplex `K^{*2}_Δ`.
* `Sarkaria.succ_ind_complement_le_chromaticNumber`: **Lemma 5.8.1**,
  `ind Δ((σ^{n-1})^{*2}_Δ ∖ K^{*2}_Δ) + 1 ≤ χ(KG(F))` for the minimal nonfaces `F` of `K`. A proper
  coloring `c` of the Kneser graph `KG(F)` with `m` colors gives the monotone equivariant map
  `F₁ ⊎ F₂ ↦ h(F₁) ⊎ h(F₂)`, `h(A) = {c(M) : M ∈ F, M ⊆ A}`, to the face poset of
  `(σ^{m-1})^{*2}_Δ`, whose order complex is free with at most `m` vertices in a face.
* `Sarkaria.natCast_le_succ_ind_add_chromaticNumber`: **Theorem 5.8.2** (Sarkaria's
  coloring/embedding theorem), `n ≤ ind K^{*2}_Δ + 1 + χ(KG(F))` for the deleted join
  `Z2.complexDeletedJoin K` of the library (`n = N + 1`), by Sarkaria's inequality
  (`Sarkaria.succ_ind_le_add`) with `ind (σ^{n-1})^{*2}_Δ = n - 1` (`Z2.ind_simplexDeletedJoin`);
  `Sarkaria.exists_disjoint_eq_of_add_chromaticNumber_le`: for `d + χ(KG(F)) + 2 ≤ n`, every map
  `|K| → ℝ^d` identifies two points with disjoint supports (`Z2.aemb_eq_empty_of_not_indexLE`).

The two models of the deleted joins are related by equivariant maps that keep the barycentric
coordinates: `Sarkaria.simplexDeletedJoinMap` from the coordinate model `Z2.SimplexDeletedJoin N` to
`|deletedJoinCx (Fin (N + 1))|`, and `Sarkaria.polyhedronDeletedJoinMap` from the polyhedron of
`K^{*2}_Δ` to `Z2.complexDeletedJoin K`.
-/

noncomputable section

open Finset AbstractSimplicialComplex TauCeti.SetLike TauCeti.AbstractSimplicialComplex

namespace TopComb.Sarkaria

/-! ### The deleted join of a simplex -/

/-- The vertices of the deleted join `(σ^W)^{*2}_Δ`: a vertex `w` of the simplex in the copy
`i : Fin 2`. -/
def DJVertex (W : Type*) : Type _ := Fin 2 × W

namespace DJVertex

variable {W : Type*}

instance [DecidableEq W] : DecidableEq (DJVertex W) := inferInstanceAs (DecidableEq (Fin 2 × W))

instance [Fintype W] : Fintype (DJVertex W) := inferInstanceAs (Fintype (Fin 2 × W))

instance [Finite W] : Finite (DJVertex W) := inferInstanceAs (Finite (Fin 2 × W))

/-- The vertex `w` in the copy `i`. -/
def mk (i : Fin 2) (w : W) : DJVertex W := (i, w)

/-- The copy of a vertex. -/
def copy (p : DJVertex W) : Fin 2 := Prod.fst (α := Fin 2) (β := W) p

/-- The underlying vertex of the simplex. -/
def vertex (p : DJVertex W) : W := Prod.snd (α := Fin 2) (β := W) p

@[simp] theorem copy_mk (i : Fin 2) (w : W) : (mk i w).copy = i := rfl

@[simp] theorem vertex_mk (i : Fin 2) (w : W) : (mk i w).vertex = w := rfl

theorem mk_copy_vertex (p : DJVertex W) : mk p.copy p.vertex = p := rfl

@[simp] theorem mk_eq_mk {i j : Fin 2} {w v : W} : mk i w = mk j v ↔ i = j ∧ w = v :=
  Prod.mk.injEq _ _ _ _ ▸ Iff.rfl

theorem mk_injective (i : Fin 2) : Function.Injective (mk (W := W) i) :=
  fun _ _ h => congrArg vertex h

/-- The exchange of the two copies. -/
def swap (p : DJVertex W) : DJVertex W := mk (Equiv.swap 0 1 p.copy) p.vertex

@[simp] theorem swap_mk (i : Fin 2) (w : W) : swap (mk i w) = mk (Equiv.swap 0 1 i) w := rfl

theorem swap_involutive : Function.Involutive (swap (W := W)) := fun p => by
  change mk _ _ = p
  simp [swap, mk_copy_vertex]

instance : MulAction ℤˣ (DJVertex W) := Z2.ofInvolution swap swap_involutive

theorem neg_one_smul_eq (p : DJVertex W) : (-1 : ℤˣ) • p = swap p :=
  Z2.ofInvolution_neg_one_smul swap_involutive p

theorem one_smul' (p : DJVertex W) : (1 : ℤˣ) • p = p := one_smul _ p

end DJVertex

open DJVertex

section Slices

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The part of a vertex set of the deleted join in the copy `i`. -/
def slice (s : Finset (DJVertex W)) (i : Fin 2) : Finset W :=
  univ.filter fun w => DJVertex.mk i w ∈ s

@[simp] theorem mem_slice {s : Finset (DJVertex W)} {i : Fin 2} {w : W} :
    w ∈ slice s i ↔ DJVertex.mk i w ∈ s := by
  simp [slice]

theorem slice_mono {s t : Finset (DJVertex W)} (h : s ⊆ t) (i : Fin 2) : slice s i ⊆ slice t i :=
  fun _ hw => mem_slice.mpr (h (mem_slice.mp hw))

theorem slice_map_swap (s : Finset (DJVertex W)) (i : Fin 2) :
    slice (s.map ⟨((-1 : ℤˣ) • ·), MulAction.injective (-1 : ℤˣ)⟩) i =
      slice s (Equiv.swap 0 1 i) := by
  ext w
  simp only [mem_slice, Finset.mem_map, Function.Embedding.coeFn_mk, neg_one_smul_eq]
  constructor
  · rintro ⟨p, hp, he⟩
    have : p = DJVertex.mk (Equiv.swap 0 1 i) w := by
      rw [← swap_involutive p, he, swap_mk]
    exact this ▸ hp
  · intro h
    exact ⟨_, h, by rw [swap_mk, Equiv.swap_apply_self]⟩

theorem slice_map_units (u : ℤˣ) (s : Finset (DJVertex W)) :
    (slice (s.map ⟨(u • ·), MulAction.injective u⟩) 0 = slice s 0 ∧
      slice (s.map ⟨(u • ·), MulAction.injective u⟩) 1 = slice s 1) ∨
    (slice (s.map ⟨(u • ·), MulAction.injective u⟩) 0 = slice s 1 ∧
      slice (s.map ⟨(u • ·), MulAction.injective u⟩) 1 = slice s 0) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · left
    simp only [one_smul']
    exact ⟨by congr 1; ext p; simp, by congr 1; ext p; simp⟩
  · right
    exact ⟨slice_map_swap s 0, slice_map_swap s 1⟩

/-- A vertex set is determined by its two slices. -/
theorem mem_iff_mem_slice {s : Finset (DJVertex W)} {p : DJVertex W} :
    p ∈ s ↔ p.vertex ∈ slice s p.copy := by
  rw [mem_slice, DJVertex.mk_copy_vertex]

/-- The vertex set with the slices `A` and `B`. -/
def pairSet (A B : Finset W) : Finset (DJVertex W) :=
  A.map ⟨DJVertex.mk 0, DJVertex.mk_injective 0⟩ ∪ B.map ⟨DJVertex.mk 1, DJVertex.mk_injective 1⟩

theorem slice_pairSet_zero (A B : Finset W) : slice (pairSet A B) 0 = A := by
  ext w
  simp [pairSet]

theorem slice_pairSet_one (A B : Finset W) : slice (pairSet A B) 1 = B := by
  ext w
  simp [pairSet]

theorem pairSet_slice (s : Finset (DJVertex W)) : pairSet (slice s 0) (slice s 1) = s := by
  ext p
  rw [mem_iff_mem_slice (s := pairSet _ _), mem_iff_mem_slice (s := s)]
  have h : p.copy = 0 ∨ p.copy = 1 := by
    have := p.copy.isLt
    omega
  rcases h with h | h <;> rw [h]
  · rw [slice_pairSet_zero]
  · rw [slice_pairSet_one]

theorem pairSet_map_neg (A B : Finset W) :
    (pairSet A B).map ⟨((-1 : ℤˣ) • ·), MulAction.injective (-1 : ℤˣ)⟩ = pairSet B A := by
  rw [← pairSet_slice ((pairSet A B).map _), slice_map_swap, slice_map_swap]
  simp [slice_pairSet_zero, slice_pairSet_one]

/-- In a vertex set with disjoint slices, a vertex of the simplex occurs at most once. -/
theorem copy_eq_of_vertex_eq {s : Finset (DJVertex W)} (hs : Disjoint (slice s 0) (slice s 1))
    {p q : DJVertex W} (hp : p ∈ s) (hq : q ∈ s) (h : p.vertex = q.vertex) : p = q := by
  rw [mem_iff_mem_slice] at hp hq
  rw [← mk_copy_vertex p, ← mk_copy_vertex q, mk_eq_mk]
  refine ⟨?_, h⟩
  rw [h] at hp
  by_contra hne
  have h₀ := p.copy.isLt
  have h₁ := q.copy.isLt
  have : (p.copy = 0 ∧ q.copy = 1) ∨ (p.copy = 1 ∧ q.copy = 0) := by omega
  rcases this with ⟨hp', hq'⟩ | ⟨hp', hq'⟩
  · rw [hp'] at hp
    rw [hq'] at hq
    exact Finset.disjoint_left.mp hs hp hq
  · rw [hp'] at hp
    rw [hq'] at hq
    exact Finset.disjoint_left.mp hs hq hp

end Slices

/-! ### The complexes -/

section Complexes

variable (W : Type*) [Fintype W] [DecidableEq W]

/-- The deleted join `(σ^W)^{*2}_Δ` of the simplex with vertex set `W`: the nonempty vertex sets
whose two slices are disjoint. -/
def deletedJoinCx : AbstractSimplicialComplex (DJVertex W) where
  faces := {s | s.Nonempty ∧ Disjoint (slice s 0) (slice s 1)}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.mono (slice_mono hts 0) (slice_mono hts 1)⟩⟩
  singleton_mem p := by
    refine ⟨singleton_nonempty p, Finset.disjoint_left.mpr fun w h₀ h₁ => ?_⟩
    rw [mem_slice, Finset.mem_singleton] at h₀ h₁
    have := (h₀.trans h₁.symm)
    simp at this

variable {W} in
theorem mem_deletedJoinCx {s : Finset (DJVertex W)} :
    s ∈ deletedJoinCx W ↔ s.Nonempty ∧ Disjoint (slice s 0) (slice s 1) := Iff.rfl

/-- The deleted join is a simplicial `ℤ₂`-complex. -/
instance : (deletedJoinCx W).IsSimplicialAction ℤˣ where
  smul_mem u s hs := by
    refine ⟨hs.1.map, ?_⟩
    rcases slice_map_units u s with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · rw [h₀, h₁]
      exact hs.2
    · rw [h₀, h₁]
      exact hs.2.symm

/-- The action of `ℤ₂` on the faces of the deleted join (the face poset of
`(σ^W)^{*2}_Δ`, whose order complex is its barycentric subdivision). -/
instance faceMulAction_deletedJoinCx :
    MulAction ℤˣ (Face (deletedJoinCx W).toPreAbstractSimplicialComplex) :=
  (deletedJoinCx W).faceMulAction ℤˣ

theorem face_neg_one_smul_val (σ : Face (deletedJoinCx W).toPreAbstractSimplicialComplex) :
    ((-1 : ℤˣ) • σ).1 = σ.1.map ⟨((-1 : ℤˣ) • ·), MulAction.injective (-1 : ℤˣ)⟩ := rfl

variable {N : ℕ}

/-- The deleted join `K^{*2}_Δ ⊆ (σ^N)^{*2}_Δ` of a complex `K` on the vertex set `Fin (N + 1)`:
the faces of `(σ^N)^{*2}_Δ` whose nonempty slices are faces of `K`. -/
def deletedJoinSub (K : Cx N) : PreAbstractSimplicialComplex (DJVertex (Fin (N + 1))) where
  faces := {s | s ∈ deletedJoinCx (Fin (N + 1)) ∧
    ∀ i, (slice s i).Nonempty → slice s i ∈ K.faces}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1.1, fun _ hts ht =>
    ⟨((deletedJoinCx _).isRelLowerSet_faces hs.1).2 hts ht, fun i hi =>
      K.down_closed _ (hs.2 i (hi.mono (slice_mono hts i))) _ (slice_mono hts i) hi⟩⟩

theorem mem_deletedJoinSub {K : Cx N} {s : Finset (DJVertex (Fin (N + 1)))} :
    s ∈ deletedJoinSub K ↔ s ∈ deletedJoinCx (Fin (N + 1)) ∧
      ∀ i, (slice s i).Nonempty → slice s i ∈ K.faces := Iff.rfl

/-- `K^{*2}_Δ` is an invariant subcomplex. -/
instance (K : Cx N) :
    IsInvariant ℤˣ (deletedJoinSub K : Set (Finset (DJVertex (Fin (N + 1))))) where
  smul_mem u s hs := by
    have hs' : s ∈ deletedJoinSub K := hs
    change _ ∈ deletedJoinSub K
    refine ⟨IsSimplicialAction.smul_mem u hs'.1, ?_⟩
    have h := hs'.2
    rcases slice_map_units u s with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [h₀]; exact h 0
      · rw [h₁]; exact h 1
    · intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [h₀]; exact h 1
      · rw [h₁]; exact h 0

theorem deletedJoinSub_le (K : Cx N) :
    deletedJoinSub K ≤ (deletedJoinCx (Fin (N + 1))).toPreAbstractSimplicialComplex :=
  fun _ hs => hs.1

end Complexes

/-! ### Lemma 5.8.1 -/

section Coloring

variable {N m : ℕ} (K : Cx N)

/-- The poset `(σ^N)^{*2}_Δ ∖ K^{*2}_Δ` of the faces of `(σ^N)^{*2}_Δ` outside `K^{*2}_Δ`; its order
complex is `Δ((σ^N)^{*2}_Δ ∖ K^{*2}_Δ)`. -/
abbrev Complement : Type :=
  FacesIn (deletedJoinCx (Fin (N + 1)))
    (deletedJoinSub K : Set (Finset (DJVertex (Fin (N + 1)))))ᶜ

variable {K} (c : K.minNonfaces (Cx.full N) → Fin m)

open Classical in
/-- The colors of the minimal nonfaces contained in a vertex set: `h(A) = {c(M) : M ∈ F, M ⊆ A}`
in the proof of Lemma 5.8.1. -/
def colorSet (A : Finset (Fin (N + 1))) : Finset (Fin m) :=
  (univ.filter fun M : K.minNonfaces (Cx.full N) => M.1 ⊆ A).image c

theorem mem_colorSet {A : Finset (Fin (N + 1))} {j : Fin m} :
    j ∈ colorSet c A ↔ ∃ M : K.minNonfaces (Cx.full N), M.1 ⊆ A ∧ c M = j := by
  classical
  simp [colorSet]

theorem colorSet_mono {A B : Finset (Fin (N + 1))} (h : A ⊆ B) : colorSet c A ⊆ colorSet c B :=
  fun _ hj => by
    obtain ⟨M, hM, he⟩ := (mem_colorSet c).mp hj
    exact (mem_colorSet c).mpr ⟨M, hM.trans h, he⟩

/-- A proper coloring of the Kneser graph gives disjoint color sets to disjoint vertex sets. -/
theorem disjoint_colorSet (hc : ∀ M M' : K.minNonfaces (Cx.full N), Disjoint M.1 M'.1 → c M ≠ c M')
    {A B : Finset (Fin (N + 1))} (h : Disjoint A B) : Disjoint (colorSet c A) (colorSet c B) := by
  refine Finset.disjoint_left.mpr fun j hA hB => ?_
  obtain ⟨M, hM, rfl⟩ := (mem_colorSet c).mp hA
  obtain ⟨M', hM', he⟩ := (mem_colorSet c).mp hB
  exact hc M M' (h.mono hM hM') he.symm

/-- A nonempty vertex set that is not a face of `K` contains a minimal nonface. -/
theorem colorSet_nonempty {A : Finset (Fin (N + 1))} (hA : A.Nonempty) (hK : A ∉ K.faces) :
    (colorSet c A).Nonempty := by
  obtain ⟨M, hM, hMA⟩ := Cx.exists_minNonfaces_subset (L := Cx.full N) hA hK
  exact ⟨c ⟨M, hM⟩, (mem_colorSet c).mpr ⟨⟨M, hM⟩, hMA, rfl⟩⟩

variable (hc : ∀ M M' : K.minNonfaces (Cx.full N), Disjoint M.1 M'.1 → c M ≠ c M')

include hc in
/-- The face `h(F₁) ⊎ h(F₂)` of `(σ^{m-1})^{*2}_Δ` for a face `F₁ ⊎ F₂` of
`(σ^N)^{*2}_Δ ∖ K^{*2}_Δ`. -/
theorem pairSet_colorSet_mem (σ : Complement K) :
    pairSet (colorSet c (slice σ.face.1 0)) (colorSet c (slice σ.face.1 1)) ∈
      deletedJoinCx (Fin m) := by
  have hσ := σ.face.2
  have hσ' : σ.face.1 ∉ deletedJoinSub K := σ.mem
  rw [mem_deletedJoinCx] at hσ ⊢
  rw [slice_pairSet_zero, slice_pairSet_one]
  refine ⟨?_, disjoint_colorSet c hc hσ.2⟩
  rw [mem_deletedJoinSub] at hσ'
  push Not at hσ'
  obtain ⟨i, hi, hiK⟩ := hσ' (by rw [mem_deletedJoinCx]; exact hσ)
  obtain ⟨j, hj⟩ := colorSet_nonempty c hi hiK
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact ⟨DJVertex.mk 0 j, by simp [pairSet, hj]⟩
  · exact ⟨DJVertex.mk 1 j, by simp [pairSet, hj]⟩

/-- The monotone map `g` of the proof of Lemma 5.8.1, from the poset
`(σ^N)^{*2}_Δ ∖ K^{*2}_Δ` to the face poset of `(σ^{m-1})^{*2}_Δ`: `F₁ ⊎ F₂ ↦ h(F₁) ⊎ h(F₂)`. -/
def colorMap : Complement K →o Face (deletedJoinCx (Fin m)).toPreAbstractSimplicialComplex where
  toFun σ := ⟨_, pairSet_colorSet_mem c hc σ⟩
  monotone' σ τ h := by
    change pairSet _ _ ⊆ pairSet _ _
    exact Finset.union_subset_union (Finset.map_subset_map.mpr (colorSet_mono c (slice_mono h 0)))
      (Finset.map_subset_map.mpr (colorSet_mono c (slice_mono h 1)))

attribute [local instance] AbstractSimplicialComplex.faceMulAction
  AbstractSimplicialComplex.realizationMulAction

omit hc in
theorem slice_smul_face (σ : Complement K) (i : Fin 2) :
    slice ((-1 : ℤˣ) • σ).face.1 i = slice σ.face.1 (Equiv.swap 0 1 i) := by
  rw [smul_val, slice_map_swap]

include hc in
/-- **Lemma 5.8.1**, equivariance of `g`. -/
theorem colorMap_neg_one_smul (σ : Complement K) :
    colorMap c hc ((-1 : ℤˣ) • σ) = (-1 : ℤˣ) • colorMap c hc σ := by
  apply Subtype.ext
  rw [face_neg_one_smul_val]
  change pairSet _ _ = (pairSet _ _).map _
  rw [pairSet_map_neg, slice_smul_face, slice_smul_face]
  rfl

end Coloring

/-! ### Order complexes of `ℤ₂`-posets -/

section OrderComplex

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

/-- For a `ℤ₂`-poset, the index of the order complex with the induced action is the index of the
involution induced by the action of `-1`. -/
theorem indexLE_orderComplex_iff {P : Type*} [Preorder P] [DecidableEq P] [MulAction ℤˣ P]
    [(orderComplex P).IsSimplicialAction ℤˣ] (a : P →o P) (ha : ∀ p, a p = (-1 : ℤˣ) • p)
    {d : ℕ} :
    Z2.IndexLE (orderComplex P).Realization d ↔
      IndexLE (orderComplexMap a).realizationMap d := by
  have h : (fun x : (orderComplex P).Realization => (-1 : ℤˣ) • x) =
      (orderComplexMap a).realizationMap := by
    funext x
    apply Subtype.ext
    rw [realizationMulAction_smul_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
    congr 1
    funext p
    rw [orderComplexMap_apply, ha]
  rw [Z2.IndexLE, h]

/-- The order complex of an empty poset has an empty realization. -/
theorem isEmpty_realization_orderComplex {P : Type*} [Preorder P] [IsEmpty P] :
    IsEmpty (orderComplex P).Realization :=
  ⟨fun x => by
    obtain ⟨p, -⟩ :=
      (orderComplex P).isRelLowerSet_faces.prop_of_mem ((orderComplex P).support_mem x)
    exact isEmptyElim p⟩

end OrderComplex

/-! ### The proof of Lemma 5.8.1 -/

section Lemma581

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

/-- The action of `-1` on the face poset of `(σ^W)^{*2}_Δ`. -/
def negFace (W : Type*) [Fintype W] [DecidableEq W] :
    Face (deletedJoinCx W).toPreAbstractSimplicialComplex →o
      Face (deletedJoinCx W).toPreAbstractSimplicialComplex :=
  ⟨fun σ => (-1 : ℤˣ) • σ, fun _ _ h => Finset.map_subset_map.mpr h⟩

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A face of `(σ^W)^{*2}_Δ` has at most `|W|` vertices. -/
theorem card_le_of_mem_deletedJoinCx {s : Finset (DJVertex W)} (hs : s ∈ deletedJoinCx W) :
    s.card ≤ Fintype.card W :=
  Finset.card_le_card_of_injOn DJVertex.vertex (fun _ _ => Finset.mem_coe.mpr (mem_univ _))
    fun _ hp _ hq h => copy_eq_of_vertex_eq hs.2 hp hq h

/-- The order complex of the face poset of `(σ^W)^{*2}_Δ` has faces of at most `|W|` vertices. -/
theorem card_le_of_isChain_face {c : Finset (Face (deletedJoinCx W).toPreAbstractSimplicialComplex)}
    (hc : IsChain (· ≤ ·) (c : Set (Face (deletedJoinCx W).toPreAbstractSimplicialComplex))) :
    c.card ≤ Fintype.card W := by
  rcases c.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision
      (fun _ hs => card_le_of_mem_deletedJoinCx hs)
      (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mpr ⟨hne, hc⟩)

/-- The action of `-1` on the faces of `(σ^W)^{*2}_Δ` is free on the face poset: no face is
contained in its image. -/
theorem not_le_negFace (σ : Face (deletedJoinCx W).toPreAbstractSimplicialComplex) :
    ¬ σ ≤ negFace W σ := by
  intro h
  have hσ : σ.1 ∈ deletedJoinCx W := σ.2
  obtain ⟨p, hp⟩ := hσ.1
  obtain ⟨q, hq, hqp⟩ := Finset.mem_map.mp (h hp)
  change (-1 : ℤˣ) • q = p at hqp
  rw [neg_one_smul_eq] at hqp
  have hpq : p = q := copy_eq_of_vertex_eq hσ.2 hp hq (by rw [← hqp]; rfl)
  rw [← hpq, ← mk_copy_vertex p, swap_mk, mk_eq_mk] at hqp
  have := p.copy.isLt
  have h' := hqp.1
  rcases Fin.exists_fin_two.mp ⟨p.copy, rfl⟩ with h0 | h1
  · rw [h0] at h'
    simp at h'
  · rw [h1] at h'
    simp at h'

theorem negFace_negFace (σ : Face (deletedJoinCx W).toPreAbstractSimplicialComplex) :
    negFace W (negFace W σ) = σ :=
  Z2.neg_one_smul_neg_one_smul σ

variable {N : ℕ} (K : Cx N)

/-- The action of `-1` on `(σ^N)^{*2}_Δ ∖ K^{*2}_Δ`. -/
def negComplement : Complement K →o Complement K :=
  ⟨fun σ => (-1 : ℤˣ) • σ, fun _ _ h => smul_le_smul _ _ h⟩

/-- **Lemma 5.8.1** for one coloring: if the Kneser graph of the minimal nonfaces of `K` has a
proper coloring with `m` colors, then `ind Δ((σ^N)^{*2}_Δ ∖ K^{*2}_Δ) + 1 ≤ m`. -/
theorem succ_ind_complement_le_of_colorable {m : ℕ}
    (hcol : (kneserGraph (K.minNonfaces (Cx.full N))).Colorable m) :
    WithBot.succ (Z2.ind (orderComplex (Complement K)).Realization) ≤ m := by
  obtain ⟨col⟩ := hcol
  have hc : ∀ M M' : K.minNonfaces (Cx.full N), Disjoint M.1 M'.1 → col M ≠ col M' := by
    intro M M' hd
    refine col.valid ⟨fun h => ?_, hd⟩
    rw [h] at hd
    exact (Cx.nonempty_of_mem_minNonfaces M'.2).ne_empty (disjoint_self.mp hd)
  rcases m with _ | d
  · have : IsEmpty (Complement K) := ⟨fun σ => by
      obtain ⟨p, -⟩ := (pairSet_colorSet_mem col hc σ).1
      exact isEmptyElim p.vertex⟩
    have := isEmpty_realization_orderComplex (P := Complement K)
    rw [Z2.ind_eq_bot_iff.mpr inferInstance]
    simp
  · have : Fintype (Face (deletedJoinCx (Fin (d + 1))).toPreAbstractSimplicialComplex) :=
      Fintype.ofFinite _
    have hQ := indexLE_orderComplex_of_free (negFace (Fin (d + 1))) negFace_negFace
      not_le_negFace (d := d) fun c hc' => by
        simpa using card_le_of_isChain_face (W := Fin (d + 1)) hc'
    have hP := indexLE_orderComplex_of_monotone (negComplement K) (negFace (Fin (d + 1)))
      (colorMap col hc) (colorMap_neg_one_smul col hc) hQ
    have h := WithBot.succ_le_succ (Z2.ind_le_iff.mpr
      ((indexLE_orderComplex_iff (negComplement K) (fun _ => rfl)).mpr hP))
    rwa [Z2.withBotSucc_natCast] at h

/-- **Lemma 5.8.1** of J. Matoušek, *Using the Borsuk–Ulam Theorem*: for a complex `K` on the
vertex set `Fin (N + 1)` with the system `F` of minimal nonfaces,
`ind Δ((σ^N)^{*2}_Δ ∖ K^{*2}_Δ) ≤ χ(KG(F)) - 1`, in the form
`ind Δ((σ^N)^{*2}_Δ ∖ K^{*2}_Δ) + 1 ≤ χ(KG(F))` (with `WithBot.succ`). -/
theorem succ_ind_complement_le_chromaticNumber :
    WithBot.succ (Z2.ind (orderComplex (Complement K)).Realization) ≤
      (kneserGraph (K.minNonfaces (Cx.full N))).chromaticNumber :=
  by
  have h := (kneserGraph (K.minNonfaces (Cx.full N))).colorable_chromaticNumber_of_fintype
  rw [← ENat.natCast_toNat (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, h⟩)]
  exact succ_ind_complement_le_of_colorable K h

end Lemma581

/-! ### The two models of the deleted joins -/

section Models

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

variable {N : ℕ}

theorem supp_coord_eq_slice {W : Type*} [Fintype W] [DecidableEq W] (x : DJVertex W →₀ ℝ)
    (i : Fin 2) : supp (fun w => x (DJVertex.mk i w)) = slice x.support i := by
  ext w
  simp [supp, mem_slice]

theorem sum_djVertex {W : Type*} [Fintype W] (f : DJVertex W → ℝ) :
    ∑ p, f p = ∑ i : Fin 2, ∑ w, f (DJVertex.mk i w) :=
  Fintype.sum_prod_type (f := f)

theorem finite_faces_deletedJoinCx (W : Type*) [Fintype W] [DecidableEq W] :
    (deletedJoinCx W).faces.Finite :=
  Set.toFinite _

/-- The point of `|(σ^N)^{*2}_Δ|` with the barycentric coordinates of a point of the coordinate
model `Z2.SimplexDeletedJoin N`. -/
def simplexDeletedJoinPoint (z : Z2.SimplexDeletedJoin N) :
    (deletedJoinCx (Fin (N + 1))).Realization := by
  refine ⟨Finsupp.equivFunOnFinite.symm fun p => z.pt p.copy p.vertex,
    TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨fun p => z.pt_mem.1 _ _, ?_, ?_⟩⟩
  · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [sum_djVertex]
    exact z.pt_mem.2.1
  · have hslice (i : Fin 2) : slice (Finsupp.equivFunOnFinite.symm
        fun p : DJVertex (Fin (N + 1)) => z.pt p.copy p.vertex).support i = supp (z.pt i) := by
      rw [← supp_coord_eq_slice]
      rfl
    refine ⟨?_, ?_⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
      have h := z.pt_mem.2.1
      have h0 (i : Fin 2) (v : Fin (N + 1)) : z.pt i v = 0 := by
        simpa using congrArg (fun f => f (DJVertex.mk i v)) hne
      simp [h0] at h
    · rw [hslice, hslice]
      exact z.pt_mem.2.2 0 1 (by decide)

theorem simplexDeletedJoinPoint_apply (z : Z2.SimplexDeletedJoin N) (i : Fin 2)
    (v : Fin (N + 1)) : (simplexDeletedJoinPoint z).1 (DJVertex.mk i v) = z.pt i v := rfl

/-- The equivariant map from the coordinate model `Z2.SimplexDeletedJoin N` of `(σ^N)^{*2}_Δ` to
the realization of `deletedJoinCx (Fin (N + 1))`, keeping the barycentric coordinates. -/
def simplexDeletedJoinMap (N : ℕ) :
    EquivariantMap ℤˣ (Z2.SimplexDeletedJoin N) (deletedJoinCx (Fin (N + 1))).Realization where
  toFun := simplexDeletedJoinPoint
  continuous_toFun := by
    apply ((deletedJoinCx (Fin (N + 1))).isClosedEmbedding_realization_coe
      (finite_faces_deletedJoinCx _)).isEmbedding.continuous_iff.mpr
    refine continuous_pi fun p => ?_
    change Continuous fun z : Z2.SimplexDeletedJoin N => z.pt p.copy p.vertex
    exact (continuous_apply p.vertex).comp ((continuous_apply p.copy).comp
      (Z2.SimplexDeletedJoin.continuous_pt N))
  map_smul' u z := by
    apply Subtype.ext
    ext p
    change (simplexDeletedJoinPoint (u • z)).1 p = (u • simplexDeletedJoinPoint z).1 p
    rw [SimplicialJoin.realization_smul_apply, Int.units_inv_eq_self]
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp only [one_smul]
    · rw [← mk_copy_vertex p, neg_one_smul_eq, swap_mk, simplexDeletedJoinPoint_apply,
        simplexDeletedJoinPoint_apply, Z2.SimplexDeletedJoin.pt_neg_one_smul]

/-- The barycentric coordinates `z i v = x (i, v)` of a point of the polyhedron of `K^{*2}_Δ`, as a
point of the coordinate model `Z2.SimplexDeletedJoin N`. -/
def polyhedronCoords (K : Cx N)
    (x : polyhedron ℤˣ (deletedJoinCx (Fin (N + 1))) (deletedJoinSub K)) :
    Z2.SimplexDeletedJoin N := by
  refine Z2.SimplexDeletedJoin.mk ⟨fun i v => x.1.1 (DJVertex.mk i v), fun i v =>
    Realization.nonneg _ x.1 _, ?_, ?_⟩
  · have h := Realization.sum_eq_one _ x.1
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), sum_djVertex] at h
    exact h
  · intro i j hij
    have hx : x.1.1.support ∈ deletedJoinSub K := x.2
    rw [supp_coord_eq_slice, supp_coord_eq_slice]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact absurd rfl hij
    · exact hx.1.2
    · exact hx.1.2.symm
    · exact absurd rfl hij

theorem polyhedronCoords_mem (K : Cx N)
    (x : polyhedron ℤˣ (deletedJoinCx (Fin (N + 1))) (deletedJoinSub K)) :
    polyhedronCoords K x ∈ Z2.complexDeletedJoin K := by
  intro i hi
  have hx : x.1.1.support ∈ deletedJoinSub K := x.2
  change (supp fun v => x.1.1 (DJVertex.mk i v)).Nonempty at hi
  change (supp fun v => x.1.1 (DJVertex.mk i v)) ∈ K.faces
  rw [supp_coord_eq_slice] at hi ⊢
  exact hx.2 i hi

/-- The equivariant map from the polyhedron of `K^{*2}_Δ ⊆ |(σ^N)^{*2}_Δ|` to the deleted join
`Z2.complexDeletedJoin K` of the library, keeping the barycentric coordinates. -/
def polyhedronDeletedJoinMap (K : Cx N) :
    EquivariantMap ℤˣ (polyhedron ℤˣ (deletedJoinCx (Fin (N + 1))) (deletedJoinSub K))
      (Z2.complexDeletedJoin K) where
  toFun x := ⟨polyhedronCoords K x, polyhedronCoords_mem K x⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine continuous_pi fun i => continuous_pi fun v => ?_
    exact (continuous_apply (DJVertex.mk i v)).comp
      ((continuous_realization_coe _).comp continuous_subtype_val)
  map_smul' u x := by
    apply Subtype.ext
    apply Subtype.ext
    funext i v
    change ((u • x).1).1 (DJVertex.mk i v) = (u • polyhedronCoords K x).pt i v
    rw [SubMulAction.val_smul, SimplicialJoin.realization_smul_apply, Int.units_inv_eq_self]
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp only [one_smul]
      rfl
    · rw [neg_one_smul_eq, swap_mk, Z2.SimplexDeletedJoin.pt_neg_one_smul]
      rfl

end Models

/-! ### Theorem 5.8.2 -/

section Theorem582

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

variable {N : ℕ} (K : Cx N)

/-- **Theorem 5.8.2** of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Sarkaria's
coloring/embedding theorem), the index bound: for a complex `K` on `n = N + 1` vertices with the
system `F` of minimal nonfaces, `ind K^{*2}_Δ ≥ n - χ(KG(F)) - 1`, in the additive form
`n ≤ ind K^{*2}_Δ + 1 + χ(KG(F))` (with `WithBot.succ` for `+ 1`). -/
theorem natCast_le_succ_ind_add_chromaticNumber :
    ((N + 1 : ℕ) : ℕ∞) ≤ WithBot.succ (Z2.ind (Z2.complexDeletedJoin K)) +
      (kneserGraph (K.minNonfaces (Cx.full N))).chromaticNumber := by
  have h₁ : ((N + 1 : ℕ) : ℕ∞) ≤
      WithBot.succ (Z2.ind (deletedJoinCx (Fin (N + 1))).Realization) := by
    have h := WithBot.succ_le_succ (Z2.ind_le_of_equivariantMap (simplexDeletedJoinMap N))
    rwa [Z2.ind_simplexDeletedJoin, Z2.withBotSucc_natCast] at h
  calc ((N + 1 : ℕ) : ℕ∞)
      ≤ WithBot.succ (Z2.ind (deletedJoinCx (Fin (N + 1))).Realization) := h₁
    _ ≤ _ := succ_ind_le_add (deletedJoinCx (Fin (N + 1))) (deletedJoinSub K)
    _ ≤ _ := add_le_add
        (WithBot.succ_le_succ (Z2.ind_le_of_equivariantMap (polyhedronDeletedJoinMap K)))
        (succ_ind_complement_le_chromaticNumber K)

/-- **Theorem 5.8.2**, the consequence: if `d + χ(KG(F)) + 2 ≤ n`, then `K` has no
almost-embedding in `ℝ^d`. -/
theorem aemb_eq_empty_of_add_chromaticNumber_le {d : ℕ}
    (h : ((d + 2 : ℕ) : ℕ∞) + (kneserGraph (K.minNonfaces (Cx.full N))).chromaticNumber ≤
      ((N + 1 : ℕ) : ℕ∞)) :
    Embedding.AEmb K d = ∅ := by
  have hχ : (kneserGraph (K.minNonfaces (Cx.full N))).chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
      ⟨_, (kneserGraph _).colorable_chromaticNumber_of_fintype⟩
  have h₁ := (h.trans (natCast_le_succ_ind_add_chromaticNumber K))
  rw [ENat.add_le_add_iff_right hχ] at h₁
  have h₂ : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ Z2.ind (Z2.complexDeletedJoin K) :=
    Z2.natCast_succ_le_withBotSucc_iff.mp h₁
  refine Z2.aemb_eq_empty_of_not_indexLE K (Z2.lt_ind_iff.mp (lt_of_lt_of_le ?_ h₂))
  exact_mod_cast Nat.lt_succ_self d

/-- **Theorem 5.8.2**, the consequence in the book's words: if `d ≤ n - χ(KG(F)) - 2`, then for
every map `f : |K| → ℝ^d` there are points `x`, `y` of `|K|` with disjoint supports (faces of `K`)
and `f x = f y`. -/
theorem exists_disjoint_eq_of_add_chromaticNumber_le {d : ℕ}
    (h : ((d + 2 : ℕ) : ℕ∞) + (kneserGraph (K.minNonfaces (Cx.full N))).chromaticNumber ≤
      ((N + 1 : ℕ) : ℕ∞))
    (f : C(K.space, EuclideanSpace ℝ (Fin d))) :
    ∃ x y : K.space, Disjoint (supp x.1) (supp y.1) ∧ f x = f y := by
  have hf : f ∉ Embedding.AEmb K d := by
    rw [aemb_eq_empty_of_add_chromaticNumber_le K h]
    exact Set.notMem_empty f
  simp only [Embedding.AEmb, Set.mem_ofPred_eq, not_forall, not_not] at hf
  obtain ⟨x, y, hd, he⟩ := hf
  exact ⟨x, y, hd, he⟩

end Theorem582


end TopComb.Sarkaria
