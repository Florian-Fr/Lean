module

public import SignRank.SignComplex
public import SignRank.Universality
public import Mathlib.Combinatorics.Configuration

@[expose] public section

/-!
# Facets meeting in at most one vertex, and projective planes

Section 6.2 of arXiv:2604.01510 (F. Frick, K. Hosseini, A. Vasileuski).

* `lemma_35` (Lemma 35): a free ℤ/2-complex whose facets pairwise meet in at most one vertex has
  index at most `1`. As in the paper, the vertex–facet incidence graph `G` is the order complex of
  the poset `Incidence K` (vertices below the facets containing them), and the map sending a
  vertex to itself and a face with at least two vertices to the unique facet containing it is an
  equivariant monotone map from the face poset of `K`, hence a simplicial map `sd K → G`.
  `TopComb.indexLE_realizationMap_of_faceMonotone` gives the equivariant map `|K| → S¹`.
* `signedIncidence σ`: the partial sign matrix of a projective plane with the sign `σ ℓ p` on the
  incidence `p ∈ ℓ` and stars elsewhere; `proposition_34_index` (the index half of
  Proposition 34): `ind(S(A)) ≤ 1` for every such matrix, since distinct signed lines meet in at
  most one signed point.
-/

noncomputable section
open Set Finset

namespace SignRank
open TopComb TopologicalFLM Signed Algorithms

/-! ### Lemma 35 -/

section Lemma35

variable {V : Type} {K : AbstractSimplicialComplex V}

/-- The vertex–facet incidence poset of `K`: the vertices and the facets, with `v ≤ F` for
`v ∈ F`. Its order complex is the vertex–facet incidence graph. -/
def Incidence (K : AbstractSimplicialComplex V) : Type := V ⊕ Simplicial.Facet K

/-- The order of the incidence poset. -/
def IncLE : Incidence K → Incidence K → Prop
  | Sum.inl v, Sum.inl w => v = w
  | Sum.inr F, Sum.inr G => F = G
  | Sum.inl v, Sum.inr F => v ∈ F.1
  | Sum.inr _, Sum.inl _ => False

instance : Preorder (Incidence K) where
  le := IncLE
  le_refl x := by cases x <;> rfl
  le_trans x y z hxy hyz := by
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
      simp only [IncLE] at hxy hyz ⊢
    · exact hxy.trans hyz
    · exact hxy ▸ hyz
    · exact hyz ▸ hxy
    · exact hxy.trans hyz

instance [Fintype V] : Fintype (Incidence K) :=
  inferInstanceAs (Fintype (V ⊕ Simplicial.Facet K))

instance : DecidableEq (Incidence K) := by
  classical
  exact inferInstanceAs (DecidableEq (V ⊕ Simplicial.Facet K))

/-- Chains of the incidence poset have at most two elements: one vertex and one facet. -/
theorem card_chain_incidence (C : Finset (Incidence K))
    (hC : IsChain (· ≤ ·) (C : Set (Incidence K))) : C.card ≤ 2 := by
  have h := Finset.card_le_card_of_injOn (t := (univ : Finset Bool))
    (fun x : Incidence K => Sum.isLeft x)
    (fun _ _ => Finset.mem_univ _) (fun x hx y hy hxy => by
      by_contra hne
      rcases hC hx hy hne with h | h <;> rcases x with x | x <;> rcases y with y | y <;>
        change IncLE _ _ at h <;> simp_all [IncLE] <;> subst h <;> exact hne rfl)
  simpa using h

variable [DecidableEq V] (t : Involution K)

/-- The involution of the incidence poset. -/
def incFlip : Incidence K →o Incidence K where
  toFun
    | Sum.inl v => Sum.inl (t.s v)
    | Sum.inr F => Sum.inr (Simplicial.facetMap t F)
  monotone' x y h := by
    rcases x with x | x <;> rcases y with y | y <;> change IncLE _ _ at h ⊢ <;>
      simp only [IncLE] at h ⊢
    · rw [h]
    · exact Finset.mem_image_of_mem _ h
    · rw [h]

theorem incFlip_incFlip (x : Incidence K) : incFlip t (incFlip t x) = x := by
  rcases x with x | x
  · exact congrArg Sum.inl (t.ss x)
  · exact congrArg Sum.inr (Simplicial.facetMap_involutive t x)

theorem not_le_incFlip (x : Incidence K) : ¬ x ≤ incFlip t x := by
  rcases x with v | F <;> change ¬ IncLE _ _ <;> simp only [IncLE]
  · exact fun h => involution_ne t v h.symm
  · intro h
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces F.2.1).1
    have hv' : v ∈ (Simplicial.facetMap t F).1 := h ▸ hv
    exact t.noPair _ F.2.1 v hv ((Simplicial.mem_image_iff t F.1 v).mp hv')

/-- A vertex of a face. -/
def someVertex (σ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex) : V :=
  (K.isRelLowerSet_faces σ.2).1.choose

omit [DecidableEq V] in
theorem someVertex_mem (σ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex) :
    someVertex σ ∈ σ.1 :=
  (K.isRelLowerSet_faces σ.2).1.choose_spec

variable [Finite V]

/-- A facet containing a face. -/
def someFacet (σ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex) : Simplicial.Facet K :=
  (Simplicial.exists_facet σ.2).choose

omit [DecidableEq V] in
theorem subset_someFacet (σ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex) :
    σ.1 ⊆ (someFacet σ).1 :=
  (Simplicial.exists_facet σ.2).choose_spec

/-- The map `f : sd K → G` of the proof of Lemma 35: a vertex to itself, a face with at least
two vertices to the facet containing it. -/
def incMap (σ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex) : Incidence K :=
  if σ.1.card ≤ 1 then Sum.inl (someVertex σ) else Sum.inr (someFacet σ)

omit [DecidableEq V] in
theorem incMap_of_le {σ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex}
    (h : σ.1.card ≤ 1) : incMap σ = Sum.inl (someVertex σ) :=
    ite_eq_left_of_eq_true _ _ (eq_true h)

omit [DecidableEq V] in
theorem incMap_of_lt {σ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex}
    (h : ¬ σ.1.card ≤ 1) : incMap σ = Sum.inr (someFacet σ) :=
    ite_eq_right_of_eq_false _ _ (eq_false h)

omit [Finite V] in
/-- If facets meet in at most one vertex, a set of at least two vertices lies in at most one
facet. -/
theorem facet_unique (h : ∀ F G : Simplicial.Facet K, F ≠ G → (F.1 ∩ G.1).card ≤ 1) {σ : Finset V}
    (hσ : 1 < σ.card) {F G : Simplicial.Facet K} (hF : σ ⊆ F.1) (hG : σ ⊆ G.1) : F = G := by
  by_contra hne
  have := Finset.card_le_card (Finset.subset_inter hF hG)
  have := h F G hne
  omega

omit [DecidableEq V] [Finite V] in
theorem eq_of_card_le_one {σ : Finset V} (h : σ.card ≤ 1) {v w : V} (hv : v ∈ σ) (hw : w ∈ σ) :
    v = w :=
  Finset.card_le_one.mp h v hv w hw

variable (h : ∀ F G : Simplicial.Facet K, F ≠ G → (F.1 ∩ G.1).card ≤ 1)
include h

theorem incMap_mono : Monotone (incMap (K := K)) := by
  intro σ τ hστ
  have hστ : σ.1 ⊆ τ.1 := hστ
  by_cases h1 : σ.1.card ≤ 1 <;> by_cases h2 : τ.1.card ≤ 1
  · rw [incMap_of_le h1, incMap_of_le h2]
    change someVertex σ = someVertex τ
    exact eq_of_card_le_one h2 (hστ (someVertex_mem σ)) (someVertex_mem τ)
  · rw [incMap_of_le h1, incMap_of_lt h2]
    change someVertex σ ∈ (someFacet τ).1
    exact subset_someFacet τ (hστ (someVertex_mem σ))
  · exact absurd ((Finset.card_le_card hστ).trans h2) h1
  · rw [incMap_of_lt h1, incMap_of_lt h2]
    change someFacet σ = someFacet τ
    exact facet_unique h (by omega) (subset_someFacet σ) (hστ.trans (subset_someFacet τ))

theorem incMap_flip (σ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex) :
    incMap (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom t.simplicialMap σ) =
      incFlip t (incMap σ) := by
  set τ := TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom t.simplicialMap σ
  have hτ : τ.1 = σ.1.image t.s :=
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply _ _
  have hcard : τ.1.card = σ.1.card := by
    rw [hτ, Finset.card_image_of_injective _ t.s.injective]
  by_cases h1 : σ.1.card ≤ 1
  · rw [incMap_of_le h1, incMap_of_le (hcard ▸ h1)]
    change Sum.inl (someVertex τ) = Sum.inl (t.s (someVertex σ))
    exact congrArg Sum.inl (eq_of_card_le_one (hcard ▸ h1) (someVertex_mem τ)
      (hτ ▸ Finset.mem_image_of_mem _ (someVertex_mem σ)))
  · rw [incMap_of_lt h1, incMap_of_lt (by omega)]
    change Sum.inr (someFacet τ) = Sum.inr (Simplicial.facetMap t (someFacet σ))
    exact congrArg Sum.inr (facet_unique h (by omega) (subset_someFacet τ)
      (hτ ▸ Finset.image_subset_image (subset_someFacet σ)))

omit h in
/-- **Lemma 35** of arXiv:2604.01510: a finite free ℤ/2-complex in which every two distinct
facets meet in at most one vertex has index at most `1`. -/
theorem lemma_35 (t : Involution K)
    (h : ∀ F G : Simplicial.Facet K, F ≠ G → (F.1 ∩ G.1).card ≤ 1) : IndexLE t.map 1 := by
  have : Fintype V := Fintype.ofFinite V
  exact indexLE_realizationMap_of_faceMonotone t.simplicialMap t.s.injective (incFlip t)
    (incFlip_incFlip t) (not_le_incFlip t) ⟨incMap, incMap_mono h⟩ (incMap_flip t h)
    fun C hC => card_chain_incidence C hC

end Lemma35

/-! ### Proposition 34, the index half -/

section ProjectivePlane

variable {P L : Type} [Membership P L]

open Classical in
/-- The partial sign matrix of a projective plane with signs `σ`: rows the lines, columns the
points, the entry `±1` given by `σ ℓ p` if `p ∈ ℓ`, and a star otherwise. -/
def signedIncidence (σ : L → P → Bool) (ℓ : L) (p : P) : ℝ :=
  if p ∈ ℓ then (if σ ℓ p then 1 else -1) else 0

theorem mem_of_hit {σ : L → P → Bool} {a : Label L} {x : Label P}
    (h : Sign.hit (signedIncidence σ) a x) : base x ∈ base a := by
  rw [hit_iff] at h
  by_contra hx
  simp only [signedIncidence, hx, ite_false] at h
  rcases sgn_mul_sgn_eq a x with h' | h' <;> linarith

theorem eq_or_eq_flip_of_base_eq {X : Type*} {x y : Label X} (h : base x = base y) :
    y = x ∨ y = flip X x := by
  rcases x with x | x <;> rcases y with y | y <;> simp_all

variable [Fintype P]

/-- In the sign complex of a signed projective plane, distinct facets meet in at most one
vertex. -/
theorem facet_inter_card_le [DecidableEq P] [Configuration.Nondegenerate P L]
    (σ : L → P → Bool) (F G : Simplicial.Facet (signComplex (signedIncidence σ))) (hFG : F ≠ G) :
    (F.1 ∩ G.1).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu w hw => ?_
  by_contra huw
  obtain ⟨-, a, ha⟩ := F.2.1
  obtain ⟨-, b, hb⟩ := G.2.1
  rw [Finset.mem_inter] at hu hw
  -- the base points of `u` and `w` differ
  have hbase : base u.1 ≠ base w.1 := by
    intro e
    rcases eq_or_eq_flip_of_base_eq e with e | e
    · exact huw (Subtype.ext e.symm)
    · exact not_hit_flip (ha u hu.1) (e ▸ ha w hw.1)
  -- so the signed rows `a` and `b` lie on the same line
  have hab : base a = base b :=
    (Configuration.Nondegenerate.eq_or_eq (mem_of_hit (ha u hu.1)) (mem_of_hit (ha w hw.1))
      (mem_of_hit (hb u hu.2)) (mem_of_hit (hb w hw.2))).resolve_left hbase
  -- and have the same sign
  have hab' : b = a := by
    rcases eq_or_eq_flip_of_base_eq hab with e | e
    · exact e
    · exfalso
      have h1 := hb u hu.2
      rw [e, ← hit_flip_right] at h1
      exact not_hit_flip (ha u hu.1) h1
  -- both facets are the face of all vertices hit by `a`
  let H : Finset (Vert (signedIncidence σ)) :=
    (Set.toFinite {v : Vert (signedIncidence σ) | Sign.hit (signedIncidence σ) a v.1}).toFinset
  have hH : H ∈ signComplex (signedIncidence σ) :=
    ⟨⟨u, by simpa [H] using ha u hu.1⟩, a, fun v hv => by simpa [H] using hv⟩
  have hF : F.1 = H := Eq.symm <| F.2.2 H hH fun v hv => by simpa [H] using ha v hv
  have hG : G.1 = H := Eq.symm <| G.2.2 H hH fun v hv => by simpa [H, ← hab'] using hb v hv
  exact hFG (Subtype.ext (hF.trans hG.symm))

/-- **Proposition 34** of arXiv:2604.01510, the index half: for every assignment of signs to the
incidences of a finite projective plane, the sign complex of the signed incidence matrix has an
equivariant map to the circle, `ind(S(A)) ≤ 1`. -/
theorem proposition_34_index [Configuration.ProjectivePlane P L]
    (σ : L → P → Bool) : IndexLE (Sign.neg (signedIncidence σ)) 1 := by
  classical
  refine indexLE_neg_of_flipMap ?_
  rw [← signInvolution_map]
  exact lemma_35 _ (facet_inter_card_le σ)

/-- **Proposition 34** of arXiv:2604.01510, the index half, for the numerical index:
`ind(S(A)) ≤ 1`. -/
theorem proposition_34_index_le [Configuration.ProjectivePlane P L]
    (σ : L → P → Bool) : index (Sign.neg (signedIncidence σ)) ≤ ((1 : ℝ) : WithTop ℝ) :=
  (proposition_34_index σ).index_le (by norm_num)

end ProjectivePlane

end SignRank
