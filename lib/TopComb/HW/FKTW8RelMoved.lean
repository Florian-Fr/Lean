module

public import TopComb.HW.FKTW8Rel

@[expose] public section

/-!
# Step B of Weber's theorem: coincidences of two simplices with moved vertices (W8.5 (d))

The relative form of `finrank_inf_le_of_vertexGeneric` for two simplices of a triangulation that
both have moved vertices, possibly common ones (`relGeneric_cases` treats one simplex with fixed
vertices only). The values at the vertices off `V₀` are generic relative to those on `V₀`
(`RelGeneric`) and generic among themselves (`VertexGeneric`).

* `vectorSpan_eq_top_of_vertexGeneric`: `d + 1` vertex-generic values span the space.
* `relGeneric_moved_cases`: a coincidence `f x = f x'` of points of two simplices `α`, `β` either
  has equal barycentric weights at the moved vertices of `α ∪ β`, so that `h x = h x'` for every
  map `h` affine on the triangulation with the values of `f` on `V₀`, or the images of the
  vertices of `α ∪ β` span the space.
* `finrank_inf_le_of_relGeneric`: in the second case the affine spans of the images of `α` and
  `β` meet in dimension `≤ #α + #β - 2 - d`.
-/

noncomputable section

open Set Finset Module Geometry

namespace TopComb.HW

variable {d : ℕ}

section Moved

variable {E : Type*} [DecidableEq E]

omit [DecidableEq E] in
/-- `d + 1` vertex-generic values span the space. -/
theorem vectorSpan_eq_top_of_vertexGeneric {V : Set E} {f : E → Fin d → ℝ}
    (hg : VertexGeneric V f) {S : Finset E} (hS : (S : Set E) ⊆ V) (hc : #S = d + 1) :
    vectorSpan ℝ (f '' (S : Set E)) = ⊤ := by
  have hai := affineIndependent_of_vertexGeneric hg hS hc.le
  have hfin : finrank ℝ (vectorSpan ℝ (range fun e : S => f e)) = d :=
    hai.finrank_vectorSpan (by rw [Fintype.card_coe, hc])
  have hr : f '' (S : Set E) = range fun e : S => f e := by ext y; simp
  rw [hr]
  exact Submodule.eq_top_of_finrank_eq (by rw [hfin, Module.finrank_fin_fun])

variable [AddCommGroup E] [Module ℝ E]

/-- **The two cases of a coincidence of two simplices with moved vertices.** Let `f` be affine on
`L`, with the values at the vertices off `V₀` generic relative to those on `V₀` and among
themselves, and `f x = f x'` with `x ∈ α`, `x' ∈ β` (simplices of `L`). Then either the
coincidence comes from the fixed values (the weights of `x` and `x'` agree at the moved
vertices, so `h x = h x'` for every `h` affine on `L` with the values of `f` on `V₀`), or the
images of the vertices of `α ∪ β` span the space. -/
theorem relGeneric_moved_cases {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ} (hf : AffOn L f)
    {V₀ : Set E} (hg : RelGeneric V₀ (L.vertices \ V₀) f)
    (hv : VertexGeneric (L.vertices \ V₀) f) {α β : Finset E} (hα : α ∈ L.faces)
    (hβ : β ∈ L.faces) {x x' : E} (hx : x ∈ convexHull ℝ (α : Set E))
    (hx' : x' ∈ convexHull ℝ (β : Set E)) (hxx : f x = f x') :
    (∀ h : E → Fin d → ℝ, AffOn L h → (∀ v ∈ V₀, h v = f v) → h x = h x') ∨
      vectorSpan ℝ (f '' ((α ∪ β : Finset E) : Set E)) = ⊤ := by
  classical
  obtain ⟨a, ha0, haα, ha1, rfl⟩ := exists_weights hx
  obtain ⟨b, hb0, hbβ, hb1, rfl⟩ := exists_weights hx'
  set S := α ∪ β with hSdef
  set S₀ := S.filter (· ∈ V₀) with hS₀
  set S₁ := S.filter (· ∉ V₀) with hS₁
  have hαS : α ⊆ S := Finset.subset_union_left
  have hβS : β ⊆ S := Finset.subset_union_right
  have hSL : ∀ e ∈ S, e ∈ L.vertices := fun e he => by
    rcases Finset.mem_union.1 he with h | h
    exacts [mem_vertices_of_mem hα h, mem_vertices_of_mem hβ h]
  have hS₀V : (S₀ : Set E) ⊆ V₀ := fun e he => (Finset.mem_filter.1 he).2
  have hS₁V : (S₁ : Set E) ⊆ L.vertices \ V₀ := fun e he =>
    ⟨hSL e (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩
  have hdis : Disjoint S₀ S₁ := Finset.disjoint_filter_filter_not S S _
  have hunion : S₀ ∪ S₁ = S := Finset.filter_union_filter_not_eq (· ∈ V₀) S
  -- the affine relation `w = a - b`
  set w : E → ℝ := fun e => a e - b e with hwdef
  have hsum : ∀ h : E → Fin d → ℝ, AffOn L h →
      h (∑ e ∈ α, a e • e) - h (∑ e ∈ β, b e • e) = ∑ e ∈ S, w e • h e := by
    intro h hh
    rw [eq_sum_of_affOn hh hα ha0 ha1, eq_sum_of_affOn hh hβ hb0 hb1,
      sum_eq_of_subset hαS (fun e he => by simp [haα e he]),
      sum_eq_of_subset hβS (fun e he => by simp [hbβ e he]), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [hwdef, sub_smul]
  have hw0 : ∑ e ∈ S, w e = 0 := by
    rw [Finset.sum_sub_distrib, ← sum_eq_of_subset hαS haα, ← sum_eq_of_subset hβS hbβ, ha1, hb1,
      sub_self]
  have hw : ∑ e ∈ S, w e • f e = 0 := by rw [← hsum f hf, hxx, sub_self]
  -- if the relation vanishes at the moved vertices, it is one of the fixed values
  have hleft : (∀ e ∈ S₁, w e = 0) →
      ∀ h : E → Fin d → ℝ, AffOn L h → (∀ v ∈ V₀, h v = f v) →
        h (∑ e ∈ α, a e • e) = h (∑ e ∈ β, b e • e) := by
    intro hz h hh hhV
    rw [← sub_eq_zero, hsum h hh, ← hw]
    refine Finset.sum_congr rfl fun e he => ?_
    by_cases heV : e ∈ V₀
    · rw [hhV e heV]
    · rw [hz e (Finset.mem_filter.2 ⟨he, heV⟩), zero_smul, zero_smul]
  rcases S₀.eq_empty_or_nonempty with hS₀e | hS₀ne
  · -- no fixed vertex: vertex genericity of the moved values
    have hS₁eq : S₁ = S := by rw [← hunion, hS₀e, Finset.empty_union]
    have hSV : (S : Set E) ⊆ L.vertices \ V₀ := hS₁eq ▸ hS₁V
    by_cases hc : #S ≤ d + 1
    · exact Or.inl (hleft fun e he => hv S hSV hc w hw0 hw e (hS₁eq ▸ he))
    · right
      obtain ⟨S', hS'S, hS'c⟩ := Finset.exists_subset_card_eq (s := S) (n := d + 1) (by omega)
      have htop := vectorSpan_eq_top_of_vertexGeneric hv
        (fun e he => hSV (hS'S he)) hS'c
      exact eq_top_iff.2 (htop ▸ vectorSpan_mono ℝ (Set.image_mono (Finset.coe_subset.2 hS'S)))
  · by_cases hc : finrank ℝ (vectorSpan ℝ (f '' (S₀ : Set E))) + #S₁ ≤ d
    · left
      refine hleft fun e he => hg S₀ S₁ hS₀V hS₁V hdis hc w ?_ ?_ e he
      · rw [hunion]; exact hw0
      · rw [hunion]; exact hw
    · right
      rw [not_le] at hc
      have hfin : finrank ℝ (vectorSpan ℝ (f '' (S₀ : Set E))) ≤ d :=
        (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
      obtain ⟨S₁', hS₁sub, hS₁card⟩ := Finset.exists_subset_card_eq
        (s := S₁) (n := d - finrank ℝ (vectorSpan ℝ (f '' (S₀ : Set E)))) (by omega)
      have htop := hg.vectorSpan_eq_top hS₀V (fun e he => hS₁V (hS₁sub he))
        (hdis.mono_right hS₁sub) hS₀ne (by omega)
      refine eq_top_iff.2 (htop ▸ vectorSpan_mono ℝ (Set.image_mono ?_))
      rw [← hunion]
      exact Finset.coe_subset.2 (Finset.union_subset_union subset_rfl hS₁sub)

/-- **The relative form of `finrank_inf_le_of_vertexGeneric`.** With `f` as in
`relGeneric_moved_cases`, a coincidence `f x = f x'` of points of two simplices `α`, `β` of `L`
(both possibly with moved vertices, possibly common ones) either comes from the fixed values, or
the affine spans of the images of `α` and `β` meet in dimension `≤ #α + #β - 2 - d`. -/
theorem finrank_inf_le_of_relGeneric {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ}
    (hf : AffOn L f) {V₀ : Set E} (hg : RelGeneric V₀ (L.vertices \ V₀) f)
    (hv : VertexGeneric (L.vertices \ V₀) f) {α β : Finset E} (hα : α ∈ L.faces)
    (hβ : β ∈ L.faces) {x x' : E} (hx : x ∈ convexHull ℝ (α : Set E))
    (hx' : x' ∈ convexHull ℝ (β : Set E)) (hxx : f x = f x') :
    (∀ h : E → Fin d → ℝ, AffOn L h → (∀ v ∈ V₀, h v = f v) → h x = h x') ∨
      (f x ∈ affineSpan ℝ (f '' (α : Set E)) ⊓ affineSpan ℝ (f '' (β : Set E)) ∧
        (finrank ℝ (affineSpan ℝ (f '' (α : Set E)) ⊓
          affineSpan ℝ (f '' (β : Set E))).direction : ℤ) ≤ (#α : ℤ) + #β - 2 - d) := by
  rcases relGeneric_moved_cases hf hg hv hα hβ hx hx' hxx with h | htop
  · exact Or.inl h
  · have hm : f x ∈ affineSpan ℝ (f '' (α : Set E)) ⊓ affineSpan ℝ (f '' (β : Set E)) :=
      (AffineSubspace.mem_inf_iff _ _ _).2 ⟨mem_affineSpan_image_of_affOn hf hα hx,
        hxx ▸ mem_affineSpan_image_of_affOn hf hβ hx'⟩
    exact Or.inr ⟨hm, finrank_inf_le_of_vectorSpan_eq_top htop hm⟩

end Moved

end TopComb.HW
