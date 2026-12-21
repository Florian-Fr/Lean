module

public import TopComb.HW.FKTW8GP

@[expose] public section

/-!
# Step B of Weber's theorem: general position restored by relatively generic values (W8.2)

After a move of Lemma 6, the
general position of `f` on the pairs involving `σ` is restored by moving the
values of `f` at the vertices of a triangulation in the open face `σ` only, generically relative
to the fixed values. This file proves that such values give general position, from general
position of the unmoved facets of `σ`.

* `RelGeneric V₀ V₁ f`: the values at points of `V₁` are generic relative to those at points of
  `V₀`: a vanishing affine relation among the values at finite `S₀ ⊆ V₀`, `S₁ ⊆ V₁` with
  `dim aff f(S₀) + #S₁ ≤ d` vanishes on `S₁`.
* `RelGeneric.eq_zero_of_mem`, `RelGeneric.vectorSpan_eq_top`: the moved values are linearly
  independent modulo the span of the fixed ones, so they fill up the space when
  `dim aff f(S₀) + #S₁ = d`.
* `relGeneric_cases`: a coincidence `f x = f x'` of a simplex `α` with a simplex `β` whose vertices
  are fixed either lies over a face `α₀` of `α` with fixed vertices, or the images of `α ∪ β` span
  the space (then the coincidences lie in a plane of dimension `≤ #α + #β - 2 - d`,
  `finrank_inf_le_of_vectorSpan_eq_top`).
* `genPos_left_of_relGeneric`, `genPos_right_of_relGeneric`: general position on `(σ, T)` and
  `(T, σ)`, when the vertices in `T` are fixed, the simplices of `σ` with fixed vertices lie in
  `∂σ` (the fixed vertices are those of `∂σ`, which is full), and (for `(σ, T)`) the facets of `σ`
  are in general position with `T`.
-/

noncomputable section

open Set Finset Module Geometry

namespace TopComb.HW

variable {N d : ℕ}

/-! ### Dimension of unions -/

theorem DimLE.union {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : Set E} {k : ℤ}
    (hA : DimLE A k) (hB : DimLE B k) : DimLE (A ∪ B) k := by
  obtain ⟨n, P, hAP, hP⟩ := hA
  obtain ⟨m, Q, hBQ, hQ⟩ := hB
  refine (dimLE_iUnion_of_finite (Sum.elim P Q) fun i => ?_).mono ?_ le_rfl
  · rcases i with i | i
    exacts [hP i, hQ i]
  · rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hAP hx)
      exact mem_iUnion.2 ⟨Sum.inl i, hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hBQ hx)
      exact mem_iUnion.2 ⟨Sum.inr i, hi⟩

theorem DimLE.biUnion_finset {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    (s : Finset ι) {Z : ι → Set E} {k : ℤ} (h : ∀ i ∈ s, DimLE (Z i) k) :
    DimLE (⋃ i ∈ s, Z i) k := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using dimLE_empty k
  · intro a s _ ih h
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Spanning images -/

/-- If the images of `α ∪ β` span the space, the affine spans of the images of `α` and `β` meet
(if at all) in dimension `≤ #α + #β - 2 - d`. -/
theorem finrank_inf_le_of_vectorSpan_eq_top {E : Type*} [DecidableEq E] {f : E → Fin d → ℝ}
    {α β : Finset E} (htop : vectorSpan ℝ (f '' ((α ∪ β : Finset E) : Set E)) = ⊤)
    {p : Fin d → ℝ}
    (hp : p ∈ affineSpan ℝ (f '' (α : Set E)) ⊓ affineSpan ℝ (f '' (β : Set E))) :
    (finrank ℝ (affineSpan ℝ (f '' (α : Set E)) ⊓ affineSpan ℝ (f '' (β : Set E))).direction :
      ℤ) ≤ (#α : ℤ) + #β - 2 - d := by
  classical
  set A := affineSpan ℝ (f '' (α : Set E)) with hAdef
  set B := affineSpan ℝ (f '' (β : Set E)) with hBdef
  have hpA : p ∈ A := hp.1
  have hpB : p ∈ B := hp.2
  have hαne : α.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp only [hAdef, Finset.coe_empty, Set.image_empty, AffineSubspace.span_empty] at hpA
    exact AffineSubspace.notMem_bot ℝ _ p hpA
  have hβne : β.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp only [hBdef, Finset.coe_empty, Set.image_empty, AffineSubspace.span_empty] at hpB
    exact AffineSubspace.notMem_bot ℝ _ p hpB
  rw [AffineSubspace.direction_inf_of_mem hpA hpB]
  have hmem : ∀ z ∈ α ∪ β, f z ∈ A ∨ f z ∈ B := fun z hz => by
    rcases Finset.mem_union.1 hz with h | h
    · exact Or.inl (subset_affineSpan ℝ _ ⟨z, h, rfl⟩)
    · exact Or.inr (subset_affineSpan ℝ _ ⟨z, h, rfl⟩)
  have hle : vectorSpan ℝ (f '' ((α ∪ β : Finset E) : Set E)) ≤ A.direction ⊔ B.direction := by
    rw [vectorSpan_def]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    show f x -ᵥ f y ∈ A.direction ⊔ B.direction
    rw [← vsub_add_vsub_cancel (f x) p (f y)]
    refine Submodule.add_mem _ ?_ ?_
    · rcases hmem x hx with h | h
      · exact Submodule.mem_sup_left (AffineSubspace.vsub_mem_direction h hpA)
      · exact Submodule.mem_sup_right (AffineSubspace.vsub_mem_direction h hpB)
    · rcases hmem y hy with h | h
      · exact Submodule.mem_sup_left (AffineSubspace.vsub_mem_direction hpA h)
      · exact Submodule.mem_sup_right (AffineSubspace.vsub_mem_direction hpB h)
  have hsup : finrank ℝ ↥(A.direction ⊔ B.direction) = d := by
    have hsupTop : A.direction ⊔ B.direction = ⊤ := by rw [eq_top_iff, ← htop]; exact hle
    rw [hsupTop, finrank_top, Module.finrank_fin_fun]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A.direction B.direction
  have hA : finrank ℝ A.direction ≤ #α - 1 := by
    rw [hAdef, direction_affineSpan, ← Finset.coe_image]
    exact finrank_vectorSpan_image_finset_le ℝ f α (by have := hαne.card_pos; omega)
  have hB : finrank ℝ B.direction ≤ #β - 1 := by
    rw [hBdef, direction_affineSpan, ← Finset.coe_image]
    exact finrank_vectorSpan_image_finset_le ℝ f β (by have := hβne.card_pos; omega)
  have h1 := hαne.card_pos
  have h2 := hβne.card_pos
  omega

/-! ### Relatively generic values -/

section Rel

variable {E : Type*} [DecidableEq E]

/-- **Relatively generic values**: the values of `f` at points of `V₁` are generic relative to its
values at points of `V₀`. A vanishing affine relation among the values at finite `S₀ ⊆ V₀`,
`S₁ ⊆ V₁` (disjoint) with `dim aff f(S₀) + #S₁ ≤ d` vanishes on `S₁`. -/
def RelGeneric (V₀ V₁ : Set E) (f : E → Fin d → ℝ) : Prop :=
  ∀ S₀ S₁ : Finset E, (S₀ : Set E) ⊆ V₀ → (S₁ : Set E) ⊆ V₁ → Disjoint S₀ S₁ →
    finrank ℝ (vectorSpan ℝ (f '' (S₀ : Set E))) + #S₁ ≤ d →
    ∀ w : E → ℝ, ∑ e ∈ S₀ ∪ S₁, w e = 0 → ∑ e ∈ S₀ ∪ S₁, w e • f e = 0 → ∀ e ∈ S₁, w e = 0

variable {V₀ V₁ : Set E} {f : E → Fin d → ℝ}

/-- **The moved values are independent modulo the span of the fixed ones.** -/
theorem RelGeneric.eq_zero_of_mem (hg : RelGeneric V₀ V₁ f) {S₀ S₁ : Finset E}
    (h0 : (S₀ : Set E) ⊆ V₀) (h1 : (S₁ : Set E) ⊆ V₁) (hdis : Disjoint S₀ S₁)
    (hc : finrank ℝ (vectorSpan ℝ (f '' (S₀ : Set E))) + #S₁ ≤ d) {e₀ : E} (he₀ : e₀ ∈ S₀)
    (c : E → ℝ) (hU : ∑ e ∈ S₁, c e • (f e - f e₀) ∈ vectorSpan ℝ (f '' (S₀ : Set E))) :
    ∀ e ∈ S₁, c e = 0 := by
  classical
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_image_of_mem f he₀), Set.image_image] at hU
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).1 hU
  simp only [vsub_eq_sub] at hc'
  set s : ℝ := ∑ e ∈ S₀, c' e - ∑ e ∈ S₁, c e with hs
  let w : E → ℝ := fun e =>
    (if e ∈ S₁ then c e else 0) - (if e ∈ S₀ then c' e else 0) + (if e = e₀ then s else 0)
  have he₀U : e₀ ∈ S₀ ∪ S₁ := Finset.mem_union_left _ he₀
  have hsum : ∀ g : E → Fin d → ℝ, ∑ e ∈ S₀ ∪ S₁, w e • g e =
      ∑ e ∈ S₁, c e • g e - ∑ e ∈ S₀, c' e • g e + s • g e₀ := by
    intro g
    simp only [w, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_smul,
      zero_smul]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_right,
      Finset.union_inter_cancel_left, Finset.sum_ite_eq']
    simp only [he₀U, ↓reduceIte]
  have key := hg S₀ S₁ h0 h1 hdis hc w ?_ ?_
  · intro e he
    have := key e he
    have he0 : e ∉ S₀ := Finset.disjoint_right.1 hdis he
    have hee : e ≠ e₀ := fun h => he0 (h ▸ he₀)
    simpa [w, he, he0, hee] using this
  · have h2 : ∑ e ∈ S₀ ∪ S₁, w e = ∑ e ∈ S₁, c e - ∑ e ∈ S₀, c' e + s := by
      simp only [w, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_right,
        Finset.union_inter_cancel_left, Finset.sum_ite_eq']
      simp only [he₀U, ↓reduceIte]
    rw [h2, hs]
    ring
  · rw [hsum f, hs, sub_smul]
    have h4 : ∑ e ∈ S₀, c' e • (f e - f e₀) =
        ∑ e ∈ S₀, c' e • f e - (∑ e ∈ S₀, c' e) • f e₀ := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    have h5 : ∑ e ∈ S₁, c e • (f e - f e₀) =
        ∑ e ∈ S₁, c e • f e - (∑ e ∈ S₁, c e) • f e₀ := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [h4, h5] at hc'
    have h6 : ∑ e ∈ S₁, c e • f e - ∑ e ∈ S₀, c' e • f e +
        ((∑ e ∈ S₀, c' e) • f e₀ - (∑ e ∈ S₁, c e) • f e₀) =
        -((∑ e ∈ S₀, c' e • f e - (∑ e ∈ S₀, c' e) • f e₀) -
          (∑ e ∈ S₁, c e • f e - (∑ e ∈ S₁, c e) • f e₀)) := by abel
    rw [h6, sub_eq_zero.2 hc', neg_zero]

/-- **The moved values fill up the space**: if `dim aff f(S₀) + #S₁ = d` (`S₀` nonempty), the
images of `S₀ ∪ S₁` span `ℝ^d`. -/
theorem RelGeneric.vectorSpan_eq_top (hg : RelGeneric V₀ V₁ f) {S₀ S₁ : Finset E}
    (h0 : (S₀ : Set E) ⊆ V₀) (h1 : (S₁ : Set E) ⊆ V₁) (hdis : Disjoint S₀ S₁)
    (hne : S₀.Nonempty) (hc : finrank ℝ (vectorSpan ℝ (f '' (S₀ : Set E))) + #S₁ = d) :
    vectorSpan ℝ (f '' ((S₀ ∪ S₁ : Finset E) : Set E)) = ⊤ := by
  classical
  obtain ⟨e₀, he₀⟩ := hne
  set U := vectorSpan ℝ (f '' (S₀ : Set E)) with hUdef
  let v : S₁ → Fin d → ℝ := fun e => f e - f e₀
  -- a combination of the `v e` in `U` is trivial
  have hcomb : ∀ g : S₁ → ℝ, ∑ i, g i • v i ∈ U → ∀ i, g i = 0 := by
    intro g hgU i
    let c : E → ℝ := fun e => if h : e ∈ S₁ then g ⟨e, h⟩ else 0
    have hsum : ∑ e ∈ S₁, c e • (f e - f e₀) = ∑ i, g i • v i := by
      rw [← Finset.sum_coe_sort S₁]
      exact Finset.sum_congr rfl fun i _ => by simp [c, v, i.2]
    have := hg.eq_zero_of_mem h0 h1 hdis hc.le he₀ c (hsum ▸ hgU) i.1 i.2
    simpa [c, i.2] using this
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg0 i
    exact hcomb g (by rw [hg0]; exact U.zero_mem) i
  set W' := Submodule.span ℝ (range v) with hW'
  have hinf : U ⊓ W' = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxU, hxW⟩ := Submodule.mem_inf.1 hx
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hxW
    have := hcomb g hxU
    simp [this]
  have hW'fin : finrank ℝ W' = #S₁ := by
    rw [hW', finrank_span_eq_card hli, Fintype.card_coe]
  have hle : U ⊔ W' ≤ vectorSpan ℝ (f '' ((S₀ ∪ S₁ : Finset E) : Set E)) := by
    refine sup_le (vectorSpan_mono ℝ (Set.image_mono
      (Finset.coe_subset.2 Finset.subset_union_left))) ?_
    rw [hW', Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    show f e - f e₀ ∈ _
    rw [← vsub_eq_sub]
    exact vsub_mem_vectorSpan ℝ ⟨e, Finset.mem_coe.2 (Finset.mem_union_right _ e.2), rfl⟩
      ⟨e₀, Finset.mem_coe.2 (Finset.mem_union_left _ he₀), rfl⟩
  have hsupfin : finrank ℝ ↥(U ⊔ W') = d := by
    have := Submodule.finrank_sup_add_finrank_inf_eq U W'
    rw [hinf, finrank_bot, hW'fin] at this
    omega
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  rw [Module.finrank_fin_fun]
  calc d = finrank ℝ ↥(U ⊔ W') := hsupfin.symm
    _ ≤ _ := Submodule.finrank_mono hle

end Rel

/-! ### The two cases of a coincidence -/

section Cases

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- **The two cases of a coincidence.** Let `f` be affine on `L` with values at the vertices off
`V₀` generic relative to those on `V₀`, and `f x = f x'` with `x ∈ α`, `x' ∈ β` (simplices of `L`),
the vertices of `β` in `V₀`. Then either `x` lies in a face `α₀` of `α` with vertices in `V₀`, or
the images of the vertices of `α ∪ β` span the space. -/
theorem relGeneric_cases {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ} (hf : AffOn L f)
    {V₀ : Set E} (hg : RelGeneric V₀ (L.vertices \ V₀) f) {α β : Finset E} (hα : α ∈ L.faces)
    (hβ : β ∈ L.faces) (hβV : (β : Set E) ⊆ V₀) {x x' : E}
    (hx : x ∈ convexHull ℝ (α : Set E)) (hx' : x' ∈ convexHull ℝ (β : Set E))
    (hxx : f x = f x') :
    (∃ α₀ ∈ L.faces, (α₀ : Set E) ⊆ V₀ ∧ α₀ ⊆ α ∧ x ∈ convexHull ℝ (α₀ : Set E)) ∨
      vectorSpan ℝ (f '' ((α ∪ β : Finset E) : Set E)) = ⊤ := by
  classical
  obtain ⟨a, ha0, haα, ha1, rfl⟩ := exists_weights hx
  obtain ⟨b, hb0, hbβ, hb1, rfl⟩ := exists_weights hx'
  set α₀ := α.filter (· ∈ V₀) with hα₀
  set α₁ := α.filter (· ∉ V₀) with hα₁
  set S₀ := α₀ ∪ β with hS₀
  have hS₀V : (S₀ : Set E) ⊆ V₀ := by
    intro e he
    rcases Finset.mem_union.1 he with h | h
    · exact (Finset.mem_filter.1 h).2
    · exact hβV h
  have hS₁V : (α₁ : Set E) ⊆ L.vertices \ V₀ := fun e he =>
    ⟨mem_vertices_of_mem hα (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩
  have hdis : Disjoint S₀ α₁ := by
    rw [Finset.disjoint_left]
    intro e he he1
    have h1 := (Finset.mem_filter.1 he1).2
    rcases Finset.mem_union.1 he with h | h
    · exact h1 (Finset.mem_filter.1 h).2
    · exact h1 (hβV h)
  have hunion : S₀ ∪ α₁ = α ∪ β := by
    ext e
    simp only [hS₀, hα₀, hα₁, Finset.mem_union, Finset.mem_filter]
    by_cases h : e ∈ V₀ <;> tauto
  have hαS : α ⊆ α ∪ β := Finset.subset_union_left
  have hβS : β ⊆ α ∪ β := Finset.subset_union_right
  by_cases hc : finrank ℝ (vectorSpan ℝ (f '' (S₀ : Set E))) + #α₁ ≤ d
  · left
    have hw := hg S₀ α₁ hS₀V hS₁V hdis hc (fun e => a e - b e) (by
        rw [hunion, Finset.sum_sub_distrib, ← sum_eq_of_subset hαS haα,
          ← sum_eq_of_subset hβS hbβ, ha1, hb1, sub_self])
      (by
        rw [hunion]
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [← sum_eq_of_subset hαS (fun e he => by simp [haα e he]),
          ← sum_eq_of_subset hβS (fun e he => by simp [hbβ e he]),
          ← eq_sum_of_affOn hf hα ha0 ha1, ← eq_sum_of_affOn hf hβ hb0 hb1, hxx, sub_self])
    have ha₁ : ∀ e ∈ α₁, a e = 0 := fun e he => by
      have h := hw e he
      have hb : b e = 0 := hbβ e (fun h' => (Finset.mem_filter.1 he).2 (hβV h'))
      rwa [hb, sub_zero] at h
    have hsum0 : ∑ e ∈ α₀, a e = 1 := by
      rw [← ha1, ← Finset.sum_filter_add_sum_filter_not α (· ∈ V₀),
        Finset.sum_eq_zero ha₁, add_zero]
    have hα₀ne : α₀.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hsum0
      exact zero_ne_one hsum0
    refine ⟨α₀, L.down_closed hα (Finset.filter_subset _ _) hα₀ne,
      fun e he => (Finset.mem_filter.1 he).2, Finset.filter_subset _ _, ?_⟩
    have hz : ∑ e ∈ α₁, a e • e = 0 := Finset.sum_eq_zero fun e he => by
      rw [ha₁ e he, zero_smul]
    have hxeq : ∑ e ∈ α, a e • e = ∑ e ∈ α₀, a e • e := by
      rw [← Finset.sum_filter_add_sum_filter_not α (· ∈ V₀), hz, add_zero]
    rw [hxeq]
    exact (convex_convexHull ℝ _).sum_mem (fun e _ => ha0 e) hsum0 fun e he =>
      subset_convexHull ℝ _ he
  · right
    rw [not_le] at hc
    have hfin : finrank ℝ (vectorSpan ℝ (f '' (S₀ : Set E))) ≤ d :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
    obtain ⟨S₁, hS₁sub, hS₁card⟩ := Finset.exists_subset_card_eq
      (s := α₁) (n := d - finrank ℝ (vectorSpan ℝ (f '' (S₀ : Set E)))) (by omega)
    have hS₀ne : S₀.Nonempty :=
      (L.nonempty_of_mem_faces hβ).mono Finset.subset_union_right
    have htop := hg.vectorSpan_eq_top hS₀V (fun e he => hS₁V (hS₁sub he))
      (hdis.mono_right hS₁sub) hS₀ne (by omega)
    refine eq_top_iff.2 (htop ▸ vectorSpan_mono ℝ (Set.image_mono ?_))
    rw [← hunion]
    exact Finset.coe_subset.2 (Finset.union_subset_union subset_rfl hS₁sub)

end Cases

/-! ### General position on the pairs involving `σ` -/

/-- **General position on `(σ, T)` from relatively generic values.** Let `f` be affine on a
subdivision `L` of `K` with the values at the vertices off `V₀` generic relative to those on `V₀`,
`σ`, `T` faces of `K` such that the simplices of `L` in `T` have their vertices in `V₀`, the
simplices of `L` in `σ` with vertices in `V₀` lie in a facet of `σ` (e.g. `V₀` the vertices off the
open face `σ`, with `∂σ` full), and the facets of `σ` in general position with `T`. Then `f` is in
general position on `(σ, T)`. -/
theorem genPos_left_of_relGeneric {K : Cx N} {L : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL : IsSubdiv K L) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : AffOn L f)
    {V₀ : Set (Fin (N + 1) → ℝ)} (hg : RelGeneric V₀ (L.vertices \ V₀) f)
    {σ T : Finset (Fin (N + 1))} (hσ : σ ∈ K.faces) (hT : T ∈ K.faces)
    (hTV : ∀ β ∈ L.faces, convexHull ℝ (β : Set (Fin (N + 1) → ℝ)) ⊆ face T →
      (β : Set (Fin (N + 1) → ℝ)) ⊆ V₀)
    (hfull : ∀ α ∈ L.faces, (α : Set (Fin (N + 1) → ℝ)) ⊆ V₀ →
      convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ⊆ face σ →
      ∃ i ∈ σ, convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ⊆ face (σ.erase i))
    (hfac : ∀ i ∈ σ, GenPos f (σ.erase i) T) : GenPos f σ T := by
  classical
  have hfac' : ∀ i ∈ σ, ∃ Z : Set (Fin d → ℝ), DimLE Z ((#(σ.erase i) : ℤ) + #T - 2 - d) ∧
      f '' face (σ.erase i) ∩ f '' face T ⊆ (⋃ j ∈ T, f '' face (T.erase j)) ∪ Z := hfac
  choose! Zf hZf hZsub using hfac'
  let ι := {q : Finset (Fin (N + 1) → ℝ) × Finset (Fin (N + 1) → ℝ) //
    q.1 ∈ L.faces ∧ q.2 ∈ L.faces ∧
      convexHull ℝ (q.1 : Set (Fin (N + 1) → ℝ)) ⊆ face σ ∧
      convexHull ℝ (q.2 : Set (Fin (N + 1) → ℝ)) ⊆ face T ∧
      vectorSpan ℝ (f '' ((q.1 ∪ q.2 : Finset _) : Set (Fin (N + 1) → ℝ))) = ⊤ ∧
      ((affineSpan ℝ (f '' (q.1 : Set (Fin (N + 1) → ℝ))) ⊓
        affineSpan ℝ (f '' (q.2 : Set (Fin (N + 1) → ℝ))) : AffineSubspace ℝ (Fin d → ℝ)) :
          Set (Fin d → ℝ)).Nonempty}
  have : Finite ι := by
    have : Finite (L.faces ×ˢ L.faces : Set _) := (hL.finite.prod hL.finite).to_subtype
    exact Finite.of_injective
      (fun q : ι => (⟨q.1, q.2.1, q.2.2.1⟩ : (L.faces ×ˢ L.faces : Set _)))
      fun q q' h => Subtype.ext (by simpa using congrArg Subtype.val h)
  let P : ι → AffineSubspace ℝ (Fin d → ℝ) := fun q =>
    affineSpan ℝ (f '' (q.1.1 : Set (Fin (N + 1) → ℝ))) ⊓
      affineSpan ℝ (f '' (q.1.2 : Set (Fin (N + 1) → ℝ)))
  have hP : DimLE (⋃ q, (P q : Set (Fin d → ℝ))) ((#σ : ℤ) + #T - 2 - d) := by
    refine dimLE_iUnion_of_finite P fun q => ?_
    obtain ⟨⟨α, β⟩, hα, hβ, hασ, hβT, htop, ⟨p, hp⟩⟩ := q
    dsimp only at hα hβ hασ hβT htop hp
    have hαc : #α ≤ #σ :=
      card_le_of_subset_face (L.indep hα) ((subset_convexHull ℝ _).trans hασ)
    have hβc : #β ≤ #T :=
      card_le_of_subset_face (L.indep hβ) ((subset_convexHull ℝ _).trans hβT)
    exact (finrank_inf_le_of_vectorSpan_eq_top htop hp).trans (by omega)
  have hZ : DimLE (⋃ i ∈ σ, Zf i) ((#σ : ℤ) + #T - 2 - d) :=
    DimLE.biUnion_finset σ fun i hi => (hZf i hi).mono subset_rfl (by
      rw [Finset.card_erase_of_mem hi]
      omega)
  refine ⟨(⋃ i ∈ σ, Zf i) ∪ ⋃ q, (P q : Set (Fin d → ℝ)), hZ.union hP, ?_⟩
  rintro y ⟨⟨x, hx, rfl⟩, ⟨x', hx', hxx'⟩⟩
  obtain ⟨α, hα, hxα, hασ⟩ := hL.exists_carrier hσ hx
  obtain ⟨β, hβ, hxβ, hβT⟩ := hL.exists_carrier hT hx'
  rcases relGeneric_cases hf hg hα hβ (hTV β hβ hβT) hxα hxβ hxx'.symm with
    ⟨α₀, hα₀, hα₀V, hα₀α, hxα₀⟩ | htop
  · obtain ⟨i, hi, hα₀i⟩ := hfull α₀ hα₀ hα₀V
      ((convexHull_mono (Finset.coe_subset.2 hα₀α)).trans hασ)
    rcases hZsub i hi ⟨⟨x, hα₀i hxα₀, rfl⟩, ⟨x', hx', hxx'⟩⟩ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨i, hi, h⟩))
  · have hβx : f x ∈ affineSpan ℝ (f '' (β : Set (Fin (N + 1) → ℝ))) := by
      rw [← hxx']; exact mem_affineSpan_image_of_affOn hf hβ hxβ
    have hm := (AffineSubspace.mem_inf_iff _ _ _).2
      ⟨mem_affineSpan_image_of_affOn hf hα hxα, hβx⟩
    exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨(α, β), hα, hβ, hασ, hβT, htop, ⟨f x, hm⟩⟩, hm⟩))

/-- **General position on `(T, σ)` from relatively generic values** (as
`genPos_left_of_relGeneric`; no hypothesis on the facets is needed: a coincidence over a face of
a simplex of `σ` with fixed vertices lies in the image of a facet of `σ`). -/
theorem genPos_right_of_relGeneric {K : Cx N} {L : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL : IsSubdiv K L) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : AffOn L f)
    {V₀ : Set (Fin (N + 1) → ℝ)} (hg : RelGeneric V₀ (L.vertices \ V₀) f)
    {σ T : Finset (Fin (N + 1))} (hσ : σ ∈ K.faces) (hT : T ∈ K.faces)
    (hTV : ∀ β ∈ L.faces, convexHull ℝ (β : Set (Fin (N + 1) → ℝ)) ⊆ face T →
      (β : Set (Fin (N + 1) → ℝ)) ⊆ V₀)
    (hfull : ∀ α ∈ L.faces, (α : Set (Fin (N + 1) → ℝ)) ⊆ V₀ →
      convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ⊆ face σ →
      ∃ i ∈ σ, convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ⊆ face (σ.erase i)) :
    GenPos f T σ := by
  classical
  let ι := {q : Finset (Fin (N + 1) → ℝ) × Finset (Fin (N + 1) → ℝ) //
    q.1 ∈ L.faces ∧ q.2 ∈ L.faces ∧
      convexHull ℝ (q.1 : Set (Fin (N + 1) → ℝ)) ⊆ face σ ∧
      convexHull ℝ (q.2 : Set (Fin (N + 1) → ℝ)) ⊆ face T ∧
      vectorSpan ℝ (f '' ((q.1 ∪ q.2 : Finset _) : Set (Fin (N + 1) → ℝ))) = ⊤ ∧
      ((affineSpan ℝ (f '' (q.1 : Set (Fin (N + 1) → ℝ))) ⊓
        affineSpan ℝ (f '' (q.2 : Set (Fin (N + 1) → ℝ))) : AffineSubspace ℝ (Fin d → ℝ)) :
          Set (Fin d → ℝ)).Nonempty}
  have : Finite ι := by
    have : Finite (L.faces ×ˢ L.faces : Set _) := (hL.finite.prod hL.finite).to_subtype
    exact Finite.of_injective
      (fun q : ι => (⟨q.1, q.2.1, q.2.2.1⟩ : (L.faces ×ˢ L.faces : Set _)))
      fun q q' h => Subtype.ext (by simpa using congrArg Subtype.val h)
  let P : ι → AffineSubspace ℝ (Fin d → ℝ) := fun q =>
    affineSpan ℝ (f '' (q.1.1 : Set (Fin (N + 1) → ℝ))) ⊓
      affineSpan ℝ (f '' (q.1.2 : Set (Fin (N + 1) → ℝ)))
  have hP : DimLE (⋃ q, (P q : Set (Fin d → ℝ))) ((#T : ℤ) + #σ - 2 - d) := by
    refine dimLE_iUnion_of_finite P fun q => ?_
    obtain ⟨⟨α, β⟩, hα, hβ, hασ, hβT, htop, ⟨p, hp⟩⟩ := q
    dsimp only at hα hβ hασ hβT htop hp
    have hαc : #α ≤ #σ :=
      card_le_of_subset_face (L.indep hα) ((subset_convexHull ℝ _).trans hασ)
    have hβc : #β ≤ #T :=
      card_le_of_subset_face (L.indep hβ) ((subset_convexHull ℝ _).trans hβT)
    exact (finrank_inf_le_of_vectorSpan_eq_top htop hp).trans (by omega)
  refine ⟨⋃ q, (P q : Set (Fin d → ℝ)), hP, ?_⟩
  rintro y ⟨⟨x', hx', rfl⟩, ⟨x, hx, hxx'⟩⟩
  obtain ⟨α, hα, hxα, hασ⟩ := hL.exists_carrier hσ hx
  obtain ⟨β, hβ, hxβ, hβT⟩ := hL.exists_carrier hT hx'
  rw [← hxx']
  rcases relGeneric_cases hf hg hα hβ (hTV β hβ hβT) hxα hxβ hxx' with
    ⟨α₀, hα₀, hα₀V, hα₀α, hxα₀⟩ | htop
  · obtain ⟨i, hi, hα₀i⟩ := hfull α₀ hα₀ hα₀V
      ((convexHull_mono (Finset.coe_subset.2 hα₀α)).trans hασ)
    exact Or.inl (mem_iUnion₂.2 ⟨i, hi, x, hα₀i hxα₀, rfl⟩)
  · have hβx : f x ∈ affineSpan ℝ (f '' (β : Set (Fin (N + 1) → ℝ))) := by
      rw [hxx']; exact mem_affineSpan_image_of_affOn hf hβ hxβ
    have hm := (AffineSubspace.mem_inf_iff _ _ _).2
      ⟨mem_affineSpan_image_of_affOn hf hα hxα, hβx⟩
    exact Or.inr (mem_iUnion.2 ⟨⟨(α, β), hα, hβ, hασ, hβT, htop, ⟨f x, hm⟩⟩, hm⟩)

end TopComb.HW
