module

public import TopComb.Carriers.Fibers
public import TopComb.Nerve.Stable

/-!
# Replacing contractible pieces of a complex by cones

Let a simplicial complex `N` be the union of a subcomplex `A₀` and subcomplexes `A i`, `i ∈ I`, such
that `A i ∩ A j ⊆ A₀` for `i ≠ j`, and let all `A i` be contractible. The index set may be infinite.

* `TopComb.Carriers.nonempty_homotopyEquiv_raiseCones`: `N` is homotopy equivalent to the complex
  `TopComb.Carriers.raiseCones A₀ A`, the union of `A₀` and cones over the complexes `A₀ ∩ A i` with
  pairwise different apices.
* `TopComb.Carriers.nonempty_homotopyEquiv_gluePoset`: the homotopy type of `N` depends only on the
  poset `TopComb.Carriers.GluePoset A₀ A`, which consists of the faces of `A₀` and the indices `i`,
  where a face `σ` lies below `i` if `σ` is a face of `A i`.

The proof compares face posets by the fiber lemma for arbitrary posets,
`TopComb.Carriers.exists_homotopyEquiv_orderComplexMap_of_contractible_Iic`. The case in which `A₀`
is contractible as well is in `TopComb.Carriers.WedgeDecomposition`.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Lemma 10.4.
-/

@[expose] public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike TopComb.Nerve
open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Carriers

variable {V I : Type*}

/-! ### The poset of a union -/

/-- The faces of `A₀` and the elements of an index set `I`. The order is given by
`face σ ≤ face τ ↔ σ ⊆ τ` and `face σ ≤ apex i ↔ σ ∈ A i`; different indices are not
comparable. -/
inductive GluePoset (A₀ : PreAbstractSimplicialComplex V) (A : I → PreAbstractSimplicialComplex V)
  /-- A face of `A₀`. -/
  | face (σ : Face A₀) : GluePoset A₀ A
  /-- An element of the index set, seen as the apex of a cone over `A₀ ∩ A i`. -/
  | apex (i : I) : GluePoset A₀ A

namespace GluePoset

variable {A₀ : PreAbstractSimplicialComplex V} {A : I → PreAbstractSimplicialComplex V}

/-- The order relation of `GluePoset`. -/
def Le : GluePoset A₀ A → GluePoset A₀ A → Prop
  | face σ, face τ => σ.1 ⊆ τ.1
  | face σ, apex i => σ.1 ∈ A i
  | apex i, apex j => i = j
  | apex _, face _ => False

instance : PartialOrder (GluePoset A₀ A) where
  le := Le
  le_refl x := by
    rcases x with σ | i
    · exact Finset.Subset.refl σ.1
    · exact Eq.refl i
  le_trans x y z hxy hyz := by
    rcases x with σ | i <;> rcases y with τ | j <;> rcases z with ρ | k
    · exact Finset.Subset.trans hxy hyz
    · exact ((A k).isRelLowerSet_faces hyz).2 hxy (A₀.isRelLowerSet_faces σ.2).1
    · exact hyz.elim
    · exact (hyz : j = k) ▸ hxy
    · exact hxy.elim
    · exact hxy.elim
    · exact hyz.elim
    · exact Eq.trans hxy hyz
  le_antisymm x y hxy hyx := by
    rcases x with σ | i <;> rcases y with τ | j
    · exact congrArg face (Subtype.ext (Finset.Subset.antisymm hxy hyx))
    · exact hyx.elim
    · exact hxy.elim
    · exact congrArg apex hxy

@[simp] theorem face_le_face {σ τ : Face A₀} :
    (face σ : GluePoset A₀ A) ≤ face τ ↔ σ.1 ⊆ τ.1 := Iff.rfl

@[simp] theorem face_le_apex {σ : Face A₀} {i : I} :
    (face σ : GluePoset A₀ A) ≤ apex i ↔ σ.1 ∈ A i := Iff.rfl

@[simp] theorem apex_le_apex {i j : I} : (apex i : GluePoset A₀ A) ≤ apex j ↔ i = j := Iff.rfl

@[simp] theorem not_apex_le_face {i : I} {σ : Face A₀} :
    ¬ (apex i : GluePoset A₀ A) ≤ face σ := fun h => h

/-- The poset depends only on the face poset of `A₀` and on the relation between its elements and
the indices. -/
def congr {V' : Type*} {A₀' : PreAbstractSimplicialComplex V'}
    {A' : I → PreAbstractSimplicialComplex V'} (e : Face A₀ ≃o Face A₀')
    (h : ∀ σ i, σ.1 ∈ A i ↔ (e σ).1 ∈ A' i) : GluePoset A₀ A ≃o GluePoset A₀' A' where
  toFun
    | face σ => face (e σ)
    | apex i => apex i
  invFun
    | face σ => face (e.symm σ)
    | apex i => apex i
  left_inv := by rintro (σ | i) <;> simp
  right_inv := by rintro (σ | i) <;> simp
  map_rel_iff' := by
    rintro (σ | i) (τ | j)
    · exact e.le_iff_le (x := σ) (y := τ)
    · exact (h σ j).symm
    · exact Iff.rfl
    · exact Iff.rfl

end GluePoset

open GluePoset

/-- **Unions with contractible pieces.** Let a complex `N` be the union of a subcomplex `A₀` and
contractible subcomplexes `A i` such that `A i ∩ A j ⊆ A₀` for `i ≠ j`. Then `N` is homotopy
equivalent to the order complex of the poset of the faces of `A₀` and the indices `i`, where a face
`σ` lies below `i` if `σ` is a face of `A i`. The index set may be infinite. -/
theorem nonempty_homotopyEquiv_gluePoset {N A₀ : PreAbstractSimplicialComplex V}
    {A : I → PreAbstractSimplicialComplex V} (hA₀ : A₀ ≤ N) (hA : ∀ i, A i ≤ N)
    (hcover : ∀ σ ∈ N, σ ∈ A₀ ∨ ∃ i, σ ∈ A i)
    (hinter : ∀ i j, i ≠ j → ∀ σ, σ ∈ A i → σ ∈ A j → σ ∈ A₀)
    (hcontr : ∀ i, ContractibleSpace (Poly (A i))) :
    Nonempty (Poly N ≃ₕ (orderComplex (GluePoset A₀ A)).Realization) := by
  classical
  have h₀ : ∀ σ : Face N, σ.1 ∉ A₀ → ∃ i, σ.1 ∈ A i := fun σ h => (hcover σ.1 σ.2).resolve_left h
  choose c hc using h₀
  have huniq : ∀ (σ : Face N) (h : σ.1 ∉ A₀) (i : I), σ.1 ∈ A i → c σ h = i := fun σ h i hi => by
    by_contra hne
    exact h (hinter _ _ hne _ (hc σ h) hi)
  let p₀ : Face N → GluePoset A₀ A := fun σ =>
    if h : σ.1 ∈ A₀ then face ⟨σ.1, h⟩ else apex (c σ h)
  have hp₁ : ∀ (σ : Face N) (h : σ.1 ∈ A₀), p₀ σ = face ⟨σ.1, h⟩ := fun σ h => dite_eq_left h
  have hp₂ : ∀ (σ : Face N) (h : σ.1 ∉ A₀), p₀ σ = apex (c σ h) :=
    fun σ h => dite_eq_right h
  have hpi : ∀ (σ : Face N) (i : I), p₀ σ ≤ apex i ↔ σ.1 ∈ A i := fun σ i => by
    by_cases h : σ.1 ∈ A₀
    · rw [hp₁ σ h, face_le_apex]
    · rw [hp₂ σ h, apex_le_apex]
      exact ⟨fun hi => hi ▸ hc σ h, huniq σ h i⟩
  have hpf : ∀ (σ : Face N) (τ : Face A₀), p₀ σ ≤ face τ ↔ σ.1 ⊆ τ.1 := fun σ τ => by
    by_cases h : σ.1 ∈ A₀
    · rw [hp₁ σ h, face_le_face]
    · rw [hp₂ σ h]
      exact ⟨fun h' => (not_apex_le_face h').elim, fun h' =>
        (h ((A₀.isRelLowerSet_faces τ.2).2 h' (N.isRelLowerSet_faces σ.2).1)).elim⟩
  let p : Face N →o GluePoset A₀ A := ⟨p₀, fun σ τ (hστ : σ.1 ⊆ τ.1) => by
    by_cases h : τ.1 ∈ A₀
    · rw [hp₁ τ h, hpf]
      exact hστ
    · rw [hp₂ τ h, hpi]
      exact ((A _).isRelLowerSet_faces (hc τ h)).2 hστ (N.isRelLowerSet_faces σ.2).1⟩
  obtain ⟨e, -⟩ := exists_homotopyEquiv_orderComplexMap_of_contractible_Iic p fun y => by
    rcases y with τ | i
    · exact contractibleSpace_realization_orderComplex_of_forall_le
        ⟨⟨τ.1, hA₀ τ.2⟩, (hpf _ τ).2 (Finset.Subset.refl _)⟩ fun σ => (hpf σ.1 τ).1 σ.2
    · have := hcontr i
      let e : {σ : Face N // p σ ≤ apex i} ≃o Face (A i) :=
        { toFun := fun σ => ⟨σ.1.1, (hpi σ.1 i).1 σ.2⟩
          invFun := fun σ => ⟨⟨σ.1, hA i σ.2⟩, (hpi _ i).2 σ.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact ((orderComplexHomeomorphOfOrderIso e).trans
        (orderComplexFaceHomeomorph _)).contractibleSpace
  exact ⟨(orderComplexFaceHomeomorph N).symm.toHomotopyEquiv.trans e⟩

/-! ### Cones -/

section Cones

variable [DecidableEq V] [DecidableEq I]

/-- The union of the complex `A₀` and cones over the complexes `A₀ ∩ A i` with pairwise different
apices `Sum.inr i`. If `A₀ ∩ A i` has no faces, then the cone is the point `Sum.inr i`. -/
def raiseCones (A₀ : PreAbstractSimplicialComplex V) (A : I → PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex (V ⊕ I) where
  faces := {s | s ∈ A₀.map (Function.Embedding.inl : V ↪ V ⊕ I) ∨
    ∃ i, s ∈ (A₀ ⊓ A i).join (simplex {i})}
  isRelLowerSet_faces := by
    rintro s (hs | ⟨i, hs⟩)
    · have := (A₀.map (Function.Embedding.inl : V ↪ V ⊕ I)).isRelLowerSet_faces hs
      exact ⟨this.1, fun t hts ht => Or.inl (this.2 hts ht)⟩
    · have := ((A₀ ⊓ A i).join (simplex {i})).isRelLowerSet_faces hs
      exact ⟨this.1, fun t hts ht => Or.inr ⟨i, this.2 hts ht⟩⟩

theorem mem_raiseCones {A₀ : PreAbstractSimplicialComplex V}
    {A : I → PreAbstractSimplicialComplex V} {s : Finset (V ⊕ I)} :
    s ∈ raiseCones A₀ A ↔ s ∈ A₀.map (Function.Embedding.inl : V ↪ V ⊕ I) ∨
      ∃ i, s ∈ (A₀ ⊓ A i).join (simplex {i}) := Iff.rfl

/-- The join of a complex with a point is a cone. -/
theorem isCone_join_simplex_singleton (B : PreAbstractSimplicialComplex V) (i : I) :
    IsCone (B.join (simplex {i})) (Sum.inr i) where
  apex_mem := PreAbstractSimplicialComplex.mem_join_iff.2 ⟨Finset.singleton_nonempty _,
    Or.inl (by ext; simp), Or.inr (mem_simplex.2 ⟨⟨i, by simp⟩, fun x hx => by simpa using hx⟩)⟩
  insert_mem σ hσ := by
    obtain ⟨-, hl, hr⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hσ
    refine PreAbstractSimplicialComplex.mem_join_iff.2 ⟨Finset.insert_nonempty _ _, ?_,
      Or.inr (mem_simplex.2 ⟨⟨i, by simp⟩, fun x hx => ?_⟩)⟩
    · have : (insert (Sum.inr i) σ).toLeft = σ.toLeft := by ext; simp
      rwa [this]
    · rcases Finset.mem_insert.1 (Finset.mem_toRight.1 hx) with h | h
      · exact Finset.mem_singleton.2 (Sum.inr_injective h)
      · rcases hr with hr | hr
        · rw [← Finset.mem_toRight, hr] at h
          exact (Finset.notMem_empty _ h).elim
        · exact (mem_simplex.1 hr).2 (Finset.mem_toRight.2 h)

omit [DecidableEq V] in
/-- The faces of the image of a complex under an embedding of the vertices. -/
noncomputable def faceMapOrderIso {W : Type*} [DecidableEq W]
    (A : PreAbstractSimplicialComplex V) (j : V ↪ W) :
    Face A ≃o Face (A.map j) where
  toEquiv := Equiv.ofBijective (fun σ => ⟨σ.1.image j, mem_map_iff.2 ⟨σ.1, σ.2, rfl⟩⟩)
    ⟨fun σ τ h => Subtype.ext (Finset.image_injective j.injective (congrArg Subtype.val h)),
      fun σ => by
        obtain ⟨τ, hτ, h⟩ := mem_map_iff.1 σ.2
        exact ⟨⟨τ, hτ⟩, Subtype.ext h⟩⟩
  map_rel_iff' := Finset.image_subset_image_iff j.injective

omit [DecidableEq V] in
@[simp] theorem coe_faceMapOrderIso {W : Type*} [DecidableEq W]
    (A : PreAbstractSimplicialComplex V) (j : V ↪ W) (σ : Face A) :
    (faceMapOrderIso A j σ).1 = σ.1.image j := rfl

/-- The complex with cones over the complexes `A₀ ∩ A i` is homotopy equivalent to the order complex
of the poset of the faces of `A₀` and the indices. -/
theorem nonempty_homotopyEquiv_raiseCones_gluePoset (A₀ : PreAbstractSimplicialComplex V)
    (A : I → PreAbstractSimplicialComplex V) :
    Nonempty (Poly (raiseCones A₀ A) ≃ₕ (orderComplex (GluePoset A₀ A)).Realization) := by
  classical
  have hleft : ∀ t : Finset V, (t.image (Sum.inl : V → V ⊕ I)).toLeft = t := fun t => by ext; simp
  have hright : ∀ t : Finset V, (t.image (Sum.inl : V → V ⊕ I)).toRight = ∅ := fun t => by
    ext; simp
  have hof : ∀ s : Finset (V ⊕ I), s.toRight = ∅ → s = s.toLeft.image Sum.inl := fun s h => by
    ext x
    rcases x with x | x
    · simp
    · simpa using fun hx => Finset.notMem_empty x (h ▸ Finset.mem_toRight.2 hx)
  obtain ⟨e⟩ := nonempty_homotopyEquiv_gluePoset (N := raiseCones A₀ A)
    (A₀ := A₀.map (Function.Embedding.inl : V ↪ V ⊕ I))
    (A := fun i => (A₀ ⊓ A i).join (simplex {i}))
    (fun s hs => Or.inl hs) (fun i s hs => Or.inr ⟨i, hs⟩) (fun s hs => hs)
    (fun i j hij s hi hj => by
      obtain ⟨hne, hi₁, hi₂⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hi
      obtain ⟨-, -, hj₂⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hj
      have hr : s.toRight = ∅ := by
        rcases hi₂ with h | h
        · exact h
        rcases hj₂ with h' | h'
        · exact h'
        obtain ⟨⟨x, hx⟩, h⟩ := mem_simplex.1 h
        exact (hij ((Finset.mem_singleton.1 (h hx)).symm.trans
          (Finset.mem_singleton.1 ((mem_simplex.1 h').2 hx)))).elim
      have hs := hof s hr
      refine mem_map_iff.2 ⟨s.toLeft, ?_, hs.symm⟩
      refine (hi₁.resolve_left fun h => ?_).1
      rw [hs, h, Finset.image_empty] at hne
      exact Finset.not_nonempty_empty hne) fun i =>
      contractibleSpace_poly_top_of_isCone (isCone_join_simplex_singleton _ i)
  have e' := GluePoset.congr (A := A) (A' := fun i => (A₀ ⊓ A i).join (simplex {i}))
    (faceMapOrderIso A₀ (Function.Embedding.inl : V ↪ V ⊕ I)) fun σ i => by
      have hne := (A₀.isRelLowerSet_faces σ.2).1
      rw [coe_faceMapOrderIso, PreAbstractSimplicialComplex.mem_join_iff]
      change _ ↔ (σ.1.image Sum.inl).Nonempty ∧ ((σ.1.image Sum.inl).toLeft = ∅ ∨
        (σ.1.image Sum.inl).toLeft ∈ A₀ ⊓ A i) ∧ ((σ.1.image Sum.inl).toRight = ∅ ∨ _)
      rw [hleft, hright]
      exact ⟨fun h => ⟨hne.image _, Or.inr ⟨σ.2, h⟩, Or.inl rfl⟩, fun h =>
        (h.2.1.resolve_left hne.ne_empty).2⟩
  exact ⟨e.trans (orderComplexHomeomorphOfOrderIso e').symm.toHomotopyEquiv⟩

/-- **Contractible pieces may be replaced by cones** (A. Björner, *Topological methods*, Handbook of
Combinatorics, 1995, Lemma 10.4 (i), for finitely many pieces). Let a simplicial complex `N` be the
union of a subcomplex `A₀` and contractible subcomplexes `A i` such that `A i ∩ A j ⊆ A₀` for
`i ≠ j`. Then `N` is homotopy equivalent to the union of `A₀` and cones over the complexes `A₀ ∩ A
i` with pairwise different apices. The index set and the complexes may be infinite. -/
theorem nonempty_homotopyEquiv_raiseCones {N A₀ : PreAbstractSimplicialComplex V}
    {A : I → PreAbstractSimplicialComplex V} (hA₀ : A₀ ≤ N) (hA : ∀ i, A i ≤ N)
    (hcover : ∀ σ ∈ N, σ ∈ A₀ ∨ ∃ i, σ ∈ A i)
    (hinter : ∀ i j, i ≠ j → ∀ σ, σ ∈ A i → σ ∈ A j → σ ∈ A₀)
    (hcontr : ∀ i, ContractibleSpace (Poly (A i))) :
    Nonempty (Poly N ≃ₕ Poly (raiseCones A₀ A)) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_gluePoset hA₀ hA hcover hinter hcontr
  obtain ⟨e'⟩ := nonempty_homotopyEquiv_raiseCones_gluePoset A₀ A
  exact ⟨e.trans e'.symm⟩

end Cones

end TopComb.Carriers
