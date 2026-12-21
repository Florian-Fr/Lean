module

public import TopComb.PLGen.Triangulate
public import TopComb.PLTop.PolyBasic
public import TopComb.Prescribable.Complex
public import TopComb.PLApprox.Generic
public import TauCeti.Analysis.Convex.SimplicialComplex.Interpolation

@[expose] public section

/-!
# Step B of Weber's theorem in the range `2n ≤ d`: subdivision and vertex genericity (B1–B3)

Three lemmas B1–B3 on subdivision and vertex genericity for Step B of the PL
Haefliger–Weber theorem (arXiv:2511.07636, Theorem 3.1).

* `IsSubdiv K L`: a finite geometric simplicial complex `L` with `|L| = |K|` in which every face
  of `K` is a union of closed simplices. `AffOn L f`: `f` is affine on every simplex of `L`.
* B1, `exists_subdiv_affOn`: a PL map on `|K|` is affine on the simplices of some subdivision.
* `VertexGeneric V Y`: the values `Y` at any `≤ d + 1` points of `V` are affinely independent
  (stated as: a vanishing affine relation among them is trivial).
* B3, `eq_of_vertexGeneric`: if `f` is affine on `L` and vertex generic,
  then `f` is injective on `conv α ∪ conv β` whenever `#(α ∪ β) ≤ d + 1`; and
  `eq_of_vertexGeneric_of_disjoint` (at most one double pair on two disjoint simplices with
  `#(α ∪ β) ≤ d + 2`).
* B2, `exists_vertexGeneric_approx`: vertex values can be moved by less than `ε` to vertex-generic
  ones; the interpolation moves by less than `ε` on `|L|`. `exists_generic_nondegAE`: for
  `2n ≤ d` this keeps nondegeneracy and the almost embedding property.
* `exists_plEmb_of_two_mul_add_one_le`: the conclusion of `FKTStmt` for `2n + 1 ≤ d`.

These pieces also serve Weber's route for Step B: general position of
vertex images and local injectivity (`eq_of_vertexGeneric` for simplices with a common vertex).
-/

noncomputable section

open Set Finset Geometry

namespace TopComb.HW

variable {N d : ℕ}

/-! ### Subdivisions on which a map is affine -/

/-- `f` is affine on every closed simplex of `L`. -/
def AffOn {E : Type*} [AddCommGroup E] [Module ℝ E] (L : SimplicialComplex ℝ E)
    (f : E → Fin d → ℝ) : Prop :=
  ∀ s ∈ L.faces, ∃ A : E →ᵃ[ℝ] (Fin d → ℝ), EqOn f A (convexHull ℝ (s : Set E))

/-- `L` subdivides `K`: `L` is finite, `|L| = |K|`, and every closed face of `K` is a union of
closed simplices of `L`. -/
structure IsSubdiv (K : Cx N) (L : SimplicialComplex ℝ (Fin (N + 1) → ℝ)) : Prop where
  finite : L.faces.Finite
  space_eq : L.space = K.space
  isSubOf : ∀ σ ∈ K.faces, PLGen.IsSubOf L (face σ)

/-- Every simplex of a subdivision of `K` lies in a closed face of `K`. -/
theorem IsSubdiv.exists_face {K : Cx N} {L : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL : IsSubdiv K L) {s : Finset (Fin (N + 1) → ℝ)} (hs : s ∈ L.faces) :
    ∃ σ ∈ K.faces, convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ⊆ face σ := by
  obtain ⟨x, hx⟩ : (intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin (N + 1) → ℝ)))).Nonempty :=
    Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _)
      ((Finset.coe_nonempty.2 (L.nonempty_of_mem_faces hs)).convexHull)
  have hxK : x ∈ K.space := by
    rw [← hL.space_eq]
    exact L.convexHull_subset_space hs (intrinsicInterior_subset hx)
  rw [Cx.space_eq_biUnion] at hxK
  obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 hxK
  exact ⟨σ, hσ, hL.isSubOf σ hσ s hs ⟨x, hx, hxσ⟩⟩

/-- **B1.** A PL map on `|K|` is affine on the simplices of some subdivision of `K`. -/
theorem exists_subdiv_affOn {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsPLOn K f) :
    ∃ L : SimplicialComplex ℝ (Fin (N + 1) → ℝ), IsSubdiv K L ∧ AffOn L f := by
  classical
  obtain ⟨T, hTi, hTK, hTa⟩ := hf
  let ι := {p : Finset (Fin (N + 1) → ℝ) × Finset (Fin (N + 1)) // p.1 ∈ T ∧ p.2 ∈ K.faces}
  have : Finite ι := by
    have : Finite {p : Finset (Fin (N + 1) → ℝ) // p ∈ T} := inferInstance
    exact Finite.of_injective (fun i : ι => ((⟨i.1.1, i.2.1⟩ : {p // p ∈ T}), i.1.2))
      fun i j h => by
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
        exact Subtype.ext (Prod.ext h.1 h.2)
  let C : ι → Set (Fin (N + 1) → ℝ) := fun i =>
    convexHull ℝ (i.1.1 : Set (Fin (N + 1) → ℝ)) ∩ face i.1.2
  let κ := {σ : Finset (Fin (N + 1)) // σ ∈ K.faces}
  have hCc : ∀ i, IsCompact (C i) := fun i =>
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) i.1.1.finite_toSet).inter_right
      (isConvexPolyhedron_face i.1.2).isClosed
  have hCp : ∀ i, TauCeti.IsConvexPolyhedron (C i) := fun i =>
    ((hTi _ i.2.1).isConvexPolyhedron_convexHull).inter (isConvexPolyhedron_face i.1.2)
  obtain ⟨L, hLf, hLs, hLC, hLD⟩ := PLGen.exists_triangulation_cells C hCc hCp
    (fun σ : κ => face σ.1) fun σ => isConvexPolyhedron_face σ.1
  have hU : (⋃ i, C i) = K.space := by
    apply Set.Subset.antisymm
    · rintro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
      exact face_subset_space i.2.2 hxi.2
    · intro x hx
      have hx' := hx
      rw [← hTK] at hx
      obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.1 hx
      rw [Cx.space_eq_biUnion] at hx'
      obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 hx'
      exact mem_iUnion.2 ⟨⟨(P, σ), hP, hσ⟩, hxP, hxσ⟩
  refine ⟨L, ⟨hLf, hLs.trans hU, fun σ hσ => hLD ⟨σ, hσ⟩⟩, fun s hs => ?_⟩
  obtain ⟨x, hx⟩ : (intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin (N + 1) → ℝ)))).Nonempty :=
    Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _)
      ((Finset.coe_nonempty.2 (L.nonempty_of_mem_faces hs)).convexHull)
  have hxL : x ∈ ⋃ i, C i := by
    rw [← hLs]
    exact L.convexHull_subset_space hs (intrinsicInterior_subset hx)
  obtain ⟨i, hxi⟩ := mem_iUnion.1 hxL
  have hsub : convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ⊆ C i := hLC i s hs ⟨x, hx, hxi⟩
  obtain ⟨A, hA⟩ := hTa _ i.2.1
  exact ⟨A, hA.mono fun y hy => (hsub hy).1⟩

/-- `f` is PL on `|K|` if it is affine on the simplices of a subdivision. -/
theorem IsSubdiv.isPLOn {K : Cx N} {L : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL : IsSubdiv K L) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : AffOn L f) : IsPLOn K f := by
  classical
  refine ⟨hL.finite.toFinset, fun P hP => L.indep (hL.finite.mem_toFinset.1 hP), ?_,
    fun P hP => hf P (hL.finite.mem_toFinset.1 hP)⟩
  rw [← hL.space_eq]
  ext x
  simp [SimplicialComplex.mem_space_iff]

/-- A simplex of a subdivision of `K` has at most `n + 1` vertices if the faces of `K` do. -/
theorem IsSubdiv.card_le {K : Cx N} {L : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL : IsSubdiv K L) {n : ℕ} (hK : ∀ τ ∈ K.faces, #τ ≤ n + 1) {s : Finset (Fin (N + 1) → ℝ)}
    (hs : s ∈ L.faces) : #s ≤ n + 1 := by
  classical
  obtain ⟨σ, hσ, hsσ⟩ := hL.exists_face hs
  have h1 : (s : Set (Fin (N + 1) → ℝ)) ⊆
      affineSpan ℝ ((σ.image fun v : Fin (N + 1) => (Pi.single v 1 : Fin (N + 1) → ℝ) :
        Finset (Fin (N + 1) → ℝ)) : Set (Fin (N + 1) → ℝ)) := by
    intro x hx
    have hx' := hsσ (subset_convexHull ℝ _ hx)
    rw [face_eq_convexHull, ← Finset.coe_image] at hx'
    exact convexHull_subset_affineSpan _ hx'
  exact ((L.indep hs).card_le_card_of_subset_affineSpan h1).trans
    (Finset.card_image_le.trans (hK σ hσ))

/-! ### Vertex genericity and R3 -/

/-- `Y` is *vertex generic* on `V`: every vanishing affine relation among the values of `Y` at
at most `d + 1` points of `V` is trivial (the values are affinely independent). -/
def VertexGeneric {E : Type*} (V : Set E) (Y : E → Fin d → ℝ) : Prop :=
  ∀ S : Finset E, (S : Set E) ⊆ V → #S ≤ d + 1 → ∀ w : E → ℝ, ∑ e ∈ S, w e = 0 →
    ∑ e ∈ S, w e • Y e = 0 → ∀ e ∈ S, w e = 0

section Coords

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Barycentric weights of a point of a simplex, extended by `0`. -/
theorem exists_weights {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ a : E → ℝ, (∀ e, 0 ≤ a e) ∧ (∀ e ∉ s, a e = 0) ∧ ∑ e ∈ s, a e = 1 ∧
      ∑ e ∈ s, a e • e = x := by
  classical
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
  refine ⟨fun e => if e ∈ s then w e else 0, fun e => ?_, fun e he => by simp [he], ?_, ?_⟩
  · by_cases he : e ∈ s
    · simp [he, hw0 e he]
    · simp [he]
  · rw [← hw1]; exact Finset.sum_congr rfl fun e he => by simp [he]
  · rw [← hwx]; exact Finset.sum_congr rfl fun e he => by simp [he]

/-- An affine map on a convex combination. -/
theorem affine_sum_weights (A : E →ᵃ[ℝ] (Fin d → ℝ)) {s : Finset E} {a : E → ℝ}
    (ha : ∑ e ∈ s, a e = 1) : A (∑ e ∈ s, a e • e) = ∑ e ∈ s, a e • A e := by
  classical
  have h1 := Finset.affineCombination_eq_linear_combination s (id : E → E) a ha
  have h2 := Finset.affineCombination_eq_linear_combination s (A ∘ (id : E → E)) a ha
  simp only [id_eq, Function.comp_apply] at h1 h2
  rw [← h1, ← h2, Finset.map_affineCombination _ _ _ ha]

/-- A point of a simplex on which `f` is affine: `f x = ∑ aₑ f(e)`. -/
theorem eq_sum_of_affOn {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ} (hf : AffOn L f)
    {s : Finset E} (hs : s ∈ L.faces) {a : E → ℝ} (ha0 : ∀ e, 0 ≤ a e) (ha1 : ∑ e ∈ s, a e = 1) :
    f (∑ e ∈ s, a e • e) = ∑ e ∈ s, a e • f e := by
  obtain ⟨A, hA⟩ := hf s hs
  have hmem : ∑ e ∈ s, a e • e ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _).sum_mem (fun e _ => ha0 e) ha1 fun e he => subset_convexHull ℝ _ he
  rw [hA hmem, affine_sum_weights A ha1]
  exact Finset.sum_congr rfl fun e he => by rw [hA (subset_convexHull ℝ _ he)]

/-- A vertex of a simplex of `L` is a vertex of `L`. -/
theorem mem_vertices_of_mem {L : SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ L.faces)
    {e : E} (he : e ∈ s) : e ∈ L.vertices :=
  L.down_closed hs (Finset.singleton_subset_iff.2 he) (Finset.singleton_nonempty e)

omit [AddCommGroup E] [Module ℝ E] in
/-- A sum over `s` of a function vanishing off `s` is a sum over any `S ⊇ s`. -/
theorem sum_eq_of_subset {M : Type*} [AddCommMonoid M] {s S : Finset E} (h : s ⊆ S)
    {g : E → M} (hg : ∀ e ∉ s, g e = 0) : ∑ e ∈ s, g e = ∑ e ∈ S, g e :=
  Finset.sum_subset h fun e _ he => hg e he

/-- **R3 (a).** If `f` is affine on the simplices of `L` and vertex generic, then `f` is
injective on `conv α ∪ conv β` for simplices with `#(α ∪ β) ≤ d + 1`. -/
theorem eq_of_vertexGeneric [DecidableEq E] {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ}
    (hf : AffOn L f) (hg : VertexGeneric L.vertices f) {α β : Finset E} (hα : α ∈ L.faces)
    (hβ : β ∈ L.faces) (hc : #(α ∪ β) ≤ d + 1) {x y : E} (hx : x ∈ convexHull ℝ (α : Set E))
    (hy : y ∈ convexHull ℝ (β : Set E)) (h : f x = f y) : x = y := by
  classical
  obtain ⟨a, ha0, haα, ha1, rfl⟩ := exists_weights hx
  obtain ⟨b, hb0, hbβ, hb1, rfl⟩ := exists_weights hy
  set S := α ∪ β
  have hαS : α ⊆ S := Finset.subset_union_left
  have hβS : β ⊆ S := Finset.subset_union_right
  have hSV : (S : Set E) ⊆ L.vertices := by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    exacts [mem_vertices_of_mem hα he, mem_vertices_of_mem hβ he]
  rw [eq_sum_of_affOn hf hα ha0 ha1, eq_sum_of_affOn hf hβ hb0 hb1] at h
  have hz := hg S hSV hc (fun e => a e - b e) (by
      rw [Finset.sum_sub_distrib, ← sum_eq_of_subset hαS haα, ← sum_eq_of_subset hβS hbβ, ha1,
        hb1, sub_self])
    (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← sum_eq_of_subset hαS (fun e he => by simp [haα e he]),
        ← sum_eq_of_subset hβS (fun e he => by simp [hbβ e he]), h, sub_self])
  rw [sum_eq_of_subset hαS (fun e he => by simp [haα e he]),
    sum_eq_of_subset hβS (fun e he => by simp [hbβ e he])]
  exact Finset.sum_congr rfl fun e he => by rw [sub_eq_zero.1 (hz e he)]

/-- **R3 (b).** For disjoint simplices with `#(α ∪ β) ≤ d + 2`, the coincidences of a vertex
generic `f` affine on `L` between `conv α` and `conv β` form at most one pair. -/
theorem eq_of_vertexGeneric_of_disjoint [DecidableEq E] {L : SimplicialComplex ℝ E}
    {f : E → Fin d → ℝ} (hf : AffOn L f) (hg : VertexGeneric L.vertices f) {α β : Finset E}
    (hα : α ∈ L.faces) (hβ : β ∈ L.faces) (hαβ : Disjoint α β) (hc : #(α ∪ β) ≤ d + 2)
    {x x' y y' : E}
    (hx : x ∈ convexHull ℝ (α : Set E)) (hx' : x' ∈ convexHull ℝ (α : Set E))
    (hy : y ∈ convexHull ℝ (β : Set E)) (hy' : y' ∈ convexHull ℝ (β : Set E))
    (h : f x = f y) (h' : f x' = f y') : x = x' ∧ y = y' := by
  classical
  obtain ⟨a, ha0, haα, ha1, rfl⟩ := exists_weights hx
  obtain ⟨a', ha0', haα', ha1', rfl⟩ := exists_weights hx'
  obtain ⟨b, hb0, hbβ, hb1, rfl⟩ := exists_weights hy
  obtain ⟨b', hb0', hbβ', hb1', rfl⟩ := exists_weights hy'
  set S := α ∪ β
  have hαS : α ⊆ S := Finset.subset_union_left
  have hβS : β ⊆ S := Finset.subset_union_right
  have hSV : (S : Set E) ⊆ L.vertices := by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    exacts [mem_vertices_of_mem hα he, mem_vertices_of_mem hβ he]
  rw [eq_sum_of_affOn hf hα ha0 ha1, eq_sum_of_affOn hf hβ hb0 hb1] at h
  rw [eq_sum_of_affOn hf hα ha0' ha1', eq_sum_of_affOn hf hβ hb0' hb1'] at h'
  -- the two relations `c₁ = a - b` and `c₂ = (a - a') - (b - b')`
  let c₁ : E → ℝ := fun e => a e - b e
  let c₂ : E → ℝ := fun e => (a e - a' e) - (b e - b' e)
  have hsum : ∀ g : E → ℝ, (∀ e ∉ α, g e = 0) → ∑ e ∈ α, g e = ∑ e ∈ S, g e :=
    fun g hg => sum_eq_of_subset hαS hg
  have hsumβ : ∀ g : E → ℝ, (∀ e ∉ β, g e = 0) → ∑ e ∈ β, g e = ∑ e ∈ S, g e :=
    fun g hg => sum_eq_of_subset hβS hg
  have hsumv : ∀ g : E → Fin d → ℝ, (∀ e ∉ α, g e = 0) → ∑ e ∈ α, g e = ∑ e ∈ S, g e :=
    fun g hg => sum_eq_of_subset hαS hg
  have hsumvβ : ∀ g : E → Fin d → ℝ, (∀ e ∉ β, g e = 0) → ∑ e ∈ β, g e = ∑ e ∈ S, g e :=
    fun g hg => sum_eq_of_subset hβS hg
  have hA : ∑ e ∈ S, a e = 1 := (hsum a haα).symm.trans ha1
  have hA' : ∑ e ∈ S, a' e = 1 := (hsum a' haα').symm.trans ha1'
  have hB : ∑ e ∈ S, b e = 1 := (hsumβ b hbβ).symm.trans hb1
  have hB' : ∑ e ∈ S, b' e = 1 := (hsumβ b' hbβ').symm.trans hb1'
  have hAv : ∑ e ∈ S, a e • f e = ∑ e ∈ α, a e • f e :=
    (hsumv _ fun e he => by simp [haα e he]).symm
  have hAv' : ∑ e ∈ S, a' e • f e = ∑ e ∈ α, a' e • f e :=
    (hsumv _ fun e he => by simp [haα' e he]).symm
  have hBv : ∑ e ∈ S, b e • f e = ∑ e ∈ β, b e • f e :=
    (hsumvβ _ fun e he => by simp [hbβ e he]).symm
  have hBv' : ∑ e ∈ S, b' e • f e = ∑ e ∈ β, b' e • f e :=
    (hsumvβ _ fun e he => by simp [hbβ' e he]).symm
  have hc₁s : ∑ e ∈ S, c₁ e = 0 := by
    simp only [c₁, Finset.sum_sub_distrib, hA, hB, sub_self]
  have hc₁v : ∑ e ∈ S, c₁ e • f e = 0 := by
    simp only [c₁, sub_smul, Finset.sum_sub_distrib, hAv, hBv, h, sub_self]
  have hc₂s : ∑ e ∈ S, c₂ e = 0 := by
    simp only [c₂, Finset.sum_sub_distrib, hA, hB, hA', hB', sub_self]
  have hc₂v : ∑ e ∈ S, c₂ e • f e = 0 := by
    simp only [c₂, sub_smul, Finset.sum_sub_distrib, hAv, hBv, hAv', hBv', h, h', sub_self]
  -- `c₁ ≠ 0` at some `e₀ ∈ S`
  obtain ⟨e₀, he₀S, he₀⟩ : ∃ e₀ ∈ S, c₁ e₀ ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    have : ∑ e ∈ α, a e = 0 := Finset.sum_eq_zero fun e he => by
      have h1 := hne e (hαS he)
      have h2 : b e = 0 := hbβ e (Finset.disjoint_left.1 hαβ he)
      simp only [c₁, h2, sub_zero] at h1
      exact h1
    rw [ha1] at this
    exact one_ne_zero this
  set l := c₂ e₀ / c₁ e₀
  let c₃ : E → ℝ := fun e => c₂ e - l * c₁ e
  have hc₃e₀ : c₃ e₀ = 0 := by simp only [c₃, l]; field_simp; ring
  have hcard : #(S.erase e₀) ≤ d + 1 := by
    rw [Finset.card_erase_of_mem he₀S]; omega
  have hz := hg (S.erase e₀) (fun e he => hSV (Finset.mem_of_mem_erase he)) hcard c₃
    (by
      rw [Finset.sum_erase _ hc₃e₀]
      simp only [c₃, Finset.sum_sub_distrib, ← Finset.mul_sum, hc₁s, hc₂s, mul_zero, sub_zero])
    (by
      rw [Finset.sum_erase _ (by rw [hc₃e₀, zero_smul])]
      simp only [c₃, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hc₁v, hc₂v,
        smul_zero, sub_zero])
  have hz' : ∀ e ∈ S, c₂ e = l * c₁ e := fun e he => by
    by_cases h0 : e = e₀
    · subst h0; simp only [l]; field_simp
    · exact sub_eq_zero.1 (hz e (Finset.mem_erase.2 ⟨h0, he⟩))
  -- on `α`: `a - a' = l * a`, so `l = 0`
  have hαeq : ∀ e ∈ α, a e - a' e = l * a e := fun e he => by
    have hb : b e = 0 := hbβ e (Finset.disjoint_left.1 hαβ he)
    have hb' : b' e = 0 := hbβ' e (Finset.disjoint_left.1 hαβ he)
    have := hz' e (hαS he)
    simp only [c₂, c₁, hb, hb', sub_zero] at this
    exact this
  have hl : l = 0 := by
    have := Finset.sum_congr rfl hαeq
    rw [Finset.sum_sub_distrib, ha1, ha1', ← Finset.mul_sum, ha1, sub_self, mul_one] at this
    exact this.symm
  have hβeq : ∀ e ∈ β, b e - b' e = l * b e := fun e he => by
    have ha : a e = 0 := haα e (Finset.disjoint_right.1 hαβ he)
    have ha' : a' e = 0 := haα' e (Finset.disjoint_right.1 hαβ he)
    have := hz' e (hβS he)
    simp only [c₂, c₁, ha, ha', sub_zero, zero_sub] at this
    linarith
  constructor
  · exact Finset.sum_congr rfl fun e he => by
      rw [sub_eq_zero.1 ((hαeq e he).trans (by rw [hl, zero_mul]))]
  · exact Finset.sum_congr rfl fun e he => by
      rw [sub_eq_zero.1 ((hβeq e he).trans (by rw [hl, zero_mul]))]

end Coords

/-! ### B2: vertex-generic values are dense -/

section Generic

open Matrix

variable {E : Type*} [DecidableEq E]

/-- Values on a finite set `V`, extended by `0`. -/
def extV (V : Finset E) (Y : V → Fin d → ℝ) (e : E) : Fin d → ℝ :=
  if h : e ∈ V then Y ⟨e, h⟩ else 0

/-- The matrix of the lifted values `(Y e, 1) ∈ ℝ^{d+1}`, `e ∈ S`. -/
def liftMat (V S : Finset E) (Y : V → Fin d → ℝ) : Matrix (Fin (d + 1)) S ℝ :=
  Matrix.of fun k e => if h : (k : ℕ) < d then extV V Y e ⟨k, h⟩ else 1

/-- A vanishing affine relation gives a kernel vector of `liftMat`. -/
theorem liftMat_mulVec_eq_zero (V S : Finset E) (Y : V → Fin d → ℝ) {w : E → ℝ}
    (hw0 : ∑ e ∈ S, w e = 0) (hw : ∑ e ∈ S, w e • extV V Y e = 0) :
    liftMat V S Y *ᵥ (fun e : S => w e) = 0 := by
  funext k
  simp only [Matrix.mulVec, dotProduct, liftMat, Matrix.of_apply, Pi.zero_apply]
  by_cases hk : (k : ℕ) < d
  · simp only [hk, ↓reduceDIte]
    have := congrFun hw ⟨k, hk⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [← this, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  · simp only [hk, ↓reduceDIte, one_mul]
    rw [← hw0, ← Finset.sum_coe_sort S]

/-- If `det (B * liftMat) ≠ 0`, the relations on `S` are trivial. -/
theorem eq_zero_of_det_ne_zero (V S : Finset E) (Y : V → Fin d → ℝ)
    (B : Matrix S (Fin (d + 1)) ℝ) (hB : (B * liftMat V S Y).det ≠ 0) {w : E → ℝ}
    (hw0 : ∑ e ∈ S, w e = 0) (hw : ∑ e ∈ S, w e • extV V Y e = 0) : ∀ e ∈ S, w e = 0 := by
  have h := liftMat_mulVec_eq_zero V S Y hw0 hw
  have h2 : (B * liftMat V S Y) *ᵥ (fun e : S => w e) = 0 := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  by_contra hne
  simp only [not_forall] at hne
  obtain ⟨e, he, hwe⟩ := hne
  apply hB
  exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, fun h0 => hwe (congrFun h0 ⟨e, he⟩), h2⟩

/-- A witness: values at distinct vertices of the standard simplex. -/
theorem exists_witness (V S : Finset E) (hSV : S ⊆ V) (hS : #S ≤ d + 1) :
    ∃ Y : V → Fin d → ℝ, ((liftMat V S Y).transpose * liftMat V S Y).det ≠ 0 := by
  classical
  obtain ⟨s⟩ : Nonempty (S ↪ Fin (d + 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hS)
  let Y : V → Fin d → ℝ := fun v l =>
    if h : v.1 ∈ S then (if (l : ℕ) = s ⟨v.1, h⟩ then 1 else 0) else 0
  have hY : ∀ (e : S) (l : Fin d), extV V Y e l = if (l : ℕ) = s e then 1 else 0 := by
    intro e l
    simp only [extV, hSV e.2, ↓reduceDIte]
    simp [Y]
  refine ⟨Y, fun h0 => ?_⟩
  obtain ⟨c, hc, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hM : liftMat V S Y *ᵥ c = 0 := by
    have : c ⬝ᵥ (((liftMat V S Y).transpose * liftMat V S Y) *ᵥ c) = 0 := by
      rw [hMc, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at this
    exact dotProduct_self_eq_zero.1 this
  have hrow : ∀ k : Fin (d + 1), ∑ e : S, liftMat V S Y k e * c e = 0 := fun k =>
    congrFun hM k
  have h1 : ∀ e : S, ((s e : ℕ) < d) → c e = 0 := by
    intro e he
    have := hrow (s e)
    simp only [liftMat, Matrix.of_apply, he, ↓reduceDIte, hY] at this
    rw [Finset.sum_eq_single e] at this
    · simpa using this
    · intro e' _ hne
      have : (s e' : ℕ) ≠ (s e : ℕ) := fun h => hne (s.injective (Fin.ext h))
      simp only [mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false]
      exact Or.inl fun h => this h.symm
    · simp
  apply hc
  funext e
  by_cases he : (s e : ℕ) < d
  · exact h1 e he
  · have := hrow (Fin.last d)
    simp only [liftMat, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
      one_mul] at this
    rw [Finset.sum_eq_single e] at this
    · exact this
    · intro e' _ hne
      apply h1
      have : (s e' : ℕ) ≠ (s e : ℕ) := fun h => hne (s.injective (Fin.ext h))
      have := (s e').isLt
      have := (s e).isLt
      omega
    · simp

/-- **Generic values are dense.** For a finite set `V`, the values `Y` such that every at most
`d + 1` of the lifted values are linearly independent form a dense set. -/
theorem dense_generic (V : Finset E) :
    Dense {Y : V → Fin d → ℝ | ∀ S ⊆ V, #S ≤ d + 1 → ∀ w : E → ℝ, ∑ e ∈ S, w e = 0 →
      ∑ e ∈ S, w e • extV V Y e = 0 → ∀ e ∈ S, w e = 0} := by
  classical
  let 𝒮 : Finset (Finset E) := V.powerset.filter fun S => #S ≤ d + 1
  have hcont : ∀ S : Finset E, Continuous (liftMat V S (d := d)) := by
    intro S
    refine continuous_pi fun k => continuous_pi fun e => ?_
    simp only [liftMat, Matrix.of_apply]
    by_cases hk : (k : ℕ) < d
    · simp only [hk, ↓reduceDIte, extV]
      by_cases he : (e : E) ∈ V
      · simp only [he, ↓reduceDIte]
        exact (continuous_apply _).comp (continuous_apply _)
      · simp only [he, ↓reduceDIte]
        exact continuous_const
    · simp only [hk, ↓reduceDIte]
      exact continuous_const
  have hdense : ∀ S ∈ 𝒮, ∃ U : Set (V → Fin d → ℝ), IsOpen U ∧ Dense U ∧
      ∀ Y ∈ U, ∀ w : E → ℝ, ∑ e ∈ S, w e = 0 → ∑ e ∈ S, w e • extV V Y e = 0 →
        ∀ e ∈ S, w e = 0 := by
    intro S hS
    obtain ⟨hSV, hSc⟩ := Finset.mem_filter.1 hS
    obtain ⟨Y₁, hY₁⟩ := exists_witness V S (Finset.mem_powerset.1 hSV) hSc
    let B := (liftMat V S Y₁).transpose
    refine ⟨{Y | (B * liftMat V S Y).det ≠ 0}, ?_, ?_, fun Y hY w hw0 hw =>
      eq_zero_of_det_ne_zero V S Y B hY hw0 hw⟩
    · exact isOpen_ne_fun ((continuous_const.matrix_mul (hcont S)).matrix_det) continuous_const
    · refine PLApprox.dense_det_ne_zero (fun Y => B * liftMat V S Y) (fun Y₀ Y₂ τ i j => ?_) hY₁
      simp only [Matrix.mul_apply, liftMat, Matrix.of_apply, extV]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp; ring
  choose! U hUo hUd hU using hdense
  refine (PLApprox.dense_biInter_finset 𝒮 hUo hUd).mono fun Y hY S hSV hSc => ?_
  exact hU S (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSV, hSc⟩) Y (mem_iInter₂.1 hY S
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSV, hSc⟩))

end Generic


/-! ### B2: the perturbation -/

section Approx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The vertices of a finite complex form a finite set. -/
theorem finite_vertices {L : SimplicialComplex ℝ E} (hL : L.faces.Finite) : L.vertices.Finite := by
  rw [SimplicialComplex.vertices_eq]
  exact hL.biUnion fun k _ => k.finite_toSet

/-- A map affine on the simplices of a finite complex is continuous on its space. -/
theorem AffOn.continuousOn {L : SimplicialComplex ℝ E} (hL : L.faces.Finite)
    {f : E → Fin d → ℝ} (hf : AffOn L f) : ContinuousOn f L.space := by
  have : Finite L.faces := hL.to_subtype
  obtain ⟨g, hgc, hgv, hgA⟩ := L.exists_continuousOn_simplexwise_affine
    (locallyFinite_of_finite _) f
  have hfg := SimplicialComplex.eqOn_of_simplexwise_affine hf
    (fun s hs => by obtain ⟨A, -, hA⟩ := hgA s hs; exact ⟨A.toAffineMap, hA⟩) hgv.symm
  exact hgc.congr fun x hx => hfg hx

/-- **B2.** The vertex values of a map affine on the simplices of a finite complex can be moved by
less than `ε` to vertex-generic values; the interpolation moves by less than `ε`. -/
theorem exists_vertexGeneric_approx {L : SimplicialComplex ℝ E} (hL : L.faces.Finite)
    {f : E → Fin d → ℝ} (hf : AffOn L f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → Fin d → ℝ, AffOn L g ∧ ContinuousOn g L.space ∧ VertexGeneric L.vertices g ∧
      ∀ x ∈ L.space, dist (g x) (f x) < ε := by
  classical
  have hV := finite_vertices hL
  set V := hV.toFinset
  let Y₀ : V → Fin d → ℝ := fun v => f v
  obtain ⟨Y, hYg, hYd⟩ := (dense_generic (d := d) V).exists_mem_open Metric.isOpen_ball
    ⟨Y₀, Metric.mem_ball_self hε⟩
  have : Finite L.faces := hL.to_subtype
  obtain ⟨g, hgc, hgv, hgA⟩ := L.exists_continuousOn_simplexwise_affine
    (locallyFinite_of_finite _) (extV V Y)
  have hAff : AffOn L g := fun s hs => by
    obtain ⟨A, -, hA⟩ := hgA s hs
    exact ⟨A.toAffineMap, hA⟩
  refine ⟨g, hAff, hgc, fun S hS hc w hw0 hw => ?_, fun x hx => ?_⟩
  · have hSV : S ⊆ V := fun e he => hV.mem_toFinset.2 (hS he)
    refine hYg S hSV hc w hw0 ?_
    rw [← hw]
    exact Finset.sum_congr rfl fun e he => by rw [hgv (hS he)]
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨a, ha0, -, ha1, rfl⟩ := exists_weights hxs
    rw [eq_sum_of_affOn hAff hs ha0 ha1, eq_sum_of_affOn hf hs ha0 ha1, dist_eq_norm,
      ← Finset.sum_sub_distrib]
    have hδ : dist Y Y₀ < ε := hYd
    calc ‖∑ e ∈ s, (a e • g e - a e • f e)‖ ≤ ∑ e ∈ s, a e * dist Y Y₀ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
          have heV : e ∈ V := hV.mem_toFinset.2 (mem_vertices_of_mem hs he)
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (ha0 e)]
          refine mul_le_mul_of_nonneg_left ?_ (ha0 e)
          have hge : g e = Y ⟨e, heV⟩ := by
            rw [hgv (mem_vertices_of_mem hs he)]; simp [extV, heV]
          rw [hge, dist_eq_norm]
          exact norm_le_pi_norm (Y - Y₀) ⟨e, heV⟩
      _ = dist Y Y₀ := by rw [← Finset.sum_mul, ha1, one_mul]
      _ < ε := hδ

end Approx

/-! ### Consequences for complexes `K` of dimension `≤ n` -/

/-- **The range `2n + 1 ≤ d`.** A vertex-generic map affine on a subdivision of an
`n`-dimensional complex is injective. -/
theorem injOn_of_two_mul_add_one_le {K : Cx N} {n : ℕ} (hK : ∀ τ ∈ K.faces, #τ ≤ n + 1)
    (hd : 2 * n + 1 ≤ d) {L : SimplicialComplex ℝ (Fin (N + 1) → ℝ)} (hL : IsSubdiv K L)
    {g : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hg : AffOn L g) (hgen : VertexGeneric L.vertices g) :
    InjOn g K.space := by
  classical
  intro x hx y hy hxy
  rw [← hL.space_eq] at hx hy
  obtain ⟨α, hα, hxα⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨β, hβ, hyβ⟩ := SimplicialComplex.mem_space_iff.1 hy
  have hc : #(α ∪ β) ≤ d + 1 :=
    (Finset.card_union_le _ _).trans (by
      have := hL.card_le hK hα; have := hL.card_le hK hβ; omega)
  exact eq_of_vertexGeneric hg hgen hα hβ hc hxα hyβ hxy

/-- The carrier simplex of a point of a face `σ` of `K` lies in `σ`. -/
theorem IsSubdiv.exists_carrier {K : Cx N} {L : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL : IsSubdiv K L) {σ : Finset (Fin (N + 1))} (hσ : σ ∈ K.faces) {x : Fin (N + 1) → ℝ}
    (hx : x ∈ face σ) : ∃ α ∈ L.faces, x ∈ convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ∧
      convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ⊆ face σ := by
  have hxL : x ∈ L.space := hL.space_eq ▸ face_subset_space hσ hx
  obtain ⟨α, ⟨hα, hxα⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hxL
  exact ⟨α, hα, intrinsicInterior_subset hxα, hL.isSubOf σ hσ α hα ⟨x, hxα, hx⟩⟩

/-- A uniform margin for finitely many pairs of disjoint compact sets. -/
theorem exists_margin {ι : Type*} [Finite ι] (A B : ι → Set (Fin d → ℝ))
    (hA : ∀ i, IsCompact (A i)) (hB : ∀ i, IsCompact (B i)) :
    ∃ δ > 0, ∀ i, Disjoint (A i) (B i) →
      Disjoint (Metric.thickening δ (A i)) (Metric.thickening δ (B i)) := by
  classical
  have h : ∀ i, ∃ δ > 0, Disjoint (A i) (B i) →
      Disjoint (Metric.thickening δ (A i)) (Metric.thickening δ (B i)) := fun i => by
    by_cases hi : Disjoint (A i) (B i)
    · obtain ⟨δ, hδ, h⟩ := hi.exists_thickenings (hA i) (hB i).isClosed
      exact ⟨δ, hδ, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hi⟩
  choose δ hδ hδi using h
  have : Fintype ι := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ,
    (Finset.lt_inf'_iff _).2 fun i _ => hδ i, fun i hi => ?_⟩
  have hle : Finset.univ.inf' Finset.univ_nonempty δ ≤ δ i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  exact (hδi i hi).mono (Metric.thickening_mono hle _) (Metric.thickening_mono hle _)


theorem isCompact_face (σ : Finset (Fin (N + 1))) : IsCompact (face σ) := by
  rw [face_eq_convexHull]
  exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) ((σ.finite_toSet).image _)

/-- **B2 for `K`.** For `2n ≤ d`, a nondegenerate almost embedding PL on an `n`-dimensional
complex `K` can be replaced by one that is affine and vertex generic on a subdivision of `K`. -/
theorem exists_generic_nondegAE {K : Cx N} {n : ℕ} (hK : ∀ τ ∈ K.faces, #τ ≤ n + 1)
    (hd : 2 * n ≤ d) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsPLOn K f)
    (hnd : ∀ σ ∈ K.faces, InjOn f (face σ))
    (hae : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, Disjoint σ τ → Disjoint (f '' face σ) (f '' face τ)) :
    ∃ (L : SimplicialComplex ℝ (Fin (N + 1) → ℝ)) (g : (Fin (N + 1) → ℝ) → Fin d → ℝ),
      IsSubdiv K L ∧ AffOn L g ∧ VertexGeneric L.vertices g ∧ IsPLOn K g ∧
      (∀ σ ∈ K.faces, InjOn g (face σ)) ∧
      ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, Disjoint σ τ → Disjoint (g '' face σ) (g '' face τ) := by
  classical
  obtain ⟨L, hL, hfL⟩ := exists_subdiv_affOn hf
  have hfc : ContinuousOn f K.space := hL.space_eq ▸ hfL.continuousOn hL.finite
  have : Finite L.faces := hL.finite.to_subtype
  have : Finite K.faces := Set.toFinite _
  let ι := (K.faces × K.faces) ⊕ (L.faces × L.faces)
  let A : ι → Set (Fin d → ℝ) := Sum.elim (fun p => f '' face p.1.1)
    (fun p => f '' convexHull ℝ (p.1.1 : Set (Fin (N + 1) → ℝ)))
  let B : ι → Set (Fin d → ℝ) := Sum.elim (fun p => f '' face p.2.1)
    (fun p => f '' convexHull ℝ (p.2.1 : Set (Fin (N + 1) → ℝ)))
  have hcK : ∀ σ ∈ K.faces, IsCompact (f '' face σ) := fun σ hσ =>
    (isCompact_face σ).image_of_continuousOn (hfc.mono (face_subset_space hσ))
  have hcL : ∀ α ∈ L.faces, IsCompact (f '' convexHull ℝ (α : Set (Fin (N + 1) → ℝ))) :=
    fun α hα => (Set.Finite.isCompact_convexHull (𝕜 := ℝ) α.finite_toSet).image_of_continuousOn
      (hfc.mono (hL.space_eq ▸ L.convexHull_subset_space hα))
  obtain ⟨δ, hδ, hδi⟩ := exists_margin A B
    (by rintro (p | p); exacts [hcK _ p.1.2, hcL _ p.1.2])
    (by rintro (p | p); exacts [hcK _ p.2.2, hcL _ p.2.2])
  obtain ⟨g, hg, -, hgen, hgf⟩ := exists_vertexGeneric_approx hL.finite hfL hδ
  have hmem : ∀ (C : Set (Fin (N + 1) → ℝ)), C ⊆ K.space → ∀ x ∈ C,
      g x ∈ Metric.thickening δ (f '' C) := fun C hC x hx =>
    Metric.mem_thickening_iff.2 ⟨f x, ⟨x, hx, rfl⟩, hgf x (hL.space_eq ▸ hC hx)⟩
  have hdisj : ∀ C D : Set (Fin (N + 1) → ℝ), C ⊆ K.space → D ⊆ K.space →
      Disjoint (Metric.thickening δ (f '' C)) (Metric.thickening δ (f '' D)) →
      Disjoint (g '' C) (g '' D) := by
    intro C D hC hD h
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact Set.disjoint_left.1 h (hmem C hC x hx) (hxy ▸ hmem D hD y hy)
  refine ⟨L, g, hL, hg, hgen, hL.isPLOn hg, fun σ hσ x hx y hy hxy => ?_,
    fun σ hσ τ hτ hστ => ?_⟩
  · obtain ⟨α, hα, hxα, hασ⟩ := hL.exists_carrier hσ hx
    obtain ⟨β, hβ, hyβ, hβσ⟩ := hL.exists_carrier hσ hy
    by_cases hαβ : (α ∩ β).Nonempty
    · have hc : #(α ∪ β) ≤ d + 1 := by
        have h1 := Finset.card_union_add_card_inter α β
        have h2 := hαβ.card_pos
        have := hL.card_le hK hα; have := hL.card_le hK hβ; omega
      exact eq_of_vertexGeneric hg hgen hα hβ hc hxα hyβ hxy
    · exfalso
      have hdαβ : Disjoint (f '' convexHull ℝ (α : Set (Fin (N + 1) → ℝ)))
          (f '' convexHull ℝ (β : Set (Fin (N + 1) → ℝ))) := by
        rw [Set.disjoint_left]
        rintro _ ⟨x', hx', rfl⟩ ⟨y', hy', hxy'⟩
        have := hnd σ hσ (hβσ hy') (hασ hx') hxy'
        subst this
        have hin := L.convexHull_inter_convexHull hα hβ
        have : y' ∈ convexHull ℝ ((α ∩ β : Finset _) : Set (Fin (N + 1) → ℝ)) := by
          rw [Finset.coe_inter, ← hin]; exact ⟨hx', hy'⟩
        rw [Finset.not_nonempty_iff_eq_empty.1 hαβ, Finset.coe_empty, convexHull_empty] at this
        exact this
      have h := hδi (Sum.inr (⟨α, hα⟩, ⟨β, hβ⟩)) hdαβ
      have hαK := hL.space_eq ▸ L.convexHull_subset_space hα
      have hβK := hL.space_eq ▸ L.convexHull_subset_space hβ
      exact Set.disjoint_left.1 (hdisj _ _ hαK hβK h) ⟨x, hxα, rfl⟩ ⟨y, hyβ, hxy.symm⟩
  · exact hdisj _ _ (face_subset_space hσ) (face_subset_space hτ)
      (hδi (Sum.inl (⟨σ, hσ⟩, ⟨τ, hτ⟩)) (hae σ hσ τ hτ hστ))


/-- **Step B for `2n + 1 ≤ d`** (the conclusion of `FKTStmt` in this
range). Every map PL on an `n`-dimensional complex `K` can be replaced by a PL embedding; neither
nondegeneracy nor the almost embedding property is needed. -/
theorem exists_plEmb_of_two_mul_add_one_le {K : Cx N} {n : ℕ}
    (hK : ∀ τ ∈ K.faces, #τ ≤ n + 1) (hd : 2 * n + 1 ≤ d)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsPLOn K f) :
    ∃ f' : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsPLOn K f' ∧ InjOn f' K.space := by
  obtain ⟨L, hL, hfL⟩ := exists_subdiv_affOn hf
  obtain ⟨g, hg, -, hgen, -⟩ := exists_vertexGeneric_approx hL.finite hfL one_pos
  exact ⟨g, hL.isPLOn hg, injOn_of_two_mul_add_one_le hK hd hL hg hgen⟩

end TopComb.HW
