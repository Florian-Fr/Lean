module

public import TopComb.SubcomplexBounds.Dimensions

/-!
# Subcomplexes of triangulated spheres

Let `T` be a subcomplex of a complex `S`, and let `A(S)`, `A(T)` be the reductions of the face rings
by the same linear forms. The projection `A(S) → A(T)` is surjective. So if multiplication by a
linear form `ℓ` from degree `e` to degree `e + 1` is surjective for `S`, it is surjective for `T`,
and `dim A_{e+1}(T) ≤ dim A_e(T)`. With the estimates of `TopComb.SubcomplexBounds.Dimensions` this
bounds the number of faces of `T`.

* `TopComb.SubcomplexBounds.finrank_gradedPiece_le_of_le`: this step, over every field.
* `TopComb.SubcomplexBounds.augFaceCount_succ_le_of_surjective`: the bound that follows, over every
  field and for any number of linear forms.
* `TopComb.SubcomplexBounds.exists_genericForm_mul_eq`: the surjectivity for the generic reduction
  of a Gorenstein* complex of dimension `d ≤ 2 e` in characteristic two.
* `TopComb.SubcomplexBounds.augFaceCount_succ_le_of_isGorensteinStar`: if `T` is a subcomplex of a
  Gorenstein* complex of dimension `d ≤ 2 e` in characteristic two, the numbers `f̃_i` of faces with
  `i` vertices satisfy `f̃_{e+1} ≤ (d + 2 - e) f̃_e`.
* `TopComb.SubcomplexBounds.faceCount_le_of_isGorensteinStar`,
  `TopComb.SubcomplexBounds.faceCount_le_of_homeomorph_sphere`: **the bound of B. Grünbaum,
  G. Kalai and K. S. Sarkaria** `f_d(T) ≤ (d + 2) f_{d-1}(T)` for subcomplexes of homology spheres
  modulo two, and of triangulated spheres, of dimension `2 d`.

The theorem is due to K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*,
arXiv:1812.10454, Corollary 4.8, there for rational homology spheres. That the Lefschetz property
implies the bound was observed by G. Kalai and by K. S. Sarkaria, with algebraic shifting. The proof
of the Lefschetz property in characteristic two is due to S. Papadakis and V. Petrotou,
arXiv:2012.09815.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.SubcomplexBounds

universe u v

/-! ### The surjection of the reductions -/

section Surjection

variable {ι k : Type*} [Fintype ι] [Field k] {D : ℕ} {S T : PreAbstractSimplicialComplex ι}
  {Θ : Matrix (Fin D) ι k}

/-- **The reduction of a subcomplex is a quotient**: the polynomials that are zero in the reduction
of `S` are zero in the reduction of each subcomplex `T`. -/
theorem reduction_eq_zero_of_le (h : T ≤ S) {p : MvPolynomial ι k} (hp : reduction S Θ p = 0) :
    reduction T Θ p = 0 := by
  obtain ⟨r, q, hr, rfl⟩ := reduction_eq_zero_iff.mp hp
  exact reduction_eq_zero_iff.mpr ⟨r, q, fun m hm h' => hr m hm (augFaces_mono h h'), rfl⟩

/-- **Surjectivity passes to subcomplexes** (Observation 4.3 of K. Adiprasito, arXiv:1812.10454, in
the dual formulation). If multiplication by the class of the polynomial `l` maps the part of degree
`i` of the reduction of `S` onto the part of degree `j`, the same holds for each subcomplex. -/
theorem exists_mul_eq_of_le (h : T ≤ S) {l : MvPolynomial ι k} {i j : ℕ}
    (hS : ∀ x ∈ gradedPiece S Θ j, ∃ y ∈ gradedPiece S Θ i, reduction S Θ l * y = x) :
    ∀ x ∈ gradedPiece T Θ j, ∃ y ∈ gradedPiece T Θ i, reduction T Θ l * y = x := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨_, ⟨q, hq, rfl⟩, hpq⟩ := hS _ ⟨p, hp, rfl⟩
  refine ⟨_, ⟨q, hq, rfl⟩, ?_⟩
  change reduction S Θ l * reduction S Θ q = reduction S Θ p at hpq
  change reduction T Θ l * reduction T Θ q = reduction T Θ p
  rw [← map_mul, ← sub_eq_zero, ← map_sub] at hpq ⊢
  exact reduction_eq_zero_of_le h hpq

theorem finrank_gradedPiece_le_of_le (h : T ≤ S) {l : MvPolynomial ι k} {i j : ℕ}
    (hS : ∀ x ∈ gradedPiece S Θ j, ∃ y ∈ gradedPiece S Θ i, reduction S Θ l * y = x) :
    finrank k (gradedPiece T Θ j) ≤ finrank k (gradedPiece T Θ i) := by
  have h1 : gradedPiece T Θ j ≤
      (gradedPiece T Θ i).map (LinearMap.mulLeft k (reduction T Θ l)) := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := exists_mul_eq_of_le h hS x hx
    exact ⟨y, hy, hxy⟩
  exact (Submodule.finrank_mono h1).trans (Submodule.finrank_map_le _ _)

/-- **The bound for the numbers of faces from surjectivity.** Let `T` be a subcomplex of `S`, and
let `Θ` be `D` linear forms whose restrictions to each face of `T` with at most `e` vertices span
the linear forms on the face. If multiplication by some polynomial maps the part of degree `e` of
the reduction of `S` onto the part of degree `e + 1`, then `f̃_{e+1}(T) ≤ (D - e + 1) f̃_e(T)` for
the numbers `f̃_i` of faces with `i` vertices. -/
theorem augFaceCount_succ_le_of_surjective (h : T ≤ S) {l : MvPolynomial ι k} {e : ℕ}
    (hΘ : ∀ σ ∈ T, σ.card ≤ e → SpansFace Θ σ)
    (hS : ∀ x ∈ gradedPiece S Θ (e + 1), ∃ y ∈ gradedPiece S Θ e, reduction S Θ l * y = x) :
    T.augFaceCount (e + 1) ≤ (D - e + 1) * T.augFaceCount e := by
  have h1 := augFaceCount_succ_le_finrank_gradedPiece hΘ
  have h2 := finrank_gradedPiece_le_of_le h hS
  have h3 := finrank_gradedPiece_le_augFaceCount fun σ hσ hc => hΘ σ hσ hc.le
  rw [add_mul, one_mul]
  omega

theorem reduction_mul_mem_gradedPiece (K : PreAbstractSimplicialComplex ι) {p : MvPolynomial ι k}
    {i j : ℕ} (hp : p.IsHomogeneous i) {x : ParamQuotient K Θ} (hx : x ∈ gradedPiece K Θ j) :
    reduction K Θ p * x ∈ gradedPiece K Θ (i + j) := by
  obtain ⟨q, hq, rfl⟩ := hx
  exact ⟨p * q, hp.mul hq, map_mul (reduction K Θ) p q⟩

end Surjection

/-! ### Gorenstein* complexes -/

section GorensteinStar

variable {k : Type u} [Field k] [CharP k 2] {ι : Type v} [DecidableEq ι]
  {S T : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **Surjectivity of the generic linear form in the upper half.** Let `S` be a Gorenstein* complex
of dimension `d` in characteristic two and `d ≤ 2 e`. Multiplication by the generic linear form maps
the part of degree `e` of the generic reduction of the face ring onto the part of degree `e + 1`.
This is the strong Lefschetz property, due to K. Adiprasito, and in characteristic two by the proof
of S. Papadakis and V. Petrotou. -/
theorem exists_genericForm_mul_eq [Fintype ι] (hS : IsGorensteinStar k S d) {e : ℕ}
    (he : d ≤ 2 * e) (hed : e ≤ d) :
    ∀ x ∈ gradedPiece S (genericMatrix k ι (d + 1)) (e + 1),
      ∃ y ∈ gradedPiece S (genericMatrix k ι (d + 1)) e,
        reduction S _ (genericForm (genericRow k ι (d + 1))) * y = x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hed
  set K := GenericField k ι (e + j + 1)
  set Θ := genericMatrix k ι (e + j + 1) with hΘ
  set l := genericForm (genericRow k ι (e + j + 1)) with hl
  have hlh : l.IsHomogeneous 1 := isHomogeneous_genericForm
  have hn : e + j + 1 - 2 * j = e - j + 1 := by omega
  -- Multiplication by the power of the form from degree `j` to degree `e + 1`.
  set φ := (LinearMap.mulLeft K (reduction S Θ l ^ (e - j + 1))).domRestrict (gradedPiece S Θ j)
    with hφ
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
    by_contra h0
    have := genericForm_pow_mul_ne_zero_of_isGorensteinStar hS (i := j) (by omega) u.2
      fun h => h0 (Subtype.ext h)
    rw [hn] at this
    exact this hu
  have hle : LinearMap.range φ ≤ gradedPiece S Θ (e + 1) := by
    rintro _ ⟨u, rfl⟩
    have := reduction_mul_mem_gradedPiece S (hlh.pow (e - j + 1)) u.2
    rw [map_pow, one_mul, show e - j + 1 + j = e + 1 by omega] at this
    exact this
  have hrange : LinearMap.range φ = gradedPiece S Θ (e + 1) := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [LinearMap.finrank_range_of_inj hinj]
    have := finrank_gradedPiece_genericMatrix_sub hS j (by omega)
    rw [show e + j + 1 - j = e + 1 by omega] at this
    exact this.symm
  intro x hx
  rw [← hrange] at hx
  obtain ⟨u, rfl⟩ := hx
  refine ⟨reduction S Θ l ^ (e - j) * u, ?_, ?_⟩
  · have := reduction_mul_mem_gradedPiece S (hlh.pow (e - j)) u.2
    rwa [map_pow, one_mul, show e - j + j = e by omega] at this
  · rw [← mul_assoc, ← pow_succ']
    rfl

/-- **The bound in the upper half.** Let `T` be a subcomplex of a complex `S` on a finite set of
vertices that is Gorenstein* of dimension `d` over a field of characteristic two, and let `d ≤ 2 e`.
Then `f̃_{e+1}(T) ≤ (d + 2 - e) f̃_e(T)`, where `f̃_i` is the number of faces with `i` vertices. The
case `d = 2 e` is Corollary 4.8 of K. Adiprasito, *Combinatorial Lefschetz theorems beyond
positivity*, arXiv:1812.10454. That the bound follows from the Lefschetz property was observed by
G. Kalai and K. S. Sarkaria. -/
theorem augFaceCount_succ_le_of_isGorensteinStar [Finite ι] (hS : IsGorensteinStar k S d)
    (h : T ≤ S) {e : ℕ} (he : d ≤ 2 * e) :
    T.augFaceCount (e + 1) ≤ (d + 2 - e) * T.augFaceCount e := by
  have := Fintype.ofFinite ι
  rcases le_or_gt e d with hed | hed
  · have hspan := spansFace_of_isPure hS.isPure
      (Θ := genericMatrix k ι (d + 1)) fun _ hg => det_genericMatrix_ne_zero hg
    refine (augFaceCount_succ_le_of_surjective h (fun σ hσ _ => hspan σ (h hσ))
      (exists_genericForm_mul_eq hS he hed)).trans_eq ?_
    rw [show d + 1 - e + 1 = d + 2 - e by omega]
  · rw [augFaceCount_succ, faceCount_eq_zero_of_bound (d := d + 1)]
    · exact Nat.zero_le _
    · exact fun σ hσ => (isGorensteinStar_iff_eulerChar.mp hS).1 σ (h hσ)
    · omega

/-- **The bound of Grünbaum, Kalai and Sarkaria for homology spheres modulo two** (K. Adiprasito,
arXiv:1812.10454, Corollary 4.8). Let `S` be a complex on a finite set of vertices that is
Gorenstein* of dimension `2 d` over a field of characteristic two, `d ≥ 1`. Each subcomplex `T` of
`S` satisfies `f_d(T) ≤ (d + 2) f_{d-1}(T)`, where `f_i` is the number of faces of dimension `i`. -/
theorem faceCount_le_of_isGorensteinStar [Finite ι] (hd : 1 ≤ d) (hS : IsGorensteinStar k S (2 * d))
    (h : T ≤ S) : T.faceCount d ≤ (d + 2) * T.faceCount (d - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have := augFaceCount_succ_le_of_isGorensteinStar hS h (e := d + 1) le_rfl
  rwa [show 2 * (d + 1) + 2 - (d + 1) = d + 1 + 2 by omega, augFaceCount_succ, augFaceCount_succ]
    at this

end GorensteinStar

/-! ### Numbers of faces and vertices -/

section Vertices

variable {ι : Type v} {T : PreAbstractSimplicialComplex ι}

/-- A complex with `n` vertices has at most `binom n (j + 1)` faces of dimension `j`. -/
theorem faceCount_le_choose (hT : T.faces.Finite) (j : ℕ) :
    T.faceCount j ≤ (T.faceCount 0).choose (j + 1) := by
  classical
  have hV : (T.faces ∩ {σ | σ.card = 1}).Finite := hT.subset Set.inter_subset_left
  have h0 : {v : ι | {v} ∈ T}.Finite := hT.preimage Finset.singleton_injective.injOn
  have h1 : T.faceCount 0 = h0.toFinset.card := by
    rw [faceCount_def, ← Set.ncard_eq_toFinset_card _ h0]
    symm
    refine Set.ncard_congr (fun v _ => {v}) (fun v hv => ⟨hv, Finset.card_singleton v⟩)
      (fun v w _ _ h => Finset.singleton_injective h) ?_
    rintro σ ⟨hσ, hc⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    exact ⟨v, hσ, rfl⟩
  rw [h1, ← Finset.card_powersetCard, faceCount_def, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
  rintro σ ⟨hσ, hc⟩
  refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨fun v hv => ?_, hc⟩)
  exact h0.mem_toFinset.mpr ((T.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v))

end Vertices

/-! ### Triangulated spheres -/

section Sphere

/-- A subcomplex of the image of `L` under an injective map is the image of a subcomplex of `L`. -/
theorem exists_map_eq_of_le_map {κ ι : Type*} [DecidableEq ι] {L : PreAbstractSimplicialComplex κ}
    (f : κ ↪ ι) {T : PreAbstractSimplicialComplex ι} (h : T ≤ L.map f) :
    ∃ T' ≤ L, T'.map f = T := by
  let T' : PreAbstractSimplicialComplex κ :=
    { faces := {s | s.map f ∈ T}
      isRelLowerSet_faces := fun s hs => ⟨Finset.map_nonempty.mp (T.isRelLowerSet_faces hs).1,
        fun t hts ht => (T.isRelLowerSet_faces hs).2 (Finset.map_subset_map.mpr hts) ht.map⟩ }
  have hT' : ∀ s, s ∈ T' ↔ s.map f ∈ T := fun s => Iff.rfl
  refine ⟨T', fun s hs => ?_, ?_⟩
  · obtain ⟨t, ht, hts⟩ := mem_map_iff.mp (h ((hT' s).mp hs))
    rw [← Finset.map_eq_image] at hts
    rwa [← Finset.map_injective f hts]
  · ext σ
    refine mem_map_iff.trans ⟨?_, fun hσ => ?_⟩
    · rintro ⟨s, hs, rfl⟩
      rw [← Finset.map_eq_image]
      exact (hT' s).mp hs
    · obtain ⟨t, ht, rfl⟩ := mem_map_iff.mp (h hσ)
      refine ⟨t, (hT' t).mpr ?_, rfl⟩
      rwa [Finset.map_eq_image]

variable {ι : Type v} [DecidableEq ι] {S T : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **The bound in the upper half for triangulated spheres.** Let `S` be a finite simplicial complex
whose polyhedron is homeomorphic to the sphere `S^d`, let `T` be a subcomplex of `S`, and let
`d ≤ 2 e`. Then `f̃_{e+1}(T) ≤ (d + 2 - e) f̃_e(T)`, where `f̃_i` is the number of faces with `i`
vertices. -/
theorem augFaceCount_succ_le_of_homeomorph_sphere (hS : S.faces.Finite)
    (s : Nerve.Poly S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (h : T ≤ S) {e : ℕ}
    (he : d ≤ 2 * e) : T.augFaceCount (e + 1) ≤ (d + 2 - e) * T.augFaceCount e := by
  classical
  obtain ⟨κ, _, f, L, rfl⟩ := exists_map_eq_of_finite hS
  obtain ⟨T', hT', rfl⟩ := exists_map_eq_of_le_map f h
  rw [FaceNumbers.augFaceCount_map, FaceNumbers.augFaceCount_map]
  exact augFaceCount_succ_le_of_isGorensteinStar
    (LocalHomology.isGorensteinStar_of_homeomorph_sphere (k := ZMod 2)
      ((Nerve.relabelHomeomorph L f).trans s)) hT' he

/-- **The bound of Grünbaum, Kalai and Sarkaria for subcomplexes of triangulated spheres**
(K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454, Corollary
4.8). Let `S` be a finite simplicial complex whose polyhedron is homeomorphic to the sphere
`S^{2d}`, `d ≥ 1`. Each subcomplex `T` of `S` satisfies `f_d(T) ≤ (d + 2) f_{d-1}(T)`, where `f_i`
is the number of faces of dimension `i`.

G. Kalai and K. S. Sarkaria observed that the bound follows from the Lefschetz property. The proof
of this property used here, in characteristic two, is due to S. Papadakis and V. Petrotou,
arXiv:2012.09815. -/
theorem faceCount_le_of_homeomorph_sphere (hd : 1 ≤ d) (hS : S.faces.Finite)
    (s : Nerve.Poly S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * d + 1))) 1) (h : T ≤ S) :
    T.faceCount d ≤ (d + 2) * T.faceCount (d - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have := augFaceCount_succ_le_of_homeomorph_sphere hS s h (e := d + 1) le_rfl
  rwa [show 2 * (d + 1) + 2 - (d + 1) = d + 1 + 2 by omega, augFaceCount_succ, augFaceCount_succ]
    at this

/-- **The bound in terms of the number of vertices** (K. Adiprasito, arXiv:1812.10454, Section 1.6):
a subcomplex `T` with `n` vertices of a triangulation of the sphere `S^{2d}`, `d ≥ 1`, has at most
`(d + 2) binom n d` faces of dimension `d`. -/
theorem faceCount_le_mul_choose_of_homeomorph_sphere (hd : 1 ≤ d) (hS : S.faces.Finite)
    (s : Nerve.Poly S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * d + 1))) 1) (h : T ≤ S) :
    T.faceCount d ≤ (d + 2) * (T.faceCount 0).choose d := by
  refine (faceCount_le_of_homeomorph_sphere hd hS s h).trans (Nat.mul_le_mul_left _ ?_)
  refine (faceCount_le_choose (hS.subset h) (d - 1)).trans_eq ?_
  rw [Nat.sub_add_cancel hd]

/-- **The case `d = 1`**: a graph with `n` vertices that is a subcomplex of a triangulation of the
sphere `S^2` has at most `3 n` edges. (By Euler's formula it has at most `3 n - 6` edges if
`n ≥ 3`.) -/
theorem faceCount_one_le_three_mul (hS : S.faces.Finite)
    (s : Nerve.Poly S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (h : T ≤ S) :
    T.faceCount 1 ≤ 3 * T.faceCount 0 :=
  faceCount_le_of_homeomorph_sphere le_rfl hS s h

end Sphere

end TopComb.SubcomplexBounds
