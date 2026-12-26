module

public import TopComb.Expansion.Matroid
public import TopComb.Buildings.Apartments
public import TopComb.Buildings.GeneralLinear
public import TopComb.CohenMacaulay.Shellable

/-!
# Expansion of finite buildings

The complex of a finite building with a group of isometries that is transitive on the chambers is a
coboundary expander below the top degree. The constant depends only on the number of types and on
the order of the Coxeter group, not on the thickness of the building: this is the theorem of M.
Gromov, *Singularities, expanders and topology of maps, Part 2*, in the form of Corollary 3.6 of A.
Lubotzky, R. Meshulam, S. Mozes, *Expansion of building-like complexes* (arXiv:1407.6303). The
constant here is `1 / (C(r, n + 1) |W|)`; the constant there has the square of the binomial
coefficient, since the faces of all types are counted, while only the faces of one type, one for
each chamber, are needed.

For a chamber `s` and a face `τ` the carrier consists of the faces of the chambers that are below
all chambers containing `τ` in the weak order with the origin `s`. The family of these chambers is
closed under descents, so it can be listed as a shelling. It has at most as many elements as the
Coxeter group.

* `buildingFaces b`: the complex of the building `b` with the empty face;
* `weakCone b s τ`: the chambers below all chambers that contain `τ`;
* `isExpanding_building`: **expansion of finite buildings**;
* `IsExpanding.of_equiv`: expansion is invariant under isomorphisms;
* `ProperSubspace k m`, `isExpanding_glBuilding`: the flags of subspaces of `k ^ m` for a finite
  field `k`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Pointwise

namespace TopComb.Expansion

open Coxeter TauCeti TauCeti.AbstractSimplicialComplex

variable {T W : Type*} [Group W] {M : CoxeterMatrix T} {cs : CoxeterSystem M W} {C : Type*}

section Building

variable (b : Building cs C) [Fintype T]

/-- The type of the vertices of the complex of a building. -/
abbrev BuildingVertex : Type _ := ChamberSystem.Vertex fun i => b.residue {i}ᶜ

/-- The faces of the complex of a building, together with the empty face: the sets of vertices of
chambers. -/
def buildingFaces : Set (Finset (BuildingVertex b)) := {σ | ∃ c, σ ⊆ b.facet c}

/-- The set `buildingFaces b` consists of the empty set and the faces of the complex of `b`. -/
theorem buildingFaces_eq_augFaces [Nonempty C] :
    buildingFaces b = augFaces b.complex.toPreAbstractSimplicialComplex := by
  ext σ
  rw [mem_augFaces]
  rcases σ.eq_empty_or_nonempty with rfl | hσ
  · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨Classical.arbitrary C, Finset.empty_subset _⟩⟩
  · rw [or_iff_right hσ.ne_empty]
    exact ⟨fun h => b.mem_complex_iff.2 ⟨hσ, h⟩, fun h => (b.mem_complex_iff.1 h).2⟩

theorem card_facet (c : C) : #(b.facet c) = Fintype.card T := by
  rw [Building.facet, Building.face, ChamberSystem.card_face, Finset.card_univ]

/-- A face of a chamber is determined by the chamber and the types of its vertices. -/
theorem eq_face_of_subset_facet [DecidableEq T] {c : C} {σ : Finset (BuildingVertex b)}
    (h : σ ⊆ b.facet c) : σ = b.face c (σ.image Sigma.fst) := by
  ext v
  rw [Building.face, ChamberSystem.mem_face]
  constructor
  · exact fun hv => ⟨Finset.mem_image_of_mem _ hv, (ChamberSystem.mem_face.1 (h hv)).2⟩
  · rintro ⟨hi, hv⟩
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 hi
    have h1 := (ChamberSystem.mem_face.1 (h hw)).2
    rw [hv, ← hwv, ← h1]
    exact hw

/-! ### The chambers below a face in the weak order -/

/-- The chambers that are below all chambers containing `τ` in the weak order with the origin `s`.
-/
def weakCone (s : C) (τ : Finset (BuildingVertex b)) : Set C :=
  {d | ∀ x, τ ⊆ b.facet x → b.WeakLE s d x}

/-- **The projection of a chamber to a face**: among the chambers containing `τ` there is a smallest
one in the weak order with the origin `s`. -/
theorem exists_projection (s : C) {τ : Finset (BuildingVertex b)} (hτ : τ ∈ buildingFaces b) :
    ∃ x ∈ weakCone b s τ, τ ⊆ b.facet x := by
  classical
  have hex : ∃ m, ∃ x, τ ⊆ b.facet x ∧ cs.length (b.dist s x) = m := by
    obtain ⟨x, hx⟩ := hτ
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, hxm⟩ := Nat.find_spec hex
  refine ⟨x, fun y hy => ?_, hx⟩
  have h1 := eq_face_of_subset_facet b hx
  set I := τ.image Sigma.fst
  have hres : ∀ z, τ ⊆ b.facet z ↔ b.residue (I : Set T)ᶜ x z := fun z => by
    rw [h1, Building.facet, b.face_subset_face_iff, and_iff_right (Finset.subset_univ I)]
  refine b.weakLE_of_disjoint (Set.disjoint_left.2 fun i hi hiI => ?_) ((hres y).1 hy)
  obtain ⟨z, hz1, -, -, hz2⟩ := b.exists_weakLE_of_mem_descentSet hi
  have h2 : τ ⊆ b.facet z := (hres z).2 (by
    rw [Building.residue_iff, hz1]
    exact cs.simple_mem_parabolic hiI)
  have h3 := Nat.find_min' hex ⟨z, h2, rfl⟩
  omega

/-- The number of chambers in `weakCone b s τ` is at most the order of the Coxeter group. -/
theorem card_le_of_subset_weakCone [Finite W] (s : C) {τ : Finset (BuildingVertex b)}
    (hτ : τ ∈ buildingFaces b) {D : Finset C} (hD : ∀ d ∈ D, d ∈ weakCone b s τ) :
    #D ≤ Nat.card W := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨x, hx⟩ := hτ
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun d => b.dist s d) (fun _ _ => Finset.mem_coe.2
    (Finset.mem_univ _)) fun d hd e he hde => ?_
  have h1 := hD d (Finset.mem_coe.1 hd) x hx
  have h2 := hD e (Finset.mem_coe.1 he) x hx
  have h3 := b.dist_eq_mul_of_length h1
  have h4 := b.dist_eq_mul_of_length h2
  dsimp only at hde
  have h5 : b.dist e x = b.dist d x := by
    rw [h3, hde] at h4
    exact (mul_left_cancel h4).symm
  exact (b.existsUnique_between h3 (by rw [← h3]; exact h1)).unique ⟨rfl, rfl⟩ ⟨hde.symm, h5⟩

/-- The faces of the chambers in `weakCone b s τ` form a complex whose cohomology vanishes below the
top degree. -/
theorem cohomologyVanishes_weakCone [Finite C] [DecidableEq (BuildingVertex b)] (s : C)
    (τ : Finset (BuildingVertex b)) {m : ℕ} (hm : m < Fintype.card T) :
    CohomologyVanishes {σ | ∃ d ∈ weakCone b s τ, σ ⊆ b.facet d} m := by
  classical
  have := Fintype.ofFinite C
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card T = n + 1 := ⟨Fintype.card T - 1, by omega⟩
  set D : Finset C := univ.filter (· ∈ weakCone b s τ) with hD
  have hmem : ∀ d, d ∈ D ↔ d ∈ weakCone b s τ := fun d => by simp [hD]
  obtain ⟨F, hF, hFD⟩ := b.exists_isGeodesicFamily (c₀ := s) (T := D) fun d hd i hi => by
    obtain ⟨e, h1, -, h2, -⟩ := b.exists_weakLE_of_mem_descentSet hi
    exact ⟨e, (hmem e).2 fun x hx =>
      (b.weakOrder s).le_trans e d x h2 ((hmem d).1 hd x hx), h1, h2⟩
  have hs : s ∈ D := (hmem s).2 fun x _ => b.weakLE_bot s x
  obtain ⟨j₀, hj₀⟩ := (hFD s).1 hs
  set K := PreAbstractSimplicialComplex.ofFacets fun j => b.facet (F j) with hK
  have h1 : {σ | ∃ d ∈ weakCone b s τ, σ ⊆ b.facet d} = augFaces K := by
    ext σ
    rw [mem_augFaces]
    constructor
    · rintro ⟨d, hd, hσ⟩
      rcases σ.eq_empty_or_nonempty with rfl | hne
      · exact Or.inl rfl
      · obtain ⟨j, rfl⟩ := (hFD d).1 ((hmem d).2 hd)
        exact Or.inr (PreAbstractSimplicialComplex.mem_ofFacets_iff.2 ⟨hne, j, hσ⟩)
    · rintro (rfl | h)
      · exact ⟨s, (hmem s).1 hs, Finset.empty_subset _⟩
      · obtain ⟨-, j, hj⟩ := PreAbstractSimplicialComplex.mem_ofFacets_iff.1 h
        exact ⟨F j, (hmem _).1 ((hFD _).2 ⟨j, rfl⟩), hj⟩
  rw [h1]
  have hsh : K.IsShellable n :=
    PreAbstractSimplicialComplex.isShellable_iff.2 ⟨_, _, hF.isShellingOrder hn, rfl⟩
  refine cohomologyVanishes_of_isCohenMacaulay
    (isCohenMacaulay_of_isShellable hsh) (τ := b.facet (F j₀))
    (PreAbstractSimplicialComplex.mem_ofFacets_iff.2 ⟨?_, j₀, subset_rfl⟩)
    (by rw [card_facet]; exact hm)
  exact Finset.card_pos.1 (by rw [card_facet]; omega)

/-! ### The theorem -/

section Action

variable {G : Type*} [Group G] [MulAction G C]

omit [Fintype T] in
/-- The action of a group of isometries on the vertices of a building. -/
abbrev vertexMulAction (h : ∀ (g : G) (c d : C), b.dist (g • c) (g • d) = b.dist c d) :
    MulAction G (BuildingVertex b) where
  smul g v := ⟨v.1, Quotient.map (g • ·) (fun c d hcd => by
    change b.dist (g • c) (g • d) ∈ _
    rw [h]
    exact hcd) v.2⟩
  one_smul v := by
    obtain ⟨i, q⟩ := v
    induction q using Quotient.inductionOn with | _ c
    exact congrArg (fun d => ChamberSystem.vertexAt (fun i => b.residue {i}ᶜ) d i) (one_smul G c)
  mul_smul g g' v := by
    obtain ⟨i, q⟩ := v
    induction q using Quotient.inductionOn with | _ c
    exact congrArg (fun d => ChamberSystem.vertexAt (fun i => b.residue {i}ᶜ) d i)
      (mul_smul g g' c)

/-- **Expansion of finite buildings** (M. Gromov; compare Corollary 3.6 of A. Lubotzky, R. Meshulam
and S. Mozes, arXiv:1407.6303). Let `b` be a building with finitely many chambers and `r` types
whose Coxeter group `W` is finite, and let `G` be a finite group of isometries that is transitive on
the chambers. For `n < r` the complex of `b` is a coboundary expander on the faces with `n`
vertices, with constant `1 / (C(r, n + 1) |W|)`, for the norm `topNorm` that weights each face by
the number of the chambers containing it, divided so that the faces of each dimension have total
weight `1`. -/
theorem isExpanding_building [Finite W] [Fintype C] [Nonempty C] [Fintype G]
    [Fintype (BuildingVertex b)] [DecidableEq (BuildingVertex b)]
    (h : ∀ (g : G) (c d : C), b.dist (g • c) (g • d) = b.dist c d)
    (htrans : ∀ c d : C, ∃ g : G, g • c = d) {n : ℕ} (hn : n < Fintype.card T) :
    IsExpanding (topNorm (buildingFaces b) (Fintype.card T)) (buildingFaces b) n
      (1 / ((Fintype.card T).choose (n + 1) * Nat.card W)) := by
  classical
  let _ := vertexMulAction b h
  have hfst : ∀ (g : G) (v : BuildingVertex b), (g • v).1 = v.1 := fun _ _ => rfl
  have hfacet : ∀ (g : G) (c : C), g • b.facet c = b.facet (g • c) := fun g c => by
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by
      rw [Finset.card_smul_finset, card_facet, card_facet])
    obtain ⟨w, hw, rfl⟩ := Finset.mem_smul_finset.1 hv
    refine ChamberSystem.mem_face.2 ⟨Finset.mem_univ _, ?_⟩
    rw [(ChamberSystem.mem_face.1 hw).2]
    rfl
  have hsub : ∀ (g : G) (σ : Finset (BuildingVertex b)) (c : C),
      g • σ ⊆ b.facet (g • c) ↔ σ ⊆ b.facet c := fun g σ c => by
    rw [← hfacet, Finset.smul_finset_subset_smul_finset_iff]
  have hweak : ∀ (g : G) (s c d : C), b.WeakLE (g • s) (g • c) (g • d) ↔ b.WeakLE s c d :=
    fun g s c d => by rw [Building.WeakLE, Building.WeakLE, h, h, h]
  have hW : 0 < Nat.card W := Nat.card_pos
  refine isExpanding_of_acyclicCarriers (G := G) (ι := C) (a := Nat.card W)
    (fun σ (hσ : ∃ c, σ ⊆ b.facet c) t ht => hσ.imp fun _ => ht.trans) (fun σ hσ => ?_)
    (fun g σ hσ => ?_)
    (fun σ hσ σ' hσ' h1 h2 => ?_) (fun s τ => {σ | ∃ d ∈ weakCone b s τ, σ ⊆ b.facet d})
    (fun s τ _ _ σ hσ => ?_) (fun s τ hτ _ => exists_projection b s hτ)
    (fun s τ _ _ σ hσ η hη => ?_) (fun g s τ _ _ η hη => ?_)
    (fun s τ _ hτn => cohomologyVanishes_weakCone b s τ (hτn.trans_lt hn)) hW
    (fun s τ hτ _ η _ _ P hP => ?_)
  · obtain ⟨c, hc⟩ := hσ
    exact ⟨b.facet c, ⟨c, subset_rfl⟩, card_facet b c, hc⟩
  · obtain ⟨c, hc⟩ := hσ
    exact ⟨g • c, (hsub g σ c).2 hc⟩
  · obtain ⟨c, hc⟩ := hσ
    obtain ⟨d, hd⟩ := hσ'
    obtain ⟨g, rfl⟩ := htrans c d
    refine ⟨g, ?_⟩
    rw [Finset.eq_of_subset_of_card_le hc (by rw [card_facet, h1]),
      Finset.eq_of_subset_of_card_le hd (by rw [card_facet, h2]), hfacet]
  · obtain ⟨d, -, hd⟩ := hσ
    exact ⟨d, hd⟩
  · obtain ⟨d, hd, hηd⟩ := hη
    exact ⟨d, fun x hx => hd x (hσ.trans hx), hηd⟩
  · obtain ⟨d, hd, hηd⟩ := hη
    refine ⟨g • d, fun x hx => ?_, (hsub g η d).2 hηd⟩
    rw [← smul_inv_smul g x] at hx ⊢
    exact (hweak g s d _).2 (hd _ ((hsub g τ _).1 hx))
  · -- a face in the orbit of `η` is determined by a chamber that contains it
    choose! f hf hfP using fun θ hθ => (hP θ hθ).1
    have himg : ∀ θ ∈ P, θ.image Sigma.fst = η.image Sigma.fst := fun θ hθ => by
      obtain ⟨g, rfl⟩ := (hP θ hθ).2
      ext i
      rw [Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨w, hw, rfl⟩ := Finset.mem_smul_finset.1 hv
        exact ⟨w, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨g • w, Finset.smul_mem_smul_finset hw, rfl⟩
    have hinj : Set.InjOn f P := fun θ hθ θ' hθ' hff => by
      rw [eq_face_of_subset_facet b (hfP θ hθ), eq_face_of_subset_facet b (hfP θ' hθ'),
        himg θ hθ, himg θ' hθ', hff]
    rw [← Finset.card_image_of_injOn hinj]
    refine card_le_of_subset_weakCone b s hτ fun d hd => ?_
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hd
    exact hf θ hθ

end Action

end Building

/-- **Expansion of the building of a finite group with a Bruhat decomposition** (Corollary 3.6 of
arXiv:1407.6303, with the constant `1 / (C(r, n + 1) |W|)`). The chambers are the cosets `g P`. -/
theorem isExpanding_bruhatDecomposition [Fintype T] [Finite W] {G : Type*} [Group G] [Finite G]
    {P : Subgroup G} (D : BruhatDecomposition cs P) [Fintype (BuildingVertex D.building)]
    [DecidableEq (BuildingVertex D.building)] {n : ℕ} (hn : n < Fintype.card T) :
    IsExpanding (topNorm (buildingFaces D.building) (Fintype.card T)) (buildingFaces D.building) n
      (1 / ((Fintype.card T).choose (n + 1) * Nat.card W)) := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (G ⧸ P)
  refine isExpanding_building (G := G) D.building (fun g c d => ?_) (fun c d => ?_) hn
  · induction c using QuotientGroup.induction_on with | _ c
    induction d using QuotientGroup.induction_on with | _ d
    change D.building.dist ((g * c : G) : G ⧸ P) ((g * d : G) : G ⧸ P) = _
    rw [D.building_dist, D.building_dist]
    congr 1
    group
  · exact MulAction.exists_smul_eq G c d

/-! ### Isomorphisms -/

/-- **Expansion is invariant under isomorphisms of complexes.** -/
theorem IsExpanding.of_equiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {S : Set (Finset α)} {S' : Set (Finset β)} (hS : ∀ s, s.map e ∈ S' ↔ s ∈ S)
    {r n : ℕ} {ε : ℝ} (h : IsExpanding (topNorm S r) S n ε) (hε : 0 ≤ ε) :
    IsExpanding (topNorm S' r) S' n ε := by
  classical
  let E : Finset α ≃ Finset β := e.finsetCongr
  have hE : ∀ s, E s = s.map e := fun s => rfl
  have hfaces : ∀ m, SetChain.facesFin S' m = (SetChain.facesFin S m).map E.toEmbedding := by
    intro m
    ext t
    obtain ⟨s, rfl⟩ := E.surjective t
    rw [Finset.mem_map_equiv, E.symm_apply_apply, SetChain.mem_facesFin, SetChain.mem_facesFin, hE,
      hS, Finset.card_map]
  have hcob : ∀ (φ : Finset β → ZMod 2) (s : Finset α),
      cobdTwo (fun t => φ (E t)) s = cobdTwo φ (E s) := by
    intro φ s
    rw [cobdTwo_apply, cobdTwo_apply, hE, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hE, Finset.map_erase]
  have hnorm : ∀ (m : ℕ) (φ : Finset β → ZMod 2),
      (topNorm S' r).norm S' m φ = (topNorm S r).norm S m fun s => φ (E s) := by
    intro m φ
    rw [FaceNorm.norm, FaceNorm.norm, topNorm, topNorm, FaceNorm.ofWeight_apply,
      FaceNorm.ofWeight_apply, hfaces m, Finset.filter_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : #((SetChain.facesFin S' r).filter (E.toEmbedding s ⊆ ·)) =
        #((SetChain.facesFin S r).filter (s ⊆ ·)) := by
      rw [hfaces r, Finset.filter_map, Finset.card_map]
      congr 1
      refine Finset.filter_congr fun t _ => ?_
      exact Finset.map_subset_map
    have h2 : #(SetChain.facesFin S' r) = #(SetChain.facesFin S r) := by
      rw [hfaces r, Finset.card_map]
    have h3 : #(E s) = #s := Finset.card_map _
    change (_ : ℝ) / _ = _
    rw [h2]
    congr 1
    · rw [Nat.cast_inj]
      convert h1
    · change ((r.choose #(E s) : ℕ) : ℝ) * _ = _
      rw [h3]
  intro φ
  have h1 := h fun s => φ (E s)
  have h2 : cobdTwo (fun s => φ (E s)) = fun s => cobdTwo φ (E s) := funext (hcob φ)
  rw [h2, ← hnorm (n + 1)] at h1
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hε) h1
  obtain ⟨ψ, hψ⟩ := exists_classNorm_eq (N := topNorm S r) (S := S) (n := n) fun s => φ (E s)
  rw [hψ]
  have h3 : (fun s => φ (E s)) + cobdTwo ψ =
      fun s => (φ + cobdTwo fun t => ψ (E.symm t)) (E s) := by
    funext s
    have h4 := hcob (fun t => ψ (E.symm t)) s
    simp only [E.symm_apply_apply] at h4
    rw [Pi.add_apply, Pi.add_apply, ← h4]
  rw [h3, ← hnorm n]
  exact classNorm_le _ _

/-! ### Flags of subspaces -/

/-- The partially ordered set of the subspaces of `k ^ m` different from `0` and `k ^ m`. -/
abbrev ProperSubspace (k : Type*) [Field k] (m : ℕ) : Type _ :=
  {U : Submodule k (Fin m → k) // U ≠ ⊥ ∧ U ≠ ⊤}

/-- **Expansion of the spherical building of the general linear group** (the example after
Corollary 3.6 of arXiv:1407.6303). Let `k` be a finite field. The complex of the chains of subspaces
of `k ^ m` different from `0` and `k ^ m` is, for `n + 1 < m`, a coboundary expander on the chains
with `n` elements, with constant `1 / (C(m - 1, n + 1) m!)`, which does not depend on the field. The
norm `topNorm` weights a chain by the number of the complete flags containing it, divided so that
the chains of each length have total weight `1`. -/
theorem isExpanding_glBuilding (k : Type*) [Field k] (m : ℕ)
    [Fintype (ProperSubspace k m)] [DecidableEq (ProperSubspace k m)] [Finite k] {n : ℕ}
    (hn : n + 1 < m) :
    IsExpanding (topNorm {s : Finset (ProperSubspace k m) |
        IsChain (· ≤ ·) (s : Set (ProperSubspace k m))} (m - 1))
      {s : Finset (ProperSubspace k m) |
        IsChain (· ≤ ·) (s : Set (ProperSubspace k m))} n
      (1 / ((m - 1).choose (n + 1) * m.factorial)) := by
  classical
  have : Finite (GL (Fin m) k) := inferInstance
  set D := glBruhatDecomposition k m with hD
  -- the subspaces of the flag of a chamber
  let φ : Fin (m - 1) → GL (Fin m) k ⧸ upperTriangularGroup (Fin m) k →
      ProperSubspace k m := fun i => Quotient.lift (glSubspace i)
    fun g h hgh => (glSubspace_eq_iff i i g h).2 ⟨rfl, by
      rw [QuotientGroup.leftRel_apply]
      exact D.le_parabolic _ (QuotientGroup.leftRel_apply.1 hgh)⟩
  have hφ : ∀ i (g : GL (Fin m) k), φ i (g : GL (Fin m) k ⧸ upperTriangularGroup (Fin m) k) =
      glSubspace i g := fun _ _ => rfl
  have h₁ : ∀ i j c d, φ i c = φ j d ↔ i = j ∧ D.building.residue {i}ᶜ c d := by
    intro i j c d
    induction c using QuotientGroup.induction_on with | _ c
    induction d using QuotientGroup.induction_on with | _ d
    rw [hφ, hφ, glSubspace_eq_iff, D.leftRel_parabolic_iff]
  have h₂ : ∀ c i j, φ i c ≤ φ j c ∨ φ j c ≤ φ i c := by
    intro c i j
    induction c using QuotientGroup.induction_on with | _ c
    exact glSubspace_le_or_le c i j
  have h₃ : ∀ s : Finset (ProperSubspace k m), s.Nonempty →
      IsChain (· ≤ ·) (s : Set (ProperSubspace k m)) →
        ∃ c, ∀ p ∈ s, ∃ i, φ i c = p := fun s _ hs => by
    obtain ⟨g, hg⟩ := exists_glSubspace_eq hs
    exact ⟨g, hg⟩
  let e : BuildingVertex D.building ≃ ProperSubspace k m :=
    ChamberSystem.vertexEquivOfOrder h₁ h₃
  have hmap := ChamberSystem.map_eq_orderComplex h₁ h₂ h₃
  have : Fintype (BuildingVertex D.building) := Fintype.ofEquiv _ e.symm
  have key := isExpanding_bruhatDecomposition D (n := n) (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at key
  refine key.of_equiv e (fun s => ?_) (by positivity)
  rw [buildingFaces_eq_augFaces, mem_augFaces, Set.mem_ofPred_eq]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  rw [or_iff_right hs.ne_empty]
  have h4 : s.map e.toEmbedding ∈ (orderComplex (ProperSubspace k m)
      ).toPreAbstractSimplicialComplex ↔ s ∈ D.building.complex.toPreAbstractSimplicialComplex := by
    rw [← hmap, PreAbstractSimplicialComplex.mem_map_iff]
    constructor
    · rintro ⟨t, ht, h5⟩
      have h6 : t = s := Finset.image_injective e.injective
        (h5.trans (Finset.map_eq_image e.toEmbedding s))
      exact h6 ▸ ht
    · exact fun h => ⟨s, h, (Finset.map_eq_image e.toEmbedding s).symm⟩
  rw [← h4]
  exact ⟨fun h => mem_orderComplex_iff.2 ⟨hs.map, h⟩, fun h => (mem_orderComplex_iff.1 h).2⟩

end TopComb.Expansion
