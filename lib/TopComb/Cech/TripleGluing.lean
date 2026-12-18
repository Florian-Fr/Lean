module

public import TopComb.Cech.TripleExcision

@[expose] public section

/-!
# Gluing classes of pairs in a space

For closed sets `A₁`, `A₂`, `Q` of a paracompact Hausdorff space `X` the groups
`Ȟⁿ_X(A, A ∩ Q; M)` of the pairs `(A, A ∩ Q)` in `X` (Bredon, *Introduction to Compact
Transformation Groups*, p. 139) satisfy the gluing properties of the closed Mayer–Vietoris
sequence of `A₁ ∪ A₂ = (A₁) ∪ (A₂)` relative to `Q`:

* `Cech.exists_pairRestrict_eq`: classes on `A₁` and `A₂` that agree on `A₁ ∩ A₂` are the
  restrictions of one class on `A₁ ∪ A₂`;
* `Cech.eq_zero_of_pairRestrict_eq_zero`: a class of degree `m + 1` on `A₁ ∪ A₂` vanishing on `A₁`
  and on `A₂` is zero when `Ȟᵐ_X(A₁ ∩ A₂, A₁ ∩ A₂ ∩ Q; M) = 0`.

Both come from the Mayer–Vietoris sequence of the subspace `A₁ ∪ A₂` (`Cech.mvToProd`), whose
groups are identified with those of the pairs in `X` by the closed embeddings of the pieces
(`Cech.bijective_cohomologyInMap_of_isClosedEmbedding`).
-/

noncomputable section

open Set CategoryTheory Topology

namespace TopComb.Cech

universe u v

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
  (Q : Set X) (n : ℕ)

/-- **Restriction of classes of pairs** `Ȟⁿ_X(S, S ∩ Q; M) → Ȟⁿ_X(S', S' ∩ Q; M)` for
`S' ⊆ S`. -/
def pairRestrict {S S' : Set X} (h : S' ⊆ S) :
    cohomologyIn PUnit.{1} X (inter_subset_left : S ∩ Q ⊆ S) M n ⟶
      cohomologyIn PUnit.{1} X (inter_subset_left : S' ∩ Q ⊆ S') M n :=
  cohomologyInMap .rel M n continuous_id (punit_equivariant _) inter_subset_left
    inter_subset_left h (inter_subset_inter_left Q h)

/-- **The map of a map into `S`** on the classes of the pair `(S, S ∩ Q)`:
`Ȟⁿ_X(S, S ∩ Q; M) → Ȟⁿ_Y(Y, g⁻¹Q; M)`. -/
abbrev pairMap {Y : Type u} [TopologicalSpace Y] {g : Y → X} (hg : Continuous g) {S : Set X}
    (hgS : ∀ y, g y ∈ S) :
    cohomologyIn PUnit.{1} X (inter_subset_left : S ∩ Q ⊆ S) M n ⟶
      cohomologyIn PUnit.{1} Y (subset_univ (g ⁻¹' Q)) M n :=
  cohomologyInMap .rel M n hg (punit_equivariant _) (subset_univ _) inter_subset_left
    (fun y _ => hgS y) (fun y hy => ⟨hgS y, hy⟩)

/-- `pairMap` along a map composed with an inclusion `S' ⊆ S` is `pairMap` after
`pairRestrict`. -/
theorem pairMap_pairRestrict {Y : Type u} [TopologicalSpace Y] {g : Y → X} (hg : Continuous g)
    {S S' : Set X} (h : S' ⊆ S) (hgS : ∀ y, g y ∈ S') (z : cohomologyIn PUnit.{1} X
      (inter_subset_left : S ∩ Q ⊆ S) M n) :
    (pairMap M Q n hg hgS).hom ((pairRestrict M Q n h).hom z) =
      (pairMap M Q n hg (fun y => h (hgS y))).hom z := by
  have e := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := g) (g := id) (h := g) hg (punit_equivariant _) continuous_id (punit_equivariant _) hg
    (punit_equivariant _) (fun _ => rfl) (subset_univ (g ⁻¹' Q))
    (inter_subset_left : S' ∩ Q ⊆ S') (inter_subset_left : S ∩ Q ⊆ S) (fun y _ => hgS y)
    (fun y hy => ⟨hgS y, hy⟩) h (inter_subset_inter_left Q h) (fun y _ => h (hgS y))
    (fun y hy => ⟨h (hgS y), hy⟩)
  rw [pairMap, pairMap, e]
  rfl

/-- `pairMap` along `g ∘ k` is the map of `k` after `pairMap` along `g`. -/
theorem pairMap_comp {Y Y' : Type u} [TopologicalSpace Y] [TopologicalSpace Y'] {g : Y → X}
    (hg : Continuous g) {k : Y' → Y} (hk : Continuous k) {S : Set X} (hgS : ∀ y, g y ∈ S)
    (z : cohomologyIn PUnit.{1} X (inter_subset_left : S ∩ Q ⊆ S) M n) :
    (pairMap M Q n (hg.comp hk) (fun y => hgS (k y))).hom z =
      (cohomologyInMap .rel M n hk (punit_equivariant _) (subset_univ ((g ∘ k) ⁻¹' Q))
        (subset_univ (g ⁻¹' Q)) (fun _ _ => trivial) (fun _ h => h)).hom
        ((pairMap M Q n hg hgS).hom z) := by
  have e := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := k) (g := g) (h := g ∘ k) hk (punit_equivariant _) hg (punit_equivariant _)
    (hg.comp hk) (punit_equivariant _) (fun _ => rfl) (subset_univ ((g ∘ k) ⁻¹' Q))
    (subset_univ (g ⁻¹' Q)) (inter_subset_left : S ∩ Q ⊆ S) (fun _ _ => trivial) (fun _ h => h)
    (fun y _ => hgS y) (fun y hy => ⟨hgS y, hy⟩) (fun y _ => hgS (k y))
    (fun y hy => ⟨hgS (k y), hy⟩)
  rw [pairMap, e]
  rfl

variable {A₁ A₂ : Set X}

/-- The trace of a set on `A₁ ∪ A₂`. -/
abbrev glueTrace (A₁ A₂ B : Set X) : Set ↥(A₁ ∪ A₂) := Subtype.val ⁻¹' B

/-- The map of the piece `A₁ ∪ A₂ ⊇ B` into `X`. -/
abbrev glueVal (A₁ A₂ B : Set X) : ↥(glueTrace A₁ A₂ B) → X := Subtype.val ∘ Subtype.val

omit [TopologicalSpace X] in
theorem range_glueVal {B : Set X} (hB : B ⊆ A₁ ∪ A₂) : range (glueVal A₁ A₂ B) = B := by
  ext x
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨⟨x, hB h⟩, h⟩, rfl⟩⟩

theorem isClosedEmbedding_glueVal (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) {B : Set X}
    (hB : IsClosed B) :
    IsClosedEmbedding (glueVal A₁ A₂ B) :=
  (hA₁.union hA₂).isClosedEmbedding_subtypeVal.comp
    (hB.preimage continuous_subtype_val).isClosedEmbedding_subtypeVal

/-- The squares of the Mayer–Vietoris sequence of `A₁ ∪ A₂` and the restrictions of pairs. -/
theorem pairMap_glueVal_pairRestrict {B : Set X} (hB : B ⊆ A₁ ∪ A₂)
    (x : cohomologyIn PUnit.{1} X (inter_subset_left : (A₁ ∪ A₂) ∩ Q ⊆ A₁ ∪ A₂) M n) :
    (pairMap M Q n (continuous_subtype_val.comp continuous_subtype_val)
        (fun y => y.2 : ∀ y, glueVal A₁ A₂ B y ∈ B)).hom ((pairRestrict M Q n hB).hom x) =
      (cohomologyInMap .rel M n continuous_subtype_val (punit_equivariant _)
        (subset_univ (Subtype.val ⁻¹' glueTrace A₁ A₂ Q : Set ↥(glueTrace A₁ A₂ B)))
        (subset_univ (glueTrace A₁ A₂ Q)) (fun _ _ => trivial) (fun _ h => h)).hom
        ((pairMap M Q n continuous_subtype_val (fun y => y.2)).hom x) := by
  rw [pairMap_pairRestrict]
  exact pairMap_comp M Q n continuous_subtype_val continuous_subtype_val
    (S := A₁ ∪ A₂) (fun y => y.2) x

/-- The squares of `i^*` and the maps of the inclusions. -/
theorem cohomologyInMap_cohomologyToIn {Y Y' : Type u} [TopologicalSpace Y]
    [TopologicalSpace Y'] {k : Y' → Y} (hk : Continuous k) {B : Set Y}
    (w : cohomology PUnit.{1} Y B M n) :
    (cohomologyInMap .rel M n hk (punit_equivariant _) (subset_univ (k ⁻¹' B)) (subset_univ B)
        (fun _ _ => trivial) (fun _ h => h)).hom
        ((cohomologyToIn PUnit.{1} .rel (subset_univ B) M n).hom w) =
      (cohomologyToIn PUnit.{1} .rel (subset_univ (k ⁻¹' B)) M n).hom
        ((cohomologyMap .rel M n hk (punit_equivariant _) (fun _ h => h)).hom w) := by
  have e := cohomologyMap_comp_cohomologyToIn (k := .rel) (M := M) (n := n) hk
    (punit_equivariant _) (hBA := subset_univ (k ⁻¹' B)) (hBA' := subset_univ B)
    (fun _ _ => trivial) (fun _ h => h)
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) w).symm

variable [T2Space X]

/-- `pairMap` along a closed embedding onto `S` is bijective. -/
theorem bijective_pairMap {Y : Type u} [TopologicalSpace Y] {g : Y → X}
    (hg : IsClosedEmbedding g) {S : Set X} (hS : range g = S) :
    Function.Bijective (pairMap M Q n hg.continuous
      (fun y => hS ▸ mem_range_self y : ∀ y, g y ∈ S)).hom :=
  bijective_cohomologyInMap_of_isClosedEmbedding M n hg hS inter_subset_left (by
    ext y
    exact ⟨fun h => h.2, fun h => ⟨hS ▸ mem_range_self y, h⟩⟩)

variable [ParacompactSpace X] (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
  (hQ : IsClosed Q)

include hA₁ hA₂ hQ in
/-- **Gluing classes of pairs** (the closed Mayer–Vietoris sequence): classes `x₁` of
`(A₁, A₁ ∩ Q)` and `x₂` of `(A₂, A₂ ∩ Q)` in `X` that agree on `A₁ ∩ A₂` are the restrictions of
a class of `(A₁ ∪ A₂, (A₁ ∪ A₂) ∩ Q)`. -/
theorem exists_pairRestrict_eq
    (x₁ : cohomologyIn PUnit.{1} X (inter_subset_left : A₁ ∩ Q ⊆ A₁) M n)
    (x₂ : cohomologyIn PUnit.{1} X (inter_subset_left : A₂ ∩ Q ⊆ A₂) M n)
    (h : (pairRestrict M Q n (inter_subset_left : A₁ ∩ A₂ ⊆ A₁)).hom x₁ =
      (pairRestrict M Q n (inter_subset_right : A₁ ∩ A₂ ⊆ A₂)).hom x₂) :
    ∃ x : cohomologyIn PUnit.{1} X (inter_subset_left : (A₁ ∪ A₂) ∩ Q ⊆ A₁ ∪ A₂) M n,
      (pairRestrict M Q n (subset_union_left : A₁ ⊆ A₁ ∪ A₂)).hom x = x₁ ∧
        (pairRestrict M Q n (subset_union_right : A₂ ⊆ A₁ ∪ A₂)).hom x = x₂ := by
  have hW := hA₁.union hA₂
  have := hW.isClosedEmbedding_subtypeVal.paracompactSpace
  have hC₁ : IsClosed (glueTrace A₁ A₂ A₁) := hA₁.preimage continuous_subtype_val
  have hC₂ : IsClosed (glueTrace A₁ A₂ A₂) := hA₂.preimage continuous_subtype_val
  have hQW : IsClosed (glueTrace A₁ A₂ Q) := hQ.preimage continuous_subtype_val
  have hcov : glueTrace A₁ A₂ A₁ ∪ glueTrace A₁ A₂ A₂ = univ := eq_univ_of_forall fun x => x.2
  have b₀ := bijective_pairMap M Q n hW.isClosedEmbedding_subtypeVal Subtype.range_coe
  have b₁ := bijective_pairMap M Q n (isClosedEmbedding_glueVal hA₁ hA₂ hA₁)
    (range_glueVal subset_union_left)
  have b₂ := bijective_pairMap M Q n (isClosedEmbedding_glueVal hA₁ hA₂ hA₂)
    (range_glueVal subset_union_right)
  have t₀ := (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_cohomologyToIn_univ PUnit.{1} .rel M n (glueTrace A₁ A₂ Q))
  have t₁ := (ConcreteCategory.isIso_iff_bijective _).1 (isIso_cohomologyToIn_univ PUnit.{1} .rel
    M n (Subtype.val ⁻¹' glueTrace A₁ A₂ Q : Set ↥(glueTrace A₁ A₂ A₁)))
  have t₂ := (ConcreteCategory.isIso_iff_bijective _).1 (isIso_cohomologyToIn_univ PUnit.{1} .rel
    M n (Subtype.val ⁻¹' glueTrace A₁ A₂ Q : Set ↥(glueTrace A₁ A₂ A₂)))
  have t₁₂ := (ConcreteCategory.isIso_iff_bijective _).1 (isIso_cohomologyToIn_univ PUnit.{1}
    .rel M n (Subtype.val ⁻¹' glueTrace A₁ A₂ Q :
      Set ↥(glueTrace A₁ A₂ A₁ ∩ glueTrace A₁ A₂ A₂)))
  obtain ⟨a₁, ha₁⟩ := t₁.2 ((pairMap M Q n (continuous_subtype_val.comp continuous_subtype_val)
    (fun y => y.2 : ∀ y, glueVal A₁ A₂ A₁ y ∈ A₁)).hom x₁)
  obtain ⟨a₂, ha₂⟩ := t₂.2 ((pairMap M Q n (continuous_subtype_val.comp continuous_subtype_val)
    (fun y => y.2 : ∀ y, glueVal A₁ A₂ A₂ y ∈ A₂)).hom x₂)
  have hc₁₂ : Continuous fun y : ↥(glueTrace A₁ A₂ A₁ ∩ glueTrace A₁ A₂ A₂) => y.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have s₁ : (cohomologyToIn PUnit.{1} .rel (subset_univ _) M n).hom
      ((cohomologyMap .rel M n (continuous_inclusion inter_subset_left) (fun _ _ => rfl)
        (A := (Subtype.val ⁻¹' glueTrace A₁ A₂ Q :
          Set ↥(glueTrace A₁ A₂ A₁ ∩ glueTrace A₁ A₂ A₂)))
        (B := (Subtype.val ⁻¹' glueTrace A₁ A₂ Q : Set ↥(glueTrace A₁ A₂ A₁)))
        fun _ h => h).hom a₁) =
      (pairMap M Q n hc₁₂ (fun y => y.2 :
        ∀ y : ↥(glueTrace A₁ A₂ A₁ ∩ glueTrace A₁ A₂ A₂), y.1.1 ∈ A₁ ∩ A₂)).hom
        ((pairRestrict M Q n (inter_subset_left : A₁ ∩ A₂ ⊆ A₁)).hom x₁) := by
    rw [← cohomologyInMap_cohomologyToIn M n (continuous_inclusion inter_subset_left) a₁, ha₁]
    exact (pairMap_comp M Q n (continuous_subtype_val.comp continuous_subtype_val)
      (continuous_inclusion inter_subset_left) (S := A₁) (fun y => y.2) x₁).symm.trans
      (pairMap_pairRestrict M Q n hc₁₂ inter_subset_left (fun y => y.2) x₁).symm
  have s₂ : (cohomologyToIn PUnit.{1} .rel (subset_univ _) M n).hom
      ((cohomologyMap .rel M n (continuous_inclusion inter_subset_right) (fun _ _ => rfl)
        (A := (Subtype.val ⁻¹' glueTrace A₁ A₂ Q :
          Set ↥(glueTrace A₁ A₂ A₁ ∩ glueTrace A₁ A₂ A₂)))
        (B := (Subtype.val ⁻¹' glueTrace A₁ A₂ Q : Set ↥(glueTrace A₁ A₂ A₂)))
        fun _ h => h).hom a₂) =
      (pairMap M Q n hc₁₂ (fun y => y.2 :
        ∀ y : ↥(glueTrace A₁ A₂ A₁ ∩ glueTrace A₁ A₂ A₂), y.1.1 ∈ A₁ ∩ A₂)).hom
        ((pairRestrict M Q n (inter_subset_right : A₁ ∩ A₂ ⊆ A₂)).hom x₂) := by
    rw [← cohomologyInMap_cohomologyToIn M n (continuous_inclusion inter_subset_right) a₂, ha₂]
    exact (pairMap_comp M Q n (continuous_subtype_val.comp continuous_subtype_val)
      (continuous_inclusion inter_subset_right) (S := A₂) (fun y => y.2) x₂).symm.trans
      (pairMap_pairRestrict M Q n hc₁₂ inter_subset_right (fun y => y.2) x₂).symm
  have hfrom : mvFromProd (glueTrace A₁ A₂ Q) (glueTrace A₁ A₂ A₁) (glueTrace A₁ A₂ A₂) M n
      (a₁, a₂) = 0 := by
    simp only [mvFromProd, LinearMap.coprod_apply, LinearMap.neg_apply]
    rw [← sub_eq_add_neg, sub_eq_zero]
    apply t₁₂.1
    rw [s₁, s₂, h]
  obtain ⟨w, hw⟩ := (exact_mvToProd_mvFromProd hQW hC₁ hC₂ hcov M n (a₁, a₂)).1 hfrom
  obtain ⟨x, hx⟩ := b₀.2 ((cohomologyToIn PUnit.{1} .rel (subset_univ _) M n).hom w)
  refine ⟨x, b₁.1 ?_, b₂.1 ?_⟩
  · rw [pairMap_glueVal_pairRestrict, hx, cohomologyInMap_cohomologyToIn, ← ha₁]
    exact congrArg _ (congrArg Prod.fst hw)
  · rw [pairMap_glueVal_pairRestrict, hx, cohomologyInMap_cohomologyToIn, ← ha₂]
    exact congrArg _ (congrArg Prod.snd hw)

include hA₁ hA₂ hQ in
/-- **Uniqueness of glued classes** (the closed Mayer–Vietoris sequence): a class of degree
`m + 1` of `(A₁ ∪ A₂, (A₁ ∪ A₂) ∩ Q)` in `X` whose restrictions to `A₁` and `A₂` vanish is zero
when `Ȟᵐ_X(A₁ ∩ A₂, A₁ ∩ A₂ ∩ Q; M) = 0`. -/
theorem eq_zero_of_pairRestrict_eq_zero {m : ℕ}
    (hsub : Subsingleton (cohomologyIn PUnit.{1} X
      (inter_subset_left : (A₁ ∩ A₂) ∩ Q ⊆ A₁ ∩ A₂) M m))
    (x : cohomologyIn PUnit.{1} X (inter_subset_left : (A₁ ∪ A₂) ∩ Q ⊆ A₁ ∪ A₂) M (m + 1))
    (h₁ : (pairRestrict M Q (m + 1) (subset_union_left : A₁ ⊆ A₁ ∪ A₂)).hom x = 0)
    (h₂ : (pairRestrict M Q (m + 1) (subset_union_right : A₂ ⊆ A₁ ∪ A₂)).hom x = 0) :
    x = 0 := by
  have hW := hA₁.union hA₂
  have := hW.isClosedEmbedding_subtypeVal.paracompactSpace
  have hC₁ : IsClosed (glueTrace A₁ A₂ A₁) := hA₁.preimage continuous_subtype_val
  have hC₂ : IsClosed (glueTrace A₁ A₂ A₂) := hA₂.preimage continuous_subtype_val
  have hQW : IsClosed (glueTrace A₁ A₂ Q) := hQ.preimage continuous_subtype_val
  have hcov : glueTrace A₁ A₂ A₁ ∪ glueTrace A₁ A₂ A₂ = univ := eq_univ_of_forall fun x => x.2
  have b₀ := bijective_pairMap M Q (m + 1) hW.isClosedEmbedding_subtypeVal Subtype.range_coe
  have b₁₂ := bijective_pairMap M Q m
    (hW.isClosedEmbedding_subtypeVal.comp (hC₁.inter hC₂).isClosedEmbedding_subtypeVal)
    (S := A₁ ∩ A₂) (by
      ext x
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨⟨x, Or.inl h.1⟩, h⟩, rfl⟩⟩)
  have t₀ := (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_cohomologyToIn_univ PUnit.{1} .rel M (m + 1) (glueTrace A₁ A₂ Q))
  have t₁ := (ConcreteCategory.isIso_iff_bijective _).1 (isIso_cohomologyToIn_univ PUnit.{1} .rel
    M (m + 1) (Subtype.val ⁻¹' glueTrace A₁ A₂ Q : Set ↥(glueTrace A₁ A₂ A₁)))
  have t₂ := (ConcreteCategory.isIso_iff_bijective _).1 (isIso_cohomologyToIn_univ PUnit.{1} .rel
    M (m + 1) (Subtype.val ⁻¹' glueTrace A₁ A₂ Q : Set ↥(glueTrace A₁ A₂ A₂)))
  have t₁₂ := (ConcreteCategory.isIso_iff_bijective _).1 (isIso_cohomologyToIn_univ PUnit.{1}
    .rel M m (Subtype.val ⁻¹' glueTrace A₁ A₂ Q :
      Set ↥(glueTrace A₁ A₂ A₁ ∩ glueTrace A₁ A₂ A₂)))
  have : Subsingleton (cohomology PUnit.{1} ↥(glueTrace A₁ A₂ A₁ ∩ glueTrace A₁ A₂ A₂)
      (Subtype.val ⁻¹' glueTrace A₁ A₂ Q) M m) :=
    have := b₁₂.2.subsingleton
    t₁₂.1.subsingleton
  obtain ⟨w, hw⟩ := t₀.2 ((pairMap M Q (m + 1) continuous_subtype_val
    (fun y => y.2 : ∀ y : ↥(A₁ ∪ A₂), y.1 ∈ A₁ ∪ A₂)).hom x)
  have hw0 : mvToProd (glueTrace A₁ A₂ Q) (glueTrace A₁ A₂ A₁) (glueTrace A₁ A₂ A₂) M (m + 1) w =
      0 := by
    refine Prod.ext (t₁.1 ?_) (t₂.1 ?_)
    · rw [Prod.fst_zero, map_zero]
      change (cohomologyToIn PUnit.{1} .rel (subset_univ _) M (m + 1)).hom
        ((cohomologyMap .rel M (m + 1) continuous_subtype_val (punit_equivariant _)
          (fun _ h => h)).hom w) = 0
      rw [← cohomologyInMap_cohomologyToIn, hw,
        ← pairMap_glueVal_pairRestrict M Q (m + 1) (subset_union_left : A₁ ⊆ A₁ ∪ A₂), h₁,
        map_zero]
    · rw [Prod.snd_zero, map_zero]
      change (cohomologyToIn PUnit.{1} .rel (subset_univ _) M (m + 1)).hom
        ((cohomologyMap .rel M (m + 1) continuous_subtype_val (punit_equivariant _)
          (fun _ h => h)).hom w) = 0
      rw [← cohomologyInMap_cohomologyToIn, hw,
        ← pairMap_glueVal_pairRestrict M Q (m + 1) (subset_union_right : A₂ ⊆ A₁ ∪ A₂), h₂,
        map_zero]
  obtain ⟨z, hz⟩ := (exact_mvConnecting_mvToProd hQW hC₁ hC₂ hcov M m w).1 hw0
  rw [Subsingleton.elim z 0, map_zero] at hz
  apply b₀.1
  rw [← hw, ← hz, map_zero, map_zero]

end TopComb.Cech
