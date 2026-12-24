module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.RotationPairs

/-!
# The Wang sequence of a pair of mapping tori

Let `Y` be a mapping torus with fibre `X` and monodromy `θ`, let `A ⊆ X` be invariant and let `B` be
the part of `Y` over `A`. The Mayer–Vietoris sequence of the cover of `Y` by two strips gives the
exact sequence

`Hⁿ(X, A) → Hⁿ(X, A) → Hⁿ⁺¹(Y, B) → Hⁿ⁺¹(X, A) → Hⁿ⁺¹(X, A)`

in which the outer maps are `θ^* - 1` and the third map is the restriction to a fibre. For
`Y = (X × S¹)/(ℤ/p)` it is the analogue for finite cyclic groups of the statement `(X × S¹)/S¹ = X`,
used for (6.4) in T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.6, p. 219.

* `TopComb.MappingTorus.exists_mayerVietoris_pair`: the Mayer–Vietoris sequence of pairs;
* `TopComb.MappingTorus.Presentation.exists_wang_sequence`: the exact sequence.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti TopComb.PairLocalization

namespace TopComb.MappingTorus

variable {k : Type} [CommRing k] (M : ModuleCat.{0} k)
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The Mayer–Vietoris sequence -/

/-- An element of a biproduct is determined by its components. -/
theorem biprod_ext {P Q : ModuleCat.{0} k} {z z' : ↑(P ⊞ Q)}
    (h₁ : (biprod.fst : P ⊞ Q ⟶ P) z = (biprod.fst : P ⊞ Q ⟶ P) z')
    (h₂ : (biprod.snd : P ⊞ Q ⟶ Q) z = (biprod.snd : P ⊞ Q ⟶ Q) z') : z = z' := by
  have h (w : ↑(P ⊞ Q)) : (biprod.inl : P ⟶ P ⊞ Q) ((biprod.fst : P ⊞ Q ⟶ P) w) +
      (biprod.inr : Q ⟶ P ⊞ Q) ((biprod.snd : P ⊞ Q ⟶ Q) w) = w :=
    ConcreteCategory.congr_hom (biprod.total (X := P) (Y := Q)) w
  rw [← h z, ← h z', h₁, h₂]

/-- The element of a biproduct with given components. -/
theorem exists_biprod {P Q : ModuleCat.{0} k} (u : P) (v : Q) : ∃ z : ↑(P ⊞ Q),
    (biprod.fst : P ⊞ Q ⟶ P) z = u ∧ (biprod.snd : P ⊞ Q ⟶ Q) z = v :=
  ⟨(biprod.inl : P ⟶ P ⊞ Q) u + (biprod.inr : Q ⟶ P ⊞ Q) v, by simp, by simp⟩

/-- The inclusion of pairs of subsets. -/
abbrev pairIncl {S W S' W' : Set Y} (h : S ⊆ W) (h' : S' ⊆ W') (hW : W ⊆ W') (hS : S ⊆ S') :
    TopPair.ofInclusion (X := TopCat.of Y) h ⟶ TopPair.ofInclusion (X := TopCat.of Y) h' :=
  TopPair.ofInclusionMap h h' (ContinuousMap.inclusion hW) fun _ hx ↦ hS hx

/-- **The Mayer–Vietoris sequence** of the pairs `(U, C)` and `(V, D)`, for open sets `U`, `V` and
relatively open subsets `C`, `D`, with the maps `x ↦ (x|U, x|V)` and `(u, v) ↦ u| - v|`. -/
theorem exists_mayerVietoris_pair {U V C D W W' S S' : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    (hC : C ⊆ U) (hD : D ⊆ V) (hS : S ⊆ W) (hS' : S' ⊆ W') (e₁ : W = U ∪ V) (e₂ : S = C ∪ D)
    (e₃ : W' = U ∩ V) (e₄ : S' = C ∩ D) (hoC : IsOpen ((↑) ⁻¹' C : Set ↥(C ∪ D)))
    (hoD : IsOpen ((↑) ⁻¹' D : Set ↥(C ∪ D))) :
    (∀ n (u : R M (TopPair.ofInclusion (X := TopCat.of Y) hC) n)
        (v : R M (TopPair.ofInclusion (X := TopCat.of Y) hD) n),
      rel M (pairIncl hS' hC (e₃.trans_subset inter_subset_left)
          (e₄.trans_subset inter_subset_left)) n u =
        rel M (pairIncl hS' hD (e₃.trans_subset inter_subset_right)
          (e₄.trans_subset inter_subset_right)) n v →
      ∃ x : R M (TopPair.ofInclusion (X := TopCat.of Y) hS) n,
        rel M (pairIncl hC hS (subset_union_left.trans_eq e₁.symm)
          (subset_union_left.trans_eq e₂.symm)) n x = u ∧
        rel M (pairIncl hD hS (subset_union_right.trans_eq e₁.symm)
          (subset_union_right.trans_eq e₂.symm)) n x = v) ∧
    (∀ x : R M (TopPair.ofInclusion (X := TopCat.of Y) hS) 0,
      rel M (pairIncl hC hS (subset_union_left.trans_eq e₁.symm)
          (subset_union_left.trans_eq e₂.symm)) 0 x = 0 →
        rel M (pairIncl hD hS (subset_union_right.trans_eq e₁.symm)
          (subset_union_right.trans_eq e₂.symm)) 0 x = 0 → x = 0) ∧
    ∀ n, ∃ δ : R M (TopPair.ofInclusion (X := TopCat.of Y) hS') n →ₗ[k]
        R M (TopPair.ofInclusion (X := TopCat.of Y) hS) (n + 1),
      (∀ x, rel M (pairIncl hC hS (subset_union_left.trans_eq e₁.symm)
          (subset_union_left.trans_eq e₂.symm)) (n + 1) x = 0 →
        rel M (pairIncl hD hS (subset_union_right.trans_eq e₁.symm)
          (subset_union_right.trans_eq e₂.symm)) (n + 1) x = 0 → ∃ y, δ y = x) ∧
      (∀ y, rel M (pairIncl hC hS (subset_union_left.trans_eq e₁.symm)
          (subset_union_left.trans_eq e₂.symm)) (n + 1) (δ y) = 0) ∧
      ∀ y, δ y = 0 ↔ ∃ u v, rel M (pairIncl hS' hC (e₃.trans_subset inter_subset_left)
          (e₄.trans_subset inter_subset_left)) n u -
        rel M (pairIncl hS' hD (e₃.trans_subset inter_subset_right)
          (e₄.trans_subset inter_subset_right)) n v = y := by
  subst e₁ e₂ e₃ e₄
  have hU' : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)) := hU.preimage continuous_subtype_val
  have hV' : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)) := hV.preimage continuous_subtype_val
  let R₀ := ModuleCat.of k k
  let P := TopPair.ofInclusion (X := TopCat.of Y) hC
  let Q := TopPair.ofInclusion (X := TopCat.of Y) hD
  let α (n) := TopCat.singularCohomologyPairMayerVietorisToBiprod (X := TopCat.of Y) R₀ k M hC hD n
  let β (n) :=
    TopCat.singularCohomologyPairMayerVietorisFromBiprod (X := TopCat.of Y) R₀ k M hC hD n
  have hβ (n) (z : ↑(P.singularCohomology R₀ k M n ⊞ Q.singularCohomology R₀ k M n)) :
      β n z = rel M (pairIncl (inter_subset_inter hC hD) hC inter_subset_left inter_subset_left) n
            ((biprod.fst : P.singularCohomology R₀ k M n ⊞ Q.singularCohomology R₀ k M n ⟶ _) z) -
          rel M (pairIncl (inter_subset_inter hC hD) hD inter_subset_right inter_subset_right) n
            ((biprod.snd : P.singularCohomology R₀ k M n ⊞ Q.singularCohomology R₀ k M n ⟶ _)
              z) := by
    have he : β n = biprod.fst ≫ TopPair.singularCohomologyMap (pairIncl
          (inter_subset_inter hC hD) hC inter_subset_left inter_subset_left) n -
        biprod.snd ≫ TopPair.singularCohomologyMap (pairIncl (inter_subset_inter hC hD) hD
          inter_subset_right inter_subset_right) n := by
      apply biprod.hom_ext' <;> simp [β]
    exact ConcreteCategory.congr_hom he z
  have h₁ (n x) : (biprod.fst : P.singularCohomology R₀ k M n ⊞ Q.singularCohomology R₀ k M n ⟶ _)
      (α n x) = rel M (pairIncl hC (union_subset_union hC hD) subset_union_left subset_union_left)
        n x :=
    ConcreteCategory.congr_hom
      (TopCat.singularCohomologyPairMayerVietorisToBiprod_fst R₀ k M hC hD n) x
  have h₂ (n x) : (biprod.snd : P.singularCohomology R₀ k M n ⊞ Q.singularCohomology R₀ k M n ⟶ _)
      (α n x) = rel M (pairIncl hD (union_subset_union hC hD) subset_union_right subset_union_right)
        n x :=
    ConcreteCategory.congr_hom
      (TopCat.singularCohomologyPairMayerVietorisToBiprod_snd R₀ k M hC hD n) x
  refine ⟨fun n u v h ↦ ?_, fun x hx hx' ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨z, rfl, rfl⟩ := exists_biprod u v
    have hz : β n z = 0 := (hβ n z).trans (sub_eq_zero.2 h)
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (TopCat.singularCohomologyPairMayerVietoris_exact₂ (X := TopCat.of Y) R₀ k M hC hD
        hU' hV' hoC hoD n) z hz
    have hx' : α n x = z := hx
    exact ⟨x, (h₁ n x).symm.trans (hx' ▸ rfl), (h₂ n x).symm.trans (hx' ▸ rfl)⟩
  · have := TopCat.mono_singularCohomologyPairMayerVietorisToBiprod_zero (X := TopCat.of Y) R₀ k M
      hC hD hU' hV' hoC hoD
    refine (ModuleCat.mono_iff_injective (α 0)).1 this ((biprod_ext ?_ ?_).trans (map_zero _).symm)
    · exact ((h₁ 0 x).trans hx).trans (map_zero _).symm
    · exact ((h₂ 0 x).trans hx').trans (map_zero _).symm
  · let δ := TopCat.singularCohomologyPairMayerVietorisδ (X := TopCat.of Y) R₀ k M hC hD
      hU' hV' hoC hoD n (n + 1) rfl
    refine ⟨δ.hom, fun x hx hx' ↦ ?_, fun y ↦ ?_, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩⟩
    · refine (ShortComplex.moduleCat_exact_iff _).1
        (TopCat.singularCohomologyPairMayerVietoris_exact₁ (X := TopCat.of Y) R₀ k M hC hD
          hU' hV' hoC hoD n (n + 1) rfl) x (biprod_ext ?_ ?_)
      · exact ((h₁ _ x).trans hx).trans (map_zero _).symm
      · exact ((h₂ _ x).trans hx').trans (map_zero _).symm
    · have h := ConcreteCategory.congr_hom (TopCat.singularCohomologyPairMayerVietorisδ_toBiprod
        (X := TopCat.of Y) R₀ k M hC hD hU' hV' hoC hoD n (n + 1) rfl) y
      have h' : α (n + 1) (δ y) = 0 := h
      refine (h₁ _ _).symm.trans ?_
      rw [h', map_zero]
    · obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1
        (TopCat.singularCohomologyPairMayerVietoris_exact₃ (X := TopCat.of Y) R₀ k M hC hD
          hU' hV' hoC hoD n (n + 1) rfl) y hy
      exact ⟨_, _, (hβ n z).symm.trans hz⟩
    · rintro ⟨u, v, rfl⟩
      obtain ⟨z, rfl, rfl⟩ := exists_biprod u v
      refine (congrArg δ (hβ n z).symm).trans ?_
      exact ConcreteCategory.congr_hom (TopCat.singularCohomologyPairMayerVietorisFromBiprod_δ
        (X := TopCat.of Y) R₀ k M hC hD hU' hV' hoC hoD n (n + 1) rfl) z

/-! ### Slices -/

namespace Presentation

variable (p : Presentation X Y) {A : Set X} {B : Set Y}
  (hB : ∀ (x : X) (t : ℝ), p.proj (x, t) ∈ B ↔ x ∈ A)

/-- The fibre `x ↦ [x, t]` as a map of pairs `(X, A) → (W, W ∩ B)`. -/
def slice (W : Set Y) (t : ℝ) (h : ∀ x, p.proj (x, t) ∈ W) :
    TopPair.ofSubset (X := TopCat.of X) A ⟶ pairOn B W :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ ⟨p.proj (x, t), h x⟩,
      (p.continuous.comp (by fun_prop : Continuous fun x : X ↦ (x, t))).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨p.proj (x, t), h x, (hB x t).2 x.2⟩,
      (p.continuous.comp (by fun_prop : Continuous fun x : A ↦ ((x : X), t))).subtype_mk _⟩) rfl

/-- The fibres over the times `t ∈ (a, b)` lie in the strip. -/
theorem proj_mem_strip {a b t : ℝ} (ht : t ∈ Ioo a b) (x : X) : p.proj (x, t) ∈ p.strip a b :=
  ⟨(x, ⟨t, ht⟩), rfl⟩

/-- **The cohomology of a strip**: all fibres over times in the interval induce the same isomorphism
onto the cohomology of `(X, A)`. -/
theorem exists_strip_equiv {a b : ℝ} (hab : a < b) (h : b ≤ a + 1) (n : ℕ) :
    ∃ e : R M (pairOn B (p.strip a b)) n ≃ₗ[k] R M (TopPair.ofSubset (X := TopCat.of X) A) n,
      ∀ (t : ℝ) (ht : t ∈ Ioo a b) x,
        rel M (p.slice hB _ t (p.proj_mem_strip ht)) n x = e x := by
  have : ContractibleSpace (Ioo a b) :=
    (convex_Ioo a b).contractibleSpace (nonempty_Ioo.mpr hab)
  let e := (p.stripHomeomorph h).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible X (Ioo a b))
  let e' := (p.stripPartHomeomorph hB h).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible A (Ioo a b))
  let c : C(p.strip a b, X) := ContinuousMap.fst.comp (p.stripHomeomorph h).toHomotopyEquiv.toFun
  let c' : C(↥(p.strip a b ∩ B), A) :=
    ContinuousMap.fst.comp (p.stripPartHomeomorph hB h).toHomotopyEquiv.toFun
  have he : e.toFun = c :=
    congrArg (ContinuousMap.comp · (p.stripHomeomorph h).toHomotopyEquiv.toFun)
      (ContinuousMap.HomotopyEquiv.prodContractible_toFun (X := X) (Y := Ioo a b))
  have he' : e'.toFun = c' :=
    congrArg (ContinuousMap.comp · (p.stripPartHomeomorph hB h).toHomotopyEquiv.toFun)
      (ContinuousMap.HomotopyEquiv.prodContractible_toFun (X := A) (Y := Ioo a b))
  let f : pairOn B (p.strip a b) ⟶ TopPair.ofSubset (X := TopCat.of X) A :=
    TopPair.ofHom (TopCat.ofHom c) (TopCat.ofHom c') rfl
  have hc (m : ℕ) : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M)
      (TopCat.ofHom c) m) := he ▸ e.isIso_singularCohomologyMap _ k M m
  have hc' (m : ℕ) : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M)
      (TopCat.ofHom c') m) := he' ▸ e'.isIso_singularCohomologyMap _ k M m
  have : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M) f n) :=
    TopPair.isIso_singularCohomologyMap_of_forall_isIso f hc hc' n
  let i := asIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M) f n)
  refine ⟨i.symm.toLinearEquiv, fun t ht x ↦ ?_⟩
  have h₁ : p.slice hB _ t (p.proj_mem_strip ht) ≫ f = 𝟙 _ := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ ?_)
    exact congrArg Prod.fst
      ((p.isOpenEmbedding_chart h).isEmbedding.toHomeomorph.symm_apply_apply (x, ⟨t, ht⟩))
  obtain ⟨y, rfl⟩ := i.toLinearEquiv.surjective x
  refine Eq.trans ?_ (i.toLinearEquiv.symm_apply_apply y).symm
  have h₂ : i.hom ≫ TopPair.singularCohomologyMap (p.slice hB _ t (p.proj_mem_strip ht)) n =
      𝟙 _ := by
    refine (TopPair.singularCohomologyMap_comp _ _ n).symm.trans ?_
    rw [h₁, TopPair.singularCohomologyMap_id]
  exact ConcreteCategory.congr_hom h₂ y

omit [TopologicalSpace X] in
/-- The part of an open set over `B` is relatively open. -/
theorem isOpen_part {U : Set Y} (hU : IsOpen U) (B : Set Y) {V : Set Y} (C : Set Y)
    (h : V = U ∩ B ∪ C) (hC : C ⊆ B) : IsOpen ((↑) ⁻¹' (U ∩ B) : Set ↥V) := by
  have he : ((↑) ⁻¹' (U ∩ B) : Set ↥V) = (↑) ⁻¹' U := by
    ext x
    exact ⟨And.left, fun h' ↦ ⟨h', (h ▸ x.2 : (x : Y) ∈ U ∩ B ∪ C).elim And.right (hC ·)⟩⟩
  rw [he]
  exact hU.preimage continuous_subtype_val

/-- The restriction to a fibre factors through the subsets which contain it. -/
theorem slice_incl {W W' : Set Y} (hW : W ⊆ W') (t : ℝ) (h : ∀ x, p.proj (x, t) ∈ W) (n : ℕ)
    (x : R M (pairOn B W') n) :
    rel M (p.slice hB W t h) n (rel M (pairIncl inter_subset_left inter_subset_left hW
      (inter_subset_inter_left B hW)) n x) = rel M (p.slice hB W' t fun x ↦ hW (h x)) n x := by
  have he : p.slice hB W t h ≫ pairIncl inter_subset_left inter_subset_left hW
      (inter_subset_inter_left B hW) = p.slice hB W' t fun x ↦ hW (h x) :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ TopPair.ofInclusionMap_fst_apply _ _ _)
  rw [← he]
  exact (ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp _ _ n) x).symm

/-- The overlap of the two strips which cover `Y`. -/
abbrev overlapStrip : Set Y := p.strip 0 1 ∩ p.strip (-(1/2)) (1/2)

/-- The first component of the overlap. -/
theorem left_subset : p.strip 0 (1/2) ⊆ p.overlapStrip :=
  subset_union_left.trans_eq p.overlap

/-- The second component of the overlap. -/
theorem right_subset : p.strip (1/2) 1 ⊆ p.overlapStrip :=
  subset_union_right.trans_eq p.overlap

/-- The fibre at `1/4` lies in the overlap. -/
theorem quarter_mem (x : X) : p.proj (x, 1/4) ∈ p.overlapStrip :=
  p.left_subset (p.proj_mem_strip ⟨by norm_num, by norm_num⟩ x)

/-- The fibre at `3/4` lies in the overlap. -/
theorem three_quarters_mem (x : X) : p.proj (x, 3/4) ∈ p.overlapStrip :=
  p.right_subset (p.proj_mem_strip ⟨by norm_num, by norm_num⟩ x)

/-- **The cohomology of the overlap**: the restrictions to the fibres at `1/4` and `3/4` give an
isomorphism onto the sum of two copies of the cohomology of `(X, A)`. -/
theorem overlap_bijective (n : ℕ) :
    (∀ x : R M (pairOn B p.overlapStrip) n,
      rel M (p.slice hB _ (1/4) p.quarter_mem) n x = 0 →
        rel M (p.slice hB _ (3/4) p.three_quarters_mem) n x = 0 → x = 0) ∧
    ∀ a b, ∃ x : R M (pairOn B p.overlapStrip) n,
      rel M (p.slice hB _ (1/4) p.quarter_mem) n x = a ∧
        rel M (p.slice hB _ (3/4) p.three_quarters_mem) n x = b := by
  have ho : ∀ a b, b ≤ a + 1 → IsOpen (p.strip a b) :=
    fun _ _ h ↦ (p.isOpenEmbedding_chart h).isOpen_range
  have h₀ : (∅ : Set Y) = p.strip 0 (1/2) ∩ p.strip (1/2) 1 := p.disjoint.inter_eq.symm
  have h₁ : (∅ : Set Y) = p.strip 0 (1/2) ∩ B ∩ (p.strip (1/2) 1 ∩ B) := by
    rw [← inter_inter_distrib_right, ← h₀, empty_inter]
  have hS : p.overlapStrip ∩ B = p.strip 0 (1/2) ∩ B ∪ p.strip (1/2) 1 ∩ B := by
    rw [← union_inter_distrib_right, p.overlap]
  obtain ⟨h₂, h₃, h₄⟩ := exists_mayerVietoris_pair M (ho 0 (1/2) (by norm_num))
    (ho (1/2) 1 (by norm_num)) inter_subset_left inter_subset_left
    (inter_subset_left : p.overlapStrip ∩ B ⊆ _) (empty_subset ∅) p.overlap.symm hS h₀ h₁
    (isOpen_part (ho 0 (1/2) (by norm_num)) B _ rfl inter_subset_right)
    (isOpen_part (ho (1/2) 1 (by norm_num)) B _ (union_comm _ _) inter_subset_right)
  have hs (n) : Subsingleton
      (R M (TopPair.ofInclusion (X := TopCat.of Y) (empty_subset (∅ : Set Y))) n) := by
    have : IsEmpty (∅ : Set Y) := ⟨fun x ↦ x.2⟩
    exact ModuleCat.subsingleton_of_isZero (@isZero_of_isEmpty _ _ M
      (TopPair.ofInclusion (X := TopCat.of Y) (empty_subset (∅ : Set Y))) this this n)
  obtain ⟨e₁, he₁⟩ := p.exists_strip_equiv M hB (a := 0) (b := 1/2) (by norm_num) (by norm_num) n
  obtain ⟨e₂, he₂⟩ := p.exists_strip_equiv M hB (a := 1/2) (b := 1) (by norm_num) (by norm_num) n
  have h₁' (x) := (he₁ (1/4) ⟨by norm_num, by norm_num⟩ _).symm.trans
    (p.slice_incl M hB p.left_subset (1/4) (p.proj_mem_strip ⟨by norm_num, by norm_num⟩) n x)
  have h₂' (x) := (he₂ (3/4) ⟨by norm_num, by norm_num⟩ _).symm.trans
    (p.slice_incl M hB p.right_subset (3/4) (p.proj_mem_strip ⟨by norm_num, by norm_num⟩) n x)
  constructor
  · intro x hx hx'
    have h₅ := e₁.map_eq_zero_iff.1 ((h₁' x).trans hx)
    have h₆ := e₂.map_eq_zero_iff.1 ((h₂' x).trans hx')
    cases n with
    | zero => exact h₃ x h₅ h₆
    | succ n =>
      obtain ⟨δ, h₇, -, -⟩ := h₄ n
      obtain ⟨y, rfl⟩ := h₇ x h₅ h₆
      rw [(hs n).elim y 0, map_zero]
  · intro a b
    obtain ⟨x, hx, hx'⟩ := h₂ n (e₁.symm a) (e₂.symm b) ((hs n).elim _ _)
    exact ⟨x, (h₁' x).symm.trans ((congrArg e₁ hx).trans (e₁.apply_symm_apply a)),
      (h₂' x).symm.trans ((congrArg e₂ hx').trans (e₂.apply_symm_apply b))⟩

/-- The operator `θ^* - 1` on `Hⁿ(X, A)` for a map `θ` of `X` which maps `A` to itself. -/
def deviation (θ : C(X, X)) (hA : ∀ x ∈ A, θ x ∈ A) (n : ℕ) :
    Module.End k (R M (TopPair.ofSubset (X := TopCat.of X) A) n) :=
  rel M (TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of X) (B := A) (B' := A)
    (TopCat.ofHom θ) hA) n - 1

/-- **The Wang sequence**: let `θ` be the monodromy, `[θ x, t - 1] = [x, t]`. Then there is an exact
sequence `Hⁿ(X, A) → Hⁿ(X, A) → Hⁿ⁺¹(Y, B) → Hⁿ⁺¹(X, A) → Hⁿ⁺¹(X, A)` whose outer maps are
`θ^* - 1`, and it begins with `0 → H⁰(Y, B) → H⁰(X, A) → H⁰(X, A)`. -/
theorem exists_wang_sequence (θ : C(X, X)) (hθ : ∀ x t, p.proj (θ x, t - 1) = p.proj (x, t))
    (hA : ∀ x ∈ A, θ x ∈ A) :
    (∀ n, Function.Exact (rel M (p.slice hB univ (1/4) fun _ ↦ mem_univ _) n)
      (deviation M θ hA n)) ∧
    Function.Injective (rel M (p.slice hB univ (1/4) fun _ ↦ mem_univ _) 0) ∧
    ∀ n, ∃ β : R M (TopPair.ofSubset (X := TopCat.of X) A) n →ₗ[k]
        R M (pairOn B (univ : Set Y)) (n + 1),
      Function.Exact (deviation M θ hA n) β ∧
      Function.Exact β (rel M (p.slice hB univ (1/4) fun _ ↦ mem_univ _) (n + 1)) := by
  have ho : ∀ a b, b ≤ a + 1 → IsOpen (p.strip a b) :=
    fun _ _ h ↦ (p.isOpenEmbedding_chart h).isOpen_range
  have hU := ho 0 1 (by norm_num)
  have hV := ho (-(1/2)) (1/2) (by norm_num)
  have hS : (univ : Set Y) ∩ B = p.strip 0 1 ∩ B ∪ p.strip (-(1/2)) (1/2) ∩ B := by
    rw [← union_inter_distrib_right, p.cover]
  obtain ⟨h₂, h₃, h₄⟩ := exists_mayerVietoris_pair M hU hV inter_subset_left inter_subset_left
    (inter_subset_left : (univ : Set Y) ∩ B ⊆ _) (inter_subset_left : p.overlapStrip ∩ B ⊆ _)
    p.cover.symm hS rfl (inter_inter_distrib_right _ _ _)
    (isOpen_part hU B _ rfl inter_subset_right)
    (isOpen_part hV B _ (union_comm _ _) inter_subset_right)
  let f : TopPair.ofSubset (X := TopCat.of X) A ⟶ TopPair.ofSubset (X := TopCat.of X) A :=
    TopPair.ofSubsetMap (TopCat.ofHom θ) hA
  let T (n) := rel M f n
  choose e₁ he₁ using p.exists_strip_equiv M hB (a := 0) (b := 1) (by norm_num) (by norm_num)
  choose e₂ he₂ using
    p.exists_strip_equiv M hB (a := -(1/2)) (b := 1/2) (by norm_num) (by norm_num)
  -- the restrictions to the fibre at `3/4` of the classes of the second strip
  have ht (W : Set Y) (h : ∀ x, p.proj (x, 3/4) ∈ W) (h' : ∀ x, p.proj (x, -(1/4)) ∈ W) (n x) :
      rel M (p.slice hB W (3/4) h) n x = T n (rel M (p.slice hB W (-(1/4)) h') n x) := by
    have he : p.slice hB W (3/4) h = f ≫ p.slice hB W (-(1/4)) h' := by
      refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ Subtype.ext ?_)
      refine (hθ x (3/4)).symm.trans ?_
      refine (congrArg (fun t : ℝ ↦ p.proj (θ x, t))
        (by norm_num : (3/4 : ℝ) - 1 = -(1/4))).trans ?_
      refine congrArg (fun y ↦ p.proj (y, -(1/4))) ?_
      exact (ConcreteCategory.congr_hom (TopPair.ofSubsetMap_fst (TopCat.ofHom θ) hA) x).symm
    rw [he]
    exact ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp _ _ n) x
  -- the restrictions of classes of the strips to the overlap
  have hu₁ (n u) := (p.slice_incl M hB (inter_subset_left : p.overlapStrip ⊆ _) (1/4)
    p.quarter_mem n u).trans (he₁ n (1/4) ⟨by norm_num, by norm_num⟩ u)
  have hu₂ (n u) := (p.slice_incl M hB (inter_subset_left : p.overlapStrip ⊆ _) (3/4)
    p.three_quarters_mem n u).trans (he₁ n (3/4) ⟨by norm_num, by norm_num⟩ u)
  have hv₁ (n v) := (p.slice_incl M hB (inter_subset_right : p.overlapStrip ⊆ _) (1/4)
    p.quarter_mem n v).trans (he₂ n (1/4) ⟨by norm_num, by norm_num⟩ v)
  have hv₂ (n v) := ((p.slice_incl M hB (inter_subset_right : p.overlapStrip ⊆ _) (3/4)
    p.three_quarters_mem n v).trans (ht _ _
      (p.proj_mem_strip ⟨by norm_num, by norm_num⟩) n v)).trans
        (congrArg (T n) (he₂ n (-(1/4)) ⟨by norm_num, by norm_num⟩ v))
  let s₁ (n) := rel M (p.slice hB _ (1/4) p.quarter_mem) n
  let s₂ (n) := rel M (p.slice hB _ (3/4) p.three_quarters_mem) n
  -- the restriction of a class of `Y` to the fibre at `1/4` through the two strips
  let s (n) := rel M (p.slice hB univ (1/4) fun _ ↦ mem_univ _) n
  have hx₁ (n x) := (he₁ n (1/4) ⟨by norm_num, by norm_num⟩ _).symm.trans
    (p.slice_incl M hB (subset_univ _) (1/4) (p.proj_mem_strip ⟨by norm_num, by norm_num⟩) n x)
  have hx₂ (n x) := (he₂ n (1/4) ⟨by norm_num, by norm_num⟩ _).symm.trans
    (p.slice_incl M hB (subset_univ _) (1/4) (p.proj_mem_strip ⟨by norm_num, by norm_num⟩) n x)
  have hx₃ (n x) : T n (s n x) = s n x := by
    have h₅ := (he₁ n (3/4) ⟨by norm_num, by norm_num⟩ _).symm.trans
      (p.slice_incl M hB (subset_univ _) (3/4) (p.proj_mem_strip ⟨by norm_num, by norm_num⟩) n x)
    have h₆ := (he₂ n (-(1/4)) ⟨by norm_num, by norm_num⟩ _).symm.trans
      (p.slice_incl M hB (subset_univ _) (-(1/4))
        (p.proj_mem_strip ⟨by norm_num, by norm_num⟩) n x)
    refine (congrArg (T n) ((hx₂ n x).symm.trans h₆)).trans ?_
    exact (ht univ (fun _ ↦ mem_univ _) (fun _ ↦ mem_univ _) n x).symm.trans
      (h₅.symm.trans (hx₁ n x))
  refine ⟨fun n w ↦ ⟨fun hw ↦ ?_, ?_⟩, ?_, fun n ↦ ?_⟩
  · have hw' : T n w = w := sub_eq_zero.1 hw
    obtain ⟨x, hx, -⟩ := h₂ n ((e₁ _).symm w) ((e₂ _).symm w) (by
      refine sub_eq_zero.1 ((p.overlap_bijective M hB n).1 _ ?_ ?_)
      · rw [map_sub]
        refine sub_eq_zero.2 ((hu₁ _ _).trans (Eq.trans ?_ (hv₁ _ _).symm))
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      · rw [map_sub]
        refine sub_eq_zero.2 ((hu₂ _ _).trans (Eq.trans ?_ (hv₂ _ _).symm))
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hw'])
    exact ⟨x, (hx₁ _ x).symm.trans ((congrArg (e₁ n) hx).trans ((e₁ n).apply_symm_apply w))⟩
  · rintro ⟨x, rfl⟩
    exact sub_eq_zero.2 (hx₃ n x)
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ h₃ x ?_ ?_
    · exact (e₁ _).map_eq_zero_iff.1 ((hx₁ _ x).trans hx)
    · exact (e₂ _).map_eq_zero_iff.1 ((hx₂ _ x).trans hx)
  obtain ⟨δ, hδ₁, hδ₂, hδ₃⟩ := h₄ n
  let E : R M (pairOn B p.overlapStrip) n ≃ₗ[k]
      R M (TopPair.ofSubset (X := TopCat.of X) A) n ×
        R M (TopPair.ofSubset (X := TopCat.of X) A) n :=
    LinearEquiv.ofBijective ((s₁ n).prod (s₂ n))
      ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ (p.overlap_bijective M hB n).1 x
        (congrArg Prod.fst hx) (congrArg Prod.snd hx), fun ⟨a, b⟩ ↦
          let ⟨x, h, h'⟩ := (p.overlap_bijective M hB n).2 a b
          ⟨x, Prod.ext h h'⟩⟩
  -- the classes with vanishing boundary
  have hK (w z) : δ (E.symm (w - z, w - T n z)) = 0 := by
    refine (hδ₃ _).2 ⟨(e₁ n).symm w, (e₂ n).symm z, E.injective ?_⟩
    rw [E.apply_symm_apply, map_sub]
    refine Prod.ext ?_ ?_
    · refine congrArg₂ (· - ·) ((hu₁ n _).trans ((e₁ n).apply_symm_apply w)) ?_
      exact (hv₁ n _).trans ((e₂ n).apply_symm_apply z)
    · refine congrArg₂ (· - ·) ((hu₂ n _).trans ((e₁ n).apply_symm_apply w)) ?_
      exact (hv₂ n _).trans (congrArg (T n) ((e₂ n).apply_symm_apply z))
  refine ⟨δ ∘ₗ E.symm.toLinearMap ∘ₗ LinearMap.inr k _ _, fun c ↦ ⟨fun hc ↦ ?_, ?_⟩,
    fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · obtain ⟨u, v, h⟩ := (hδ₃ _).1 hc
    have h' := (E.symm_apply_eq.1 h.symm)
    rw [map_sub] at h'
    have h₅ : (0 : R M (TopPair.ofSubset (X := TopCat.of X) A) n) = e₁ n u - e₂ n v :=
      (congrArg Prod.fst h').trans (congrArg₂ (· - ·) (hu₁ n u) (hv₁ n v))
    have h₆ : c = e₁ n u - T n (e₂ n v) :=
      (congrArg Prod.snd h').trans (congrArg₂ (· - ·) (hu₂ n u) (hv₂ n v))
    refine ⟨-e₂ n v, ?_⟩
    have h₇ : T n (-e₂ n v) - -e₂ n v = c := by
      rw [h₆, sub_eq_zero.1 h₅.symm, map_neg]
      abel
    exact h₇
  · rintro ⟨z, rfl⟩
    have h := hK (-z) (-z)
    have h' : ((0 : R M (TopPair.ofSubset (X := TopCat.of X) A) n), T n z - z) =
        (-z - -z, -z - T n (-z)) := by
      rw [map_neg]
      refine Prod.ext (by simp) ?_
      change T n z - z = -z - -T n z
      abel
    exact (congrArg (fun y ↦ δ (E.symm y)) h').trans h
  · obtain ⟨y, rfl⟩ := hδ₁ x ((e₁ _).map_eq_zero_iff.1 ((hx₁ _ x).trans hx))
      ((e₂ _).map_eq_zero_iff.1 ((hx₂ _ x).trans hx))
    obtain ⟨⟨a, b⟩, rfl⟩ := E.symm.surjective y
    refine ⟨b - a, ?_⟩
    have h := hK a 0
    have h' : (a, b) = (a - 0, a - T n 0) + (0, b - a) := by
      rw [map_zero, sub_zero]
      exact Prod.ext (add_zero a).symm (add_sub_cancel a b).symm
    refine Eq.symm ((congrArg (fun y ↦ δ (E.symm y)) h').trans ?_)
    change δ (E.symm ((a - 0, a - T n 0) + (0, b - a))) = δ (E.symm (0, b - a))
    rw [map_add, map_add, h, zero_add]
  · rintro ⟨c, rfl⟩
    refine (hx₁ _ _).symm.trans ?_
    exact (congrArg (e₁ (n + 1)) (hδ₂ _)).trans (map_zero _)

end Presentation

end TopComb.MappingTorus
