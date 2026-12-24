module

public import TopComb.EquivariantHomotopy.StableSplitting.FixedPointInjective
public import TopComb.EquivariantHomotopy.StableTheory.StableExact

/-!
# Fixed points and contractions of mapping cones

Let `f : X → Y` be a pointed `G`-map with mapping cone `C(f)`.

* `TopComb.MappingCone.fixed_cases`: a point of `C(f)` which is fixed by a subgroup `J` is `[x, t]`
  for a point `x` fixed by `J` or it is a point of `Y` which is fixed by `J`.
* `TopComb.FixedModel.mappingCone`: if `X^H` is the base point, then a model of `Y^H` is a model of
  `C(f)^H`.
* `TopComb.MappingCone.hasPointedContraction`: a contraction of `X` and `Y` onto the same
  subspace, compatible with `f`, gives a contraction of `C(f)`.

These statements are used for the maps `E₂⁺ ∧ X → E₁⁺ ∧ X` of a pair of classifying spaces
`(E₁, E₂)` of families of subgroups.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

variable {G : Type*} [Group G] {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}

namespace ConeCylinder

theorem continuous_glue (h₀ : IsClosed ({x₀} : Set X)) (f : PointedEquivariantMap G X Y x₀ y₀) :
    Continuous (glue f) := by
  have hfst : Continuous fun p : ends x₀ ↦ (p.1 : X × I).1 :=
    continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous fun p : ends x₀ ↦ (p.1 : X × I).2 :=
    continuous_snd.comp continuous_subtype_val
  let A : Set (ends x₀) := {p | p.1.2 = 1}
  let B : Set (ends x₀) := {p | p.1.1 = x₀ ∨ p.1.2 = 0}
  have hA : IsClosed A := isClosed_singleton.preimage hsnd
  have hB : IsClosed B := (h₀.preimage hfst).union (isClosed_singleton.preimage hsnd)
  have hAB : A ∪ B = univ := eq_univ_of_forall fun p ↦ by
    rcases p.2 with h | h | h
    exacts [.inr (.inl h), .inr (.inr h), .inl h]
  rw [← continuousOn_univ, ← hAB]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
  · exact (f.1.continuous.comp hfst).continuousOn.congr fun p hp ↦ ite_eq_left hp
  · refine (continuous_const (y := y₀)).continuousOn.congr fun p hp ↦ ?_
    by_cases h : p.1.2 = 1
    · rcases hp with h' | h'
      · exact (ite_eq_left h).trans ((congrArg f.1 h').trans f.2)
      · exact absurd (h'.symm.trans h) zero_ne_one
    · exact ite_eq_right h

theorem isClosed_ends (h₀ : IsClosed ({x₀} : Set X)) : IsClosed (ends x₀) :=
  (h₀.preimage (continuous_fst : Continuous fun p : X × I ↦ p.1)).union
    ((isClosed_singleton.preimage (continuous_snd : Continuous fun p : X × I ↦ p.2)).union
      (isClosed_singleton.preimage (continuous_snd : Continuous fun p : X × I ↦ p.2)))

end ConeCylinder

namespace MappingCone

variable (hx₀ : ∀ g : G, g • x₀ = x₀) (f : PointedEquivariantMap G X Y x₀ y₀)

/-- The space `Y` is a closed subspace of `C(f)`. -/
theorem isClosedEmbedding_incl (h₀ : IsClosed ({x₀} : Set X)) :
    IsClosedEmbedding (incl hx₀ f).1 :=
  AdjunctionSpace.isClosedEmbedding_inr (ConeCylinder.isClosed_ends h₀)
    (ConeCylinder.continuous_glue h₀ f)

variable {hx₀ f} in
/-- A point of `C(f)` which is fixed by all elements of `J` is `[x, t]` for a point `x` with this
property or a point of `Y` with this property. -/
theorem fixed_cases {J : Set G} {z : MappingCone hx₀ f} (hz : ∀ k ∈ J, k • z = z) :
    (∃ x t, (∀ k ∈ J, k • x = x) ∧ cone hx₀ f x t = z) ∨
      ∃ y, (∀ k ∈ J, k • y = y) ∧ (incl hx₀ f).1 y = z := by
  have hY (y : Y) (hy : ∀ k ∈ J, k • (incl hx₀ f).1 y = (incl hx₀ f).1 y) :
      ∀ k ∈ J, k • y = y := fun k hk ↦
    AdjunctionSpace.inr_injective (A := ConeCylinder.ends x₀) (f := ConeCylinder.glue f)
      (hy k hk)
  induction z using MappingCone.induction with
  | hincl y => exact .inr ⟨y, hY y hz, rfl⟩
  | hcone x t =>
    by_cases h : ((x, t) : ConeCylinder X) ∈ ConeCylinder.ends x₀
    · have h1 := cone_eq_of_mem hx₀ f h
      rw [h1] at hz ⊢
      exact .inr ⟨_, hY _ hz, rfl⟩
    · refine .inl ⟨x, t, fun k hk ↦ ?_, rfl⟩
      have h1 : (AdjunctionSpace.inl ((x, t) : ConeCylinder X) :
          AdjunctionSpace _ (ConeCylinder.glue f)) = AdjunctionSpace.inl (k • x, t) :=
        (hz k hk).symm
      exact (congrArg Prod.fst ((AdjunctionSpace.inl_eq_inl_iff h).1 h1)).symm

variable {hx₀ f} in
/-- If the elements of `J` have only the base points of `X` and `Y` as common fixed points, then so
it is for `C(f)`. -/
theorem eq_base_of_fixed {J : Set G} (hX : ∀ x : X, (∀ k ∈ J, k • x = x) → x = x₀)
    (hY : ∀ y : Y, (∀ k ∈ J, k • y = y) → y = y₀) {z : MappingCone hx₀ f}
    (hz : ∀ k ∈ J, k • z = z) : z = base hx₀ f := by
  rcases fixed_cases hz with ⟨x, t, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · rw [hX x hx, cone_pt]
  · rw [hY y hy]
    rfl

theorem continuousConstSMul [ContinuousConstSMul G X] [ContinuousConstSMul G Y] :
    ContinuousConstSMul G (MappingCone hx₀ f) :=
  ⟨fun g ↦ (continuous_lift hx₀ f (p := fun x t ↦ cone hx₀ f (g • x) t)
      (q := fun y ↦ (incl hx₀ f).1 (g • y))
      (fun x ↦ by rw [cone_zero, (incl hx₀ f).1.map_smul, (incl hx₀ f).2, smul_base])
      (fun t ↦ by rw [hx₀, cone_pt, (incl hx₀ f).1.map_smul, (incl hx₀ f).2, smul_base])
      (fun x ↦ by rw [cone_one, f.1.map_smul])
      ((continuous_cone hx₀ f).comp (((continuous_const_smul g).comp continuous_fst).prodMk
        continuous_snd)) ((incl hx₀ f).1.continuous.comp (continuous_const_smul g))).congr
    fun z ↦ by
      induction z using MappingCone.induction with
      | hcone x t => rfl
      | hincl y => rfl⟩

/-- **Contraction of a mapping cone.** Let `a_t : X → X` and `b_t : Y → Y` be pointed
`K`-homotopies which start at the identity, with `f a_t = b_t f`, and let `d : Y → X` be a pointed
`K`-map with `d f = a₁` and `f d = b₁`. Then `C(f)` has a pointed `K`-contraction. -/
theorem hasPointedContraction {K : Subgroup G} (a : C(I × X, X)) (b : C(I × Y, Y)) (d : C(Y, X))
    (ha0 : ∀ x, a (0, x) = x) (hb0 : ∀ y, b (0, y) = y) (hap : ∀ t, a (t, x₀) = x₀)
    (hbp : ∀ t, b (t, y₀) = y₀) (haK : ∀ t, ∀ k ∈ K, ∀ x, a (t, k • x) = k • a (t, x))
    (hbK : ∀ t, ∀ k ∈ K, ∀ y, b (t, k • y) = k • b (t, y)) (hab : ∀ t x, f.1 (a (t, x)) =
      b (t, f.1 x)) (hdp : d y₀ = x₀) (hdK : ∀ k ∈ K, ∀ y, d (k • y) = k • d y)
    (hdf : ∀ x, d (f.1 x) = a (1, x)) (hfd : ∀ y, f.1 (d y) = b (1, y)) :
    HasPointedContraction K (base hx₀ f) := by
  let F (s : I) : MappingCone hx₀ f → MappingCone hx₀ f :=
    lift hx₀ f (fun x t ↦ cone hx₀ f (a (s, x)) t) (fun y ↦ (incl hx₀ f).1 (b (s, y)))
      (fun x ↦ by rw [cone_zero, hbp]; rfl) (fun t ↦ by rw [hap, cone_pt, hbp]; rfl)
      (fun x ↦ by rw [cone_one, hab])
  let F' (s : I) : MappingCone hx₀ f → MappingCone hx₀ f :=
    lift hx₀ f (fun x t ↦ cone hx₀ f (a (1, x)) (t * σ s)) (fun y ↦ cone hx₀ f (d y) (σ s))
      (fun x ↦ by rw [zero_mul, cone_zero, hdp, cone_pt]) (fun t ↦ by rw [hap, hdp, cone_pt,
        cone_pt]) (fun x ↦ by rw [one_mul, hdf])
  have hF : Continuous fun p : I × MappingCone hx₀ f ↦ F p.1 p.2 :=
    (continuous_prod_iff hx₀ f).2 ⟨(continuous_cone hx₀ f).comp ((a.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)), (incl hx₀ f).1.continuous.comp b.continuous⟩
  have hF' : Continuous fun p : I × MappingCone hx₀ f ↦ F' p.1 p.2 :=
    (continuous_prod_iff hx₀ f).2 ⟨(continuous_cone hx₀ f).comp ((a.continuous.comp
      (continuous_const.prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((continuous_snd.comp continuous_snd).mul (continuous_symm.comp continuous_fst))),
      (continuous_cone hx₀ f).comp ((d.continuous.comp continuous_snd).prodMk
        (continuous_symm.comp continuous_fst))⟩
  let P : C(MappingCone hx₀ f, MappingCone hx₀ f) → Prop := fun k ↦
    k (base hx₀ f) = base hx₀ f ∧ ∀ g ∈ K, ∀ z, k (g • z) = g • k z
  have h1 : ContinuousMap.HomotopicWith (.id _) ⟨F 1, hF.comp (.prodMk_right 1)⟩ P := ⟨{
    toFun := fun p ↦ F p.1 p.2
    continuous_toFun := hF
    map_zero_left := fun z ↦ by
      induction z using MappingCone.induction with
      | hcone x t => exact congrArg (cone hx₀ f · t) (ha0 x)
      | hincl y => exact congrArg (incl hx₀ f).1 (hb0 y)
    map_one_left := fun _ ↦ rfl
    prop' := fun s ↦ ⟨congrArg (incl hx₀ f).1 (hbp s), fun g hg z ↦ by
      induction z using MappingCone.induction with
      | hcone x t => exact congrArg (cone hx₀ f · t) (haK s g hg x)
      | hincl y => exact congrArg (incl hx₀ f).1 (hbK s g hg y)⟩ }⟩
  have h2 : ContinuousMap.HomotopicWith ⟨F 1, hF.comp (.prodMk_right 1)⟩ (.const _ (base hx₀ f))
      P := ⟨{
    toFun := fun p ↦ F' p.1 p.2
    continuous_toFun := hF'
    map_zero_left := fun z ↦ by
      induction z using MappingCone.induction with
      | hcone x t =>
        change cone hx₀ f (a (1, x)) (t * σ 0) = cone hx₀ f (a (1, x)) t
        rw [symm_zero, mul_one]
      | hincl y =>
        change cone hx₀ f (d y) (σ 0) = (incl hx₀ f).1 (b (1, y))
        rw [symm_zero, cone_one, hfd]
    map_one_left := fun z ↦ by
      induction z using MappingCone.induction with
      | hcone x t =>
        change cone hx₀ f (a (1, x)) (t * σ 1) = base hx₀ f
        rw [symm_one, mul_zero, cone_zero]
      | hincl y =>
        change cone hx₀ f (d y) (σ 1) = base hx₀ f
        rw [symm_one, cone_zero]
    prop' := fun s ↦ ⟨(congrArg (cone hx₀ f · (σ s)) hdp).trans (cone_pt _ _ _), fun g hg z ↦ by
      induction z using MappingCone.induction with
      | hcone x t => exact congrArg (cone hx₀ f · (t * σ s)) (haK 1 g hg x)
      | hincl y => exact congrArg (cone hx₀ f · (σ s)) (hdK g hg y)⟩ }⟩
  obtain ⟨C⟩ := h1.trans h2
  exact ⟨C.toContinuousMap, C.apply_zero, C.apply_one, fun t ↦ (C.prop t).1,
    fun t ↦ (C.prop t).2⟩

end MappingCone

/-- If the fixed points of the kernel of `φ` in `X` are the base point, then a model of the fixed
points of `Y` is a model of the fixed points of the mapping cone of `f : X → Y`. -/
def FixedModel.mappingCone {K : Subgroup G} {W : Type*} [Group W] {φ : K →* W} {Y₀ : Type*}
    [TopologicalSpace Y₀] [MulAction W Y₀] {y₀' : Y₀} (i : FixedModel φ y₀' y₀)
    (hx₀ : ∀ g : G, g • x₀ = x₀) (f : PointedEquivariantMap G X Y x₀ y₀)
    (h₀ : IsClosed ({x₀} : Set X))
    (hX : ∀ x : X, (∀ k : K, φ k = 1 → k • x = x) → x = x₀) :
    FixedModel φ y₀' (MappingCone.base hx₀ f) where
  toMap := (MappingCone.incl hx₀ f).1.toContinuousMap.comp i.toMap
  map_base := (congrArg (MappingCone.incl hx₀ f).1 i.map_base).trans (MappingCone.incl hx₀ f).2
  isClosedEmbedding := (MappingCone.isClosedEmbedding_incl hx₀ f h₀).comp i.isClosedEmbedding
  map_smul k y := (congrArg (MappingCone.incl hx₀ f).1 (i.map_smul k y)).trans
    ((MappingCone.incl hx₀ f).1.map_smul (k : G) _)
  exists_eq z hz := by
    rcases MappingCone.fixed_cases (J := {g | ∃ k : K, φ k = 1 ∧ (k : G) = g})
        (by rintro _ ⟨k, hk, rfl⟩; exact hz k hk) with ⟨x, t, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · refine ⟨y₀', ?_⟩
      rw [hX x fun k hk ↦ hx k ⟨k, hk, rfl⟩, MappingCone.cone_pt]
      exact (congrArg (MappingCone.incl hx₀ f).1 i.map_base).trans (MappingCone.incl hx₀ f).2
    · obtain ⟨y', rfl⟩ := i.exists_eq y fun k hk ↦ hy k ⟨k, hk, rfl⟩
      exact ⟨y', rfl⟩
  isClosed_base := by
    have h := (MappingCone.isClosedEmbedding_incl hx₀ f h₀).isClosedMap _ i.isClosed_base
    rwa [image_singleton, (MappingCone.incl hx₀ f).2] at h

theorem FixedModel.mappingCone_apply {K : Subgroup G} {W : Type*} [Group W] {φ : K →* W}
    {Y₀ : Type*} [TopologicalSpace Y₀] [MulAction W Y₀] {y₀' : Y₀} (i : FixedModel φ y₀' y₀)
    (hx₀ : ∀ g : G, g • x₀ = x₀) (f : PointedEquivariantMap G X Y x₀ y₀)
    (h₀ : IsClosed ({x₀} : Set X))
    (hX : ∀ x : X, (∀ k : K, φ k = 1 → k • x = x) → x = x₀) (y : Y₀) :
    (i.mappingCone hx₀ f h₀ hX).toMap y = (MappingCone.incl hx₀ f).1 (i.toMap y) := rfl

end TopComb
