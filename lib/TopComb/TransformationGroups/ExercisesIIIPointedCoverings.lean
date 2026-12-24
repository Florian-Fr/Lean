module

public import TopComb.TransformationGroups.ExercisesIIICechCocycles

/-!
# Equivariant families of coverings with vertex set the space

For Exercise III.11 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 168. For a finite group `G` acting freely on a compact Hausdorff space `X`, the
coverings `x ↦ U_x` with `x ∈ U_x`, `U_{gx} = g U_x` and `U_x ⊆ U⁰_x` for a fixed small `U⁰` form a
directed set, cofinal among the open coverings, on whose nerves, with vertex set `X`, the group
acts regularly.

* `Cech.IsEquivariantFamily G W`: the properties of such a family;
* `Cech.exists_isEquivariantFamily`: existence;
* `Cech.IsEquivariantFamily.isRegularAction`: the action on the nerves is regular;
* `Cech.orbitFamily`, `Cech.IsEquivariantFamily.isCofinalFamily_orbitFamily`,
  `Cech.IsEquivariantFamily.isNerveOf_quotient`: the images `π(U_x)` are a cofinal family on
  `X/G`, and its nerves are the orbit complexes.
-/

@[expose] public section

noncomputable section

open Set Finset CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex
open TopComb.Smith MulAction
open scoped Pointwise

namespace TopComb.Cech

universe u

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {J : Type*}
  [Preorder J] {W : J → X → Set X}

/-- The nerve of a covering of a cofinal family, with vertex set the index set. -/
def IsCofinalFamily.nerve {ι Y : Type u} [TopologicalSpace Y] {W : J → ι → Set Y}
    (hW : IsCofinalFamily W) (j : J) : AbstractSimplicialComplex ι :=
  AbstractSimplicialComplex.nerve (W j) (hW.nonempty j)

theorem IsCofinalFamily.isNerveOf_nerve {ι Y : Type u} [TopologicalSpace Y] {W : J → ι → Set Y}
    (hW : IsCofinalFamily W) (j : J) : IsNerveOf (hW.nerve j) (W j) :=
  fun _ => Iff.rfl

variable (G) in
/-- **Equivariant families**: a cofinal family of coverings `x ↦ W j x` with `W j (g x) = g W j x`
such that translates `a(x) x` of the vertices `x` of a face, if they are the vertices of a face, are
translates by one element of `G`. -/
class IsEquivariantFamily (W : J → X → Set X) : Prop extends IsCofinalFamily W where
  /-- Equivariance. -/
  smul : ∀ j (g : G) x, W j (g • x) = g • W j x
  /-- Regularity, for a free action. -/
  regular : ∀ j (s : Finset X) (a : X → G), (⋂ x ∈ s, W j x).Nonempty →
    (⋂ x ∈ s, W j (a x • x)).Nonempty → ∃ g, ∀ x ∈ s, a x = g

namespace IsEquivariantFamily

/-- `G` acts regularly on the nerves. -/
instance isRegularAction [hW : IsEquivariantFamily G W] (j : J) :
    IsRegularAction (hW.nerve j) G where
  smul_mem g s hs := by
    obtain ⟨hne, y, hy⟩ := hs
    refine ⟨hne.map, g • y, mem_iInter₂.2 fun x hx => ?_⟩
    obtain ⟨x, hxs, rfl⟩ := Finset.mem_map.1 hx
    change g • y ∈ W j (g • x)
    rw [hW.smul]
    exact smul_mem_smul_set (mem_iInter₂.1 hy x hxs)
  conditionB H s hs t ht f hf := by
    obtain ⟨y, hy⟩ := ht.2
    obtain ⟨x₀, hx₀⟩ := hs.1
    obtain ⟨g, hg⟩ := hW.regular j s (fun x => (f x : G)) hs.2
      ⟨y, mem_iInter₂.2 fun x hx => mem_iInter₂.1 hy _ (hf x hx)⟩
    exact ⟨f x₀, fun x hx => by rw [hg x hx, hg x₀ hx₀]⟩

variable (hW : IsEquivariantFamily G W) (j : J)

omit [TopologicalSpace X] in
variable (G) in
/-- The images of the sets of the family in the orbit space. -/
def _root_.TopComb.Cech.orbitFamily (W : J → X → Set X) (j : J)
    (o : orbitRel.Quotient G X) : Set (orbitRel.Quotient G X) :=
  Quotient.mk (orbitRel G X) '' W j o.out

include hW in
theorem orbitFamily_mk (x : X) :
    orbitFamily G W j (Quotient.mk (orbitRel G X) x) = Quotient.mk (orbitRel G X) '' W j x := by
  obtain ⟨g, hg⟩ : ∃ g : G, g • x = (Quotient.mk (orbitRel G X) x).out :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G X) x))
  rw [orbitFamily, ← hg, hW.smul]
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, (Quotient.sound (mem_orbit y g)).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨g • y, smul_mem_smul_set hy, Quotient.sound (mem_orbit y g)⟩

include hW in
/-- The images of the sets of an equivariant family are a cofinal family on the orbit space. -/
theorem isCofinalFamily_orbitFamily [ContinuousConstSMul G X] :
    IsCofinalFamily (orbitFamily G W) where
  isOpen j o := isOpenMap_quotient_mk'_mul _ (hW.isOpen j _)
  nonempty j o := (hW.nonempty j _).image _
  exists_mem j o := by
    obtain ⟨x, hx⟩ := hW.exists_mem j o.out
    refine ⟨Quotient.mk _ x, ?_⟩
    rw [hW.orbitFamily_mk]
    exact ⟨_, hx, Quotient.out_eq o⟩
  anti h o := image_mono (hW.anti h _)
  exists_refines 𝒰 j := by
    let 𝒱 : Covering X := 𝒰.comap (Quotient.mk (orbitRel G X)) continuous_quotient_mk'
      fun _ _ => rfl
    obtain ⟨j', hj, h⟩ := hW.exists_refines 𝒱 j
    refine ⟨j', hj, fun o => ?_⟩
    obtain ⟨V, hV, hWV⟩ := h o.out
    obtain ⟨⟨U, rfl⟩, -⟩ := GCovering.mem_comap_sets.1 hV
    exact ⟨U.val, U.mem, image_subset_iff.2 hWV⟩

/-- **The orbit complexes are the nerves of the image coverings.** -/
theorem isNerveOf_quotient : IsNerveOf ((hW.nerve j).quotient G) (orbitFamily G W j) := by
  classical
  intro s
  rw [mem_quotient_iff_image]
  constructor
  · rintro ⟨σ, ⟨hne, y, hy⟩, rfl⟩
    refine ⟨hne.image _, Quotient.mk _ y, mem_iInter₂.2 fun o ho => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ho
    rw [hW.orbitFamily_mk]
    exact ⟨y, mem_iInter₂.1 hy x hx, rfl⟩
  · rintro ⟨hne, z, hz⟩
    have h (o : orbitRel.Quotient G X) : ∃ x : X, Quotient.mk (orbitRel G X) x = o ∧
        (o ∈ s → z.out ∈ W j x) := by
      by_cases ho : o ∈ s
      · obtain ⟨y, hy, hyz⟩ := mem_iInter₂.1 hz o ho
        obtain ⟨g, hg⟩ : ∃ g : G, g • y = z.out := by
          rw [← hyz]
          exact Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G X) y))
        refine ⟨g • o.out, (Quotient.sound (mem_orbit o.out g)).trans (Quotient.out_eq o),
          fun _ => ?_⟩
        rw [hW.smul, ← hg]
        exact smul_mem_smul_set hy
      · exact ⟨o.out, Quotient.out_eq o, fun h => (ho h).elim⟩
    choose x hx hxz using h
    refine ⟨s.image x, ⟨hne.image _, z.out, mem_iInter₂.2 fun y hy => ?_⟩, ?_⟩
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hy
      exact hxz o ho
    · rw [Finset.image_image]
      exact (Finset.image_congr fun o _ => hx o).trans Finset.image_id

end IsEquivariantFamily

variable (G) in
/-- Equivariant coverings `x ↦ U_x ∋ x` with `U_x ⊆ U⁰_x`. -/
structure PointedCovering (U₀ : X → Set X) where
  /-- The sets. -/
  sets : X → Set X
  /-- They are open. -/
  isOpen : ∀ x, IsOpen (sets x)
  /-- They contain their indices. -/
  mem : ∀ x, x ∈ sets x
  /-- They are equivariant. -/
  smul : ∀ (g : G) x, sets (g • x) = g • sets x
  /-- They lie in the sets of `U⁰`. -/
  subset : ∀ x, sets x ⊆ U₀ x

instance (U₀ : X → Set X) : Preorder (PointedCovering G U₀) where
  le U V := ∀ x, V.sets x ⊆ U.sets x
  le_refl _ _ := subset_rfl
  le_trans _ _ _ h h' x := (h' x).trans (h x)

instance (U₀ : X → Set X) : IsDirectedOrder (PointedCovering G U₀) where
  directed U V := ⟨
    { sets := fun x => U.sets x ∩ V.sets x
      isOpen := fun x => (U.isOpen x).inter (V.isOpen x)
      mem := fun x => ⟨U.mem x, V.mem x⟩
      smul := fun g x => by rw [U.smul, V.smul, smul_set_inter]
      subset := fun x => inter_subset_left.trans (U.subset x) },
    fun _ => inter_subset_left, fun _ => inter_subset_right⟩

/-- Coverings by small sets, for a free action of a finite group on a Hausdorff space. -/
theorem exists_isOpen_smul_disjoint [Finite G] [T2Space X] [ContinuousConstSMul G X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ g : G, (U ∩ g • U).Nonempty → g = 1 := by
  have h (g : G) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ((U ∩ g • U).Nonempty → g = 1) := by
    by_cases hg : g = 1
    · exact ⟨univ, isOpen_univ, mem_univ x, fun _ => hg⟩
    · obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := t2_separation fun h => hg (hfree g x h.symm)
      refine ⟨A ∩ (g • ·) ⁻¹' B, hA.inter (hB.preimage (continuous_const_smul g)), ⟨hxA, hxB⟩, ?_⟩
      rintro ⟨_, ⟨h₁, -⟩, y, ⟨-, h₂⟩, rfl⟩
      exact (disjoint_left.1 hAB h₁ h₂).elim
  choose U hU hxU h using h
  refine ⟨⋂ g, U g, isOpen_iInter_of_finite hU, mem_iInter.2 hxU, fun g hg => h g ?_⟩
  exact hg.mono (inter_subset_inter (iInter_subset U g) (smul_set_mono (iInter_subset U g)))

/-- **Existence of equivariant families** for a free action of a finite group on a compact
Hausdorff space. -/
theorem exists_isEquivariantFamily [Finite G] [T2Space X] [CompactSpace X]
    [ContinuousConstSMul G X] (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    ∃ (J : Type u) (_ : Preorder J) (_ : IsDirectedOrder J) (j₀ : J) (W : J → X → Set X),
      (∀ j, j₀ ≤ j) ∧ IsEquivariantFamily G W := by
  classical
  -- a regular covering by small sets
  choose A hA hxA hAs using exists_isOpen_smul_disjoint hfree
  obtain ⟨𝒰, hreg, -, href, -⟩ := exists_regular_refinement (G := G)
    (GCovering.ofSets (range A) (by rintro _ ⟨x, rfl⟩; exact hA x)
      (eq_univ_of_forall fun x => ⟨_, ⟨x, rfl⟩, hxA x⟩))
  have hsmall (V : Set X) (hV : V ∈ 𝒰.sets) (g : G) (h : (V ∩ g • V).Nonempty) : g = 1 := by
    obtain ⟨_, ⟨x, rfl⟩, hVA⟩ := href V hV
    exact hAs x g (h.mono (inter_subset_inter hVA (smul_set_mono hVA)))
  -- an equivariant choice of members containing the points
  choose B hB hxB using 𝒰.exists_mem
  have hr (x : X) : ∃ g : G, g • (Quotient.mk (orbitRel G X) x).out = x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G X) x)).symm
  choose r hr using hr
  let U₀ (x : X) : Set X := r x • B (Quotient.mk (orbitRel G X) x).out
  have hU₀ (x : X) : U₀ x ∈ 𝒰.sets := 𝒰.smul_mem _ _ (hB _)
  have hrs (g : G) (x : X) : r (g • x) = g * r x := by
    have h1 : Quotient.mk (orbitRel G X) (g • x) = Quotient.mk (orbitRel G X) x :=
      Quotient.sound (mem_orbit x g)
    have h2 := hr (g • x)
    rw [h1] at h2
    have h3 : (g * r x)⁻¹ * r (g • x) = 1 := by
      refine hfree _ (Quotient.mk (orbitRel G X) x).out ?_
      rw [mul_smul, h2, inv_smul_eq_iff, mul_smul, hr]
    exact (inv_mul_eq_one.1 h3).symm
  have hU₀s (g : G) (x : X) : U₀ (g • x) = g • U₀ x := by
    have h1 : Quotient.mk (orbitRel G X) (g • x) = Quotient.mk (orbitRel G X) x :=
      Quotient.sound (mem_orbit x g)
    simp only [U₀, hrs, h1, mul_smul]
  have hxU₀ (x : X) : x ∈ U₀ x := by
    have h := smul_mem_smul_set (a := r x) (hxB (Quotient.mk (orbitRel G X) x).out)
    rwa [hr] at h
  let j₀ : PointedCovering G U₀ :=
    ⟨U₀, fun x => 𝒰.isOpen _ (hU₀ x), hxU₀, hU₀s, fun _ => subset_rfl⟩
  refine ⟨PointedCovering G U₀, inferInstance, inferInstance, j₀, fun U => U.sets,
    fun U => U.subset, ?_⟩
  refine ⟨⟨fun U => U.isOpen, fun U x => ⟨x, U.mem x⟩, fun U x => ⟨x, U.mem x⟩, fun h => h, ?_⟩,
    fun U => U.smul, ?_⟩
  · -- refinement of a given covering
    have : Fintype G := Fintype.ofFinite G
    intro 𝒱 U
    choose C hC hxC using 𝒱.exists_mem
    refine ⟨⟨fun x => U.sets x ∩ ⋂ g : G, g⁻¹ • C (g • x), fun x => ?_, fun x => ?_, fun g x => ?_,
      fun x => inter_subset_left.trans (U.subset x)⟩, fun x => inter_subset_left, fun x => ?_⟩
    · exact (U.isOpen x).inter (isOpen_iInter_of_finite fun g => (𝒱.isOpen _ (hC _)).smul _)
    · refine ⟨U.mem x, mem_iInter.2 fun g => ?_⟩
      rw [mem_inv_smul_set_iff]
      exact hxC _
    · rw [U.smul, smul_set_inter]
      congr 1
      ext y
      simp only [mem_iInter, mem_smul_set_iff_inv_smul_mem, inv_inv]
      constructor
      · intro h k
        have := h (k * g⁻¹)
        rwa [mul_smul, mul_smul, inv_smul_smul] at this
      · intro h k
        have := h (k * g)
        rwa [mul_smul, mul_smul, smul_inv_smul] at this
    · refine ⟨_, hC x, fun y hy => ?_⟩
      have := mem_iInter.1 hy.2 1
      rwa [inv_one, one_smul, one_smul] at this
  · -- regularity
    intro U s a hs hs'
    let v (x : X) : 𝒰.Vertex := ⟨U₀ x, hU₀ x, ⟨x, hxU₀ x⟩⟩
    obtain ⟨y, hy⟩ := hs
    obtain ⟨z, hz⟩ := hs'
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨1, by simp⟩
    have hy₀ x (hx : x ∈ s) : y ∈ U₀ x := U.subset x (mem_iInter₂.1 hy x hx)
    have hz₀ x (hx : x ∈ s) : z ∈ a x • U₀ x := by
      rw [← hU₀s]
      exact U.subset _ (mem_iInter₂.1 hz x hx)
    -- the elements `a x` depend on the sets `U₀ x` only
    have key x (hx : x ∈ s) x' (hx' : x' ∈ s) (h : U₀ x = U₀ x') : a x = a x' := by
      refine (inv_mul_eq_one.1 (hsmall _ (hU₀ x) _ ⟨(a x)⁻¹ • z, ?_, ?_⟩))
      · exact mem_smul_set_iff_inv_smul_mem.1 (hz₀ x hx)
      · rw [mul_smul, smul_mem_smul_set_iff, h]
        exact hz₀ x' hx'
    let f (V : 𝒰.Vertex) : (⊤ : Subgroup G) :=
      if h : ∃ x ∈ s, v x = V then ⟨a h.choose, Subgroup.mem_top _⟩ else 1
    have hf x (hx : x ∈ s) : (f (v x) : G) = a x := by
      have h : ∃ x' ∈ s, v x' = v x := ⟨x, hx, rfl⟩
      simp only [f, dite_eq_left h]
      exact key _ h.choose_spec.1 x hx (congrArg GCovering.Vertex.val h.choose_spec.2)
    have hs₁ : s.image v ∈ 𝒰.nerve := by
      refine GCovering.mem_nerve.2 ⟨⟨v x₀, Finset.mem_image_of_mem v hx₀⟩, y,
        mem_iInter₂.2 fun V hV => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hV
      exact hy₀ x hx
    have hs₂ : s.image (fun x => a x • v x) ∈ 𝒰.nerve := by
      refine GCovering.mem_nerve.2 ⟨⟨a x₀ • v x₀, Finset.mem_image.2 ⟨x₀, hx₀, rfl⟩⟩, z,
        mem_iInter₂.2 fun V hV => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hV
      exact hz₀ x hx
    obtain ⟨h, hh⟩ := hreg.conditionB ⊤ hs₁ hs₂ f fun V hV => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hV
      exact Finset.mem_image.2 ⟨x, hx, by rw [hf x hx]⟩
    refine ⟨h, fun x hx => ?_⟩
    have h1 := congrArg GCovering.Vertex.val (hh (v x) (Finset.mem_image_of_mem v hx))
    rw [hf x hx] at h1
    change (h : G) • U₀ x = a x • U₀ x at h1
    refine inv_mul_eq_one.1 (hsmall _ (hU₀ x) _ ⟨x, hxU₀ x, ?_⟩)
    rw [mul_smul, h1, inv_smul_smul]
    exact hxU₀ x

end TopComb.Cech
