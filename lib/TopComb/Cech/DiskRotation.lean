module

public import TopComb.Cech.DiskThom
public import TopComb.Cech.CircleBundle

/-!
# Rotations fix the Thom class of the product disk bundle

For a paracompact Hausdorff space `C` and a map `γ : C → T` to the circle group, the rotation
`(c, z) ↦ (c, γ(c) z)` of `(C × D², C × S¹)` fixes the Thom class `U_C`
(`Cech.cohomologyMap_diskRot_diskThomClass`). This is the orientability of the disk bundles of
circle actions used in Bredon, *Introduction to Compact Transformation Groups*, p. 161 ("arises
from a `T`-action").

**Proof.** `U_C` is pulled back from the universal case `C = T`, `γ = id`, along `γ × id`. On
`T × D²` the rotation `m(g, z) = (g, g z)` is homotopic to the identity, as a map of pairs, over
each of the closed half circles `{Re g ≥ 0}` and `{Re g ≤ 0}` (a continuous branch of the
argument contracts the rotations). Two classes of `Ȟ²(C × D², C × S¹)` agreeing over the members
`C₁ × D²`, `C₂ × D²` of a closed covering agree, since `Ȟ¹` of `(C₁ ∩ C₂) × (D², S¹)` vanishes
(`Cech.eq_of_diskRestrict_eq`, the closed Mayer–Vietoris sequence).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology

namespace TopComb.Cech

universe u v

section Identities

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- `f^* g^* = h^*` for `g ∘ f = h`, for the groups of pairs in spaces, on elements. -/
theorem cohomologyInMap_cohomologyInMap_apply {X Y Z : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {A B : Set X} {A' B' : Set Y} {A'' B'' : Set Z}
    {f : X → Y} {g : Y → Z} {h : X → Z} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hgf : ∀ x, g (f x) = h x) (hBA : B ⊆ A) (hBA' : B' ⊆ A')
    (hBA'' : B'' ⊆ A'') (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (hA' : A' ⊆ g ⁻¹' A'')
    (hB' : B' ⊆ g ⁻¹' B'') (hA'' : A ⊆ h ⁻¹' A'') (hB'' : B ⊆ h ⁻¹' B'')
    (x : cohomologyIn PUnit.{1} Z hBA'' M n) :
    (cohomologyInMap .rel M n hf (punit_equivariant f) hBA hBA' hA hB).hom
        ((cohomologyInMap .rel M n hg (punit_equivariant g) hBA' hBA'' hA' hB').hom x) =
      (cohomologyInMap .rel M n hh (punit_equivariant h) hBA hBA'' hA'' hB'').hom x := by
  have e := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := n) hf
    (punit_equivariant f) hg (punit_equivariant g) hh (punit_equivariant h) hgf hBA hBA' hBA''
    hA hB hA' hB' hA'' hB''
  have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this.symm

/-- The map of the identity between equal pairs is bijective. -/
theorem bijective_cohomologyInMap_id {X : Type u} [TopologicalSpace X] {A B A' B' : Set X}
    (hBA : B ⊆ A) (hBA' : B' ⊆ A') (hA : A' ⊆ id ⁻¹' A) (hB : B' ⊆ id ⁻¹' B) (eA : A = A')
    (eB : B = B') :
    Function.Bijective (cohomologyInMap .rel M n continuous_id (punit_equivariant id) hBA' hBA
      hA hB).hom := by
  subst eA eB
  rw [cohomologyInMap_id, ModuleCat.hom_id]
  exact Function.bijective_id

/-- `i^* : Ȟⁿ(X, B; M) → Ȟⁿ_X(X, B; M)` is bijective. -/
theorem bijective_cohomologyToIn_univ {X : Type u} [TopologicalSpace X] (B : Set X) :
    Function.Bijective (cohomologyToIn PUnit.{1} .rel (subset_univ B) M n).hom :=
  (ConcreteCategory.isIso_iff_bijective _).1 (isIso_cohomologyToIn_univ PUnit.{1} .rel M n B)

end Identities

section Gluing

variable {C : Type u} [TopologicalSpace C] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)

omit [TopologicalSpace C] in
theorem diskCircle_preimage_prodMap {C' : Type u} (f : C' → C) :
    Prod.map f (id : Disk → Disk) ⁻¹' diskCircle = diskCircle := by
  ext p
  simp only [mem_preimage, mem_diskCircle]
  rfl

omit [TopologicalSpace C] in
theorem range_prodMap_subtypeVal (S : Set C) :
    range (Prod.map (Subtype.val : S → C) (id : Disk → Disk)) = Prod.fst ⁻¹' S := by
  rw [range_prodMap, Subtype.range_coe, range_id, prod_univ]

theorem isClosedEmbedding_prodMap_subtypeVal {S : Set C} (hS : IsClosed S) :
    IsClosedEmbedding (Prod.map (Subtype.val : S → C) (id : Disk → Disk)) :=
  hS.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id

/-- **The restriction** `Ȟⁿ(C × D², C × S¹; M) → Ȟⁿ(S × D², S × S¹; M)` to a subset `S ⊆ C`. -/
abbrev diskRestrict (S : Set C) (n : ℕ) :
    cohomology PUnit.{1} (C × Disk) diskCircle M n ⟶
      cohomology PUnit.{1} (S × Disk) diskCircle M n :=
  cohomologyMap .rel M n (continuous_subtype_val.prodMap continuous_id) (punit_equivariant _)
    (diskCircle_subset_preimage C (Subtype.val : S → C))

variable [ParacompactSpace C] [T2Space C]

/-- **Classes of `Ȟ²(C × D², C × S¹)` are determined over the members of a closed covering**
`C = C₁ ∪ C₂`. -/
theorem eq_of_diskRestrict_eq {C₁ C₂ : Set C} (h₁ : IsClosed C₁) (h₂ : IsClosed C₂)
    (hC : C₁ ∪ C₂ = univ) {w w' : cohomology PUnit.{1} (C × Disk) diskCircle M 2}
    (e₁ : (diskRestrict M C₁ 2).hom w = (diskRestrict M C₁ 2).hom w')
    (e₂ : (diskRestrict M C₂ 2).hom w = (diskRestrict M C₂ 2).hom w') : w = w' := by
  rw [← sub_eq_zero]
  set v := w - w' with hv
  have hv₁ : (diskRestrict M C₁ 2).hom v = 0 := by rw [hv, map_sub, e₁, sub_self]
  have hv₂ : (diskRestrict M C₂ 2).hom v = 0 := by rw [hv, map_sub, e₂, sub_self]
  have hA₁ : IsClosed (Prod.fst ⁻¹' C₁ : Set (C × Disk)) := h₁.preimage continuous_fst
  have hA₂ : IsClosed (Prod.fst ⁻¹' C₂ : Set (C × Disk)) := h₂.preimage continuous_fst
  have hAU : (Prod.fst ⁻¹' C₁ ∪ Prod.fst ⁻¹' C₂ : Set (C × Disk)) = univ := by
    rw [← preimage_union, hC, preimage_univ]
  -- the classes of the pair `(A₁ ∪ A₂, (A₁ ∪ A₂) ∩ Q)`
  have hT := bijective_cohomologyInMap_id M 2 (subset_univ (diskCircle : Set (C × Disk)))
    (inter_subset_left : (Prod.fst ⁻¹' C₁ ∪ Prod.fst ⁻¹' C₂) ∩ diskCircle ⊆ _)
    (fun _ _ => trivial) (fun _ h => h.2) hAU.symm (by rw [hAU, univ_inter])
  -- restriction to a piece, through its chart
  have hpiece : ∀ {S : Set C} (hS : IsClosed S) (hSA : (Prod.fst ⁻¹' S : Set (C × Disk)) ⊆
      Prod.fst ⁻¹' C₁ ∪ Prod.fst ⁻¹' C₂),
      (diskRestrict M S 2).hom v = 0 →
      (pairRestrict M diskCircle 2 hSA).hom
        ((cohomologyInMap .rel M 2 continuous_id (punit_equivariant id) inter_subset_left
          (subset_univ diskCircle) (fun _ _ => trivial) (fun _ h => h.2)).hom
          ((cohomologyToIn PUnit.{1} .rel (subset_univ diskCircle) M 2).hom v)) = 0 := by
    intro S hS hSA hvS
    have hb := bijective_cohomologyInMap_of_isClosedEmbedding M 2
      (isClosedEmbedding_prodMap_subtypeVal hS) (range_prodMap_subtypeVal S)
      (inter_subset_left : Prod.fst ⁻¹' S ∩ diskCircle ⊆ _)
      (by rw [preimage_inter, ← range_prodMap_subtypeVal S, preimage_range, univ_inter,
        diskCircle_preimage_prodMap])
    have hg := isClosedEmbedding_prodMap_subtypeVal hS
    have s1 := cohomologyInMap_cohomologyInMap_apply M 2 (f := id) (g := id) (h := id)
      continuous_id continuous_id continuous_id (fun _ => rfl)
      (inter_subset_left : Prod.fst ⁻¹' S ∩ diskCircle ⊆ Prod.fst ⁻¹' S)
      (inter_subset_left : (Prod.fst ⁻¹' C₁ ∪ Prod.fst ⁻¹' C₂) ∩ diskCircle ⊆ _)
      (subset_univ (diskCircle : Set (C × Disk))) hSA (inter_subset_inter_left _ hSA)
      (fun _ _ => trivial) (fun _ h => h.2) (fun _ _ => trivial) (fun _ h => h.2)
      ((cohomologyToIn PUnit.{1} .rel (subset_univ diskCircle) M 2).hom v)
    have s2 := cohomologyInMap_cohomologyInMap_apply M 2 (g := id) hg.continuous continuous_id
      hg.continuous (fun _ => rfl) (subset_univ (diskCircle : Set (S × Disk)))
      (inter_subset_left : Prod.fst ⁻¹' S ∩ diskCircle ⊆ Prod.fst ⁻¹' S)
      (subset_univ (diskCircle : Set (C × Disk)))
      (fun y _ => range_prodMap_subtypeVal S ▸ mem_range_self y)
      (fun y hy => ⟨range_prodMap_subtypeVal S ▸ mem_range_self y, hy⟩)
      (fun _ _ => trivial) (fun _ h => h.2) (fun _ _ => trivial)
      (diskCircle_subset_preimage C (Subtype.val : S → C))
      ((cohomologyToIn PUnit.{1} .rel (subset_univ diskCircle) M 2).hom v)
    have s3 := cohomologyInMap_cohomologyToIn' M 2 hg.continuous (fun _ _ => trivial)
      (diskCircle_subset_preimage C (Subtype.val : S → C)) v
    refine hb.1 ?_
    rw [map_zero]
    refine (congrArg _ s1).trans (s2.trans (s3.trans ?_))
    rw [hvS, map_zero]
  -- vanishing over the intersection
  have hsub : Subsingleton (cohomologyIn PUnit.{1} (C × Disk)
      (inter_subset_left : (Prod.fst ⁻¹' C₁ ∩ Prod.fst ⁻¹' C₂) ∩ diskCircle ⊆ _) M 1) := by
    have h₁₂ := h₁.inter h₂
    have : ParacompactSpace ↥(C₁ ∩ C₂) := h₁₂.isClosedEmbedding_subtypeVal.paracompactSpace
    have := subsingleton_cohomology_disk_one (C := ↥(C₁ ∩ C₂)) isClosed_empty M
    have := (bijective_cohomologyToIn_univ M 1
      (diskCircle : Set (↥(C₁ ∩ C₂) × Disk))).2.subsingleton
    exact (bijective_cohomologyInMap_of_isClosedEmbedding M 1
      (isClosedEmbedding_prodMap_subtypeVal h₁₂) (range_prodMap_subtypeVal _)
      (inter_subset_left : Prod.fst ⁻¹' (C₁ ∩ C₂) ∩ diskCircle ⊆ _)
      (by rw [preimage_inter, ← range_prodMap_subtypeVal (C₁ ∩ C₂), preimage_range, univ_inter,
        diskCircle_preimage_prodMap])).1.subsingleton
  have hx := eq_zero_of_pairRestrict_eq_zero M diskCircle hA₁ hA₂ isClosed_diskCircle hsub _
    (hpiece h₁ subset_union_left hv₁) (hpiece h₂ subset_union_right hv₂)
  exact (bijective_cohomologyToIn_univ M 2 _).1 ((hT.1 (hx.trans (map_zero _).symm)).trans
    (map_zero _).symm)

end Gluing

section Rotation

variable (R : Type v) [CommRing R]

/-- The rotation of the disk by `g ∈ T`. -/
def circleSmulDisk (g : Circle) (z : Disk) : Disk :=
  ⟨g * z, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact norm_le_one_of_mem_disk z⟩

theorem continuous_circleSmulDisk : Continuous fun p : Circle × Disk => circleSmulDisk p.1 p.2 :=
  Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)) fun p => (circleSmulDisk p.1 p.2).2

/-- A point of the circle with nonnegative real part lies in the slit plane. -/
theorem mem_slitPlane_of_re_nonneg {g : Circle} (hg : 0 ≤ (g : ℂ).re) :
    (g : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hg.lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr fun him => ?_
    have := norm_sq_eq (g : ℂ)
    rw [Circle.norm_coe, ← h, him] at this
    norm_num at this

/-- **Rotations over a half circle**: over the preimage `C_A = γ⁻¹(A)` of a closed set `A ⊆ T`
with a continuous branch `θ` of the argument, the rotation `(c, z) ↦ (c, γ(c) z)` fixes the
restriction of `U_C` to `C_A × D²` (it is homotopic to the identity there). -/
theorem diskRestrict_diskRot {C : Type u} [TopologicalSpace C] [ParacompactSpace C] [T2Space C]
    {γ : C → Circle} (hγ : Continuous γ) {A : Set Circle} (hA : IsClosed A) {θ : A → ℝ}
    (hθ : Continuous θ) (hθa : ∀ a, Circle.exp (θ a) = a) :
    (diskRestrict _ (γ ⁻¹' A) 2).hom ((cohomologyMap .rel _ 2 (continuous_diskRot hγ)
      (punit_equivariant _) (diskRot_preimage_diskCircle γ).ge).hom (diskThomClass R C)) =
      (diskRestrict _ (γ ⁻¹' A) 2).hom (diskThomClass R C) := by
  have : ParacompactSpace ↥(γ ⁻¹' A) :=
    (hA.preimage hγ).isClosedEmbedding_subtypeVal.paracompactSpace
  have hv : Continuous (Prod.map (Subtype.val : γ ⁻¹' A → C) (id : Disk → Disk)) :=
    continuous_subtype_val.prodMap continuous_id
  have hc : Continuous fun p : ↥(γ ⁻¹' A) × Disk => diskRot γ (Prod.map Subtype.val id p) :=
    (continuous_diskRot hγ).comp hv
  have hsub : (diskCircle : Set (↥(γ ⁻¹' A) × Disk)) ⊆
      (fun p => diskRot γ (Prod.map Subtype.val id p)) ⁻¹' diskCircle := fun _ h =>
    (diskRot_preimage_diskCircle γ).ge (diskCircle_subset_preimage C Subtype.val h)
  refine (cohomologyMap_cohomologyMap_apply _ 2 hv (continuous_diskRot hγ) hc
    (fun _ => rfl) (diskCircle_subset_preimage C (Subtype.val : γ ⁻¹' A → C))
    (diskRot_preimage_diskCircle γ).ge hsub _).trans ?_
  let f₀ : C(↥(γ ⁻¹' A) × Disk, C × Disk) := ⟨_, hc⟩
  let f₁ : C(↥(γ ⁻¹' A) × Disk, C × Disk) := ⟨_, hv⟩
  have hθ' : Continuous fun c : ↥(γ ⁻¹' A) => θ ⟨γ c, c.2⟩ :=
    hθ.comp (Continuous.subtype_mk (hγ.comp continuous_subtype_val) _)
  let F : f₀.Homotopy f₁ :=
    { toFun := fun q => (q.2.1.1, circleSmulDisk (Circle.exp ((1 - q.1) * θ ⟨γ q.2.1, q.2.1.2⟩))
        q.2.2)
      continuous_toFun := (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_circleSmulDisk.comp ((Circle.exp.continuous.comp
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (hθ'.comp (continuous_fst.comp continuous_snd)))).prodMk
          (continuous_snd.comp continuous_snd)))
      map_zero_left := fun p => by
        refine Prod.ext rfl (Subtype.ext ?_)
        change (Circle.exp ((1 - 0) * θ ⟨γ p.1, p.1.2⟩) : ℂ) * p.2 = (γ p.1 : ℂ) * p.2
        rw [sub_zero, one_mul, hθa]
      map_one_left := fun p => by
        refine Prod.ext rfl (Subtype.ext ?_)
        change (Circle.exp ((1 - 1) * θ ⟨γ p.1, p.1.2⟩) : ℂ) * p.2 = p.2
        rw [sub_self, zero_mul, Circle.exp_zero, Circle.coe_one, one_mul] }
  have hF : ∀ t : unitInterval, ∀ x ∈ (diskCircle : Set (↥(γ ⁻¹' A) × Disk)),
      F (t, x) ∈ (diskCircle : Set (C × Disk)) := fun t x hx => by
    rw [mem_diskCircle] at hx ⊢
    change ‖(Circle.exp ((1 - t) * θ ⟨γ x.1, x.1.2⟩) : ℂ) * x.2‖ = 1
    rw [norm_mul, Circle.norm_coe, one_mul, hx]
  have e := cohomologyMap_eq_of_homotopy .rel (Smith.fieldCoeff.{v, u} R) 2 F hF hsub
    (diskCircle_subset_preimage C (Subtype.val : γ ⁻¹' A → C))
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) (diskThomClass R C)

/-- **Rotations fix the Thom class**: for a map `γ : C → T`, the rotation
`(c, z) ↦ (c, γ(c) z)` of `(C × D², C × S¹)` fixes `U_C`. -/
theorem cohomologyMap_diskRot_diskThomClass {C : Type u} [TopologicalSpace C]
    [ParacompactSpace C] [T2Space C] {γ : C → Circle} (hγ : Continuous γ) :
    (cohomologyMap .rel _ 2 (continuous_diskRot hγ) (punit_equivariant _)
      (diskRot_preimage_diskCircle γ).ge).hom (diskThomClass R C) = diskThomClass R C := by
  have hc : Continuous fun g : Circle => (g : ℂ) := continuous_subtype_val
  have hp : IsClosed {g : Circle | 0 ≤ (g : ℂ).re} :=
    isClosed_le continuous_const (Complex.continuous_re.comp hc)
  have hm : IsClosed {g : Circle | (g : ℂ).re ≤ 0} :=
    isClosed_le (Complex.continuous_re.comp hc) continuous_const
  refine eq_of_diskRestrict_eq _ (hp.preimage hγ) (hm.preimage hγ)
    (eq_univ_of_forall fun c => le_total 0 (γ c : ℂ).re)
    (diskRestrict_diskRot R hγ hp (θ := fun a => Complex.arg (a : ℂ)) ?_ fun a =>
      Circle.coe_injective (diskDir_of_norm_eq_one (Circle.norm_coe a.1)))
    (diskRestrict_diskRot R hγ hm (θ := fun a => Complex.arg (-(a : ℂ)) + Real.pi) ?_
      fun a => ?_)
  · refine continuous_iff_continuousAt.2 fun a => ?_
    exact ContinuousAt.comp (g := Complex.arg) (f := fun a : ↥{g : Circle | 0 ≤ (g : ℂ).re} =>
      ((a : Circle) : ℂ)) (Complex.continuousAt_arg (mem_slitPlane_of_re_nonneg a.2))
      (hc.comp continuous_subtype_val).continuousAt
  · refine continuous_iff_continuousAt.2 fun a => ?_
    have ha : 0 ≤ ((-a.1 : Circle) : ℂ).re := by
      rw [Circle.coe_neg, Complex.neg_re]
      linarith [a.2.out]
    have h := ContinuousAt.comp (g := Complex.arg)
      (f := fun a : ↥{g : Circle | (g : ℂ).re ≤ 0} => -((a : Circle) : ℂ))
      (x := a) (Complex.continuousAt_arg (mem_slitPlane_of_re_nonneg ha))
      ((continuous_neg.comp (hc.comp continuous_subtype_val)).continuousAt)
    exact ContinuousAt.add (f := fun a : ↥{g : Circle | (g : ℂ).re ≤ 0} => Complex.arg (-(a : ℂ)))
      (g := fun _ => Real.pi) h continuousAt_const
  · refine Circle.coe_injective ?_
    have h : (diskDir (-(a : ℂ)) : ℂ) = -(a : ℂ) :=
      diskDir_of_norm_eq_one (by rw [norm_neg, Circle.norm_coe])
    rw [diskDir, Circle.coe_exp] at h
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, h, Complex.exp_pi_mul_I,
      mul_neg_one, neg_neg]

end Rotation

end TopComb.Cech
