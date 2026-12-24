module

public import TopComb.GCW.Quotient
public import TopComb.TransformationGroups.BasicExamples.OrbitSpaceModels
public import TopComb.TransformationGroups.InductionAdjunction

/-!
# Chapter I, Section 4: exercises

Exercises of (4.14) in Chapter I of T. tom Dieck, *Transformation Groups* (pp. 36–37). The induced
space `G ×_H X` is `TopComb.TwistedProduct H X` with classes
`[g, x] = TopComb.TwistedProduct.mk g x`, as in `TomDieck.ChapterI.Section4`. The displays (4.5),
(4.6), (4.7) and (4.13), whose verification is Exercise 6, are `proposition_I_4_5`,
`display_I_4_6`, `display_I_4_7` and `display_I_4_13` there.
-/

@[expose] public section

open Set Topology MulAction TauCeti TopComb TopComb.TwistedProduct

namespace TomDieck

section Induction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  {X : Type*} [TopologicalSpace X] [MulAction H X]

/-- **Exercise I.(4.14).1** (p. 36). For an `H`-space `A`, the inclusion `A → G ×_H A`,
`a ↦ [e, a]`, induces a homeomorphism `A/H ≅ (G ×_H A)/G`. -/
theorem exercise_I_4_14_1 [ContinuousConstSMul H X] :
    ∃ e : orbitRel.Quotient H X ≃ₜ orbitRel.Quotient G (TwistedProduct H X),
      ∀ a : X, e (Quotient.mk _ a) = Quotient.mk _ (mk 1 a) :=
  ⟨orbitQuotientHomeomorph, fun _ => rfl⟩

omit [TopologicalSpace X] [MulAction H X] in
/-- **Exercise I.(4.14).2** (p. 36). For a right `H`-space `X`, a left `H`- and right `K`-space `Y`
with commuting actions, and a left `K`-space `Z` there is a homeomorphism
`(X ×_H Y) ×_K Z ≅ X ×_H (Y ×_K Z)`, `((x, y), z) ↦ (x, (y, z))`. Right actions are given as left
actions by inverse elements, and `X ×_H Y` is the orbit space of the diagonal action. -/
theorem exercise_I_4_14_2 {H K X Y Z : Type*} [Group H] [Group K] [MulAction H X] [MulAction H Y]
    [MulAction K Y] [SMulCommClass H K Y] [MulAction K Z] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [ContinuousConstSMul H X] [ContinuousConstSMul H Y]
    [ContinuousConstSMul K Y] [ContinuousConstSMul K Z] :
    letI := balancedProductSMulRight H X Y K
    letI := balancedProductSMulLeft K Y Z H
    ∃ e : BalancedProduct K (BalancedProduct H X Y) Z ≃ₜ
        BalancedProduct H X (BalancedProduct K Y Z),
      ∀ x y z, e (BalancedProduct.mk K (BalancedProduct.mk H x y) z) =
        BalancedProduct.mk H x (BalancedProduct.mk K y z) :=
  ⟨balancedProductAssocHomeomorph, balancedProductAssocHomeomorph_mk⟩

omit [TopologicalSpace X] [MulAction H X] in
/-- **Exercise I.(4.14).3** (p. 36). For subgroups `K ⊆ H ⊆ G` and a `K`-space `X` there is a
`G`-homeomorphism `G ×_K X ≅ G ×_H (H ×_K X)`, `[g, x] ↦ [g, [e, x]]`. Here `K` is regarded as a
subgroup of `H`. -/
theorem exercise_I_4_14_3 {K : Subgroup G} (hKH : K ≤ H) {X : Type*} [TopologicalSpace X]
    [MulAction K X] [ContinuousConstSMul K X] :
    letI := subgroupOfMulAction X hKH
    ∃ e : TwistedProduct K X ≃ₜ TwistedProduct H (TwistedProduct (K.subgroupOf H) X),
      (∀ g x, e (mk g x) = mk g (mk 1 x)) ∧ ∀ (g : G) z, e (g • z) = g • e z :=
  ⟨subgroupHomeomorph X hKH, subgroupHomeomorph_mk X hKH, subgroupHomeomorph_smul X hKH⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] in
/-- **Exercise I.(4.14).4** (p. 36). The isotropy group of `G ×_H X` at `[g, x]` is `g H_x g⁻¹`. -/
theorem exercise_I_4_14_4 (g : G) (x : X) :
    stabilizer G (mk g x : TwistedProduct H X) =
      ((stabilizer H x).map H.subtype).map (MulAut.conj g).toMonoidHom := by
  rw [mk_eq_smul_mk_one, stabilizer_smul_eq_stabilizer_map_conj, stabilizer_mk_one]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] in
/-- **Exercise I.(4.14).9** (p. 37). For subgroups `H`, `K` of `G` and an `H`-space `X`, the fixed
point set `(G ×_H X)^K` consists of the classes `[g, x]` with `g⁻¹ K g ⊆ H` and
`x ∈ X^{g⁻¹ K g}`. -/
theorem exercise_I_4_14_9 (K : Subgroup G) (g : G) (x : X) :
    (mk g x : TwistedProduct H X) ∈ fixedPoints K (TwistedProduct H X) ↔
      ∃ h : ∀ k ∈ K, g⁻¹ * k * g ∈ H, ∀ (k : G) (hk : k ∈ K),
        (⟨g⁻¹ * k * g, h k hk⟩ : H) • x = x := by
  have key : ∀ k : G, k • (mk g x : TwistedProduct H X) = mk g x ↔
      ∃ h : g⁻¹ * k * g ∈ H, (⟨g⁻¹ * k * g, h⟩ : H) • x = x := by
    intro k
    rw [smul_mk, eq_comm, mk_eq_mk_iff]
    constructor
    · rintro ⟨h, hh, hx⟩
      have h1 : g⁻¹ * k * g = h := by rw [mul_assoc, hh, inv_mul_cancel_left]
      refine ⟨h1 ▸ h.2, ?_⟩
      rw [show (⟨g⁻¹ * k * g, h1 ▸ h.2⟩ : H) = h from Subtype.ext h1]
      exact hx.symm
    · rintro ⟨h, hx⟩
      exact ⟨⟨_, h⟩, by simp [mul_assoc], hx.symm⟩
  constructor
  · intro h
    have h' : ∀ k (hk : k ∈ K), _ := fun k hk => (key k).1 (h ⟨k, hk⟩)
    exact ⟨fun k hk => (h' k hk).1, fun k hk => (h' k hk).2⟩
  · rintro ⟨h, hx⟩ ⟨k, hk⟩
    exact (key k).2 ⟨h k hk, hx k hk⟩

omit [TopologicalSpace X] [MulAction H X] in
/-- **Exercise I.(4.14).10** (p. 37). For a `G`-space `X`, the map `[g, x] ↦ (g H, g x)` is a
`G`-homeomorphism `G ×_H X ≅ G/H × X`. -/
theorem exercise_I_4_14_10 (H : Subgroup G) {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] :
    ∃ e : TwistedProduct H X ≃ₜ (G ⧸ H) × X,
      (∀ (g : G) (x : X), e (mk g x) = ((g : G ⧸ H), g • x)) ∧
        ∀ (g : G) z, e (g • z) = g • e z := by
  let f : TwistedProduct H X → (G ⧸ H) × X := lift (fun g x => ((g : G ⧸ H), g • x))
    fun g h x => Prod.ext (QuotientGroup.eq.2 (by simp)) (mul_smul g (h : G) x)
  have hfmk : ∀ (g : G) (x : X), f (mk g x) = ((g : G ⧸ H), g • x) := fun g x => by
    simp only [f, lift_mk]
  have hf : Continuous f := continuous_lift (by fun_prop)
  have hq : IsOpenQuotientMap (Prod.map (QuotientGroup.mk : G → G ⧸ H) (id : X → X)) :=
    (QuotientGroup.isOpenQuotientMap_mk).prodMap .id
  let s : G × X ≃ₜ G × X :=
    { toFun := fun p => (p.1, p.1 • p.2)
      invFun := fun p => (p.1, p.1⁻¹ • p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcomp : f ∘ (mk' : G × X → TwistedProduct H X) =
      Prod.map (QuotientGroup.mk : G → G ⧸ H) id ∘ s :=
    funext fun p => hfmk p.1 p.2
  have hsurj : Function.Surjective (f ∘ (mk' : G × X → TwistedProduct H X)) := by
    rw [hcomp]
    exact hq.surjective.comp s.surjective
  have hopen : IsOpenMap (f ∘ (mk' : G × X → TwistedProduct H X)) := by
    rw [hcomp]
    exact hq.isOpenMap.comp s.isOpenMap
  have hinj : Function.Injective f := by
    intro z w hzw
    induction z using ind with | hp g x =>
    induction w using ind with | hp g' x' =>
    rw [hfmk, hfmk] at hzw
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hzw
    have h3 : g⁻¹ * g' ∈ H := QuotientGroup.eq.1 h1
    refine mk_eq_mk_iff.2 ⟨⟨_, h3⟩, by simp, ?_⟩
    change x = (g⁻¹ * g') • x'
    rw [mul_smul, show g' • x' = g • x from h2.symm, inv_smul_smul]
  have hfo : IsOpenMap f := fun U hU => by
    rw [← image_preimage_eq U (isOpenQuotientMap_mk' (H := H) (A := X)).surjective, ← image_comp]
    exact hopen _ (hU.preimage continuous_mk')
  have hh : IsHomeomorph f := ⟨hf, hfo, hinj, hsurj.of_comp⟩
  refine ⟨hh.homeomorph, hfmk, fun g z => ?_⟩
  induction z using ind with | hp g' x =>
  change f (g • mk g' x) = g • f (mk g' x)
  rw [smul_mk, hfmk, hfmk]
  exact Prod.ext rfl (mul_smul g g' x)

omit [TopologicalSpace X] [MulAction H X] [IsTopologicalGroup G] in
/-- **Exercise I.(4.14).11** (p. 37). Let `A` be a `G`-subspace of the `G`-space `X` and let `X/A`
be the space obtained by identifying `A` with a point. If `G` is locally compact, there is an
induced continuous action of `G` on `X/A` such that the quotient map `p : X → X/A` is equivariant.
(For `A = ∅`, the space `X/A` is `X` with an additional point.) -/
theorem exercise_I_4_14_11 [LocallyCompactSpace G] {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (A : SubMulAction G X) :
    (∀ x x' : X, Collapse.mk A x = Collapse.mk A x' ↔ x = x' ∨ x ∈ A ∧ x' ∈ A) ∧
      (∀ S : Set (Collapse A), IsClosed S ↔ IsClosed (Collapse.mk A ⁻¹' S)) ∧
      ContinuousSMul G (Collapse A) ∧
      ∀ (g : G) (x : X), Collapse.mk A (g • x) = g • Collapse.mk A x := by
  refine ⟨fun x x' => ⟨fun h => ?_, ?_⟩, fun _ => Collapse.isClosed_iff, inferInstance,
    fun _ _ => rfl⟩
  · by_cases hx : x ∈ A
    · exact .inr ⟨hx, Collapse.mk_eq_pt_iff.1 (h.symm.trans (Collapse.mk_of_mem hx))⟩
    · exact .inl ((Collapse.mk_eq_mk_iff hx).1 h)
  · rintro (rfl | ⟨h, h'⟩)
    · rfl
    · exact (Collapse.mk_of_mem h).trans (Collapse.mk_of_mem h').symm

end Induction

section InducedAlong

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
  (α : H →* G) (Y : Type*) [TopologicalSpace Y] [MulAction H Y]

/-- The product `G × Y` for a homomorphism `α : H → G` and an `H`-space `Y`, with the action
`h (g, y) = (g α(h)⁻¹, h y)` of `H` and the action `g' (g, y) = (g' g, y)` of `G`. -/
def InducedPairs (_α : H →* G) (Y : Type*) : Type _ := G × Y

instance : TopologicalSpace (InducedPairs α Y) := inferInstanceAs (TopologicalSpace (G × Y))

instance : MulAction H (InducedPairs α Y) where
  smul h p := (p.1 * (α h)⁻¹, h • p.2)
  one_smul p := Prod.ext (by change p.1 * (α 1)⁻¹ = p.1; simp) (one_smul H p.2)
  mul_smul h k p := Prod.ext
    (by change p.1 * (α (h * k))⁻¹ = p.1 * (α k)⁻¹ * (α h)⁻¹; simp [mul_assoc]) (mul_smul h k p.2)

instance : MulAction G (InducedPairs α Y) where
  smul g p := (g * p.1, p.2)
  one_smul _ := Prod.ext (one_mul _) rfl
  mul_smul g k _ := Prod.ext (mul_assoc g k _) rfl

instance : SMulCommClass H G (InducedPairs α Y) :=
  ⟨fun _ g p => Prod.ext (mul_assoc g p.1 _) rfl⟩

/-- The space `G ×_α Y` (p. 36), the quotient of `G × Y` by the relation
`(g, y) ∼ (g α(h), h⁻¹ y)`. -/
abbrev InducedAlong : Type _ := orbitRel.Quotient H (InducedPairs α Y)

/-- The action `g' [g, y] = [g' g, y]` of `G` on `G ×_α Y`. -/
noncomputable instance : MulAction G (InducedAlong α Y) :=
  commutingQuotientMulAction H (InducedPairs α Y) G

variable {Y} in
/-- The class of `(g, y)` in `G ×_α Y`. -/
def InducedAlong.mk (g : G) (y : Y) : InducedAlong α Y :=
  Quotient.mk (orbitRel H (InducedPairs α Y)) (g, y)

/-- **Exercise I.(4.14).5** (p. 36). Let `α : H → G` be a homomorphism of topological groups (its
continuity makes `res_α` take values in `H`-spaces and is not used otherwise). For an `H`-space
`Y`, the space `G ×_α Y`, the quotient of `G × Y` by `(g, y) ∼ (g α(h), h⁻¹ y)`, is a `G`-space with
the action `g' [g, y] = [g' g, y]`. For a `G`-space `X`, with `H` acting on `X` by
`(h, x) ↦ α(h) x`, there is a bijection `Top_G(G ×_α Y, X) ≅ Top_H(Y, res_α X)`, which
sends `F` to `y ↦ F [e, y]`. -/
theorem exercise_I_4_14_5 [IsTopologicalGroup G] [ContinuousConstSMul H Y] :
    ContinuousSMul G (InducedAlong α Y) ∧
      (∀ (g : G) (h : H) (y : Y),
        InducedAlong.mk α (g * α h) (h⁻¹ • y) = InducedAlong.mk α g y) ∧
      ∀ (X : Type*) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X],
        letI : MulAction H X := MulAction.compHom X α
        ∃ e : EquivariantMap G (InducedAlong α Y) X ≃ EquivariantMap H Y X,
          (∀ F y, e F y = F (InducedAlong.mk α 1 y)) ∧
            ∀ f g y, e.symm f (InducedAlong.mk α g y) = g • f y := by
  have hc₁ : ContinuousConstSMul H (InducedPairs α Y) :=
    ⟨fun h => (continuous_fst.mul continuous_const).prodMk
      ((continuous_const_smul h).comp continuous_snd)⟩
  have hc₂ : ContinuousSMul G (InducedPairs α Y) :=
    ⟨(continuous_fst.mul continuous_snd.fst).prodMk continuous_snd.snd⟩
  have hrel : ∀ (g : G) (h : H) (y : Y),
      InducedAlong.mk α (g * α h) (h⁻¹ • y) = InducedAlong.mk α g y := fun g h y =>
    Quotient.sound (orbitRel_apply.2 ⟨h⁻¹, Prod.ext (by
      change g * (α h⁻¹)⁻¹ = g * α h
      simp) rfl⟩)
  refine ⟨continuousSMul_commutingQuotient, hrel, fun X _ _ _ => ?_⟩
  let : MulAction H X := MulAction.compHom X α
  have hmk : ∀ (g g' : G) (y : Y), g • InducedAlong.mk α g' y = InducedAlong.mk α (g * g') y :=
    fun _ _ _ => rfl
  refine ⟨⟨fun F => ⟨⟨fun y => F (InducedAlong.mk α 1 y), F.continuous.comp
      (continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id))⟩, fun h y => ?_⟩,
    fun f => ⟨⟨Quotient.lift (fun p : InducedPairs α Y => p.1 • f p.2) ?_, ?_⟩, ?_⟩,
    fun F => ?_, fun f => ?_⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
  · change F (InducedAlong.mk α 1 (h • y)) = α h • F (InducedAlong.mk α 1 y)
    rw [← F.map_smul, hmk, mul_one, ← hrel (α h) h⁻¹ y]
    simp
  · rintro _ ⟨g, y⟩ ⟨h, rfl⟩
    change (g * (α h)⁻¹) • f (h • y) = g • f y
    rw [f.map_smul]
    change (g * (α h)⁻¹) • α h • f y = g • f y
    rw [smul_smul, inv_mul_cancel_right]
  · exact Continuous.quotient_lift (continuous_fst.smul (f.continuous.comp continuous_snd)) _
  · intro g z
    induction z using Quotient.inductionOn with
    | h p => exact mul_smul g p.1 (f p.2)
  · refine DFunLike.ext _ _ fun z => ?_
    induction z using Quotient.inductionOn with
    | h p =>
      change p.1 • F (InducedAlong.mk α 1 p.2) = F (InducedAlong.mk α p.1 p.2)
      rw [← F.map_smul, hmk, mul_one]
  · exact DFunLike.ext _ _ fun y => one_smul G (f y)

end InducedAlong

end TomDieck
