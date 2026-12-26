module

public import TopComb.Arrangement.Deligne.Asphericity
public import TopComb.Arrangement.Deligne.Isometry
public import TopComb.ArtinGroups.CoxeterArrangement
public import TopComb.ArtinGroups.PositiveLift
public import TopComb.GraphConfiguration.StratifyingPoset
public import TopComb.Nerve.LowerFiniteFiber
public import TopComb.Nerve.UpperFiber

/-!
# A contractible poset with a free action of the Artin group

Let `W` be a finite Coxeter group with its reflection arrangement in `V`. For a pair `(A, B)` of
faces that lie on no common hyperplane let `A ∘ B` be the region that one reaches from `A` by a
small step in the direction of `B`. The poset of this module consists of the triples `(A, B, a)`,
where `a` is an element of the Artin group whose image in `W` corresponds to the region `A ∘ B`, and
`(A, B, a) ≤ (A', B', b)` if `A ≤ A'`, `B ≤ B'` and `b` is the product of `a` with the positive lift
of `a⁻¹ b`, considered in `W`.

The Artin group acts on this poset: on the pairs through `W`, and on the third component by the
multiplication on the left. The order complex of the poset is contractible, since the map
`(A, B) ↦ (A, A ∘ B)` to the Salvetti poset has contractible fibers and the covering of the Salvetti
poset that belongs to the groupoid of galleries is contractible by Deligne's theorem.

## Main definitions

* `CoxeterArrangement.ArtinPair h`: the poset, with the action of the Artin group.

## Main results

* `CoxeterArrangement.artinPair_le_iff`: the order;
* `CoxeterArrangement.contractibleSpace_orderComplex_artinPair`: **the order complex is
  contractible** if the arrangement is simplicial.

## References

* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
* M. Salvetti, *Topology of the complement of real hyperplanes in ℂ^N*, Invent. Math. 88 (1987),
  603–618.
-/

@[expose] public section

open Set CategoryTheory TauCeti TauCeti.AbstractSimplicialComplex
open scoped TopComb.SignVector ContinuousMap

/-! ### Upper fibers over posets with finite upper sets -/

namespace TopComb.ArtinGroups

/-- Let `f : P → Q` be an order-preserving map such that every element of `Q` has only finitely many
elements above it, and such that the order complexes of the sets `{x | y ≤ f x}` are contractible.
If the order complex of `Q` is contractible, then so is the order complex of `P`. -/
theorem contractibleSpace_orderComplex_of_upper_fibers {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] (hQ : ∀ y : Q, (Ici y).Finite) (f : P →o Q)
    (hf : ∀ y : Q, ContractibleSpace (orderComplex {x : P // y ≤ f x}).Realization)
    (hc : ContractibleSpace (orderComplex Q).Realization) :
    ContractibleSpace (orderComplex P).Realization := by
  classical
  obtain ⟨e, -⟩ := Nerve.exists_homotopyEquiv_orderComplexMap_of_finite_Iic (Q := Qᵒᵈ)
    (fun y => hQ (OrderDual.ofDual y)) f.dual fun y => by
      let i : {x : P // OrderDual.ofDual y ≤ f x}ᵒᵈ ≃o {x : Pᵒᵈ // f.dual x ≤ y} :=
        { toFun := fun x => ⟨OrderDual.toDual (OrderDual.ofDual x).1, (OrderDual.ofDual x).2⟩
          invFun := fun x => OrderDual.toDual ⟨OrderDual.ofDual x.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      have := hf (OrderDual.ofDual y)
      exact ((Nerve.orderComplexDualHomeomorph _).trans
        (Nerve.orderComplexHomeomorphOfOrderIso i)).symm.contractibleSpace
  have h1 := (Nerve.orderComplexDualHomeomorph Q).symm.contractibleSpace
  have h2 := e.contractibleSpace
  exact (Nerve.orderComplexDualHomeomorph P).contractibleSpace

namespace CoxeterArrangement

open Gallery AffineArrangement

variable {ι B W V : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

section Order

variable [AddCommGroup V] [Module ℝ V] {l : ι → V →ₗ[ℝ] ℝ} [Finite ι]
  {h : CoxeterArrangement cs l}

/-! ### The map to the Salvetti poset -/

/-- The pair `(A, A ∘ B)`. -/
noncomputable def toSalvetti (t : h.FacePair) : SalvettiPoset (centralForms l) :=
  SalvettiPoset.ofLE t.1.1 (reg t) (SignVector.conforms_comp _ _)

@[simp] theorem reg_toSalvetti (t : h.FacePair) : (toSalvetti t).reg = reg t := rfl

/-- An element `(A, C)` of the Salvetti poset is below `(A', A' ∘ B')` if and only if `A ≤ A'` and
the signs of `C` are the ones of `B'` where `A'` has the sign zero. -/
theorem le_toSalvetti_iff {p : SalvettiPoset (centralForms l)} {t : h.FacePair} :
    p ≤ toSalvetti t ↔ p.face ≤ t.1.1 ∧ ∀ i, t.1.1.signs i = 0 → t.1.2.signs i = p.reg.signs i := by
  refine and_congr_right fun _ => funext_iff.trans (forall_congr' fun i => ?_)
  change (reg t).signs i = (if t.1.1.signs i = 0 then p.reg.signs i else t.1.1.signs i) ↔ _
  rw [signs_reg]
  split_ifs with h0
  · exact ⟨fun h1 _ => h1, fun h1 => h1 h0⟩
  · exact ⟨fun _ h1 => absurd h1 h0, fun _ => rfl⟩

/-- The map `(A, B) ↦ (A, A ∘ B)` is order-preserving. -/
noncomputable def salvettiHom (h : CoxeterArrangement cs l) :
    h.FacePair →o SalvettiPoset (centralForms l) where
  toFun := toSalvetti
  monotone' t t' ht := le_toSalvetti_iff.2 ⟨ht.1, fun i h0 => by
    have h1 : t.1.1.signs i = 0 := by
      by_contra h2
      exact h2 ((ht.1 i h2).trans h0)
    change _ = (reg t).signs i
    rw [signs_reg, h1, ite_eq_left rfl]
    exact (ht.2 i ((t.2 i).resolve_left (not_not.2 h1))).symm⟩

/-- The functor from the pairs of faces to the groupoid of galleries. -/
noncomputable def pairFunctor (h : CoxeterArrangement cs l) : h.FacePair ⥤ Gal (Region l) :=
  (salvettiHom h).monotone.functor ⋙ salvettiGalFunctor l

theorem galMap_region_bijective (h : CoxeterArrangement cs l) (C D : Chambers cs) :
    Function.Bijective (galMap (C := C) (D := D) h.region h.d_region) :=
  galMap_bijective h.regionEquiv h.d_region C D

omit [Finite ι] in
theorem facePair_le_iff {t t' : h.FacePair} :
    t ≤ t' ↔ t.1.1 ≤ t'.1.1 ∧ t.1.2 ≤ t'.1.2 := Iff.rfl

/-! ### The poset -/

/-- **The triples `(A, B, a)`** of a pair of faces and an element of the Artin group over the region
`A ∘ B`. -/
@[ext] structure ArtinPair (h : CoxeterArrangement cs l) where
  /-- The pair of faces. -/
  pair : h.FacePair
  /-- The element of the Artin group. -/
  elt : ArtinGroup M
  region_eq : h.region ⟨ArtinGroup.toCoxeterGroup cs elt⟩ = reg pair

/-- The morphism of the groupoid of galleries that is given by an element of the Artin group. -/
noncomputable def homOfArtin (h : CoxeterArrangement cs l) (a : ArtinGroup M) (R : Region l)
    (hR : h.region (Chambers.artinEquiv cs a).target = R) : gpt (h.region ⟨1⟩) ⟶ gpt R :=
  galMap h.region h.d_region (Chambers.artinEquiv cs a).hom ≫ eqToHom (congrArg gpt hR)

theorem target_artinEquiv_eq (a : ArtinGroup M) :
    (Chambers.artinEquiv cs a).target = ⟨ArtinGroup.toCoxeterGroup cs a⟩ :=
  Chambers.ext (Chambers.target_artinEquiv a)

/-- The composition with minimal galleries is the multiplication with a positive lift. -/
theorem homOfArtin_comp_geod {a b : ArtinGroup M} {R R' : Region l}
    (hR : h.region (Chambers.artinEquiv cs a).target = R)
    (hR' : h.region (Chambers.artinEquiv cs b).target = R') :
    homOfArtin h a R hR ≫ gmk (geod R R') = homOfArtin h b R' hR' ↔
      a * posLift cs ((ArtinGroup.toCoxeterGroup cs a)⁻¹ * ArtinGroup.toCoxeterGroup cs b) = b := by
  subst hR hR'
  have hsymm : ∀ a, Chambers.toArtin cs (Chambers.artinEquiv cs a).hom = a :=
    (Chambers.artinEquiv cs).symm_apply_apply
  have h1 : Chambers.toArtin cs ((Chambers.artinEquiv cs a).hom ≫
      gmk (geod (Chambers.artinEquiv cs a).target (Chambers.artinEquiv cs b).target)) =
        a * posLift cs ((ArtinGroup.toCoxeterGroup cs a)⁻¹ * ArtinGroup.toCoxeterGroup cs b) := by
    rw [Chambers.toArtin_comp, hsymm, toArtin_gmk_geod, target_artinEquiv_eq, target_artinEquiv_eq]
  simp only [homOfArtin, eqToHom_refl, Category.comp_id]
  rw [← posMap_geod h.region h.d_region, ← galMap_gmk h.region h.d_region, ← galMap_comp,
    ← h1]
  constructor
  · intro h2
    rw [(galMap_region_bijective h _ _).1 h2, hsymm]
  · intro h2
    congr 1
    have h3 := (Chambers.artinEquiv cs).symm.injective (a₁ := ⟨_, (Chambers.artinEquiv cs a).hom ≫
      gmk (geod (Chambers.artinEquiv cs a).target (Chambers.artinEquiv cs b).target)⟩)
      (a₂ := Chambers.artinEquiv cs b) (h2.trans (hsymm b).symm)
    exact eq_of_heq ((GalFrom.mk.injEq ..).mp h3).2

/-- A triple as an element of the poset of arrows. -/
noncomputable def ArtinPair.toArrow (q : h.ArtinPair) :
    ArrowPoset (pairFunctor h) (gpt (h.region ⟨1⟩)) where
  base := q.pair
  hom := homOfArtin h q.elt (reg q.pair) ((congrArg _ (target_artinEquiv_eq _)).trans q.region_eq)

theorem ArtinPair.toArrow_le_iff {q q' : h.ArtinPair} : q.toArrow ≤ q'.toArrow ↔ q.pair ≤ q'.pair ∧
    q.elt * posLift cs ((ArtinGroup.toCoxeterGroup cs q.elt)⁻¹ *
      ArtinGroup.toCoxeterGroup cs q'.elt) = q'.elt := by
  rw [← homOfArtin_comp_geod (h := h) ((congrArg _ (target_artinEquiv_eq _)).trans q.region_eq)
    ((congrArg _ (target_artinEquiv_eq _)).trans q'.region_eq)]
  exact ⟨fun h1 => ⟨h1.1, h1.2⟩, fun h1 => ⟨h1.1, h1.2⟩⟩

theorem ArtinPair.toArrow_injective : Function.Injective (ArtinPair.toArrow (h := h)) := by
  intro q q' hq
  have h1 := toArrow_le_iff.1 hq.le
  have h2 : q.pair = q'.pair := congrArg ArrowPoset.base hq
  refine ArtinPair.ext h2 ?_
  have h3 : ArtinGroup.toCoxeterGroup cs q.elt = ArtinGroup.toCoxeterGroup cs q'.elt :=
    Chambers.mk.inj (h.region_injective (q.region_eq.trans
      ((congrArg reg h2).trans q'.region_eq.symm)))
  rw [← h1.2, h3, inv_mul_cancel, posLift_one, mul_one]

theorem ArtinPair.toArrow_surjective : Function.Surjective (ArtinPair.toArrow (h := h)) := by
  rintro ⟨t, g⟩
  change gpt (h.region ⟨1⟩) ⟶ gpt (reg t) at g
  obtain ⟨u, hu⟩ : ∃ u, h.region u = reg t := h.regionEquiv.surjective _
  obtain ⟨f, hf⟩ := (galMap_region_bijective h ⟨1⟩ u).2
    (g ≫ eqToHom (congrArg gpt hu.symm))
  let a := (Chambers.artinEquiv cs).symm ⟨u, f⟩
  have ha : Chambers.artinEquiv cs a = ⟨u, f⟩ := (Chambers.artinEquiv cs).apply_symm_apply _
  have ha' : h.region ⟨ArtinGroup.toCoxeterGroup cs a⟩ = reg t := by
    rw [← target_artinEquiv_eq, ha, hu]
  have key : ∀ (x : GalFrom (⟨1⟩ : Chambers cs)) (_ : x = ⟨u, f⟩) (h1 : h.region x.target = reg t),
      galMap h.region h.d_region x.hom ≫ eqToHom (congrArg gpt h1) = g := by
    rintro _ rfl h1
    change galMap h.region h.d_region f ≫ _ = g
    rw [hf, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact ⟨⟨t, a, ha'⟩, congrArg (ArrowPoset.mk t) (key _ ha
    ((congrArg _ (target_artinEquiv_eq _)).trans ha'))⟩

/-- **The order of the triples** `(A, B, a)`: `(A, B, a) ≤ (A', B', b)` if `A ≤ A'`, `B ≤ B'` and
`b` is the product of `a` with the positive lift of the element `a⁻¹ b` of `W`. -/
noncomputable instance : PartialOrder h.ArtinPair :=
  .lift _ ArtinPair.toArrow_injective

theorem artinPair_le_iff {q q' : h.ArtinPair} : q ≤ q' ↔ q.pair ≤ q'.pair ∧
    q.elt * posLift cs ((ArtinGroup.toCoxeterGroup cs q.elt)⁻¹ *
      ArtinGroup.toCoxeterGroup cs q'.elt) = q'.elt := ArtinPair.toArrow_le_iff

/-- The triples are the poset of arrows of the functor to the groupoid of galleries. -/
noncomputable def artinPairIso (h : CoxeterArrangement cs l) :
    h.ArtinPair ≃o ArrowPoset (pairFunctor h) (gpt (h.region ⟨1⟩)) where
  toEquiv := Equiv.ofBijective _ ⟨ArtinPair.toArrow_injective, ArtinPair.toArrow_surjective⟩
  map_rel_iff' := Iff.rfl

/-- **The Artin group acts on the triples.** -/
noncomputable instance : MulAction (ArtinGroup M) h.ArtinPair where
  smul a q := ⟨ArtinGroup.toCoxeterGroup cs a • q.pair, a * q.elt, by
    have h1 : (h.region ⟨ArtinGroup.toCoxeterGroup cs (a * q.elt)⟩).face =
        (reg (ArtinGroup.toCoxeterGroup cs a • q.pair)).face := by
      rw [face_reg_smul, ← q.region_eq, h.smulFace_region, map_mul]
    exact Region.ext fun i => congrFun (congrArg Face.signs h1) i⟩
  one_smul q := ArtinPair.ext ((congrArg (· • q.pair) (map_one _)).trans (one_smul _ _))
    (one_mul _)
  mul_smul a b q := ArtinPair.ext ((congrArg (· • q.pair) (map_mul _ _ _)).trans (mul_smul _ _ _))
    (mul_assoc _ _ _)

theorem artinPair_smul_pair (a : ArtinGroup M) (q : h.ArtinPair) :
    (a • q).pair = ArtinGroup.toCoxeterGroup cs a • q.pair := rfl

theorem artinPair_smul_elt (a : ArtinGroup M) (q : h.ArtinPair) : (a • q).elt = a * q.elt := rfl

instance : CovariantClass (ArtinGroup M) h.ArtinPair (· • ·) (· ≤ ·) where
  elim a q q' hq := by
    replace hq := artinPair_le_iff.1 hq
    refine artinPair_le_iff.2 ?_
    refine ⟨facePair_smul_mono _ _ _ hq.1, ?_⟩
    rw [artinPair_smul_elt, artinPair_smul_elt, map_mul, map_mul, mul_inv_rev, mul_assoc,
      mul_assoc _ _ (_ * _), inv_mul_cancel_left, hq.2]

end Order

/-! ### Contractibility -/

section Topology

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {l : ι → V →ₗ[ℝ] ℝ}
  [Finite ι] {h : CoxeterArrangement cs l}

/-- The pairs of faces above an element of the Salvetti poset have a contractible order complex. -/
theorem contractibleSpace_orderComplex_fiber (p : SalvettiPoset (centralForms l)) :
    ContractibleSpace (orderComplex {t : h.FacePair // p ≤ toSalvetti t}).Realization := by
  obtain ⟨x₀, hx₀⟩ := exists_faceOf_eq p.face
  obtain ⟨y₀, hy₀⟩ := exists_faceOf_eq p.reg.face
  have hx₁ : ∀ i, SignType.sign (l i x₀) = p.face.signs i := fun i =>
    congrFun (congrArg Face.signs hx₀) i
  have hy₁ : ∀ i, SignType.sign (l i y₀) = p.reg.signs i := fun i =>
    congrFun (congrArg Face.signs hy₀) i
  -- the union of the strata
  let S : Set (V × V) := {z | p.face ≤ faceOf (centralForms l) z.1 ∧
    ∀ i, l i z.1 = 0 → SignType.sign (l i z.2) = p.reg.signs i}
  have hstar : StarConvex ℝ (x₀, y₀) S := by
    rw [starConvex_iff_forall_pos]
    · rintro ⟨x, y⟩ ⟨hx, hy⟩ a b ha hb hab
      have hl : ∀ (i : ι) (v w : V), l i (a • v + b • w) = a * l i v + b * l i w := fun i v w => by
        simp
      have key : ∀ (r s : ℝ), SignType.sign r = SignType.sign s →
          SignType.sign (a * r + b * s) = SignType.sign r := by
        intro r s hrs
        rcases lt_trichotomy r 0 with hr | rfl | hr
        · have hs : s < 0 := sign_eq_neg_one_iff.1 (hrs ▸ sign_neg hr)
          rw [sign_neg hr, sign_neg (by nlinarith)]
        · have hs : s = 0 := sign_eq_zero_iff.1 (hrs ▸ sign_zero)
          simp [hs]
        · have hs : 0 < s := sign_eq_one_iff.1 (hrs ▸ sign_pos hr)
          rw [sign_pos hr, sign_pos (by positivity)]
      have h1 : ∀ i, p.face.signs i ≠ 0 →
          p.face.signs i = SignType.sign (l i (a • x₀ + b • x)) := fun i hi => by
        have h2 : SignType.sign (l i x₀) = SignType.sign (l i x) := (hx₁ i).trans (hx i hi)
        rw [hl, key _ _ h2, hx₁]
      refine ⟨h1, fun i hi => ?_⟩
      have h2 : p.face.signs i = 0 := by
        by_contra h0
        exact h0 ((h1 i h0).trans (sign_eq_zero_iff.2 hi))
      change l i (a • x₀ + b • x) = 0 at hi
      rw [hl, sign_eq_zero_iff.1 ((hx₁ i).trans h2), mul_zero, zero_add] at hi
      have h3 := hy i ((mul_eq_zero.1 hi).resolve_left hb.ne')
      change SignType.sign (l i (a • y₀ + b • y)) = _
      rw [hl, key _ _ ((hy₁ i).trans h3.symm), hy₁]
    · exact ⟨hx₀.ge, fun i _ => hy₁ i⟩
  have hmem : ∀ z ∈ S, ∀ i, signVector (centralForms l) z.1 i ≠ 0 ∨
      signVector (centralForms l) z.2 i ≠ 0 := fun z hz i => by
    by_cases h0 : l i z.1 = 0
    · refine .inr fun h1 => p.reg.ne_zero i ?_
      exact (hz.2 i h0).symm.trans h1
    · exact .inl (sign_ne_zero.2 h0)
  have hS : ∀ {t : h.FacePair}, p ≤ toSalvetti t → ∀ {z : V × V},
      t.1.1 ≤ faceOf _ z.1 → t.1.2 ≤ faceOf _ z.2 → z ∈ S := fun {t} ht {z} h1 h2 => by
    rw [le_toSalvetti_iff] at ht
    refine ⟨ht.1.trans h1, fun i h0 => ?_⟩
    have h3 : t.1.1.signs i = 0 := by
      by_contra h4
      exact h4 ((h1 i h4).trans (sign_eq_zero_iff.2 h0))
    rw [← ht.2 i h3]
    exact (h2 i ((t.2 i).resolve_left (not_not.2 h3))).symm
  have : ContractibleSpace S := hstar.contractibleSpace ⟨(x₀, y₀), hx₀.ge, fun i _ => hy₁ i⟩
  have : Finite {t : h.FacePair // p ≤ toSalvetti t} := inferInstance
  let U : {t : h.FacePair // p ≤ toSalvetti t} → Set (V × V) := fun t =>
    openStar (centralForms l) t.1.1.1 ×ˢ openStar (centralForms l) t.1.1.2
  obtain ⟨e⟩ := StratifyingPoset.nonempty_homotopyEquiv_orderComplex (Y := S)
    (U := fun t => Subtype.val ⁻¹' U t)
    (fun t => ((isOpen_openStar _).prod (isOpen_openStar _)).preimage continuous_subtype_val)
    (fun t t' ht z hz => ⟨openStar_anti (facePair_le_iff.1 ht).1 hz.1,
      openStar_anti (facePair_le_iff.1 ht).2 hz.2⟩)
    (fun t t' z hz hz' => ⟨⟨⟨(faceOf _ z.1.1, faceOf _ z.1.2), hmem _ z.2⟩,
      t.2.trans ((salvettiHom h).monotone ⟨hz.1, hz.2⟩)⟩, facePair_le_iff.2 ⟨hz.1, hz.2⟩,
        facePair_le_iff.2 ⟨hz'.1, hz'.2⟩, self_mem_openStar _, self_mem_openStar _⟩)
    (eq_univ_of_forall fun z => mem_iUnion.2 ⟨⟨⟨(faceOf _ z.1.1, faceOf _ z.1.2), hmem _ z.2⟩,
      le_toSalvetti_iff.2 ⟨z.2.1, fun i h0 => z.2.2 i (sign_eq_zero_iff.1 h0)⟩⟩,
        self_mem_openStar _, self_mem_openStar _⟩) fun t => by
      have h1 : Subtype.val '' (Subtype.val ⁻¹' U t : Set S) = U t := by
        rw [Subtype.image_preimage_coe]
        exact inter_eq_right.2 fun z hz => hS t.2 hz.1 hz.2
      obtain ⟨x, hx⟩ := exists_faceOf_eq t.1.1.1
      obtain ⟨y, hy⟩ := exists_faceOf_eq t.1.1.2
      have h2 : ContractibleSpace (U t) :=
        ((convex_openStar _).prod (convex_openStar _)).contractibleSpace ⟨(x, y), hx.ge, hy.ge⟩
      rw [← h1] at h2
      exact (Topology.IsEmbedding.subtypeVal.homeomorphImage _).contractibleSpace
  exact e.symm.contractibleSpace

/-- **The order complex of the triples `(A, B, a)` is contractible**, if the arrangement is
simplicial. -/
theorem contractibleSpace_orderComplex_artinPair (hl : IsSimplicial l) :
    ContractibleSpace (orderComplex h.ArtinPair).Realization := by
  classical
  let X := gpt (h.region ⟨1⟩)
  let f : ArrowPoset (pairFunctor h) X →o ArrowPoset (salvettiGalFunctor l) X :=
    ⟨fun e => ⟨toSalvetti e.base, e.hom⟩, fun e e' he =>
      ⟨(salvettiHom h).monotone he.1, he.2⟩⟩
  suffices h1 : ContractibleSpace (orderComplex (ArrowPoset (pairFunctor h) X)).Realization from
    (Nerve.orderComplexHomeomorphOfOrderIso (artinPairIso h)).contractibleSpace
  refine contractibleSpace_orderComplex_of_upper_fibers (fun y => ?_) f (fun y => ?_)
    (hl.contractibleSpace_arrowPoset _)
  · exact Set.finite_coe_iff.1 (Finite.of_equiv _ (ArrowPoset.iciOrderIso y).symm.toEquiv)
  · let i : {t : h.FacePair // y.base ≤ toSalvetti t} ≃o {e // y ≤ f e} :=
      { toFun := fun t => ⟨⟨t.1, y.hom ≫ (salvettiGalFunctor l).map (homOfLE t.2)⟩, t.2, rfl⟩
        invFun := fun e => ⟨e.1.base, e.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun e => Subtype.ext (congrArg (ArrowPoset.mk e.1.base) e.2.2)
        map_rel_iff' := fun {t t'} => by
          refine ⟨fun h1 => h1.1, fun h1 => ⟨h1, ?_⟩⟩
          change (y.hom ≫ _) ≫ (salvettiGalFunctor l).map _ = y.hom ≫ _
          rw [Category.assoc, ← Functor.map_comp]
          rfl }
    have := contractibleSpace_orderComplex_fiber (h := h) y.base
    exact (Nerve.orderComplexHomeomorphOfOrderIso i).symm.contractibleSpace

end Topology

end CoxeterArrangement

end TopComb.ArtinGroups
