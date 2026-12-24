module

public import TopComb.Mackey.BurnsideCategory
public import TopComb.Mackey.StableOrbits.SpanClass

/-!
# The Burnside groups of spans and stable maps

Let `G` be a finite group and let `A`, `B` be finite `G`-sets. The homomorphism

`A(G; A × B) → ω₀ᴳ(A⁺; B⁺)`, `[A ←α Z →β B] ↦ β₊ ∘ α^!`

(`TopComb.StableClasses.spanHom`) is compatible with composition
(`TopComb.StableClasses.spanHom_spanComp`), and **it is an isomorphism**
(`TopComb.StableClasses.bijective_spanHom`). For an orbit `A = G/H` it sends the basis of
`A(G; G/H × B)`, which consists of the spans `G/H ← G/L → B`, to the basis of
`ω₀ᴳ((G/H)⁺; B⁺) ≅ ω₀ᴴ(S⁰; B⁺)` of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
II.(8.13), Exercise 8, p. 160.

The result compares the induction category with the category of stable maps of orbits, loc. cit.,
IV.(8.14), Exercise 3, p. 278.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti MulAction TopComb.BurnsideOver
open scoped Pointwise

namespace TopComb.StableClasses

universe u

attribute [local instance] continuousConstSMul_of_discreteSpace

/-- A map of discrete `G`-sets as a continuous `G`-map. -/
def ofHom {G S T : Type*} [Group G] [MulAction G S] [MulAction G T] [TopologicalSpace S]
    [DiscreteTopology S] [TopologicalSpace T] (f : S →[G] T) : EquivariantMap G S T :=
  ⟨⟨f, continuous_of_discreteTopology⟩, fun g s ↦ f.map_smul g s⟩

theorem ofHom_apply {G S T : Type*} [Group G] [MulAction G S] [MulAction G T] [TopologicalSpace S]
    [DiscreteTopology S] [TopologicalSpace T] (f : S →[G] T) (s : S) : ofHom f s = f s := rfl

section Hom

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  {A B C : Type*} [MulAction G A] [TopologicalSpace A] [DiscreteTopology A] [Fintype A]
  [MulAction G B] [TopologicalSpace B] [DiscreteTopology B] [MulAction G C] [TopologicalSpace C]
  [DiscreteTopology C]

/-- The stable map of the transitive span `A ← G/L → B` of a point of `(A × B)^L`. -/
def pointSpan (p : OverPoint G (A × B)) :
    StableClasses (AddBasepoint.smul_base (G := G) (Z := A))
      (AddBasepoint.smul_base (G := G) (Z := B)) :=
  spanClass (quotientMap p.sub p.pt.1 fun k hk ↦ congrArg Prod.fst (p.smul_pt k hk))
    (quotientMap p.sub p.pt.2 fun k hk ↦ congrArg Prod.snd (p.smul_pt k hk))

omit [DiscreteTopology B] in
/-- The stable map of a transitive span depends only on the conjugacy class of the pair. -/
theorem pointSpan_smul (g : G) (p : OverPoint G (A × B)) : pointSpan (g • p) = pointSpan p := by
  let e := quotientConjEquiv p.sub g
  refine (spanClass_congr ⟨⟨e, continuous_of_discreteTopology⟩, e.map_smul⟩ e.toEquiv.bijective
    (fun c ↦ ?_) fun c ↦ ?_).symm
  · induction c using QuotientGroup.induction_on with
    | H a =>
      change (a * g⁻¹) • (g • p.pt.1) = a • p.pt.1
      rw [smul_smul, inv_mul_cancel_right]
  · induction c using QuotientGroup.induction_on with
    | H a =>
      change (a * g⁻¹) • (g • p.pt.2) = a • p.pt.2
      rw [smul_smul, inv_mul_cancel_right]

variable (A B) in
/-- **The homomorphism from the Burnside group of spans to the group of stable maps**: it sends the
class of a span `A ←α Z →β B` to `β₊ ∘ α^!` (`TopComb.StableClasses.spanHom_classOver`). -/
def spanHom : BurnsideOver G (A × B) →+ StableClasses (AddBasepoint.smul_base (G := G) (Z := A))
    (AddBasepoint.smul_base (G := G) (Z := B)) :=
  BurnsideOver.lift fun o ↦ pointSpan o.out

omit [DiscreteTopology B] in
theorem spanHom_basisElt (p : OverPoint G (A × B)) :
    spanHom A B (basisElt (Quotient.mk _ p)) = pointSpan p := by
  rw [spanHom, lift_basisElt]
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G (OverPoint G (A × B))) p)
  rw [← hg]
  exact pointSpan_smul g p

omit [DiscreteTopology B] in
/-- **The value on a span.** -/
theorem spanHom_classOver {Z : Type*} [MulAction G Z] [Finite Z] [TopologicalSpace Z]
    [DiscreteTopology Z] (f : Z →[G] A × B) : spanHom A B (classOver Z f) =
      spanClass (ofHom ((MulActionHom.fst G A B).comp f))
        (ofHom ((MulActionHom.snd G A B).comp f)) := by
  rw [classOver, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun ω _ ↦ spanHom_basisElt _) ?_
  have : Finite (orbitRel.Quotient G Z) := Quotient.finite _
  let := Fintype.ofFinite (orbitRel.Quotient G Z)
  refine Eq.trans (Finset.sum_congr rfl fun ω _ ↦ ?_) (sum_spanClass
    (IsOrbitRepresentatives.exists_representatives G Z) _ _)
  refine congrArg₂ spanClass (EquivariantMap.ext fun c ↦ ?_) (EquivariantMap.ext fun c ↦ ?_)
  · induction c using QuotientGroup.induction_on with
    | H g => exact (congrArg Prod.fst (f.map_smul g ω.out)).symm
  · induction c using QuotientGroup.induction_on with
    | H g => exact (congrArg Prod.snd (f.map_smul g ω.out)).symm

omit [DiscreteTopology B] in
/-- The value on a span which is given by its two maps. -/
theorem spanHom_classOver_pairHom {Z : Type*} [MulAction G Z] [Finite Z] [TopologicalSpace Z]
    [DiscreteTopology Z] (α : Z →[G] A) (β : Z →[G] B) :
    spanHom A B (classOver Z (pairHom α β)) = spanClass (ofHom α) (ofHom β) :=
  spanHom_classOver _

omit [DiscreteTopology C] in
/-- The homomorphisms are compatible with the composition of transitive spans. -/
theorem spanHom_spanComp_basisElt [Fintype B] [Fintype C] (o : OverType G (A × B))
    (o' : OverType G (B × C)) : spanHom A C (spanComp (basisElt o) (basisElt o')) =
      compose (spanHom B C (basisElt o')) (spanHom A B (basisElt o)) := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep o
  obtain ⟨p', rfl⟩ := Quotient.exists_rep o'
  rw [← classOver_quotMap, ← classOver_quotMap]
  let α : G ⧸ p.sub →[G] A := (MulActionHom.fst G A B).comp p.quotMap
  let β : G ⧸ p.sub →[G] B := (MulActionHom.snd G A B).comp p.quotMap
  let α' : G ⧸ p'.sub →[G] B := (MulActionHom.fst G B C).comp p'.quotMap
  let β' : G ⧸ p'.sub →[G] C := (MulActionHom.snd G B C).comp p'.quotMap
  have h1 : p.quotMap = pairHom α β := rfl
  have h2 : p'.quotMap = pairHom α' β' := rfl
  let : TopologicalSpace (FibProd β α') := ⊥
  have : DiscreteTopology (FibProd β α') := ⟨rfl⟩
  rw [h1, h2, spanComp_classOver, spanHom_classOver_pairHom, spanHom_classOver_pairHom,
    spanHom_classOver_pairHom]
  refine Eq.trans ?_ (compose_spanClass (ofHom α) (ofHom β) (ofHom α') (ofHom β')
    (ofHom (FibProd.fstHom β α')) (ofHom (FibProd.sndHom β α')) (fun x ↦ x.eq.symm)
      (fun z z' h ↦ ⟨⟨z, z', h.symm⟩, rfl, rfl⟩) fun x y h h' ↦ ?_).symm
  · rfl
  · cases x
    cases y
    cases h
    cases h'
    rfl

omit [DiscreteTopology C] in
/-- **The homomorphisms are compatible with composition.** -/
theorem spanHom_spanComp [Fintype B] [Fintype C] (a : BurnsideOver G (A × B))
    (b : BurnsideOver G (B × C)) :
    spanHom A C (spanComp a b) = compose (spanHom B C b) (spanHom A B a) := by
  let F : BurnsideOver G (A × B) →+ BurnsideOver G (B × C) →+
      StableClasses (AddBasepoint.smul_base (G := G) (Z := A))
        (AddBasepoint.smul_base (G := G) (Z := C)) :=
    AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk' (fun b ↦ spanHom A C (spanComp a b))
      fun b b' ↦ by rw [spanComp_add_right, _root_.map_add]) fun a a' ↦ AddMonoidHom.ext fun b ↦ by
        change spanHom A C (spanComp (a + a') b) = spanHom A C (spanComp a b) +
          spanHom A C (spanComp a' b)
        rw [spanComp_add_left, _root_.map_add]
  let F' : BurnsideOver G (A × B) →+ BurnsideOver G (B × C) →+
      StableClasses (AddBasepoint.smul_base (G := G) (Z := A))
        (AddBasepoint.smul_base (G := G) (Z := C)) :=
    (composeHom.flip.comp (spanHom A B)).compr₂ (.id _) |>.compl₂ (spanHom B C)
  have h : F = F' := BurnsideOver.addHom_ext fun o ↦ BurnsideOver.addHom_ext fun o' ↦
    spanHom_spanComp_basisElt o o'
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

/-- The class of the identity span is sent to the identity. -/
theorem spanHom_spanId : spanHom A A (spanId : BurnsideOver G (A × A)) =
    classOfMap _ _ (.id G _) :=
  (spanHom_classOver_pairHom (MulActionHom.id G) (MulActionHom.id G)).trans spanClass_id

end Hom

/-! ### Bijectivity -/

section Bijective

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  {A B : Type*} [MulAction G A] [TopologicalSpace A] [DiscreteTopology A] [Fintype A]
  [MulAction G B] [TopologicalSpace B] [DiscreteTopology B] [Fintype B] {H : Subgroup G} {t : A}

section Orbit

variable {I : Type*} {K : I → Subgroup H} {x : I → B}

/-- The point of `(A × B)^L` for a subgroup `L` of the isotropy group `H` of `t` and a point of
`B^L`. -/
def orbitOverPoint (ht : IsOrbitPoint H t) (hx : IsObjectRepresentatives (G := H) K x) (i : I) :
    OverPoint G (A × B) where
  sub := (K i).map H.subtype
  pt := (t, x i)
  smul_pt := by
    rintro _ ⟨k, hk, rfl⟩
    exact Prod.ext (ht.smul_eq k k.2) (hx.smul_eq i k hk)

omit [Fintype A] in
/-- **The stable maps of the spans** `G/H ← G/L → B` **are the members of the basis** of
`ω₀ᴳ((G/H)⁺; B⁺) ≅ ω₀ᴴ(S⁰; B⁺)`. -/
theorem orbitSourceEquiv_pointSpan (ht : IsOrbitPoint H t)
    (hx : IsObjectRepresentatives (G := H) K x) (i : I) :
    orbitSourceEquiv.{0} ht (AddBasepoint.smul_base (G := G) (Z := B))
      (pointSpan (orbitOverPoint ht hx i)) = hx.pointBasis i := by
  rw [hx.pointBasis_apply]
  refine (orbitSourceEquiv_spanClass.{0} _ _ ht (L := K i)
    (z := ((1 : G) : G ⧸ (K i).map H.subtype)) (one_smul G t) (fun h ↦ ?_) fun z ↦ ?_).trans ?_
  · refine ((isOrbitPoint_quotient ((K i).map H.subtype)).smul_eq_iff (h : G)).trans ?_
    exact ⟨fun ⟨k, hk, hk'⟩ ↦ Subtype.ext hk' ▸ hk, fun hk ↦ ⟨h, hk, rfl⟩⟩
  · exact (isOrbitPoint_quotient _).exists_smul_eq z
  · congr 1
    exact one_smul G (x i)

omit [TopologicalSpace G] [DiscreteTopology G] [Finite G] [TopologicalSpace A] [DiscreteTopology A]
  [Fintype A] [TopologicalSpace B] [DiscreteTopology B] [Fintype B] in
/-- Each transitive span `A ← G/L → B` is isomorphic to one of the spans of the basis. -/
theorem exists_mk_orbitOverPoint (ht : IsOrbitPoint H t)
    (hx : IsObjectRepresentatives (G := H) K x) (o : OverType G (A × B)) :
    ∃ i, (Quotient.mk _ (orbitOverPoint ht hx i) : OverType G (A × B)) = o := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep o
  obtain ⟨g, hg⟩ := ht.exists_smul_eq p.pt.1
  let p' := g⁻¹ • p
  have h1 : p'.pt.1 = t := (congrArg (g⁻¹ • ·) hg.symm).trans (inv_smul_smul g t)
  have h2 : p'.sub ≤ H := fun l hl ↦ (ht.smul_eq_iff l).1 (by
    rw [← h1]
    exact congrArg Prod.fst (p'.smul_pt l hl))
  obtain ⟨i, h, hi, hi'⟩ := hx.exists_eq (p'.sub.subgroupOf H) p'.pt.2 fun k hk ↦
    congrArg Prod.snd (p'.smul_pt k hk)
  refine ⟨i, Quotient.sound (orbitRel_apply.2 ⟨(h : G) * g⁻¹, ?_⟩)⟩
  change ((h : G) * g⁻¹) • p = _
  rw [mul_smul]
  refine OverPoint.ext' ?_ (Prod.ext ?_ hi'.symm)
  · change MulAut.conj (h : G) • p'.sub = (K i).map H.subtype
    rw [hi, Subgroup.map_map]
    refine (congrArg (MulAut.conj (h : G) • ·) (Subgroup.map_subgroupOf_eq_of_le h2).symm).trans ?_
    exact Subgroup.map_map _ _ _
  · change (h : G) • p'.pt.1 = t
    rw [h1]
    exact ht.smul_eq h h.2

/-- **For an orbit** `A = G/H` **the homomorphism** `A(G; G/H × B) → ω₀ᴳ((G/H)⁺; B⁺)` **is
bijective**: the basis of transitive spans is sent to the basis of `ω₀ᴴ(S⁰; B⁺)`. -/
theorem bijective_spanHom_of_orbit (ht : IsOrbitPoint H t) :
    Function.Bijective (spanHom A B : BurnsideOver G (A × B) →+ _) := by
  obtain ⟨I, K, x, hx⟩ := exists_isObjectRepresentatives H B
  let E := orbitSourceEquiv.{0} ht (AddBasepoint.smul_base (G := G) (Z := B))
  let F : (I →₀ ℤ) →ₗ[ℤ] BurnsideOver G (A × B) :=
    Finsupp.linearCombination ℤ fun i ↦ basisElt (Quotient.mk _ (orbitOverPoint ht hx i))
  have hF : Function.Surjective F := by
    refine LinearMap.range_eq_top.1 (top_le_iff.1 ?_)
    rw [← (BurnsideOver.basis (G := G) (X := A × B)).span_eq, Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    obtain ⟨i, hi⟩ := exists_mk_orbitOverPoint ht hx o
    refine ⟨Finsupp.single i 1, ?_⟩
    rw [Finsupp.linearCombination_single, one_smul, hi, basis_apply]
  have hEF (v : I →₀ ℤ) : E (spanHom A B (F v)) = hx.pointBasis.repr.symm v := by
    have h1 : (E.toAddMonoidHom.comp (spanHom A B)).toIntLinearMap.comp F =
        hx.pointBasis.repr.symm.toLinearMap := by
      refine Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring ?_
      change E (spanHom A B (F (Finsupp.single i 1))) =
        hx.pointBasis.repr.symm (Finsupp.single i 1)
      rw [Finsupp.linearCombination_single, one_smul, spanHom_basisElt,
        Basis.repr_symm_single_one]
      exact orbitSourceEquiv_pointSpan ht hx i
    exact LinearMap.congr_fun h1 v
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := hF u
    have h1 := hEF v
    rw [hu, map_zero] at h1
    rw [hx.pointBasis.repr.symm.map_eq_zero_iff.1 h1.symm, map_zero]
  · refine ⟨F (hx.pointBasis.repr (E w)), E.injective ?_⟩
    rw [hEF, LinearEquiv.symm_apply_apply]

end Orbit

/-- **The Burnside group of spans is the group of stable maps**: for finite `G`-sets `A` and `B` the
homomorphism `A(G; A × B) → ω₀ᴳ(A⁺; B⁺)`, `[A ←α Z →β B] ↦ β₊ ∘ α^!`, is an isomorphism. -/
theorem bijective_spanHom :
    Function.Bijective (spanHom A B : BurnsideOver G (A × B) →+ _) := by
  have : Finite (orbitRel.Quotient G A) := Quotient.finite _
  have := Fintype.ofFinite (orbitRel.Quotient G A)
  have hs := IsOrbitRepresentatives.exists_representatives G A
  let := fun K : Subgroup G ↦ Fintype.ofFinite (G ⧸ K)
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ ext_markOver fun K ⟨s, b⟩ ↦ ?_, fun w ↦ ?_⟩
  · rw [map_zero]
    by_cases hsK : s ∈ fixedPointsSet K A
    · -- the composite with the inclusion of the orbit of `s` vanishes
      classical
      let i : G ⧸ stabilizer G s →[G] A :=
        ⟨quotientMap (stabilizer G s) s fun _ h ↦ h, EquivariantMap.map_smul _⟩
      let v := spanComp (classOver _ (pairHom (MulActionHom.id G) i)) u
      have hv : v = 0 := by
        refine (bijective_spanHom_of_orbit (isOrbitPoint_quotient (stabilizer G s))).injective ?_
        rw [spanHom_spanComp, hu, map_zero, zero_compose]
      have h1 : ((1 : G) : G ⧸ stabilizer G s) ∈ fixedPointsSet K (G ⧸ stabilizer G s) :=
        fun k hk ↦ ((isOrbitPoint_quotient (stabilizer G s)).smul_eq_iff k).2
          (mem_fixedPointsSet_iff'.1 hsK k hk)
      have h2 : i ((1 : G) : G ⧸ stabilizer G s) = s := one_smul G s
      have h3 := congrArg (markOver K (((1 : G) : G ⧸ stabilizer G s), b)) hv
      rw [map_zero, markOver_spanComp, Finset.sum_eq_single s] at h3
      · rwa [markOver_classOver, count_pairHom_id, ite_eq_left ⟨h1, h2⟩, Nat.cast_one,
          one_mul] at h3
      · intro s' _ hs'
        rw [markOver_classOver, count_pairHom_id, ite_eq_right fun h ↦ hs' (h.2.symm.trans h2),
          Nat.cast_zero, zero_mul]
      · exact fun h ↦ (h (Finset.mem_univ s)).elim
    · exact markOver_eq_zero K (fun h ↦ hsK (mem_fixedPointsSet_prod.1 h).1) u
  · have h1 (j : orbitRel.Quotient G A) := (bijective_spanHom_of_orbit (B := B)
      (isOrbitPoint_quotient (stabilizer G j.out))).surjective
        (StableClasses.map (hs.orbitInclusion j) (.id G _) w)
    choose u hu using h1
    let i (j : orbitRel.Quotient G A) : G ⧸ stabilizer G j.out →[G] A :=
      ⟨quotientMap (stabilizer G j.out) j.out (hs.smul_eq j), EquivariantMap.map_smul _⟩
    refine ⟨∑ j, spanComp (classOver _ (pairHom (i j) (MulActionHom.id G))) (u j), ?_⟩
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) (sum_orbitSource hs w)
    rw [spanHom_spanComp, hu, spanHom_classOver_pairHom]
    refine Eq.trans (congrArg (compose _) ?_) (compose_classOfMap (hs.orbitCollapse j) _)
    refine Eq.trans ?_ (transferOf_quotientMap hs j)
    refine Eq.trans (congrArg (fun F ↦ compose (classOfMap _ _ F) _)
      (Subtype.ext (EquivariantMap.ext fun c ↦ ?_))) (id_compose _)
    rcases c with c | c <;> rfl

end Bijective

end TopComb.StableClasses
