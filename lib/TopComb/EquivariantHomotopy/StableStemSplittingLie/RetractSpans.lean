module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import TopComb.BurnsideRingLie.Functoriality
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.FibreRetracts

/-!
# The induction category of a compact Lie group

Let `G` be a compact Lie group. The induction category `Ω(G)` has the orbits `G/H` of closed
subgroups `H` as objects, and the morphisms `G/H → G/K` are the elements of the group
`U(G; G/H × G/K)` of compact `G`-ENRs over `G/H × G/K` (T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, IV.(8.1)–(8.3), pp. 271–272).

* `TopComb.RetractClassGroupOver.spanComp`: the composition, a biadditive map. It is defined as in
  IV.(8.3) by the isomorphisms `U(G; G/K × Y) ≅ U(K; Y)`, the product of classes and the projection.
* `TopComb.RetractClassGroupOver.spanComp_of`: the composite of the classes of `Z → G/H × G/K` and
  `W → G/K × G/J` is the class of the pullback `Z ×_{G/K} W → G/H × G/J`.
* `TopComb.RetractSpans`: the induction category, a preadditive category.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction

namespace TopComb

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {X Y : GSpaceCat.{0} G}

/-- The exchange `G/H × G/K ≅ G/K × G/H`. -/
def orbitProduct.swap (H K : Subgroup G) :
    orbitProduct H (cosetSpace K) ⟶ orbitProduct K (cosetSpace H) :=
  ⟨⟨Prod.swap, continuous_swap⟩, fun _ _ ↦ rfl⟩

/-- The `K`-space `G/H × Y`. -/
abbrev resPair (K H : Subgroup G) (Y : GSpaceCat.{0} G) : GSpaceCat.{0} K :=
  (GSpaceCat.res (subgroupInclusionHom K) (cosetSpace H)).diagProd
    (GSpaceCat.res (subgroupInclusionHom K) Y)

/-- The action `(g, (x, y)) ↦ (g x, g y)` of `G` on `G/H × Y`. -/
def pairSMul (K H : Subgroup G) (Y : GSpaceCat.{0} G) (g : G) (p : resPair K H Y) :
    orbitProduct H Y := (g • (id p.1 : G ⧸ H), g • (id p.2 : Y))

theorem continuous_pairSMul (K H : Subgroup G) (Y : GSpaceCat.{0} G) :
    Continuous fun q : G × resPair K H Y ↦ pairSMul K H Y q.1 q.2 := by
  have h : Continuous fun q : G × ((G ⧸ H) × Y) ↦ ((q.1 • q.2.1, q.1 • q.2.2) : (G ⧸ H) × Y) :=
    (continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.smul (continuous_snd.comp continuous_snd))
  exact h

/-- The `G`-map `G ×_K (G/H × Y) → G/H × Y`, `[g, (x, y)] ↦ (g x, g y)`. -/
def pairAction (K H : Subgroup G) (Y : GSpaceCat.{0} G) :
    GSpaceCat.induce K (resPair K H Y) ⟶ orbitProduct H Y :=
  inducedLift (pairSMul K H Y)
    (fun g k p ↦ Prod.ext (mul_smul g (k : G) (id p.1 : G ⧸ H)) (mul_smul g (k : G) (id p.2 : Y)))
    (continuous_pairSMul K H Y)
    fun g g' p ↦ Prod.ext (mul_smul g g' (id p.1 : G ⧸ H)) (mul_smul g g' (id p.2 : Y))

theorem pairAction_mk (K H : Subgroup G) (Y : GSpaceCat.{0} G) (g : G) (p : resPair K H Y) :
    (pairAction K H Y).toFun (TwistedProduct.mk g p) = pairSMul K H Y g p :=
  inducedLift_mk _ (continuous_pairSMul K H Y) _ g p

variable [CompactSpace G] [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The pullback** `Z ×_{G/K} W → G/H × Y` of compact `G`-ENRs `Z → G/H × G/K` and
`W → G/K × Y`. -/
def CompactGENROver.spanPullback (hK : IsClosed (K : Set G)) {H : Subgroup G}
    (Z : CompactGENROver (orbitProduct H (cosetSpace K))) (W : CompactGENROver (orbitProduct K Y)) :
    CompactGENROver (orbitProduct H Y) :=
  have : T2Space (G ⧸ K) := inferInstance
  have := Z.isGENR.continuousSMul
  have := W.isGENR.continuousSMul
  let f : Z.space → G ⧸ K := fun z ↦ (Z.map.toFun z).2
  let h : W.space → G ⧸ K := fun w ↦ (W.map.toFun w).1
  have hf : Continuous f := continuous_snd.comp Z.map.toFun.continuous
  have hh : Continuous h := continuous_fst.comp W.map.toFun.continuous
  have hfg (g : G) (z : Z.space) : f (g • z) = g • f z := congrArg Prod.snd (Z.map.map_smul g z)
  have hhg (g : G) (w : W.space) : h (g • w) = g • h w := congrArg Prod.fst (W.map.map_smul g w)
  { space := ⟨equivariantPullback f h hfg hhg⟩
    map := ⟨⟨fun p ↦ ((Z.map.toFun p.1.1).1, (W.map.toFun p.1.2).2),
      ((continuous_fst.comp Z.map.toFun.continuous).comp (continuous_fst.comp
        continuous_subtype_val)).prodMk ((continuous_snd.comp W.map.toFun.continuous).comp
          (continuous_snd.comp continuous_subtype_val))⟩, fun g p ↦ Prod.ext
            (congrArg Prod.fst (Z.map.map_smul g p.1.1) :)
            (congrArg Prod.snd (W.map.map_smul g p.1.2) :)⟩
    compact := compactSpace_equivariantPullback hf hh hfg hhg
    isGENR := Z.isGENR.pullback hG.out W.isGENR hf hh hfg hhg }

namespace RetractClassGroupOver

/-- The product group of a compact Lie group with itself is a compact Lie group. -/
theorem fact_prod_self (G : Type) [Group G] [TopologicalSpace G]
    [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] :
    Fact (TopologicalGroup.IsFiniteDimRealLieGroup (G × G)) :=
  ⟨isFiniteDimRealLieGroup_prod hG.out hG.out⟩

attribute [local instance] fact_prod_self

/-- **The internal product** `U(G; X) × U(G; Y) → U(G; X × Y)`, `([f], [f']) ↦ [f × f']`. -/
def diagMul (u : RetractClassGroupOver X) (v : RetractClassGroupOver Y) :
    RetractClassGroupOver (X.diagProd Y) := restrict (diagHom G) (X.extProd Y) (extMul X Y u v)

theorem diagMul_of (Z : CompactGENROver X) (W : CompactGENROver Y) :
    diagMul (of Z) (of W) = of (Z.diagProd hG.out W) := by
  rw [diagMul]
  refine Eq.trans ?_ (restrict_extMul_of Z W)
  congr 1

theorem add_diagMul (u u' : RetractClassGroupOver X) (v : RetractClassGroupOver Y) :
    diagMul (u + u') v = diagMul u v + diagMul u' v := by
  rw [diagMul, map_add, AddMonoidHom.add_apply, map_add]
  rfl

theorem diagMul_add (u : RetractClassGroupOver X) (v v' : RetractClassGroupOver Y) :
    diagMul u (v + v') = diagMul u v + diagMul u v' := by
  rw [diagMul, map_add, map_add]
  rfl

variable [CompactSpace K] [hKL : Fact (TopologicalGroup.IsFiniteDimRealLieGroup K)]

/-- **The composition of the induction category**
`U(G; G/H × G/K) × U(G; G/K × Y) → U(G; G/H × Y)`: the composite of the isomorphisms with
`U(K; G/H)` and `U(K; Y)`, of the product `U(K; G/H) × U(K; Y) → U(K; G/H × Y)`, and of the
homomorphism `U(K; G/H × Y) ≅ U(G; G ×_K (G/H × Y)) → U(G; G/H × Y)`. -/
def spanComp {H : Subgroup G} (hK : IsClosed (K : Set G)) [T2Space (cosetSpace H)]
    [CompactSpace Y] [T2Space Y] (u : RetractClassGroupOver (orbitProduct H (cosetSpace K)))
    (v : RetractClassGroupOver (orbitProduct K Y)) : RetractClassGroupOver (orbitProduct H Y) :=
  map (pairAction K H Y) (induceEquiv _ hK (diagMul
    (sliceEquiv (cosetSpace H) hK (map (orbitProduct.swap H K) u)) (sliceEquiv Y hK v)))

theorem add_spanComp {H : Subgroup G} (hK : IsClosed (K : Set G)) [T2Space (cosetSpace H)]
    [CompactSpace Y] [T2Space Y] (u u' : RetractClassGroupOver (orbitProduct H (cosetSpace K)))
    (v : RetractClassGroupOver (orbitProduct K Y)) :
    spanComp hK (u + u') v = spanComp hK u v + spanComp hK u' v := by
  simp only [spanComp, map_add, add_diagMul]

theorem spanComp_add {H : Subgroup G} (hK : IsClosed (K : Set G)) [T2Space (cosetSpace H)]
    [CompactSpace Y] [T2Space Y] (u : RetractClassGroupOver (orbitProduct H (cosetSpace K)))
    (v v' : RetractClassGroupOver (orbitProduct K Y)) :
    spanComp hK u (v + v') = spanComp hK u v + spanComp hK u v' := by
  simp only [spanComp, map_add, diagMul_add]

/-- **The composition on representatives**: the composite of the classes of `Z → G/H × G/K` and
`W → G/K × Y` is the class of the pullback `Z ×_{G/K} W → G/H × Y`. -/
theorem spanComp_of {H : Subgroup G} (hK : IsClosed (K : Set G)) [T2Space (cosetSpace H)]
    [CompactSpace Y] [T2Space Y] (Z : CompactGENROver (orbitProduct H (cosetSpace K)))
    (W : CompactGENROver (orbitProduct K Y)) :
    spanComp hK (of Z) (of W) = of (Z.spanPullback hK W) := by
  let Z' := (Z.comp (orbitProduct.swap H K)).fibre (subgroupInclusionHom K) hK ((1 : G) : G ⧸ K)
    smul_unitCoset
  let W' := W.fibre (subgroupInclusionHom K) hK ((1 : G) : G ⧸ K) smul_unitCoset
  have h1 : sliceEquiv (cosetSpace H) hK (map (orbitProduct.swap H K) (of Z)) = of Z' := by
    rw [map_of]
    exact sliceEquiv_of hK _
  have h2 : sliceEquiv Y hK (of W) = of W' := sliceEquiv_of hK W
  refine (congrArg₂ (fun a b ↦ map (pairAction K H Y) (induceEquiv _ hK
    (diagMul a b))) h1 h2).trans ?_
  rw [diagMul_of, induceEquiv_of, map_of]
  have := Z.isGENR.continuousSMul
  have := W.isGENR.continuousSMul
  let i : C(Z'.space, Z.space) := fibreInclusion _ _ _ smul_unitCoset
  let j : C(W'.space, W.space) := fibreInclusion _ _ _ smul_unitCoset
  let A := Z'.space.diagProd W'.space
  let P := Z.spanPullback hK W
  have hi (z : Z'.space) : (Z.map.toFun (i z)).2 = ((1 : G) : G ⧸ K) := z.2
  have hj (w : W'.space) : (W.map.toFun (j w)).1 = ((1 : G) : G ⧸ K) := w.2
  have hZ (g : G) (z : Z.space) : (Z.map.toFun (g • z)).2 = g • (Z.map.toFun z).2 :=
    (congrArg Prod.snd (Z.map.map_smul g z) :)
  have hW (g : G) (w : W.space) : (W.map.toFun (g • w)).1 = g • (W.map.toFun w).1 :=
    (congrArg Prod.fst (W.map.map_smul g w) :)
  have hg (g : G) (a : A) : (Z.map.toFun (g • i a.1)).2 = (W.map.toFun (g • j a.2)).1 := by
    rw [hZ, hW, hi, hj]
  let F (g : G) (a : A) : P.space := ⟨(g • i a.1, g • j a.2), hg g a⟩
  have hc : Continuous fun q : G × A ↦ F q.1 q.2 := by
    have h : Continuous fun q : G × (Z'.space × W'.space) ↦ (q.1 • i q.2.1, q.1 • j q.2.2) :=
      (continuous_fst.smul (i.continuous.comp (continuous_fst.comp continuous_snd))).prodMk
        (continuous_fst.smul (j.continuous.comp (continuous_snd.comp continuous_snd)))
    exact h.subtype_mk _
  let e : GSpaceCat.induce K A ⟶ P.space := inducedLift F
    (fun g k a ↦ Subtype.ext (Prod.ext (mul_smul g (k : G) (i a.1)) (mul_smul g (k : G) (j a.2))))
    hc fun g g' a ↦ Subtype.ext (Prod.ext (mul_smul g g' (i a.1)) (mul_smul g g' (j a.2)))
  have he (g : G) (a : A) : e.toFun (TwistedProduct.mk g a) = F g a := inducedLift_mk _ hc _ g a
  refine of_eq_of_bijective (W := P) e ⟨fun a b h ↦ ?_, fun p ↦ ?_⟩ fun a ↦ ?_
  · obtain ⟨g, a, rfl⟩ := TwistedProduct.mk_surjective a
    obtain ⟨g', a', rfl⟩ := TwistedProduct.mk_surjective b
    replace h := (he g a).symm.trans (h.trans (he g' a'))
    have h1 : g • i a.1 = g' • i a'.1 := congrArg (fun p ↦ p.1.1) h
    have h2 : g • j a.2 = g' • j a'.2 := congrArg (fun p ↦ p.1.2) h
    have h3 : (g : G ⧸ K) = g' := by
      have h4 := congrArg (fun z ↦ (Z.map.toFun z).2) h1
      simp only [hZ, hi] at h4
      exact (congrArg QuotientGroup.mk (mul_one g)).symm.trans
        ((h4 : _).trans (congrArg QuotientGroup.mk (mul_one g')))
    refine TwistedProduct.mk_eq_mk_iff.2 ⟨⟨g⁻¹ * g', QuotientGroup.eq.1 h3⟩, by simp,
      Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change i a.1 = (g⁻¹ * g') • i a'.1
      rw [mul_smul, ← h1, inv_smul_smul]
    · change j a.2 = (g⁻¹ * g') • j a'.2
      rw [mul_smul, ← h2, inv_smul_smul]
  · obtain ⟨g, hg'⟩ := QuotientGroup.mk_surjective (Z.map.toFun p.1.1).2
    have hp : (Z.map.toFun p.1.1).2 = (W.map.toFun p.1.2).1 := p.2
    have h0 : g⁻¹ • (g : G ⧸ K) = ((1 : G) : G ⧸ K) :=
      congrArg QuotientGroup.mk (inv_mul_cancel g)
    have h1 : (Z.map.toFun (g⁻¹ • p.1.1)).2 = ((1 : G) : G ⧸ K) := by rw [hZ, ← hg', h0]
    have h2 : (W.map.toFun (g⁻¹ • p.1.2)).1 = ((1 : G) : G ⧸ K) := by rw [hW, ← hp, ← hg', h0]
    exact ⟨TwistedProduct.mk g ((⟨g⁻¹ • p.1.1, h1⟩, ⟨g⁻¹ • p.1.2, h2⟩) : Z'.space × W'.space),
      (he g _).trans (Subtype.ext (Prod.ext (smul_inv_smul g _) (smul_inv_smul g _)))⟩
  · obtain ⟨g, a, rfl⟩ := TwistedProduct.mk_surjective a
    refine (congrArg P.map.toFun (he g a)).trans ?_
    let f := (Z'.diagProd hKL.out W').map
    have h1 : P.map.toFun (F g a) = pairSMul K H Y g (f.toFun a) :=
      Prod.ext (congrArg Prod.fst (Z.map.map_smul g (i a.1)) :)
        (congrArg Prod.snd (W.map.map_smul g (j a.2)) :)
    refine h1.trans ?_
    exact ((congrArg (pairAction K H Y).toFun (GSpaceCat.induceHom_mk f g a)).trans
      (pairAction_mk K H Y g (f.toFun a))).symm

/-! ### Units and associativity -/

omit [CompactSpace G] [T2Space G] hG [CompactSpace K] hKL in
theorem diagonal_mem_fixedSet (K : Subgroup G) :
    (((1 : G) : G ⧸ K), ((1 : G) : G ⧸ K)) ∈ fixedSet K (orbitProduct K (cosetSpace K)) :=
  fun k hk ↦ Prod.ext (unitCoset_mem_fixedSet K k hk) (unitCoset_mem_fixedSet K k hk)

omit [CompactSpace K] hKL in
/-- **The identity of** `G/K`: the class of the diagonal `G/K → G/K × G/K`. -/
def spanId (hK : IsClosed (K : Set G)) : RetractClassGroupOver (orbitProduct K (cosetSpace K)) :=
  of (.orbit hG.out hK (diagonal_mem_fixedSet K))

omit [T2Space G] [CompactSpace K] hKL in
theorem orbit_diagonal_map (hK : IsClosed (K : Set G)) (q : G ⧸ K) :
    (CompactGENROver.orbit hG.out hK (diagonal_mem_fixedSet K)).map.toFun q = (q, q) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact Prod.ext (congrArg QuotientGroup.mk (mul_one g)) (congrArg QuotientGroup.mk (mul_one g))

/-- The diagonal is a left unit. -/
theorem spanId_spanComp (hK : IsClosed (K : Set G)) [T2Space (cosetSpace K)] [CompactSpace Y]
    [T2Space Y] (v : RetractClassGroupOver (orbitProduct K Y)) :
    spanComp hK (spanId hK) v = v := by
  obtain ⟨W, rfl⟩ := of_surjective v
  let D := CompactGENROver.orbit hG.out hK (diagonal_mem_fixedSet K)
  have hD (q : G ⧸ K) : D.map.toFun q = (q, q) := orbit_diagonal_map hK q
  refine (spanComp_of hK D W).trans (Eq.symm ?_)
  have hW (g : G) (w : W.space) : (W.map.toFun (g • w)).1 = g • (W.map.toFun w).1 :=
    (congrArg Prod.fst (W.map.map_smul g w) :)
  have hw (w : W.space) : (D.map.toFun (W.map.toFun w).1).2 = (W.map.toFun w).1 :=
    congrArg Prod.snd (hD _)
  let e : W.space ⟶ (D.spanPullback hK W).space :=
    ⟨⟨fun w ↦ ⟨((W.map.toFun w).1, w), hw w⟩, ((continuous_fst.comp
      W.map.toFun.continuous).prodMk continuous_id).subtype_mk _⟩,
        fun g w ↦ Subtype.ext (Prod.ext (hW g w) rfl)⟩
  refine of_eq_of_bijective (W := D.spanPullback hK W) e ⟨fun a b h ↦ ?_, fun p ↦ ⟨p.1.2, ?_⟩⟩
    fun w ↦ ?_
  · exact congrArg (fun p ↦ p.1.2) h
  · refine Subtype.ext (Prod.ext ?_ rfl)
    exact Eq.trans (Eq.symm p.2) (congrArg Prod.snd (hD p.1.1))
  · exact Prod.ext (congrArg Prod.fst (hD (W.map.toFun w).1) :) rfl

/-- The diagonal is a right unit. -/
theorem spanComp_spanId {H : Subgroup G} (hK : IsClosed (K : Set G)) [T2Space (cosetSpace H)]
    [T2Space (cosetSpace K)] [CompactSpace (cosetSpace K)]
    (u : RetractClassGroupOver (orbitProduct H (cosetSpace K))) :
    spanComp hK u (spanId hK) = u := by
  obtain ⟨Z, rfl⟩ := of_surjective u
  let D := CompactGENROver.orbit hG.out hK (diagonal_mem_fixedSet K)
  have hD (q : G ⧸ K) : D.map.toFun q = (q, q) := orbit_diagonal_map hK q
  refine (spanComp_of hK Z D).trans (Eq.symm ?_)
  have hZ (g : G) (z : Z.space) : (Z.map.toFun (g • z)).2 = g • (Z.map.toFun z).2 :=
    (congrArg Prod.snd (Z.map.map_smul g z) :)
  have hz (z : Z.space) : (Z.map.toFun z).2 = (D.map.toFun (Z.map.toFun z).2).1 :=
    (congrArg Prod.fst (hD _)).symm
  let e : Z.space ⟶ (Z.spanPullback hK D).space :=
    ⟨⟨fun z ↦ ⟨(z, (Z.map.toFun z).2), hz z⟩, (continuous_id.prodMk (continuous_snd.comp
      Z.map.toFun.continuous)).subtype_mk _⟩,
        fun g z ↦ Subtype.ext (Prod.ext rfl (hZ g z))⟩
  refine of_eq_of_bijective (W := Z.spanPullback hK D) e ⟨fun a b h ↦ ?_, fun p ↦ ⟨p.1.1, ?_⟩⟩
    fun z ↦ ?_
  · exact congrArg (fun p ↦ p.1.1) h
  · refine Subtype.ext (Prod.ext rfl ?_)
    exact Eq.trans p.2 (congrArg Prod.fst (hD p.1.2))
  · exact Prod.ext rfl (congrArg Prod.snd (hD (Z.map.toFun z).2) :)

/-- **The composition is associative.** -/
theorem spanComp_assoc {H J : Subgroup G} (hK : IsClosed (K : Set G)) (hJ : IsClosed (J : Set G))
    [CompactSpace J] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup J)] [T2Space (cosetSpace H)]
    [T2Space (cosetSpace K)] [T2Space (cosetSpace J)] [CompactSpace (cosetSpace J)]
    [CompactSpace Y] [T2Space Y] (u : RetractClassGroupOver (orbitProduct H (cosetSpace K)))
    (v : RetractClassGroupOver (orbitProduct K (cosetSpace J)))
    (w : RetractClassGroupOver (orbitProduct J Y)) :
    spanComp hJ (spanComp hK u v) w = spanComp hK u (spanComp hJ v w) := by
  obtain ⟨A, rfl⟩ := of_surjective u
  obtain ⟨B, rfl⟩ := of_surjective v
  obtain ⟨C, rfl⟩ := of_surjective w
  rw [spanComp_of hK A B, spanComp_of hJ B C, spanComp_of hJ, spanComp_of hK]
  let P := (A.spanPullback hK B).spanPullback hJ C
  let Q := A.spanPullback hK (B.spanPullback hJ C)
  have := A.isGENR.continuousSMul
  have := B.isGENR.continuousSMul
  have := C.isGENR.continuousSMul
  have h : Continuous fun p : P.space ↦ (((p.1.1.1.1, p.1.1.1.2), p.1.2) :
      (A.space × B.space) × C.space) := by
    have h1 : Continuous fun p : P.space ↦ (p.1 : (A.spanPullback hK B).space × C.space) :=
      continuous_subtype_val
    have h2 : Continuous fun p : (A.spanPullback hK B).space ↦ (p.1 : A.space × B.space) :=
      continuous_subtype_val
    exact (h2.comp (continuous_fst.comp h1)).prodMk (continuous_snd.comp h1)
  let e : P.space ⟶ Q.space :=
    ⟨⟨fun p ↦ ⟨(p.1.1.1.1, ⟨(p.1.1.1.2, p.1.2), p.2⟩), p.1.1.2⟩,
      ((continuous_fst.comp (continuous_fst.comp h)).prodMk (((continuous_snd.comp
        (continuous_fst.comp h)).prodMk (continuous_snd.comp h)).subtype_mk _)).subtype_mk _⟩,
          fun _ _ ↦ rfl⟩
  refine of_eq_of_bijective (Z := P) (W := Q) e ⟨fun p q h ↦ ?_, fun q ↦ ?_⟩ fun p ↦ rfl
  · have h1 : p.1.1.1.1 = q.1.1.1.1 := congrArg (fun p : Q.space ↦ p.1.1) h
    have h2 : p.1.1.1.2 = q.1.1.1.2 := congrArg (fun p : Q.space ↦ p.1.2.1.1) h
    have h3 : p.1.2 = q.1.2 := congrArg (fun p : Q.space ↦ p.1.2.1.2) h
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext h1 h2)) h3)
  · exact ⟨⟨(⟨(q.1.1, q.1.2.1.1), q.2⟩, q.1.2.1.2), q.1.2.2⟩, rfl⟩

end RetractClassGroupOver

/-! ### The category -/

/-- **The induction category of a compact Lie group** `G`: the objects are the orbits `G/H` of the
closed subgroups `H`, and the morphisms `G/H → G/K` are the elements of `U(G; G/H × G/K)` (T. tom
Dieck, *Transformation Groups*, IV.(8.1)–(8.3), pp. 271–272). -/
structure RetractSpans (G : Type) [Group G] [TopologicalSpace G] : Type where
  /-- The closed subgroup `H` of the orbit `G/H`. -/
  subgroup : SubgroupSpace G

namespace RetractSpans

open RetractClassGroupOver

omit [CompactSpace G] hG in
instance t2Space_cosetSpace (H : SubgroupSpace G) : T2Space (cosetSpace H.toSubgroup) :=
  have : IsClosed (H.toSubgroup : Set G) := H.isClosed_toSubgroup
  inferInstanceAs (T2Space (G ⧸ H.toSubgroup))

omit [T2Space G] hG in
instance compactSpace_cosetSpace (H : SubgroupSpace G) :
    CompactSpace (cosetSpace H.toSubgroup) :=
  inferInstanceAs (CompactSpace (G ⧸ H.toSubgroup))

/-- The group `U(G; G/H × G/K)` of morphisms from `G/H` to `G/K`. -/
abbrev Spans (H K : SubgroupSpace G) : Type _ :=
  RetractClassGroupOver (orbitProduct H.toSubgroup (cosetSpace K.toSubgroup))

instance : Category (RetractSpans G) where
  Hom H K := Spans H.subgroup K.subgroup
  id H := spanId H.subgroup.isClosed_toSubgroup
  comp {_ K _} a b := spanComp K.subgroup.isClosed_toSubgroup a b
  id_comp {H _} a := spanId_spanComp H.subgroup.isClosed_toSubgroup a
  comp_id {_ K} a := spanComp_spanId K.subgroup.isClosed_toSubgroup a
  assoc {_ K J _} a b c :=
    spanComp_assoc K.subgroup.isClosed_toSubgroup J.subgroup.isClosed_toSubgroup a b c

/-- The composition is the composition of the groups `U(G; G/H × G/K)`. -/
theorem comp_def {H K J : RetractSpans G} (a : H ⟶ K) (b : K ⟶ J) :
    a ≫ b = (spanComp K.subgroup.isClosed_toSubgroup a b : Spans H.subgroup J.subgroup) := rfl

theorem id_def (H : RetractSpans G) :
    𝟙 H = (spanId H.subgroup.isClosed_toSubgroup : Spans H.subgroup H.subgroup) := rfl

instance : Preadditive (RetractSpans G) where
  homGroup H K := (inferInstance : AddCommGroup (Spans H.subgroup K.subgroup))
  add_comp _ K _ a a' b := add_spanComp K.subgroup.isClosed_toSubgroup a a' b
  comp_add _ K _ a b b' := spanComp_add K.subgroup.isClosed_toSubgroup a b b'

end RetractSpans

end TopComb
