module

public import TopComb.CechBorel.Cohomology
public import TopComb.CechBorel.TupleCup

@[expose] public section

/-!
# Tuple cochains and ordered cochains

Let `(K, L)` be a simplicial pair on a linearly ordered set `V` of vertices. Its cohomology with
coefficients in `M` is defined by the cochains on the cells `v₀ < ⋯ < vₙ` of `K` not in `L`
(`Smith.relCohomology`). A cochain has a value on every tuple of vertices, with the sign of the
sorting permutation and zero on tuples with a repetition (`Smith.tupleEval`). For a bijection
`e : W ≃ V` with a set `W` with an action of a trivial group `G` this gives an isomorphism of the
ordered cohomology with the equivariant tuple cohomology of the corresponding pair on `W`.

* `CechBorel.orderedToTuple`, `CechBorel.tupleToOrdered`: the two maps of cochains.
* `CechBorel.orderedTupleIso`: the isomorphism in cohomology.

The composite of the two maps on tuple cochains is the action of the operator that sorts tuples; it
has the same carriers as the identity.
-/

noncomputable section

open CategoryTheory Finset Finsupp AbstractSimplicialComplex TauCeti TopComb.Smith

namespace TopComb.CechBorel

universe u v

variable {V W : Type u} [LinearOrder V] {G : Type} [Group G] [MulAction G W]
  {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R} {K : AbstractSimplicialComplex V}
  {L : PreAbstractSimplicialComplex V} {K' L' : PreAbstractSimplicialComplex W}

/-- **A bijection of the vertices that identifies two pairs of complexes**, one on a linearly
ordered set of vertices. -/
structure VertexEquiv (K : AbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex V)
    (K' L' : PreAbstractSimplicialComplex W) (e : W ≃ V) : Prop where
  /-- Tuples of `K'` correspond to tuples of `K`. -/
  spans_iff : ∀ {n : ℕ} {w : Fin (n + 1) → W},
    Spans K' w ↔ Spans K.toPreAbstractSimplicialComplex (e ∘ w)
  /-- Tuples of `L'` correspond to tuples of `L`. -/
  spans_iff_rel : ∀ {n : ℕ} {w : Fin (n + 1) → W}, Spans L' w ↔ Spans L (e ∘ w)

variable {e : W ≃ V}

theorem smul_eq_of_subsingleton [Subsingleton G] (g : G) (w : W) : g • w = w := by
  rw [Subsingleton.elim g 1, one_smul]

section Cochains

variable [Subsingleton G]

/-- **The tuple cochain of an ordered cochain** `φ`: its values `φ[e w₀, …, e wₙ]` on tuples. -/
def orderedToTupleHom (he : VertexEquiv K L K' L' e) (n : ℕ) :
    ((relChainComplex K L R).X n ⟶ M) →ₗ[R] cochains K' L' (trivialCoeff G M) n where
  toFun φ := ⟨fun w => tupleEval φ (e ∘ w.1), fun g x y h => by
      have hxy : y = x := Subtype.ext (h.trans (funext fun i => smul_eq_of_subsingleton g (x.1 i)))
      rw [hxy]
      rfl, fun _ hx => tupleEval_eq_zero_of_mem φ
        (spans_iff_image_mem.1 (he.spans_iff_rel.1 hx))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem orderedToTupleHom_apply (he : VertexEquiv K L K' L' e) {n : ℕ}
    (φ : (relChainComplex K L R).X n ⟶ M) (w : Tuple K' n) :
    (orderedToTupleHom (G := G) he n φ).1 w = tupleEval φ (e ∘ w.1) :=
  rfl

theorem coboundary_orderedToTupleHom (he : VertexEquiv K L K' L' e) {n : ℕ}
    (φ : (relChainComplex K L R).X n ⟶ M) :
    coboundary K' L' (trivialCoeff G M) n (orderedToTupleHom (G := G) he n φ) =
      orderedToTupleHom (G := G) he (n + 1) ((relChainComplex K L R).d (n + 1) n ≫ φ) :=
  Subtype.ext <| funext fun w =>
    (tupleEval_d φ (spans_iff_image_mem.1 (he.spans_iff.1 w.2))).symm

/-- The values of a tuple cochain on the increasing enumerations of cells. -/
def tupleToOrderedAbs (e : W ≃ V) (K : AbstractSimplicialComplex V) {n : ℕ}
    (c : cochains K' L' (trivialCoeff G M) n) : (RealizationCell K n →₀ R) →ₗ[R] M :=
  linearCombination R fun a => value c (e.symm ∘ a.vertexEmbedding)

omit [Subsingleton G] in
theorem tupleToOrderedAbs_single {n : ℕ} (c : cochains K' L' (trivialCoeff G M) n)
    (a : RealizationCell K n) (r : R) :
    tupleToOrderedAbs e K c (single a r) = r • value c (e.symm ∘ a.vertexEmbedding) :=
  linearCombination_single _ _ _

omit [MulAction G W] in
theorem spans_symm (he : VertexEquiv K L K' L' e) {n : ℕ} {v : Fin (n + 1) → V} :
    Spans K' (e.symm ∘ v) ↔ univ.image v ∈ K := by
  rw [he.spans_iff, ← Function.comp_assoc, e.self_comp_symm, Function.id_comp]
  exact spans_iff_image_mem

omit [MulAction G W] in
theorem spans_symm_rel (he : VertexEquiv K L K' L' e) {n : ℕ} {v : Fin (n + 1) → V} :
    Spans L' (e.symm ∘ v) ↔ univ.image v ∈ L := by
  rw [he.spans_iff_rel, ← Function.comp_assoc, e.self_comp_symm, Function.id_comp]
  exact spans_iff_image_mem

omit [Subsingleton G] in
theorem tupleToOrderedAbs_comp_incl_proj (he : VertexEquiv K L K' L' e) {n : ℕ}
    (c : cochains K' L' (trivialCoeff G M) n) :
    tupleToOrderedAbs e K c ∘ₗ RelChain.incl R n ∘ₗ RelChain.proj R L n =
      tupleToOrderedAbs e K c :=
  RelChain.comp_incl_proj _ fun a ha r => by
    rw [tupleToOrderedAbs_single, value_eq_zero c ((spans_symm_rel he).2
      (by rwa [a.image_vertexEmbedding])), smul_zero]

variable (K L e) in
/-- **The ordered cochain of a tuple cochain**: its values on the increasing enumerations. -/
def tupleToOrderedCochain {n : ℕ} (c : cochains K' L' (trivialCoeff G M) n) :
    (relChainComplex K L R).X n ⟶ M :=
  ModuleCat.ofHom (tupleToOrderedAbs e K c ∘ₗ RelChain.incl R n)

omit [Subsingleton G] in
theorem cochainHom_tupleToOrderedCochain {n : ℕ}
    (c : cochains K' L' (trivialCoeff G M) n) :
    cochainHom (tupleToOrderedCochain K L e c) = tupleToOrderedAbs e K c ∘ₗ RelChain.incl R n :=
  rfl

omit [Subsingleton G] in
theorem tupleToOrderedCochain_single {n : ℕ} (c : cochains K' L' (trivialCoeff G M) n)
    (a : RelCell K L n) : cochainHom (tupleToOrderedCochain K L e c) (single a 1) =
      value c (e.symm ∘ a.cell.vertexEmbedding) := by
  rw [cochainHom_tupleToOrderedCochain, LinearMap.comp_apply, RelChain.incl_single,
    tupleToOrderedAbs_single, one_smul]

omit [Subsingleton G] in
theorem value_add_trivialCoeff {n : ℕ} (c c' : cochains K' L' (trivialCoeff G M) n)
    (w : Fin (n + 1) → W) : value (c + c') w = value c w + value c' w := by
  rw [value, value, value]
  split_ifs
  · rfl
  · rw [add_zero]

omit [Subsingleton G] in
theorem value_smul_trivialCoeff {n : ℕ} (r : R) (c : cochains K' L' (trivialCoeff G M) n)
    (w : Fin (n + 1) → W) : value (r • c) w = r • value c w := by
  rw [value, value]
  split_ifs
  · rfl
  · rw [smul_zero]

variable (K L e) in
/-- The ordered cochain of a tuple cochain depends linearly on it. -/
def tupleToOrderedHom (n : ℕ) :
    cochains K' L' (trivialCoeff G M) n →ₗ[R] ((relChainComplex K L R).X n ⟶ M) where
  toFun c := tupleToOrderedCochain K L e c
  map_add' c c' := cochain_ext fun a => by
    rw [cochainHom_add, LinearMap.add_apply, tupleToOrderedCochain_single,
      tupleToOrderedCochain_single, tupleToOrderedCochain_single, value_add_trivialCoeff]
  map_smul' r c := cochain_ext fun a => by
    rw [RingHom.id_apply, cochainHom_smul, LinearMap.smul_apply, tupleToOrderedCochain_single,
      tupleToOrderedCochain_single, value_smul_trivialCoeff]

omit [Subsingleton G] in
theorem cochainHom_tupleToOrderedHom {n : ℕ} (c : cochains K' L' (trivialCoeff G M) n) :
    cochainHom (tupleToOrderedHom K L e n c) = tupleToOrderedAbs e K c ∘ₗ RelChain.incl R n :=
  rfl

omit [Subsingleton G] in
theorem tupleToOrderedHom_single {n : ℕ} (c : cochains K' L' (trivialCoeff G M) n)
    (a : RelCell K L n) : cochainHom (tupleToOrderedHom K L e n c) (single a 1) =
      value c (e.symm ∘ a.cell.vertexEmbedding) :=
  tupleToOrderedCochain_single c a

omit [Subsingleton G] in
theorem d_comp_tupleToOrderedHom (he : VertexEquiv K L K' L' e) {n : ℕ}
    (c : cochains K' L' (trivialCoeff G M) n) :
    (relChainComplex K L R).d (n + 1) n ≫ tupleToOrderedHom K L e n c =
      tupleToOrderedHom K L e (n + 1) (coboundary K' L' (trivialCoeff G M) n c) := by
  refine cochain_ext fun a => ?_
  have hs : Spans K' (e.symm ∘ a.cell.vertexEmbedding) :=
    (spans_symm he).2 (by rw [a.cell.image_vertexEmbedding]; exact a.cell.1.2)
  rw [tupleToOrderedHom_single, value_of_spans _ hs, coboundary_apply, cochainHom_d_comp,
    LinearMap.comp_apply, cochainHom_tupleToOrderedHom, RelChain.boundary, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, RelChain.incl_single]
  have key := LinearMap.congr_fun (tupleToOrderedAbs_comp_incl_proj he c)
    (OrderedSimplicialChain.boundary R n (single a.cell 1))
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at key
  rw [key, OrderedSimplicialChain.boundary_single, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, tupleToOrderedAbs_single, one_smul, RealizationCell.vertexEmbedding_face,
    ← Function.comp_assoc, value_of_spans c (hs.comp _)]
  rfl

/-- **An ordered cochain is determined by its tuple cochain.** -/
theorem tupleToOrderedHom_orderedToTupleHom (he : VertexEquiv K L K' L' e) {n : ℕ}
    (φ : (relChainComplex K L R).X n ⟶ M) :
    tupleToOrderedHom K L e n (orderedToTupleHom (G := G) he n φ) = φ := by
  refine cochain_ext fun a => ?_
  rw [tupleToOrderedHom_single, value_of_spans _ ((spans_symm he).2
    (by rw [a.cell.image_vertexEmbedding]; exact a.cell.1.2)), orderedToTupleHom_apply]
  change tupleEval φ (e ∘ e.symm ∘ a.cell.vertexEmbedding) = _
  rw [← Function.comp_assoc, e.self_comp_symm, Function.id_comp, tupleEval_vertexEmbedding]

/-- **The map of cochain complexes from ordered to tuple cochains.** -/
def orderedToTuple (he : VertexEquiv K L K' L' e) (M : ModuleCat.{max u v} R) :
    relCochainComplex K L R M ⟶ cochainComplex K' L' (trivialCoeff G M) where
  f n := ModuleCat.ofHom (orderedToTupleHom (G := G) he n)
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => ?_)
    rw [cochainComplex_d]
    exact coboundary_orderedToTupleHom (G := G) he φ

/-- **The map of cochain complexes from tuple to ordered cochains.** -/
def tupleToOrdered (he : VertexEquiv K L K' L' e) (M : ModuleCat.{max u v} R) :
    cochainComplex K' L' (trivialCoeff G M) ⟶ relCochainComplex K L R M where
  f n := ModuleCat.ofHom (tupleToOrderedHom K L e n)
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    rw [cochainComplex_d]
    exact d_comp_tupleToOrderedHom he c

theorem orderedToTuple_tupleToOrdered (he : VertexEquiv K L K' L' e) :
    orderedToTuple (G := G) he M ≫ tupleToOrdered he M = 𝟙 (relCochainComplex K L R M) :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun φ =>
    tupleToOrderedHom_orderedToTupleHom (G := G) he φ)

/-! ### Sorting as an operator -/

variable (R K e) in
/-- The operator on tuple chains of `W` that sorts tuples in the order of `V`. -/
def sortLinear (n : ℕ) : TupleChain W R n →ₗ[R] TupleChain W R n :=
  chainMap R e.symm n ∘ₗ tupleSort K R n ∘ₗ chainMap R e n

omit [MulAction G W] in
theorem sortLinear_single {n : ℕ} (w : Fin (n + 1) → W) :
    sortLinear R K e n (single w 1) = chainMap R e.symm n (tupleSort K R n (single (e ∘ w) 1)) := by
  rw [sortLinear, LinearMap.comp_apply, LinearMap.comp_apply, chainMap_single]

omit [LinearOrder V] [MulAction G W] in
theorem chainMap_symm_mem_chainsOn {n : ℕ} {s : Finset W} [DecidableEq V] {z : TupleChain V R n}
    (hz : z ∈ chainsOn R n (s.image e)) : chainMap R e.symm n z ∈ chainsOn R n s :=
  chainMap_mem_chainsOn (fun v hv => by
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    rwa [e.symm_apply_apply]) hz

omit [MulAction G W] in
theorem sortLinear_mem {n : ℕ} {s : Finset W} {z : TupleChain W R n} (hz : z ∈ chainsOn R n s) :
    sortLinear R K e n z ∈ chainsOn R n s := by
  classical
  refine chainMap_symm_mem_chainsOn ?_
  have h : chainMap R e n z ∈ chainsOn R n (s.image e) :=
    chainMap_mem_chainsOn (fun w hw => mem_image_of_mem e hw) hz
  have h' := tupleSort_mem (K := K) (s := s.image e) (y := chainMap R e n z) (by convert h)
  convert h'

omit [MulAction G W] in
theorem image_mem_of_spans (he : VertexEquiv K L K' L' e) {s : Finset W} (hs : s ∈ K') {n : ℕ}
    {v : Fin (n + 1) → W} (hv : ∀ i, v i ∈ s) : univ.image (e ∘ v) ∈ K :=
  spans_iff_image_mem.1 (he.spans_iff.1 ⟨s, hs, hv⟩)

omit [MulAction G W] in
/-- Sorting commutes with the boundary on the chains on a face. -/
theorem tupleBoundary_sortLinear (he : VertexEquiv K L K' L' e) {s : Finset W} (hs : s ∈ K')
    {n : ℕ} {z : TupleChain W R (n + 1)} (hz : z ∈ chainsOn R (n + 1) s) :
    tupleBoundary R n (sortLinear R K e (n + 1) z) =
      sortLinear R K e n (tupleBoundary R n z) := by
  refine eq_on_chainsOn (tupleBoundary R n ∘ₗ sortLinear R K e (n + 1))
    (sortLinear R K e n ∘ₗ tupleBoundary R n) (fun v hv => ?_) hz
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sortLinear_single, tupleBoundary_chainMap,
    tupleBoundary_tupleSort (image_mem_of_spans he hs hv), sortLinear, LinearMap.comp_apply,
    LinearMap.comp_apply, ← tupleBoundary_chainMap, chainMap_single]

omit [MulAction G W] in
/-- Sorting is the identity on vertices. -/
theorem sortLinear_zero (he : VertexEquiv K L K' L' e) {s : Finset W} (hs : s ∈ K')
    {z : TupleChain W R 0} (hz : z ∈ chainsOn R 0 s) : sortLinear R K e 0 z = z := by
  refine eq_on_chainsOn (sortLinear R K e 0) LinearMap.id (fun v hv => ?_) hz
  rw [sortLinear_single, tupleSort_zero (image_mem_of_spans he hs hv), chainMap_single,
    ← Function.comp_assoc, e.symm_comp_self, Function.id_comp, LinearMap.id_apply]

variable (R) in
/-- **Sorting as an operator** on the pair `(K', L')`. -/
def sortOperator (e : W ≃ V) (K : AbstractSimplicialComplex V)
    (K' L' : PreAbstractSimplicialComplex W) (n : ℕ) :
    TupleOperator (MonoidHom.id G) K' L' K' L' R n n where
  toLinearMap := sortLinear R K e n
  map_smul' g z := by
    have h : (fun w : W => g • w) = id := funext (smul_eq_of_subsingleton g)
    have h' : ∀ y : TupleChain W R n, chainMap R id n y = y := fun _ => mapDomain_id
    change sortLinear R K e n (chainMap R (fun w : W => g • w) n z) =
      chainMap R (fun w : W => g • w) n _
    rw [h, h', h']
  carries s hs := ⟨s, hs, fun _ hz => sortLinear_mem hz⟩
  carries_rel s hs := ⟨s, hs, fun _ hz => sortLinear_mem hz⟩

omit [Subsingleton G] in
/-- **The value on a sorted tuple** is the value of the ordered cochain. -/
theorem evalChain_sortLinear (he : VertexEquiv K L K' L' e) {n : ℕ}
    (c : cochains K' L' (trivialCoeff G M) n) (w : Fin (n + 1) → W) :
    evalChain c (sortLinear R K e n (single w 1)) =
      tupleEval (tupleToOrderedHom K L e n c) (e ∘ w) := by
  have key := LinearMap.congr_fun (tupleToOrderedAbs_comp_incl_proj he c)
    (OrderedSimplicialChain.tupleChain (K := K) R (e ∘ w))
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at key
  rw [sortLinear_single, tupleSort_single, tupleEval, cochainHom_tupleToOrderedHom,
    LinearMap.comp_apply, key]
  change linearCombination R (value c) (mapDomain _ (mapDomain _ _)) = _
  rw [← mapDomain_comp, linearCombination_mapDomain]
  rfl

/-- The tuple cochain of the ordered cochain of `c` is the action of sorting on `c`. -/
theorem orderedToTupleHom_tupleToOrderedHom (he : VertexEquiv K L K' L' e) {n : ℕ}
    (c : cochains K' L' (trivialCoeff G M) n) :
    orderedToTupleHom (G := G) he n (tupleToOrderedHom K L e n c) =
      (sortOperator R e K K' L' n).pull LinearMap.id (fun _ _ => rfl) c :=
  Subtype.ext <| funext fun w => (evalChain_sortLinear he c w.1).symm

/-- The sorted cocycle of a cocycle. -/
def sortCocycle (he : VertexEquiv K L K' L' e) {n : ℕ}
    (c : cocycles K' L' (trivialCoeff G M) n) : cocycles K' L' (trivialCoeff G M) n :=
  ⟨orderedToTupleHom (G := G) he n (tupleToOrderedHom K L e n c.1), by
    have h : (relChainComplex K L R).d (n + 1) n ≫ tupleToOrderedHom K L e n c.1 = 0 := by
      rw [d_comp_tupleToOrderedHom he, mem_cocycles.1 c.2, map_zero]
    rw [mem_cocycles, coboundary_orderedToTupleHom, h, map_zero]⟩

/-- **The composite on tuple cochains induces the identity in cohomology.** -/
theorem tupleToOrdered_orderedToTuple_cocycleClass (he : VertexEquiv K L K' L' e) {n : ℕ}
    (c : cocycles K' L' (trivialCoeff G M) n) :
    cocycleClass K' L' (trivialCoeff G M) n (sortCocycle he c) =
      cocycleClass K' L' (trivialCoeff G M) n c := by
  have hK : ∀ g w, id (g • w) = MonoidHom.id G g • (id w : W) := fun _ _ => rfl
  refine cocycleClass_pull_eq_of_carried (α := MonoidHom.id G)
    (sortOperator R e K K' L')
    (TupleOperator.ofMap id hK (Carries.id_of_le le_rfl) (Carries.id_of_le le_rfl) R) id hK
    (fun s hs n z hz => tupleBoundary_sortLinear he hs hz)
    (fun _ _ n z _ => tupleBoundary_chainMap R id z)
    (fun s hs z hz => congrArg _ ((sortLinear_zero he hs hz).trans mapDomain_id.symm))
    (fun s hs => ⟨s, hs, fun _ hw => hw, fun n z hz =>
      ⟨sortLinear_mem hz, chainMap_mem_chainsOn (fun _ hw => hw) hz⟩⟩)
    (fun s hs => ⟨s, hs, fun _ hw => hw, fun n z hz =>
      ⟨sortLinear_mem hz, chainMap_mem_chainsOn (fun _ hw => hw) hz⟩⟩)
    LinearMap.id (fun _ _ => rfl) c
    (sortCocycle he c) c (orderedToTupleHom_tupleToOrderedHom he c.1) ?_
  exact (TupleOperator.pull_ofMap (ρ₁ := trivialCoeff G M) id hK _ _ LinearMap.id
    (fun _ _ => rfl) n c.1).symm

/-- **Tuple cohomology for the trivial group is ordered cohomology**:
`Hⁿ(K', L'; M) ≅ Hⁿ(K, L; M)`, given by the values on increasing enumerations of cells. -/
def orderedTupleIso (he : VertexEquiv K L K' L' e) (M : ModuleCat.{max u v} R) (n : ℕ) :
    tupleCohomology K' L' (trivialCoeff G M) n ≅ relCohomology K L R M n where
  hom := HomologicalComplex.homologyMap (tupleToOrdered he M) n
  inv := HomologicalComplex.homologyMap (orderedToTuple (G := G) he M) n
  hom_inv_id := by
    refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
      (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    obtain ⟨c, rfl⟩ := exists_cocycleClass x
    exact (HomologicalComplex.homologyMap_moduleCatKerHomologyClass (next_nat n)
      (tupleToOrdered he M ≫ orderedToTuple (G := G) he M) (cocyclesToKer K' L' _ n c)).trans
        (tupleToOrdered_orderedToTuple_cocycleClass he c)
  inv_hom_id := by
    refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
    rw [orderedToTuple_tupleToOrdered, HomologicalComplex.homologyMap_id]

/-- The isomorphism on the class of a cocycle: the class of its ordered cochain. -/
theorem orderedTupleIso_hom_cocycleClass (he : VertexEquiv K L K' L' e) {n : ℕ}
    (c : cocycles K' L' (trivialCoeff G M) n)
    (hc : (relCochainComplex K L R M).d n (n + 1) (tupleToOrderedHom K L e n c.1) = 0) :
    (orderedTupleIso he M n).hom.hom (cocycleClass K' L' (trivialCoeff G M) n c) =
      (relCochainComplex K L R M).homologyπ n ((relCochainComplex K L R M).moduleCatCyclesMk
        (tupleToOrderedHom K L e n c.1) (n + 1) (next_nat n) hc) := by
  have hc' : (cochainComplex K' L' (trivialCoeff G M)).d n (n + 1) c.1 = 0 :=
    (cochainComplex_d_apply c.1).trans (mem_cocycles.1 c.2)
  refine (congrArg _ (homologyπ_moduleCatCyclesMk c hc').symm).trans ?_
  exact HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (tupleToOrdered he M) c.1
    (n + 1) (next_nat n) hc'

omit [Subsingleton G] in
theorem d_tupleToOrderedHom_eq_zero (he : VertexEquiv K L K' L' e) {n : ℕ}
    (c : cocycles K' L' (trivialCoeff G M) n) :
    (relCochainComplex K L R M).d n (n + 1) (tupleToOrderedHom K L e n c.1) = 0 :=
  (d_comp_tupleToOrderedHom he c.1).trans
    ((congrArg (tupleToOrderedHom K L e (n + 1)) (mem_cocycles.1 c.2)).trans (map_zero _))

end Cochains

/-! ### Naturality and products -/

section Naturality

variable {V₁ V₂ W₁ W₂ : Type u} [LinearOrder V₁] [LinearOrder V₂] {G₁ G₂ : Type} [Group G₁]
  [Group G₂] [Subsingleton G₁] [Subsingleton G₂] [MulAction G₁ W₁] [MulAction G₂ W₂]
  {K₁ : AbstractSimplicialComplex V₁} {L₁ : PreAbstractSimplicialComplex V₁}
  {K₂ : AbstractSimplicialComplex V₂} {L₂ : PreAbstractSimplicialComplex V₂}
  {K₁' L₁' : PreAbstractSimplicialComplex W₁} {K₂' L₂' : PreAbstractSimplicialComplex W₂}
  {e₁ : W₁ ≃ V₁} {e₂ : W₂ ≃ V₂}

/-- **Naturality of the comparison** for simplicial maps. -/
theorem orderedTupleIso_naturality (he₁ : VertexEquiv K₁ L₁ K₁' L₁' e₁)
    (he₂ : VertexEquiv K₂ L₂ K₂' L₂' e₂)
    (f : PreAbstractSimplicialComplex.SimplicialMap K₁.toPreAbstractSimplicialComplex
      K₂.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset V₁⦄, s ∈ L₁ → s.image f ∈ L₂)
    (α : G₁ →* G₂) (g : W₁ → W₂) (hg : ∀ a w, g (a • w) = α a • g w) (hK : Carries g K₁' K₂')
    (hL : Carries g L₁' L₂') (hfg : ∀ w, e₂ (g w) = f (e₁ w)) (n : ℕ) :
    tupleCohomologyMap α g hg hK hL (ρ₂ := trivialCoeff G₂ M) (ρ₁ := trivialCoeff G₁ M)
        LinearMap.id (fun _ _ => rfl) n ≫ (orderedTupleIso he₁ M n).hom =
      (orderedTupleIso he₂ M n).hom ≫ cohomologyMap (relChainComplexMap R f hf) M n := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ n))
  refine congrArg (fun φ => HomologicalComplex.homologyMap φ n) ?_
  refine HomologicalComplex.hom_ext _ _ fun m => ModuleCat.hom_ext (LinearMap.ext fun
    (φ : (relChainComplex K₂ L₂ R).X m ⟶ M) => Subtype.ext (funext fun w => ?_))
  have h := tupleEval_map f hf φ (e₁ ∘ w.1) (spans_iff_image_mem.1 (he₁.spans_iff.1 w.2))
  have h' : e₂ ∘ g ∘ w.1 = f ∘ e₁ ∘ w.1 := funext fun i => hfg _
  exact (congrArg (tupleEval φ) h').trans h.symm

end Naturality

section Cup

variable {M₁ M₂ M₃ : ModuleCat.{max u v} R}
  {L₁ L₂ L₃ : PreAbstractSimplicialComplex V} {L₁' L₂' L₃' : PreAbstractSimplicialComplex W}

/-- The ordered cochain of `c` has the value of `c` on increasing tuples. -/
theorem tupleEval_tupleToOrderedHom {n : ℕ}
    (he : VertexEquiv K L K' L' e) (c : cochains K' L' (trivialCoeff G M) n)
    {g : Fin (n + 1) → V} (hg : StrictMono g) (hK : univ.image g ∈ K) :
    tupleEval (tupleToOrderedHom K L e n c) g = value c (e.symm ∘ g) := by
  obtain ⟨a, rfl⟩ := exists_vertexEmbedding_eq hg hK
  by_cases ha : a.1.1 ∈ L
  · have ha' : univ.image a.vertexEmbedding ∈ L := by rwa [a.image_vertexEmbedding]
    rw [tupleEval_eq_zero_of_mem _ ha', value_eq_zero c ((spans_symm_rel he).2 ha')]
  · exact (tupleEval_vertexEmbedding _ ⟨a, ha⟩).trans (tupleToOrderedHom_single c _)

/-- **The comparison is multiplicative on cochains.** -/
theorem tupleToOrderedHom_cupCochain (h₁ : VertexEquiv K L₁ K' L₁' e)
    (h₂ : VertexEquiv K L₂ K' L₂' e) (μ : CoeffPairing (trivialCoeff G M₁) (trivialCoeff G M₂)
      (trivialCoeff G M₃)) (hL : CupSpans L₁' L₂' L₃') {p q n : ℕ} (h : p + q = n)
    (c : cochains K' L₁' (trivialCoeff G M₁) p) (d : cochains K' L₂' (trivialCoeff G M₂) q) :
    tupleToOrderedHom K L₃ e n (cupCochain μ hL h c d) =
      Smith.cupCochain L₃ μ.toLinearMap n (tupleToOrderedHom K L₁ e p c)
        (tupleToOrderedHom K L₂ e q d) := by
  subst h
  refine cochain_ext fun a => ?_
  have hK : univ.image a.cell.vertexEmbedding ∈ K := by
    rw [a.cell.image_vertexEmbedding]
    exact a.cell.1.2
  have hs : Spans K' (e.symm ∘ a.cell.vertexEmbedding) := (spans_symm h₁).2 hK
  have hm := a.cell.strictMono_vertexEmbedding
  rw [tupleToOrderedHom_single, value_of_spans _ hs, cupCochain_apply, cupCochain_single, one_smul,
    seqCup, tupleEval_tupleToOrderedHom h₁ c (strictMono_seqSeg hm (by omega))
      (image_seqSeg_mem hK p), tupleEval_tupleToOrderedHom h₂ d
      (strictMono_seqSeg_shift hm le_rfl) (image_seqSeg_shift_mem hK p q)]
  have e₁ : e.symm ∘ seqSeg p (seqExt a.cell.vertexEmbedding) =
      (e.symm ∘ a.cell.vertexEmbedding) ∘ frontPos rfl := funext fun i => by
    rw [Function.comp_apply, seqSeg, seqExt_apply_of_le _ (by omega)]
    rfl
  have e₂ : e.symm ∘ (seqSeg q fun i => seqExt a.cell.vertexEmbedding (p + i)) =
      (e.symm ∘ a.cell.vertexEmbedding) ∘ backPos rfl := funext fun i => by
    rw [Function.comp_apply, seqSeg, seqExt_apply_of_le _ (by omega)]
    rfl
  rw [e₁, e₂, value_of_spans c (hs.comp _), value_of_spans d (hs.comp _)]
  rfl

/-- **The comparison is multiplicative.** -/
theorem orderedTupleIso_cup [Subsingleton G] (h₁ : VertexEquiv K L₁ K' L₁' e)
    (h₂ : VertexEquiv K L₂ K' L₂' e) (h₃ : VertexEquiv K L₃ K' L₃' e)
    (μ : CoeffPairing (trivialCoeff G M₁) (trivialCoeff G M₂) (trivialCoeff G M₃))
    (hL : CupSpans L₁' L₂' L₃') (hL' : CupCompatible K L₁ L₂ L₃)
    {p q n : ℕ} (h : p + q = n) (x : tupleCohomology K' L₁' (trivialCoeff G M₁) p)
    (y : tupleCohomology K' L₂' (trivialCoeff G M₂) q) :
    (orderedTupleIso h₃ M₃ n).hom.hom (tupleCohomologyCup μ hL h x y) =
      cupHom μ.toLinearMap hL' h ((orderedTupleIso h₁ M₁ p).hom.hom x)
        ((orderedTupleIso h₂ M₂ q).hom.hom y) := by
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  obtain ⟨d, rfl⟩ := exists_cocycleClass y
  rw [tupleCohomologyCup_cocycleClass,
    orderedTupleIso_hom_cocycleClass h₁ c (d_tupleToOrderedHom_eq_zero h₁ c),
    orderedTupleIso_hom_cocycleClass h₂ d (d_tupleToOrderedHom_eq_zero h₂ d),
    orderedTupleIso_hom_cocycleClass h₃ _ (d_tupleToOrderedHom_eq_zero h₃ _)]
  refine Eq.trans ?_ (cupHom_homologyπ μ.toLinearMap hL' h _ _).symm
  refine congrArg _ (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
  refine Eq.trans ?_ (iCycles_cupPairing_cycles μ.toLinearMap hL' h _ _).symm
  refine (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _).trans
    ((tupleToOrderedHom_cupCochain h₁ h₂ μ hL h c.1 d.1).trans ?_)
  exact congrArg₂ (Smith.cupCochain L₃ μ.toLinearMap n)
    (HomologicalComplex.iCycles_moduleCatCyclesMk (relCochainComplex K L₁ R M₁) p _ _
      (next_nat p) (d_tupleToOrderedHom_eq_zero h₁ c)).symm
    (HomologicalComplex.iCycles_moduleCatCyclesMk (relCochainComplex K L₂ R M₂) q _ _
      (next_nat q) (d_tupleToOrderedHom_eq_zero h₂ d)).symm

end Cup

end TopComb.CechBorel
