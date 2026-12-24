module

public import TopComb.Cech.NerveMaps.SkeletonMaps
public import TopComb.Cech.OddSphereProducts
public import TopComb.Cech.ProVanishing
public import TopComb.AlexanderSpanier.Cochains
public import TopComb.TransformationGroups.ExercisesIIICechCocycles

@[expose] public section

/-!
# Čech classes and cocycles on coverings indexed by the points

Let `F` be a space with a linear order on its points. For a covering `u` of `F` by open sets
`u x ∋ x` indexed by the points of `F` (`NerveMaps.PointCovering`), the nerve `u.nerve` has the
points of `F` as vertices. If `u'` is finer than `u`, that is, `u' x ⊆ u x` for all `x`, then the
nerve of `u'` is a subcomplex of the nerve of `u`, with the same vertices, and cochains are pulled
back by restriction. Cochains are functions of the tuples of points; only the values on the
increasing enumerations of the faces matter.

* `NerveMaps.Represents u c x`: the cocycle `c` on the nerve of `u` represents the class `x` of
  `Ȟᵐ(F; M)`;
* `NerveMaps.exists_represents`: every class is represented by a cocycle on some covering;
* `NerveMaps.Represents.mono`: restriction to a finer covering;
* `NerveMaps.Represents.eq_zero_of_coboundary`, `NerveMaps.Represents.exists_coboundary`: a cocycle
  represents zero if and only if it is a coboundary on a finer covering;
* `NerveMaps.Represents.ringCup`: products are represented by the products with the front and back
  faces.
-/

noncomputable section

open Set Finset CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex
open TopComb.Smith TopComb.Cech TopComb.Cech.GCovering TopComb.AlexanderSpanier

namespace TopComb.NerveMaps

universe u

/-- **Coverings indexed by the points** of the space, by open sets `u x ∋ x`. -/
structure PointCovering (F : Type u) [TopologicalSpace F] where
  /-- The sets. -/
  sets : F → Set F
  /-- They are open. -/
  isOpen : ∀ x, IsOpen (sets x)
  /-- They contain their indices. -/
  mem : ∀ x, x ∈ sets x

namespace PointCovering

variable {F : Type u} [TopologicalSpace F]

/-- Finer coverings are larger. -/
instance : Preorder (PointCovering F) where
  le u u' := ∀ x, u'.sets x ⊆ u.sets x
  le_refl _ _ := subset_rfl
  le_trans _ _ _ h h' x := (h' x).trans (h x)

/-- The nerve, with the points of the space as vertices. -/
def nerve (u : PointCovering F) : AbstractSimplicialComplex F :=
  AbstractSimplicialComplex.nerve u.sets fun x => ⟨x, u.mem x⟩

theorem isNerveOf (u : PointCovering F) : IsNerveOf u.nerve u.sets := fun _ => Iff.rfl

/-- The nerve of a finer covering is a subcomplex. -/
theorem nerve_anti {u u' : PointCovering F} (h : u ≤ u') : u'.nerve ≤ u.nerve :=
  fun _ hs => ⟨hs.1, hs.2.mono (iInter₂_mono fun x _ => h x)⟩

/-- The covering by the sets `u x`. -/
def covering (u : PointCovering F) : Covering F :=
  GCovering.ofSets (Set.range u.sets) (by rintro _ ⟨x, rfl⟩; exact u.isOpen x)
    (eq_univ_of_forall fun x => ⟨_, ⟨x, rfl⟩, u.mem x⟩)

/-- An index of a member of the covering. -/
def index (u : PointCovering F) (V : u.covering.Vertex) : F :=
  V.mem.choose

theorem sets_index (u : PointCovering F) (V : u.covering.Vertex) : u.sets (u.index V) = V.val :=
  V.mem.choose_spec

/-- Every open covering has a finer covering indexed by the points, finer than a given one. -/
theorem exists_refines (u : PointCovering F) (𝒰 : Covering F) :
    ∃ u', u ≤ u' ∧ ∃ p : F → 𝒰.Vertex, ∀ x, u'.sets x ⊆ (p x).val := by
  choose U hU hx using 𝒰.exists_mem
  exact ⟨⟨fun x => u.sets x ∩ U x, fun x => (u.isOpen x).inter (𝒰.isOpen _ (hU x)),
    fun x => ⟨u.mem x, hx x⟩⟩, fun x => inter_subset_left,
    fun x => ⟨U x, hU x, ⟨x, hx x⟩⟩, fun x => inter_subset_right⟩

/-- The covering by the whole space. -/
def whole (F : Type u) [TopologicalSpace F] : PointCovering F :=
  ⟨fun _ => univ, fun _ => isOpen_univ, fun _ => mem_univ _⟩

end PointCovering

section NerveMap

variable {R : Type} [CommRing R] {ι κ τ : Type u} [LinearOrder ι] [LinearOrder κ] [LinearOrder τ]
  {K : AbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  {K'' : AbstractSimplicialComplex τ} {L : PreAbstractSimplicialComplex ι}
  {L' : PreAbstractSimplicialComplex κ} {L'' : PreAbstractSimplicialComplex τ}
  {Y : Type u} {W : ι → Set Y} {W' : κ → Set Y} {W'' : τ → Set Y}

/-- The map of a vertex map `p` with `W i ⊆ W' (p i)` on the cohomology of the nerves. -/
def nerveMap (hL : ∀ s, s ∉ L) (hK : IsNerveOf K W) (hK' : IsNerveOf K' W') {p : ι → κ}
    (hp : ∀ i, W i ⊆ id ⁻¹' W' (p i)) (M : ModuleCat.{u} R) (m : ℕ) :
    relCohomology K' L' R M m ⟶ relCohomology K L R M m :=
  Smith.cohomologyMap (relChainComplexMap R (hK.simplicialMap hK' hp)
    fun s hs => (hL s hs).elim) M m

/-- Triangles of vertex maps commute on cohomology. -/
theorem nerveMap_comp (hL : ∀ s, s ∉ L) (hL' : ∀ s, s ∉ L') (hK : IsNerveOf K W)
    (hK' : IsNerveOf K' W') (hK'' : IsNerveOf K'' W'') {p : ι → κ} {r : κ → τ} {q : ι → τ}
    (hp : ∀ i, W i ⊆ id ⁻¹' W' (p i)) (hr : ∀ i, W' i ⊆ id ⁻¹' W'' (r i))
    (hq : ∀ i, W i ⊆ id ⁻¹' W'' (q i)) (M : ModuleCat.{u} R) (m : ℕ) :
    nerveMap (L' := L'') hL' hK' hK'' hr M m ≫ nerveMap hL hK hK' hp M m =
      nerveMap hL hK hK'' hq M m := by
  have hrp : ∀ i, W i ⊆ id ⁻¹' W'' ((r ∘ p) i) := fun i => (hp i).trans (hr (p i))
  refine (cohomologyMap_relChainComplexMap_comp _ _ _ _ (hK.simplicialMap hK'' hrp)
    (fun s hs => (hL s hs).elim) (fun _ => rfl) M m).trans ?_
  exact Smith.cohomologyMap_eq_of_areContiguous (f := hK.simplicialMap hK'' hq)
    (g := hK.simplicialMap hK'' hrp) (fun s hs => (hL s hs).elim)
    (fun _ hs => hK.union_image_mem hK'' hq hrp hs) M m

end NerveMap

variable {F : Type u} [TopologicalSpace F] [LinearOrder F] {R : Type} [CommRing R]
  {M : ModuleCat.{u} R} {m : ℕ}

omit [TopologicalSpace F] [LinearOrder F] in
theorem notMem_bot (s : Finset F) : s ∉ (⊥ : PreAbstractSimplicialComplex F) :=
  fun h => h

/-- The cochains of the nerve of a covering. -/
abbrev Cochains (u : PointCovering F) (R : Type) [CommRing R] (M : ModuleCat.{u} R) :=
  (relChainComplex u.nerve ⊥ R).linearYonedaObj R M

/-- The map `Hᵐ(K(u); M) → Ȟᵐ(F; M)`. -/
def toCech (u : PointCovering F) (M : ModuleCat.{u} R) (m : ℕ) :
    relCohomology u.nerve ⊥ R M m ⟶ cohomology PUnit.{1} F ∅ M m :=
  nerveMap (notMem_nerve_empty u.covering) (isNerveOf_nerve _) u.isNerveOf
    (fun V => (u.sets_index V).symm.subset) M m ≫ toCohomology .rel ∅ M m u.covering

/-- **The cocycle `c` on the nerve of `u` represents the class `x`** of `Ȟᵐ(F; M)`. -/
def Represents (u : PointCovering F) (c : (Fin (m + 1) → F) → M)
    (x : cohomology PUnit.{1} F ∅ M m) : Prop :=
  ∃ z : (Cochains u R M).cycles m, (∀ a : Fin (m + 1) → F, IsTuple u.nerve a →
    tupleEval (((Cochains u R M).iCycles m).hom z) a = c a) ∧
      (toCech u M m).hom (((Cochains u R M).homologyπ m).hom z) = x

omit [TopologicalSpace F] in
/-- An increasing enumeration of a face is the enumeration of a cell. -/
theorem IsTuple.exists_cell {K : AbstractSimplicialComplex F} {a : Fin (m + 1) → F}
    (ha : IsTuple K a) : ∃ d : RelCell K ⊥ m, a = d.cell.vertexEmbedding := by
  let d : RealizationCell K m :=
    ⟨⟨_, ha.2⟩, by simp [Finset.card_image_of_injective _ ha.1.injective]⟩
  refine ⟨⟨d, notMem_bot _⟩, (ha.1.range_inj_of_wellFoundedLT d.strictMono_vertexEmbedding).1 ?_⟩
  have h : Finset.univ.image a = Finset.univ.image d.vertexEmbedding := by
    convert d.image_vertexEmbedding.symm
  simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
    congrArg (fun s : Finset F => (s : Set F)) h

omit [TopologicalSpace F] in
theorem isTuple_cell {K : AbstractSimplicialComplex F} (d : RelCell K ⊥ m) :
    IsTuple K d.cell.vertexEmbedding :=
  ⟨d.cell.strictMono_vertexEmbedding, by
    have := d.cell.1.2
    rw [← d.cell.image_vertexEmbedding] at this
    convert this⟩

/-- The cochain with given values on the enumerations of the faces. -/
def ofFun (K : AbstractSimplicialComplex F) (c : (Fin (m + 1) → F) → M) :
    (relChainComplex K ⊥ R).X m ⟶ M :=
  ModuleCat.ofHom (Finsupp.linearCombination R fun d : RelCell K ⊥ m => c d.cell.vertexEmbedding)

omit [TopologicalSpace F] in
theorem tupleEval_ofFun {K : AbstractSimplicialComplex F} (c : (Fin (m + 1) → F) → M)
    {a : Fin (m + 1) → F} (ha : IsTuple K a) : tupleEval (R := R) (ofFun K c) a = c a := by
  obtain ⟨d, rfl⟩ := ha.exists_cell
  rw [tupleEval_vertexEmbedding]
  exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

omit [TopologicalSpace F] in
theorem cochain_eq_of_tupleEval {K : AbstractSimplicialComplex F}
    {φ ψ : (relChainComplex K ⊥ R).X m ⟶ M}
    (h : ∀ a, IsTuple K a → tupleEval φ a = tupleEval ψ a) : φ = ψ :=
  cochain_ext fun d => by
    rw [← tupleEval_vertexEmbedding, ← tupleEval_vertexEmbedding]
    exact h _ (isTuple_cell d)

omit [TopologicalSpace F] in
theorem tupleEval_d_eq_coboundary {K : AbstractSimplicialComplex F}
    (φ : (relChainComplex K ⊥ R).X m ⟶ M) {a : Fin (m + 2) → F} (ha : IsTuple K a) :
    tupleEval ((relChainComplex K ⊥ R).d (m + 1) m ≫ φ) a = coboundary (tupleEval φ) a := by
  rw [tupleEval_d φ ha.2, coboundary]
  exact Finset.sum_congr rfl fun j _ => (neg_one_pow_zsmul R _ _).symm

/-- **Every cocycle represents a class.** -/
theorem exists_class (u : PointCovering F) (c : (Fin (m + 1) → F) → M)
    (hc : ∀ a, IsTuple u.nerve a → coboundary c a = 0) :
    ∃ x : cohomology PUnit.{1} F ∅ M m, Represents u c x := by
  have h : ((Cochains u R M).d m (m + 1)).hom (ofFun u.nerve c) = 0 := by
    refine cochain_eq_of_tupleEval (φ := (relChainComplex u.nerve ⊥ R).d (m + 1) m ≫ ofFun _ c)
      fun a ha => ?_
    refine (tupleEval_d_eq_coboundary _ ha).trans (Eq.trans ?_ ((hc a ha).trans
      (tupleEval_zero a).symm))
    exact coboundary_congr fun j => tupleEval_ofFun c (ha.succAbove j)
  exact ⟨_, (Cochains u R M).moduleCatCyclesMk (ofFun u.nerve c) (m + 1) (by simp) h,
    fun a ha => (congrArg (fun φ => tupleEval (K := u.nerve) (L := ⊥) (R := R) (M := M) φ a)
      (HomologicalComplex.iCycles_moduleCatCyclesMk ..)).trans (tupleEval_ofFun c ha), rfl⟩

namespace Represents

variable {u u' : PointCovering F} {c c' : (Fin (m + 1) → F) → M}
  {x x' : cohomology PUnit.{1} F ∅ M m}

theorem congr (h : Represents u c x) (hc : ∀ a, IsTuple u.nerve a → c a = c' a) :
    Represents u c' x :=
  let ⟨z, hz, hx⟩ := h
  ⟨z, fun a ha => (hz a ha).trans (hc a ha), hx⟩

theorem smul (r : R) (h : Represents u c x) : Represents u (r • c) (r • x) := by
  obtain ⟨z, hz, rfl⟩ := h
  refine ⟨r • z, fun a ha => ?_, by rw [map_smul, map_smul]⟩
  rw [map_smul]
  exact (tupleEval_smul r _ a).trans (congrArg (r • ·) (hz a ha))

/-- A representing function is a cocycle. -/
theorem coboundary_eq_zero (h : Represents u c x) {a : Fin (m + 2) → F}
    (ha : IsTuple u.nerve a) : coboundary c a = 0 := by
  obtain ⟨z, hz, -⟩ := h
  have h1 : (relChainComplex u.nerve ⊥ R).d (m + 1) m ≫ ((Cochains u R M).iCycles m).hom z = 0 :=
    TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles _ _ _
  have h2 := tupleEval_d_eq_coboundary (((Cochains u R M).iCycles m).hom z) ha
  rw [h1, tupleEval_zero] at h2
  rw [h2]
  exact coboundary_congr fun j => (hz _ (ha.succAbove j)).symm

/-- **Restriction to a finer covering.** -/
theorem mono (h : Represents u c x) (hu : u ≤ u') : Represents u' c x := by
  obtain ⟨z, hz, rfl⟩ := h
  have hp : ∀ i, u'.sets i ⊆ id ⁻¹' u.sets (id i) := hu
  let φ := relChainComplexMap R (u'.isNerveOf.simplicialMap u.isNerveOf hp)
    (L := ⊥) (L' := ⊥) fun s hs => (notMem_bot s hs).elim
  refine ⟨(HomologicalComplex.cyclesMap (Smith.cochainMap φ M) m).hom z,
    fun a ha => ?_, ?_⟩
  · rw [← hz a (ha.mono (PointCovering.nerve_anti hu))]
    refine (congrArg (fun ψ => tupleEval (K := u'.nerve) (L := ⊥) (R := R) (M := M) ψ a)
      (TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply _ _ _)).trans ?_
    exact tupleEval_map (L := ⊥) (L' := ⊥) _ (fun s hs => (notMem_bot s hs).elim) _ a ha.2
  · have e : nerveMap (L := ⊥) (L' := ⊥) notMem_bot u'.isNerveOf u.isNerveOf hp M m ≫
        toCech u' M m = toCech u M m := by
      have href : u'.covering.Refines u.covering := by
        rintro _ ⟨i, rfl⟩
        exact ⟨_, ⟨i, rfl⟩, hu i⟩
      obtain ⟨q, hq⟩ := href.exists_isProjection
      have h1 := hq.cohomologyMap_comp_toCohomology (k := .rel) (A := ∅) (M := M) (n := m) href
      rw [toCech, toCech, ← h1, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ _) ((nerveMap_comp (notMem_nerve_empty _) notMem_bot
        (isNerveOf_nerve _) u'.isNerveOf u.isNerveOf _ hp (q := fun V => u.index (q V))
        (fun V => (hq V).trans (u.sets_index _).symm.subset) M m).trans ?_)
      exact (nerveMap_comp (notMem_nerve_empty _) (notMem_nerve_empty _) (isNerveOf_nerve _)
        (isNerveOf_nerve _) u.isNerveOf hq _ _ M m).symm
    refine Eq.trans ?_ (congrArg (fun ψ => ψ.hom (((Cochains u R M).homologyπ m).hom z)) e)
    exact congrArg (toCech u' M m).hom
      (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply _ _ _).symm

/-- A coboundary represents zero. -/
theorem eq_zero_of_coboundary {c : (Fin (m + 2) → F) → M}
    {x : cohomology PUnit.{1} F ∅ M (m + 1)} (h : Represents u c x) (b : (Fin (m + 1) → F) → M)
    (hb : ∀ a, IsTuple u.nerve a → coboundary b a = c a) : x = 0 := by
  obtain ⟨z, hz, rfl⟩ := h
  refine (congrArg _ ?_).trans (map_zero (toCech u M (m + 1)).hom)
  refine ((Cochains u R M).moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ m) z).2
    ⟨ofFun u.nerve b, (Cochains u R M).moduleCat_iCycles_injective _ ?_⟩
  refine ((Cochains u R M).moduleCat_iCycles_toCycles_apply _ _ _).trans ?_
  refine cochain_eq_of_tupleEval (φ := (relChainComplex u.nerve ⊥ R).d (m + 1) m ≫ ofFun _ b)
    fun a ha => ?_
  refine (tupleEval_d_eq_coboundary _ ha).trans (Eq.trans ?_ ((hb a ha).trans (hz a ha).symm))
  exact coboundary_congr fun j => tupleEval_ofFun b (ha.succAbove j)

/-- **A cocycle that represents zero is a coboundary on a finer covering.** -/
theorem exists_coboundary {c : (Fin (m + 2) → F) → M} (h : Represents (m := m + 1) u c 0) :
    ∃ u', u ≤ u' ∧ ∃ b : (Fin (m + 1) → F) → M, ∀ a, IsTuple u'.nerve a →
      coboundary b a = c a := by
  obtain ⟨z, hz, h0⟩ := h
  let y := ((Cochains u R M).homologyπ (m + 1)).hom z
  let s := nerveMap (L' := ⊥) (notMem_nerve_empty u.covering) (isNerveOf_nerve _) u.isNerveOf
    (fun V => (u.sets_index V).symm.subset) M (m + 1)
  obtain ⟨𝒱, i, h1⟩ := exists_map_eq_zero_of_ι_eq_zero
    (cohomologyDiagram PUnit.{1} F .rel ∅ M (m + 1)) (j := u.covering) (x := s.hom y) h0
  obtain ⟨q, hq⟩ := (leOfHom i).exists_isProjection
  rw [cohomologyDiagram_map i hq] at h1
  obtain ⟨u', hu, p, hp⟩ := u.exists_refines 𝒱
  have hinc : ∀ i, u'.sets i ⊆ id ⁻¹' u.sets (id i) := hu
  have e : nerveMap (L := ⊥) (L' := ⊥) notMem_bot u'.isNerveOf u.isNerveOf hinc M (m + 1) =
      (s ≫ hq.cohomologyMap .rel ∅ M (m + 1)) ≫ nerveMap (L := ⊥) notMem_bot u'.isNerveOf
        (isNerveOf_nerve 𝒱) hp M (m + 1) := by
    have hr (V : 𝒱.Vertex) : V.val ⊆ id ⁻¹' u.sets (u.index (q V)) :=
      (hq V).trans (u.sets_index _).symm.subset
    refine Eq.symm ((congrArg (· ≫ _) (nerveMap_comp (notMem_nerve_empty _) (notMem_nerve_empty _)
      (isNerveOf_nerve _) (isNerveOf_nerve _) u.isNerveOf hq _ hr M (m + 1))).trans ?_)
    exact nerveMap_comp notMem_bot (notMem_nerve_empty _) u'.isNerveOf (isNerveOf_nerve _)
      u.isNerveOf hp hr hinc M (m + 1)
  have h2 : (nerveMap (L := ⊥) (L' := ⊥) notMem_bot u'.isNerveOf u.isNerveOf hinc M (m + 1)).hom
      y = 0 := by
    rw [e]
    exact (congrArg (nerveMap (L := ⊥) notMem_bot u'.isNerveOf (isNerveOf_nerve 𝒱) hp M
      (m + 1)).hom h1).trans (map_zero _)
  let φ := relChainComplexMap R (u'.isNerveOf.simplicialMap u.isNerveOf hinc)
    (L := ⊥) (L' := ⊥) fun s hs => (notMem_bot s hs).elim
  have h3 : ((Cochains u' R M).homologyπ (m + 1)).hom
      ((HomologicalComplex.cyclesMap (Smith.cochainMap φ M) (m + 1)).hom z) = 0 :=
    (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply _ _ _).symm.trans h2
  obtain ⟨b, hb⟩ := ((Cochains u' R M).moduleCat_homologyπ_eq_zero_iff
    (CochainComplex.prev_nat_succ m) _).1 h3
  refine ⟨u', hu, tupleEval (K := u'.nerve) (L := ⊥) (R := R) (M := M) b, fun a ha => ?_⟩
  rw [← hz a (ha.mono (PointCovering.nerve_anti hu))]
  refine (tupleEval_d_eq_coboundary (K := u'.nerve) (R := R) (M := M) b ha).symm.trans ?_
  have h4 := congrArg ((Cochains u' R M).iCycles (m + 1)).hom hb
  refine (congrArg (fun ψ => tupleEval (K := u'.nerve) (L := ⊥) (R := R) (M := M) ψ a)
    (((Cochains u' R M).moduleCat_iCycles_toCycles_apply _ _ _).symm.trans (h4.trans
    (TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply _ _ _)))).trans ?_
  exact tupleEval_map (L := ⊥) (L' := ⊥) _ (fun s hs => (notMem_bot s hs).elim) _ a ha.2

/-- **Products**: the product of the classes of two cocycles is represented by the product with the
front and back faces. -/
theorem ringCup {p q n : ℕ} (h : p + q = n) {c : (Fin (p + 1) → F) → fieldCoeff.{0, u} R}
    {c' : (Fin (q + 1) → F) → fieldCoeff.{0, u} R} {x : CohomologyGroup R F p}
    {x' : CohomologyGroup R F q} (hc : Represents u c x) (hc' : Represents u c' x') :
    Represents (M := fieldCoeff.{0, u} R) u (fun a : Fin (n + 1) → F =>
      smulPairing R (fieldCoeff.{0, u} R) (c (seqSeg p (seqExt a)))
        (c' (seqSeg q fun i => seqExt a (p + i)))) (Cech.ringCup h x x') := by
  obtain ⟨z, hz, rfl⟩ := hc
  obtain ⟨z', hz', rfl⟩ := hc'
  let μ := smulPairing R (fieldCoeff.{0, u} R)
  have hL : CupCompatible u.nerve ⊥ ⊥ ⊥ := fun s _ hs => (notMem_bot s hs).elim
  refine ⟨(cupPairing μ hL).cycles p q n h z z', fun a ha => ?_, ?_⟩
  · refine (congrArg (fun φ => tupleEval (K := u.nerve) (L := ⊥) (R := R)
      (M := fieldCoeff.{0, u} R) φ a) (iCycles_cupPairing_cycles μ hL h z z')).trans ?_
    refine (tupleEval_cupCochain μ hL h _ _ ha.1 ha.2).trans ?_
    have h1 : IsTuple u.nerve (seqSeg p (seqExt a)) :=
      ⟨strictMono_seqSeg ha.1 (by omega), by
        simpa only [zero_add] using image_seqSeg_shift_mem ha.2 0 p⟩
    have h2 : IsTuple u.nerve (seqSeg q fun i => seqExt a (p + i)) :=
      ⟨strictMono_seqSeg_shift ha.1 (by omega), image_seqSeg_shift_mem ha.2 p q⟩
    exact congrArg₂ (fun s t => μ s t) (hz _ h1) (hz' _ h2)
  · refine Eq.trans ?_ (cup_toCohomology_self μ (empty_subset _) h u.covering _ _).symm
    refine congrArg (toCohomology .rel ∅ _ n u.covering).hom ?_
    refine Eq.trans ?_ (Smith.cupHom_naturality μ _ hL _ _ _
      (fun s hs => (notMem_nerve_empty u.covering s hs).elim) h _ _)
    exact congrArg (nerveMap (L' := ⊥) (notMem_nerve_empty u.covering) (isNerveOf_nerve _)
      u.isNerveOf (fun V => (u.sets_index V).symm.subset) _ n).hom
      (cupHom_homologyπ μ hL h z z').symm

end Represents

/-- **Every class is represented by a cocycle** on some covering. -/
theorem exists_represents (x : cohomology PUnit.{1} F ∅ M m) :
    ∃ (u : PointCovering F) (c : (Fin (m + 1) → F) → M), Represents u c x := by
  obtain ⟨𝒰, y, rfl⟩ := exists_rep_toCohomology x
  obtain ⟨u, -, p, hp⟩ := (PointCovering.whole F).exists_refines 𝒰
  let a := nerveMap (L := ⊥) (L' := 𝒰.subnerve .rel ∅) notMem_bot u.isNerveOf (isNerveOf_nerve 𝒰)
    hp M m
  obtain ⟨z, hz⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (Cochains u R M) m (a.hom y)
  refine ⟨u, tupleEval (K := u.nerve) (L := ⊥) (R := R) (M := M)
    (((Cochains u R M).iCycles m).hom z), z, fun _ _ => rfl, ?_⟩
  have href : u.covering.Refines 𝒰 := by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (p i).mem, hp i⟩
  obtain ⟨q, hq⟩ := href.exists_isProjection
  have h2 : a ≫ toCech u M m = toCohomology .rel ∅ M m 𝒰 := by
    rw [← hq.cohomologyMap_comp_toCohomology (k := .rel) (A := ∅) (M := M) (n := m) href, toCech,
      ← Category.assoc]
    exact congrArg (· ≫ _) (nerveMap_comp (notMem_nerve_empty _) notMem_bot (isNerveOf_nerve _)
      u.isNerveOf (isNerveOf_nerve 𝒰) _ hp hq M m)
  exact (congrArg (toCech u M m).hom hz).trans (congrArg (fun φ => φ.hom y) h2)

end TopComb.NerveMaps
