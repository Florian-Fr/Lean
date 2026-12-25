module

public import TopComb.Cech.NerveMaps.Lifting

@[expose] public section

/-!
# Relative cocycles on coverings indexed by the points

Let `F` be a space with a linear order on its points, `A` a subset and `u` a covering of `F` by open
sets `u x ∋ x` (`TopComb.NerveMaps.PointCovering`). The faces of the nerve of `u` whose intersection
meets `A` form the subcomplex `HopfExtension.subnerve u A`. If `Ȟᵐ⁺¹(F, A; M) = 0`, then every
cocycle of degree `m + 1` on the nerve of `u` that vanishes on this subcomplex is, on a finer
covering `u'`, the coboundary of a cochain that vanishes on `subnerve u' A`
(`HopfExtension.exists_relative_coboundary`). The version with values in an abelian group in the
lowest universe is `HopfExtension.RelVanishes`.
-/

noncomputable section

open Set Finset CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex
open TopComb.Smith TopComb.Cech TopComb.Cech.GCovering TopComb.AlexanderSpanier TopComb.NerveMaps

namespace TopComb.HopfExtension

universe u

section Families

variable {R : Type} [CommRing R] {ι κ τ : Type u} [LinearOrder ι] [LinearOrder κ] [LinearOrder τ]
  {K : AbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  {K'' : AbstractSimplicialComplex τ} {L : PreAbstractSimplicialComplex ι}
  {L' : PreAbstractSimplicialComplex κ} {L'' : PreAbstractSimplicialComplex τ}
  {Y : Type u} {W : ι → Set Y} {W' : κ → Set Y} {W'' : τ → Set Y} {A : Set Y}

omit [LinearOrder ι] in
variable (L W A) in
/-- `L` consists of the faces of the nerve of the family `W` whose intersection meets `A`. -/
def IsNerveOn : Prop :=
  ∀ s : Finset ι, s ∈ L ↔ s.Nonempty ∧ ((⋂ i ∈ s, W i) ∩ A).Nonempty

omit [LinearOrder ι] in
theorem IsNerveOn.union_image_mem (hL : IsNerveOn L W A) (hL' : IsNerveOn L' W' A) {p q : ι → κ}
    (hp : ∀ i, W i ⊆ id ⁻¹' W' (p i)) (hq : ∀ i, W i ⊆ id ⁻¹' W' (q i)) {s : Finset ι}
    (hs : s ∈ L) : s.image p ∪ s.image q ∈ L' := by
  obtain ⟨hne, y, hy, hyA⟩ := (hL s).1 hs
  refine (hL' _).2 ⟨(hne.image p).mono subset_union_left, y, mem_iInter₂.2 fun k hk => ?_, hyA⟩
  rcases Finset.mem_union.1 hk with hk | hk
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    exact hp i (mem_iInter₂.1 hy i hi)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    exact hq i (mem_iInter₂.1 hy i hi)

omit [LinearOrder ι] in
theorem IsNerveOn.image_mem (hL : IsNerveOn L W A) (hL' : IsNerveOn L' W' A) {p : ι → κ}
    (hp : ∀ i, W i ⊆ id ⁻¹' W' (p i)) {s : Finset ι} (hs : s ∈ L) : s.image p ∈ L' := by
  have h := hL.union_image_mem hL' hp hp hs
  rwa [Finset.union_self] at h

/-- The map of a vertex map `p` with `W i ⊆ W' (p i)` on the relative cohomology of the nerves. -/
def pairMap (hK : IsNerveOf K W) (hK' : IsNerveOf K' W') (hL : IsNerveOn L W A)
    (hL' : IsNerveOn L' W' A) {p : ι → κ} (hp : ∀ i, W i ⊆ id ⁻¹' W' (p i)) (M : ModuleCat.{u} R)
    (m : ℕ) : relCohomology K' L' R M m ⟶ relCohomology K L R M m :=
  Smith.cohomologyMap (relChainComplexMap R (hK.simplicialMap hK' hp)
    fun _ hs => hL.image_mem hL' hp hs) M m

/-- Triangles of vertex maps commute on relative cohomology. -/
theorem pairMap_comp (hK : IsNerveOf K W) (hK' : IsNerveOf K' W') (hK'' : IsNerveOf K'' W'')
    (hL : IsNerveOn L W A) (hL' : IsNerveOn L' W' A) (hL'' : IsNerveOn L'' W'' A)
    {p : ι → κ} {r : κ → τ} {q : ι → τ}
    (hp : ∀ i, W i ⊆ id ⁻¹' W' (p i)) (hr : ∀ i, W' i ⊆ id ⁻¹' W'' (r i))
    (hq : ∀ i, W i ⊆ id ⁻¹' W'' (q i)) (M : ModuleCat.{u} R) (m : ℕ) :
    pairMap hK' hK'' hL' hL'' hr M m ≫ pairMap hK hK' hL hL' hp M m =
      pairMap hK hK'' hL hL'' hq M m := by
  have hrp : ∀ i, W i ⊆ id ⁻¹' W'' ((r ∘ p) i) := fun i => (hp i).trans (hr (p i))
  refine (cohomologyMap_relChainComplexMap_comp _ _ _ _ (hK.simplicialMap hK'' hrp)
    (fun _ hs => hL.image_mem hL'' hrp hs) (fun _ => rfl) M m).trans ?_
  exact Smith.cohomologyMap_eq_of_areContiguous (f := hK.simplicialMap hK'' hq)
    (g := hK.simplicialMap hK'' hrp) (fun _ hs => hL.union_image_mem hL'' hq hrp hs)
    (fun _ hs => hK.union_image_mem hK'' hq hrp hs) M m

end Families

section Cochains

variable {F : Type u} [LinearOrder F] {R : Type} [CommRing R] {M : ModuleCat.{u} R} {m : ℕ}
  {K : AbstractSimplicialComplex F} {L : PreAbstractSimplicialComplex F}

/-- An increasing enumeration of a face outside `L` is the enumeration of a relative cell. -/
theorem exists_relCell {a : Fin (m + 1) → F} (ha : IsTuple K a) (hL : Finset.univ.image a ∉ L) :
    ∃ d : RelCell K L m, a = d.cell.vertexEmbedding := by
  obtain ⟨d, hd⟩ := ha.exists_cell
  refine ⟨⟨d.cell, fun h => hL ?_⟩, hd⟩
  rw [← d.cell.image_vertexEmbedding] at h
  rw [hd]
  convert h

theorem isTuple_relCell (d : RelCell K L m) : IsTuple K d.cell.vertexEmbedding :=
  isTuple_cell (⟨d.cell, notMem_bot _⟩ : RelCell K ⊥ m)

variable (K L) in
/-- The relative cochain with given values on the enumerations of the faces outside `L`. -/
def relOfFun (c : (Fin (m + 1) → F) → M) : (relChainComplex K L R).X m ⟶ M :=
  ModuleCat.ofHom (Finsupp.linearCombination R fun d : RelCell K L m => c d.cell.vertexEmbedding)

theorem tupleEval_relOfFun (c : (Fin (m + 1) → F) → M) {a : Fin (m + 1) → F} (ha : IsTuple K a)
    (hc : Finset.univ.image a ∈ L → c a = 0) : tupleEval (R := R) (relOfFun K L c) a = c a := by
  by_cases h : Finset.univ.image a ∈ L
  · rw [tupleEval_eq_zero_of_mem _ h, hc h]
  · obtain ⟨d, rfl⟩ := exists_relCell ha h
    rw [tupleEval_vertexEmbedding]
    exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

theorem relCochain_eq_of_tupleEval {φ ψ : (relChainComplex K L R).X m ⟶ M}
    (h : ∀ a, IsTuple K a → tupleEval φ a = tupleEval ψ a) : φ = ψ :=
  cochain_ext fun d => by
    rw [← tupleEval_vertexEmbedding, ← tupleEval_vertexEmbedding]
    exact h _ (isTuple_relCell d)

theorem tupleEval_d_eq_coboundary (φ : (relChainComplex K L R).X m ⟶ M) {a : Fin (m + 2) → F}
    (ha : IsTuple K a) :
    tupleEval ((relChainComplex K L R).d (m + 1) m ≫ φ) a = coboundary (tupleEval φ) a := by
  rw [tupleEval_d φ ha.2, coboundary]
  exact Finset.sum_congr rfl fun j _ => (neg_one_pow_zsmul R _ _).symm

end Cochains

variable {F : Type u} [TopologicalSpace F]

/-- The faces of the nerve of `u` whose intersection meets `A`. -/
def subnerve (u : PointCovering F) (A : Set F) : PreAbstractSimplicialComplex F where
  faces := {s | s.Nonempty ∧ ((⋂ x ∈ s, u.sets x) ∩ A).Nonempty}
  isRelLowerSet_faces := fun {_} ⟨hs, x, hx, hxA⟩ =>
    ⟨hs, fun _ hts ht =>
      ⟨ht, x, mem_iInter₂.mpr fun V hV => mem_iInter₂.mp hx V (hts hV), hxA⟩⟩

theorem isNerveOn_subnerve (u : PointCovering F) (A : Set F) :
    IsNerveOn (subnerve u A) u.sets A := fun _ => Iff.rfl

theorem isNerveOn_covering (𝒰 : Covering F) (A : Set F) :
    IsNerveOn (𝒰.subnerve .rel A) (fun V : 𝒰.Vertex => V.val) A := fun _ => Iff.rfl

theorem subnerve_anti {u u' : PointCovering F} (h : u ≤ u') (A : Set F) :
    subnerve u' A ≤ subnerve u A :=
  fun _ hs => ⟨hs.1, hs.2.mono (inter_subset_inter_left _ (iInter₂_mono fun x _ => h x))⟩

theorem subnerve_le (u : PointCovering F) (A : Set F) :
    subnerve u A ≤ u.nerve.toPreAbstractSimplicialComplex :=
  fun _ hs => ⟨hs.1, hs.2.mono inter_subset_left⟩

variable [LinearOrder F] {R : Type} [CommRing R] {M : ModuleCat.{u} R} {m : ℕ} {A : Set F}

/-- **Relative cocycles are relative coboundaries on a finer covering** if `Ȟᵐ⁺¹(F, A; M) = 0`. -/
theorem exists_relative_coboundary
    (hv : Subsingleton (cohomology PUnit.{1} F A M (m + 1))) (u : PointCovering F)
    (c : (Fin (m + 2) → F) → M) (hc : ∀ a, IsTuple u.nerve a → coboundary c a = 0)
    (hcA : ∀ a, Finset.univ.image a ∈ subnerve u A → c a = 0) :
    ∃ u', u ≤ u' ∧ ∃ b : (Fin (m + 1) → F) → M,
      (∀ a, IsTuple u'.nerve a → coboundary b a = c a) ∧
        ∀ a, Finset.univ.image a ∈ subnerve u' A → b a = 0 := by
  let C (w : PointCovering F) := (relChainComplex w.nerve (subnerve w A) R).linearYonedaObj R M
  have h : ((C u).d (m + 1) (m + 2)).hom (relOfFun u.nerve (subnerve u A) c) = 0 := by
    refine relCochain_eq_of_tupleEval
      (φ := (relChainComplex u.nerve (subnerve u A) R).d (m + 2) (m + 1) ≫ relOfFun _ _ c)
      fun a ha => ?_
    refine (tupleEval_d_eq_coboundary _ ha).trans (Eq.trans ?_ ((hc a ha).trans
      (tupleEval_zero a).symm))
    exact coboundary_congr fun j => tupleEval_relOfFun c (ha.succAbove j) (hcA _)
  let z : (C u).cycles (m + 1) :=
    (C u).moduleCatCyclesMk (relOfFun u.nerve (subnerve u A) c) (m + 2) (by simp) h
  have hz : ((C u).iCycles (m + 1)).hom z = relOfFun u.nerve (subnerve u A) c :=
    HomologicalComplex.iCycles_moduleCatCyclesMk ..
  let y := ((C u).homologyπ (m + 1)).hom z
  let s := pairMap (R := R) (isNerveOf_nerve u.covering) u.isNerveOf (isNerveOn_covering _ A)
    (isNerveOn_subnerve u A) (fun V => (u.sets_index V).symm.subset) M (m + 1)
  obtain ⟨𝒱, i, h1⟩ := exists_map_eq_zero_of_ι_eq_zero
    (cohomologyDiagram PUnit.{1} F .rel A M (m + 1)) (j := u.covering) (x := s.hom y)
    (Subsingleton.elim (α := cohomology PUnit.{1} F A M (m + 1)) _ _)
  obtain ⟨q, hq⟩ := (leOfHom i).exists_isProjection
  rw [cohomologyDiagram_map i hq] at h1
  obtain ⟨u', hu, p, hp⟩ := u.exists_refines 𝒱
  have hinc : ∀ i, u'.sets i ⊆ id ⁻¹' u.sets (id i) := hu
  have e : pairMap (R := R) u'.isNerveOf u.isNerveOf (isNerveOn_subnerve u' A)
        (isNerveOn_subnerve u A) hinc M (m + 1) =
      (s ≫ hq.cohomologyMap .rel A M (m + 1)) ≫ pairMap u'.isNerveOf
        (isNerveOf_nerve 𝒱) (isNerveOn_subnerve u' A) (isNerveOn_covering 𝒱 A) hp M (m + 1) := by
    have hr (V : 𝒱.Vertex) : V.val ⊆ id ⁻¹' u.sets (u.index (q V)) :=
      (hq V).trans (u.sets_index _).symm.subset
    refine Eq.symm ((congrArg (· ≫ _) (pairMap_comp (isNerveOf_nerve _) (isNerveOf_nerve _)
      u.isNerveOf (isNerveOn_covering _ A) (isNerveOn_covering _ A) (isNerveOn_subnerve u A)
      hq _ hr M (m + 1))).trans ?_)
    exact pairMap_comp u'.isNerveOf (isNerveOf_nerve _) u.isNerveOf (isNerveOn_subnerve u' A)
      (isNerveOn_covering _ A) (isNerveOn_subnerve u A) hp hr hinc M (m + 1)
  have h2 : (pairMap (R := R) u'.isNerveOf u.isNerveOf (isNerveOn_subnerve u' A)
        (isNerveOn_subnerve u A) hinc M (m + 1)).hom y = 0 := by
    rw [e]
    exact (congrArg (pairMap u'.isNerveOf (isNerveOf_nerve 𝒱) (isNerveOn_subnerve u' A)
      (isNerveOn_covering 𝒱 A) hp M (m + 1)).hom h1).trans (map_zero _)
  have himg : ∀ ⦃s : Finset F⦄, s ∈ subnerve u' A →
      s.image (u'.isNerveOf.simplicialMap u.isNerveOf hinc) ∈ subnerve u A :=
    fun _ hs => (isNerveOn_subnerve u' A).image_mem (isNerveOn_subnerve u A) hinc hs
  let φ := relChainComplexMap R (u'.isNerveOf.simplicialMap u.isNerveOf hinc) himg
  have h3 : ((C u').homologyπ (m + 1)).hom
      ((HomologicalComplex.cyclesMap (Smith.cochainMap φ M) (m + 1)).hom z) = 0 :=
    (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply _ _ _).symm.trans h2
  obtain ⟨b, hb⟩ := ((C u').moduleCat_homologyπ_eq_zero_iff
    (CochainComplex.prev_nat_succ m) _).1 h3
  refine ⟨u', hu, tupleEval (K := u'.nerve) (L := subnerve u' A) (R := R) (M := M) b,
    fun a ha => ?_, fun a ha => tupleEval_eq_zero_of_mem _ ha⟩
  rw [← tupleEval_relOfFun (R := R) c (ha.mono (PointCovering.nerve_anti hu)) (hcA a), ← hz]
  refine (tupleEval_d_eq_coboundary (K := u'.nerve) (R := R) (M := M) b ha).symm.trans ?_
  have h4 := congrArg ((C u').iCycles (m + 1)).hom hb
  refine (congrArg (fun ψ => tupleEval (K := u'.nerve) (L := subnerve u' A) (R := R) (M := M) ψ a)
    (((C u').moduleCat_iCycles_toCycles_apply _ _ _).symm.trans (h4.trans
    (TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply _ _ _)))).trans ?_
  exact tupleEval_map _ himg _ a ha.2

variable (A) in
/-- **Vanishing in degree `i` relative to `A`**: every `B`-valued cocycle of degree `i` on the nerve
of a covering indexed by the points that vanishes on the faces meeting `A` is, on a finer covering,
the coboundary of a cochain that vanishes on the faces meeting `A`. -/
def RelVanishes (B : Type) [AddCommGroup B] (i : ℕ) : Prop :=
  ∀ (u : PointCovering F) (c : (Fin (i + 1) → F) → B), IsCocycleOn u c →
    (∀ a, Finset.univ.image a ∈ subnerve u A → c a = 0) →
    ∃ u', u ≤ u' ∧ ∃ b : (Fin i → F) → B, IsCoboundaryOn u' b c ∧
      ∀ a, Finset.univ.image a ∈ subnerve u' A → b a = 0

/-- The condition depends only on the isomorphism class of the coefficients. -/
theorem RelVanishes.congr {B B' : Type} [AddCommGroup B] [AddCommGroup B'] {i : ℕ}
    (h : RelVanishes A B i) (e : B ≃+ B') : RelVanishes A B' i := fun u c hc hcA => by
  obtain ⟨u', hu, b, hb, hbA⟩ := h u (fun a => e.symm (c a)) (fun a ha =>
    (coboundary_comp e.symm.toAddMonoidHom c a).trans ((congrArg e.symm (hc a ha)).trans
      (map_zero e.symm))) fun a ha => (congrArg e.symm (hcA a ha)).trans (map_zero e.symm)
  refine ⟨u', hu, fun a => e (b a), fun a ha => ?_, fun a ha =>
    (congrArg e (hbA a ha)).trans (map_zero e)⟩
  exact (coboundary_comp e.toAddMonoidHom b a).trans
    ((congrArg e (hb a ha)).trans (e.apply_symm_apply _))

/-- **Vanishing cohomology of the pair** gives vanishing on the nerves, for the coefficients in an
abelian group `B`. -/
theorem relVanishes_of_subsingleton {B : Type} [AddCommGroup B]
    (h : Subsingleton (cohomology PUnit.{1} F A (ModuleCat.of ℤ (ULift.{u} B)) (m + 1))) :
    RelVanishes A B (m + 1) := fun u c hc hcA => by
  let e : B ≃+ ULift.{u} B := AddEquiv.ulift.symm
  obtain ⟨u', hu, b, hb, hbA⟩ := exists_relative_coboundary (R := ℤ) h u
    (fun a => e (c a)) (fun a ha => (coboundary_comp e.toAddMonoidHom c a).trans
      ((congrArg e (hc a ha)).trans (map_zero e))) fun a ha =>
        (congrArg e (hcA a ha)).trans (map_zero e)
  refine ⟨u', hu, fun a => e.symm (b a), fun a ha => ?_, fun a ha =>
    (congrArg e.symm (hbA a ha)).trans (map_zero e.symm)⟩
  exact (coboundary_comp e.symm.toAddMonoidHom b a).trans
    ((congrArg e.symm (hb a ha)).trans (e.symm_apply_apply _))

end TopComb.HopfExtension
