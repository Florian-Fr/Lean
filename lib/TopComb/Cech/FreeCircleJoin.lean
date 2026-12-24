module

public import TopComb.BorelCech.GysinCover
public import TopComb.Cech.AlexanderSpanierPairs
public import TopComb.Cech.ThomIsomorphism
public import TopComb.Cech.VietorisBegle

/-!
# Free circle actions and their products with the joins of circles

Let the circle act freely on a paracompact Hausdorff space `P`, let `D → B` be the `2`-disk bundle
of the action (`Cech.CircleCyl`), and let `E_N` be the join of `N + 1` circles
(`Cech.CircleJoin N`), a compact free circle space with the Čech cohomology of a point in the
degrees `< N`. The projection `E_N × P → P` induces maps of the orbit spaces and of the disk bundles

`(E_N × P)/T → B`, `D' → D`,

which are closed and whose fibres are homeomorphic to `E_N`. By the theorem of Vietoris and Begle
they induce isomorphisms in Čech cohomology in the degrees `< N`
(`Cech.bijective_joinProj_quotient`, `Cech.bijective_joinProj_cyl`). The orbit space `(E_N × P)/T`
is the union of finitely many closed sets with sections, for every `P`
(`Cech.hasFiniteSections_circleJoin_prod`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TauCeti TauCeti.MappingCylinder TopComb.JoinStages
  TopComb.BorelCech

namespace TopComb.Cech

universe u v

section Cylinder

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}

/-- **The map `[0, 1] × X → M_f` is closed** for a closed map `f`. -/
theorem isClosedMap_mkCyl (hf : IsClosedMap f) : IsClosedMap (mkCyl f) := by
  intro C hC
  have hC₁ : IsClosed (f '' {x | ((1 : unitInterval), x) ∈ C}) :=
    hf _ (hC.preimage (continuous_const.prodMk continuous_id))
  refine isClosed_of_preimages ?_
    ((congrArg IsClosed (MappingCylinder.mkBase_preimage_image C)).mpr hC₁)
  have : mkCyl f ⁻¹' (mkCyl f '' C) = C ∪ ({1} : Set unitInterval) ×ˢ
      (f ⁻¹' (f '' {x | ((1 : unitInterval), x) ∈ C})) := by
    ext ⟨t, x⟩
    constructor
    · rintro ⟨⟨s, y⟩, hy, he⟩
      rcases mkCyl_eq_mkCyl_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hfe⟩
      · exact Or.inl hy
      · exact Or.inr ⟨rfl, y, hy, hfe⟩
    · rintro (h | ⟨rfl, y, hy, hfe⟩)
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, hy, mkCyl_eq_mkCyl_iff.2 (Or.inr ⟨rfl, rfl, hfe⟩)⟩
  rw [this]
  exact hC.union (isClosed_singleton.prod (hC₁.preimage f.continuous))

/-- For a surjective map `f` the map `[0, 1] × X → M_f` is surjective. -/
theorem surjective_mkCyl (hf : Function.Surjective f) : Function.Surjective (mkCyl f) := by
  intro m
  induction m using ind with
  | cyl q => exact ⟨q, rfl⟩
  | base y =>
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨(1, x), mkCyl_one x⟩

end Cylinder

section Join

/-- **The join `E_N` of `N + 1` circles**, as a space in an arbitrary universe. -/
def CircleJoin (N : ℕ) : Type u := stage (ULift.{u} Circle) N

namespace CircleJoin

variable (N : ℕ)

instance : TopologicalSpace (CircleJoin.{u} N) :=
  inferInstanceAs (TopologicalSpace (stage (ULift.{u} Circle) N))

instance : T2Space (CircleJoin.{u} N) :=
  have := MilnorJoin.t2Space (L := ULift.{u} Circle)
  inferInstanceAs (T2Space (stage (ULift.{u} Circle) N : Set (MilnorJoin (ULift.{u} Circle))))

instance : CompactSpace (CircleJoin.{u} N) :=
  isCompact_iff_compactSpace.1 (isCompact_stage N)

instance : MulAction Circle (CircleJoin.{u} N) :=
  MulAction.compHom (stage (ULift.{u} Circle) N) 
    (MulEquiv.ulift.symm : Circle ≃* ULift.{u} Circle).toMonoidHom

theorem smul_def (g : Circle) (e : CircleJoin.{u} N) :
    g • e = (ULift.up g • (e : stage (ULift.{u} Circle) N) : stage (ULift.{u} Circle) N) :=
  rfl

instance : ContinuousSMul Circle (CircleJoin.{u} N) :=
  ⟨((continuous_uliftUp.comp continuous_fst).smul continuous_snd :
    Continuous fun p : Circle × stage (ULift.{u} Circle) N => ULift.up p.1 • p.2)⟩

instance : Nonempty (CircleJoin.{u} N) :=
  ⟨(⟨vertexPoint 0 1, vertexPoint_mem_stage (Nat.zero_le _) 1⟩ :
    stage (ULift.{u} Circle) N)⟩

/-- **The joins `E_N` have finite slice coverings.** -/
theorem hasSliceCover : HasSliceCover Circle (CircleJoin.{u} N) := by
  obtain ⟨n, C, hC, hU, h⟩ := hasSliceCover_stage (ULift.{u} Circle) N
  refine ⟨n, C, hC, hU, fun k => ⟨fun g x hx => (h k).1 (ULift.up g) x hx, ?_⟩⟩
  obtain ⟨l, hl, hle⟩ := (h k).2
  exact ⟨fun x => (l x).down, continuous_uliftDown.comp_continuousOn hl, fun g x hx =>
    congrArg ULift.down (hle (ULift.up g) x hx)⟩

end CircleJoin

/-- The cohomology of the stages of Milnor's join in the degrees `< N` is that of a point. -/
theorem isIso_pointCohomologyMap_stage (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) {n N : ℕ}
    (hn : n < N) : IsIso (pointCohomologyMap (stage G N) M n) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have h₁ := bijective_cohomologyMap_stage_snd_pair G (N := N) (M := M)
    (Z := PUnit.{u + 1}) isClosed_empty hn
  have h₂ := bijective_cohomologyMap_homeomorph M n (Homeomorph.prodPUnit (stage G N)).symm
    (A := ∅) (B := (Prod.snd : stage G N × PUnit.{u + 1} → PUnit.{u + 1}) ⁻¹' ∅) rfl
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp (h₂.comp h₁)
  exact cohomologyMap_apply_comp (Homeomorph.prodPUnit (stage G N)).symm.continuous
    continuous_snd continuous_const (fun _ => rfl) _ _ _ x

/-- **The cohomology of the join** `E_N` of circles in the degrees `< N` is that of a point. -/
theorem CircleJoin.isIso_pointCohomologyMap {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
    {n N : ℕ} (hn : n < N) : IsIso (pointCohomologyMap (CircleJoin.{u} N) M n) :=
  isIso_pointCohomologyMap_stage (ULift.{u} Circle) M hn

end Join

section Fibre

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Fibres that are images of a compact space**: if `φ : E → Y` is continuous and injective with
image `q⁻¹(b)`, `E` is compact and `Y` Hausdorff, and `E` has the cohomology of a point in degree
`n`, then so has `q⁻¹(b)`. -/
theorem isIso_pointCohomologyMap_of_range {E Y : Type u} {B : Type*} [TopologicalSpace E]
    [TopologicalSpace Y] [CompactSpace E] [T2Space Y] {φ : E → Y} (hφ : Continuous φ)
    (hi : Function.Injective φ) {q : Y → B} {b : B} (hr : range φ = q ⁻¹' {b})
    (h : IsIso (pointCohomologyMap E M n)) :
    IsIso (pointCohomologyMap ↥(q ⁻¹' {b}) M n) := by
  rw [ConcreteCategory.isIso_iff_bijective] at h ⊢
  let e : E ≃ₜ ↥(q ⁻¹' {b}) :=
    (hφ.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  have he := bijective_cohomologyMap_homeomorph M n e (A := ∅) (B := ∅) rfl
  refine (Function.Bijective.of_comp_iff' he _).1 ?_
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp h
  exact (cohomologyMap_apply_comp _ continuous_const continuous_const (fun _ => rfl) _ _ _ x).symm

end Fibre

section Projection

variable (P : Type u) [TopologicalSpace P] [MulAction Circle P] (N : ℕ)

/-- **Finitely many sections**: the orbit space is the union of finitely many closed sets with
sections. -/
def HasFiniteSections : Prop :=
  ∃ n : ℕ, ∃ F : Fin n → Set (orbitRel.Quotient Circle P), (∀ k, IsClosed (F k)) ∧
    (⋃ k, F k) = univ ∧ ∀ k, HasCircleSection (F k)

/-- **The products `E_N × P` have finitely many sections**, for every circle space `P`. -/
theorem hasFiniteSections_circleJoin_prod [ContinuousSMul Circle P] :
    HasFiniteSections (CircleJoin.{u} N × P) :=
  ((CircleJoin.hasSliceCover N).comap continuous_fst fun _ _ => rfl).exists_sections

/-- The circle acts freely on `E_N × P`. -/
theorem circleJoin_prod_free (g : Circle) (x : CircleJoin.{u} N × P) (hx : g • x = x) : g = 1 :=
  ((CircleJoin.hasSliceCover N).comap (f := (Prod.fst : _ × P → _)) continuous_fst
    fun _ _ => rfl).free g x hx

variable {P}

/-- **The map of orbit spaces** `(E_N × P)/T → P/T`. -/
abbrev joinQuotient :
    C(orbitRel.Quotient Circle (CircleJoin.{u} N × P), orbitRel.Quotient Circle P) :=
  circleQuotientMap (P' := CircleJoin.{u} N × P) continuous_snd fun _ _ => rfl

/-- **The map of disk bundles** `D' → D` of the projection `E_N × P → P`. -/
abbrev joinCyl : C(CircleCyl (CircleJoin.{u} N × P), CircleCyl P) :=
  cylMap (P' := CircleJoin.{u} N × P) continuous_snd fun _ _ => rfl

theorem joinCyl_mkCyl (t : unitInterval) (e : CircleJoin.{u} N) (x : P) :
    joinCyl N (mkCyl (circleProj _) (t, (e, x))) = mkCyl (circleProj P) (t, x) :=
  cylMap_mkCyl _ _ _

/-- The points of `D'` over the face `P` of `D` are those of the face `E_N × P`. -/
theorem joinCyl_preimage_circleFace :
    joinCyl N ⁻¹' circleFace P = circleFace (CircleJoin.{u} N × P) := by
  ext z
  obtain ⟨⟨t, q⟩, rfl⟩ := surjective_mkCyl (f := circleProj _) Quotient.mk_surjective z
  change joinCyl N (mkCyl (circleProj _) (t, (q.1, q.2))) ∈ range (incl (circleProj P)) ↔
    mkCyl _ _ ∈ range (incl _)
  rw [joinCyl_mkCyl, mkCyl_mem_range_incl_iff, mkCyl_mem_range_incl_iff]

/-- The points of `D'` over `P ∪ D|K`. -/
theorem joinCyl_preimage_thomSet (K : Set (orbitRel.Quotient Circle P)) :
    joinCyl N ⁻¹' (circleFace P ∪ cylOver P K) =
      circleFace (CircleJoin.{u} N × P) ∪ cylOver _ (joinQuotient N ⁻¹' K) := by
  rw [preimage_union, joinCyl_preimage_circleFace]
  congr 1
  ext m
  exact iff_of_eq (congrArg (· ∈ K) (circleCylProj_cylMap _ _ m))

variable [ContinuousSMul Circle P]

theorem isClosedMap_circleProj : IsClosedMap (circleProj P) :=
  isClosedMap_orbitRel_mk

theorem isClosedMap_joinQuotient : IsClosedMap (joinQuotient (P := P) N) :=
  IsClosedMap.of_comp_surjective (f := circleProj (CircleJoin.{u} N × P))
    Quotient.mk_surjective (circleProj _).continuous
    (isClosedMap_circleProj.comp isClosedMap_snd_of_compactSpace)

theorem isClosedMap_joinCyl : IsClosedMap (joinCyl (P := P) N) := by
  refine IsClosedMap.of_comp_surjective (f := mkCyl (circleProj (CircleJoin.{u} N × P)))
    (surjective_mkCyl Quotient.mk_surjective) (mkCyl _).continuous ?_
  have h : IsClosedMap (Prod.map id Prod.snd :
      unitInterval × (CircleJoin.{u} N × P) → unitInterval × P) :=
    (isProperMap_id.prodMap isProperMap_snd_of_compactSpace).isClosedMap
  exact (congrArg IsClosedMap (funext fun q => (cylMap_mkCyl _ _ q).symm)).mp
    ((isClosedMap_mkCyl isClosedMap_circleProj).comp h)

variable [T2Space P] [ParacompactSpace P] (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) {N} {n : ℕ} (hn : n < N)

omit [ParacompactSpace P] in
include hfree hn in
/-- **The fibres of `(E_N × P)/T → P/T`** are homeomorphic to `E_N`. -/
theorem isIso_pointCohomologyMap_joinQuotient (b : orbitRel.Quotient Circle P) :
    IsIso (pointCohomologyMap ↥(joinQuotient N ⁻¹' {b}) M n) := by
  have : T2Space (orbitRel.Quotient Circle (CircleJoin.{u} N × P)) := t2Space_orbitRel_quotient
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective b
  refine isIso_pointCohomologyMap_of_range M n (φ := fun e : CircleJoin.{u} N =>
    circleProj (CircleJoin.{u} N × P) (e, x)) ((circleProj _).continuous.comp (by fun_prop)) ?_ ?_
    (CircleJoin.isIso_pointCohomologyMap M hn)
  · intro e e' h
    obtain ⟨g, hg⟩ := exists_smul_eq_of_circleProj_eq h
    obtain rfl := hfree g x (congrArg Prod.snd hg)
    exact (congrArg Prod.fst hg).symm.trans (one_smul Circle e')
  · refine Subset.antisymm (range_subset_iff.2 fun e => rfl) fun z hz => ?_
    obtain ⟨⟨e, y⟩, rfl⟩ := Quotient.mk_surjective z
    obtain ⟨g, rfl⟩ := exists_smul_eq_of_circleProj_eq (hz : circleProj P y = circleProj P x)
    refine ⟨g⁻¹ • e, (circleProj_smul g _).symm.trans (congrArg (circleProj _) ?_)⟩
    exact Prod.ext (smul_inv_smul g e) rfl

omit [ParacompactSpace P] in
include hfree hn in
/-- **The fibres of `D' → D`** are homeomorphic to `E_N`. -/
theorem isIso_pointCohomologyMap_joinCyl (m : CircleCyl P) :
    IsIso (pointCohomologyMap ↥(joinCyl N ⁻¹' {m}) M n) := by
  have : T2Space (orbitRel.Quotient Circle (CircleJoin.{u} N × P)) := t2Space_orbitRel_quotient
  obtain ⟨⟨t, x⟩, rfl⟩ := surjective_mkCyl (f := circleProj P) Quotient.mk_surjective m
  refine isIso_pointCohomologyMap_of_range M n (φ := fun e : CircleJoin.{u} N =>
    mkCyl (circleProj (CircleJoin.{u} N × P)) (t, (e, x)))
    ((mkCyl _).continuous.comp (by fun_prop)) ?_ ?_ (CircleJoin.isIso_pointCohomologyMap M hn)
  · intro e e' h
    rcases mkCyl_eq_mkCyl_iff.1 h with ⟨-, h⟩ | ⟨-, -, h⟩
    · exact congrArg Prod.fst h
    · obtain ⟨g, hg⟩ := exists_smul_eq_of_circleProj_eq h
      obtain rfl := hfree g x (congrArg Prod.snd hg)
      exact (congrArg Prod.fst hg).symm.trans (one_smul Circle e')
  · refine Subset.antisymm (range_subset_iff.2 fun e => joinCyl_mkCyl N t e x) fun z hz => ?_
    obtain ⟨⟨s, e, y⟩, rfl⟩ := surjective_mkCyl (f := circleProj _) Quotient.mk_surjective z
    rcases mkCyl_eq_mkCyl_iff.1 ((joinCyl_mkCyl N s e y).symm.trans hz) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩
    · exact ⟨e, rfl⟩
    · obtain ⟨g, rfl⟩ := exists_smul_eq_of_circleProj_eq h
      refine ⟨g⁻¹ • e, mkCyl_eq_mkCyl_iff.2 (Or.inr ⟨rfl, rfl, ?_⟩)⟩
      refine (circleProj_smul g _).symm.trans (congrArg (circleProj _) ?_)
      exact Prod.ext (smul_inv_smul g e) rfl

include hfree hn in
/-- **The map `(E_N × P)/T → P/T` in cohomology**: for a free action, closed `K ⊆ P/T` and `n < N`
the map `Ȟⁿ(P/T, K; M) → Ȟⁿ((E_N × P)/T, K'; M)` is bijective, `K'` the inverse image of `K`. -/
theorem bijective_joinProj_quotient {K : Set (orbitRel.Quotient Circle P)} (hK : IsClosed K) :
    Function.Bijective (cohomologyMap .rel M n (joinQuotient N).continuous (punit_equivariant _)
      (subset_rfl : joinQuotient N ⁻¹' K ⊆ _)).hom := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := P)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := P)
  have := t2Space_orbitRel_quotient (G := Circle) (X := CircleJoin.{u} N × P)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := CircleJoin.{u} N × P)
  exact (vietorisBegle_of_acyclic _ (isClosedMap_joinQuotient N) hK fun b k hk =>
    isIso_pointCohomologyMap_joinQuotient hfree M hk b).1 n hn

include hfree hn in
/-- **The map `D' → D` in cohomology**: for a free action, closed `S ⊆ D` and `n < N` the map
`Ȟⁿ(D, S; M) → Ȟⁿ(D', S'; M)` is bijective, `S'` the inverse image of `S`. -/
theorem bijective_joinProj_cyl {S : Set (CircleCyl P)} (hS : IsClosed S)
    {S' : Set (CircleCyl (CircleJoin.{u} N × P))} (h : joinCyl N ⁻¹' S = S') :
    Function.Bijective (cohomologyMap .rel M n (joinCyl N).continuous (punit_equivariant _)
      h.ge).hom := by
  subst h
  have := t2Space_orbitRel_quotient (G := Circle) (X := P)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := P)
  have := t2Space_orbitRel_quotient (G := Circle) (X := CircleJoin.{u} N × P)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := CircleJoin.{u} N × P)
  exact (vietorisBegle_of_acyclic _ (isClosedMap_joinCyl N) hS fun b k hk =>
    isIso_pointCohomologyMap_joinCyl hfree M hk b).1 n hn

end Projection

end TopComb.Cech
