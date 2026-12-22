module

public import TopComb.Cohomology.CircleRelativeSplitting
import all TopComb.Cohomology.CircleRelativeThom

/-!
# A split Thom comparison for pairs

A projection to a space X that is a cohomology equivalence on the
punctured bundle splits the Thom exact sequence into short exact
sequences. We keep track of this splitting under restriction to a
second space. This gives the equality case needed for III(4.19).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Bundle Module

namespace TopComb.CircleRelative

open PairLocalization

variable {k : Type} [Field k]
local notation "𝕜" => (ModuleCat.of k k)

section Absolute

variable {U V T : TopPair.{0}} {X : TopCat.{0}}

private theorem pull_comp {Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) (x : H 𝕜 Z i) :
    pull 𝕜 (f ≫ g) i x = pull 𝕜 f i (pull 𝕜 g i x) :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp f g i) x

private theorem split_bijective (p : U.fst ⟶ X)
    (hp : ∀ i, Function.Bijective (pull 𝕜 (U.map ≫ p) i)) (n : ℕ) :
    Function.Bijective ((forget 𝕜 U n).coprod (pull 𝕜 p n)) := by
  have hj {x : R 𝕜 U n} (h : forget 𝕜 U n x = 0) : x = 0 := by
    cases n with
    | zero => exact forget_zero_inj h
    | succ i =>
      obtain ⟨v,rfl⟩ := lift_delta h
      obtain ⟨y,rfl⟩ := (hp i).2 v
      rw [pull_comp, delta_restrict]
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · rintro ⟨x,y⟩ e
    change forget 𝕜 U n x + pull 𝕜 p n y = 0 at e
    have hy : y = 0 := by
      apply (hp n).1
      have a := congrArg (pull 𝕜 U.map n) e
      rw [map_add, restrict_forget, zero_add, map_zero] at a
      rw [map_zero, pull_comp, a]
    rw [hy, map_zero, add_zero] at e
    exact Prod.ext (hj e) hy
  · intro z
    obtain ⟨y,hy⟩ := (hp n).2 (pull 𝕜 U.map n z)
    have e : pull 𝕜 U.map n (z - pull 𝕜 p n y) = 0 := by
      rw [map_sub, ← pull_comp, hy, sub_self]
    obtain ⟨x,hx⟩ := lift_forget e
    exact ⟨(x,y), by change forget 𝕜 U n x + pull 𝕜 p n y = z; rw [hx, sub_add_cancel]⟩

/-- A splitting of the two exact sequences compatible with restriction. -/
theorem split_ambient (a : V ⟶ U) (p : U.fst ⟶ T.fst) (q : V.fst ⟶ T.snd)
    (h : TopPair.Hom.fst a ≫ p = q ≫ T.map)
    (hp : ∀ i, Function.Bijective (pull 𝕜 (U.map ≫ p) i))
    (hq : ∀ i, Function.Bijective (pull 𝕜 (V.map ≫ q) i)) (i : ℕ) :
    Equivalent ((rel 𝕜 a i).prodMap (pull 𝕜 T.map i)) (pull 𝕜 (TopPair.Hom.fst a) i) := by
  refine ⟨LinearEquiv.ofBijective _ (split_bijective p hp i),
    LinearEquiv.ofBijective _ (split_bijective q hq i), ?_⟩
  rintro ⟨x,y⟩
  change pull 𝕜 (TopPair.Hom.fst a) i (forget 𝕜 U i x + pull 𝕜 p i y) =
    forget 𝕜 V i (rel 𝕜 a i x) + pull 𝕜 q i (pull 𝕜 T.map i y)
  rw [map_add, pull_forget, ← pull_comp, h, pull_comp]

end Absolute

section Plane

variable {S T : TopPair.{0}} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {E : S.fst → Type} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E]

omit [FiniteDimensional ℝ F] in
private theorem equiv_base (i : ℕ) : Equivalent
    (pull 𝕜 (TopPair.Hom.fst (pullbackThomPairMap F E S.map.hom)) i)
    (pull 𝕜 S.map i) := by
  let f := S.map.hom
  let e := zeroSectionEquiv F E
  let e' := zeroSectionEquiv F ((⇑f) *ᵖ E)
  let a := pullbackThomPairMap F E f
  refine ⟨(e.singularCohomologyIso 𝕜 k 𝕜 i).toLinearEquiv,
    (e'.singularCohomologyIso 𝕜 k 𝕜 i).toLinearEquiv, fun x => ?_⟩
  have he : S.map ≫ TopCat.ofHom e.toFun = TopCat.ofHom e'.toFun ≫ TopPair.Hom.fst a :=
    TopCat.ext fun y => (pullbackThomPairMap_fst_apply F E f
      (zeroSection F ((⇑f) *ᵖ E) y)).symm
  change pull 𝕜 S.map i ((e.singularCohomologyIso 𝕜 k 𝕜 i).hom x) =
    (e'.singularCohomologyIso 𝕜 k 𝕜 i).hom (pull 𝕜 (TopPair.Hom.fst a) i x)
  rw [ContinuousMap.HomotopyEquiv.singularCohomologyIso_hom,
    ContinuousMap.HomotopyEquiv.singularCohomologyIso_hom]
  exact (pull_comp S.map (TopCat.ofHom e.toFun) i x).symm.trans
    ((congrArg (fun m => pull 𝕜 m i x) he).trans (pull_comp _ _ _ _))

private theorem equiv_thom (hF : finrank ℝ F = 2)
    {u : R 𝕜 (thomPair F E) (finrank ℝ F)} (hu : IsThomClass F E u) (i : ℕ) :
    Equivalent (pull 𝕜 S.map i) (rel 𝕜 (pullbackThomPairMap F E S.map.hom) (i+2)) := by
  have hd : i + finrank ℝ F = i + 2 := congrArg (i + ·) hF
  have hv := hu.pullback S.map.hom
  exact ⟨LinearEquiv.ofBijective _
      (TopComb.IsThomClass.bijective_thomMap_of_field 𝕜 hF.ge hu hd),
    LinearEquiv.ofBijective _
      (TopComb.IsThomClass.bijective_thomMap_of_field 𝕜 hF.ge hv hd),
    fun x => (thomMap_pullback F E (M := 𝕜) S.map.hom hd u x).symm⟩

/-- A projection of a base pair to a pair T, inducing cohomology
isomorphisms on both punctured bundles, realizes the parity bound. -/
theorem finrank_plane_split (hF : finrank ℝ F = 2)
    {u : R 𝕜 (thomPair F E) (finrank ℝ F)} (hu : IsThomClass F E u)
    (p : S.fst ⟶ T.fst) (q : S.snd ⟶ T.snd) (h : S.map ≫ p = q ≫ T.map)
    (hp : ∀ i, Function.Bijective
      (pull 𝕜 ((thomPair F E).map ≫ thomPairProj F E ≫ p) i))
    (hq : ∀ i, Function.Bijective
      (pull 𝕜 ((thomPair F ((⇑S.map.hom) *ᵖ E)).map ≫
        thomPairProj F ((⇑S.map.hom) *ᵖ E) ≫ q) i))
    (hT : ∀ i, FiniteDimensional k (Coh k T i)) (n : ℕ) :
    FiniteDimensional k (Coh k S n) ∧
      finrank k (Coh k S n) = parity (fun i => finrank k (Coh k T i)) n := by
  let f := S.map.hom
  let a := pullbackThomPairMap F E f
  let j := thomPairProj F E ≫ p
  let l := thomPairProj F ((⇑f) *ᵖ E) ≫ q
  have ha : TopPair.Hom.fst a ≫ j = l ≫ T.map := by
    have hx : TopPair.Hom.fst a ≫ thomPairProj F E =
        thomPairProj F ((⇑f) *ᵖ E) ≫ S.map :=
      pullbackThomPairMap_fst_comp_thomPairProj F E f
    refine TopCat.ext fun x => ?_
    exact (congrArg p (ConcreteCategory.congr_hom hx x)).trans (ConcreteCategory.congr_hom h _)
  have combine (i : ℕ) : Equivalent
      ((rel 𝕜 a i).prodMap (pull 𝕜 T.map i)) (pull 𝕜 S.map i) :=
    (split_ambient a j l ha hp hq i).trans (equiv_base i)
  refine finrank_of_split ?_ (fun i =>
    ((equiv_thom hF hu i).prod _).trans (combine (i+2))) hT n
  intro i hi
  have : Subsingleton (R 𝕜 (thomPair F E) i) := low hF i hi
  have : Subsingleton (R 𝕜 (thomPair F ((⇑f) *ᵖ E)) i) := low hF i hi
  exact (Equivalent.delete (N := R 𝕜 (thomPair F ((⇑f) *ᵖ E)) i) _ _).trans (combine i)

end Plane


/-- The split comparison stated over an explicit embedding of bases. -/
theorem finrank_embedding_split {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) (hf : Topology.IsEmbedding f) {T : TopPair.{0}}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type} [t : TopologicalSpace (TotalSpace F E)]
    [a : ∀ b, AddCommMonoid (E b)] [m : ∀ b, Module ℝ (E b)] [t' : ∀ b, TopologicalSpace (E b)]
    [fb : FiberBundle F E] [vb : VectorBundle ℝ F E]
    (hF : finrank ℝ F = 2)
    {u : R 𝕜 (thomPair F E) (finrank ℝ F)} (hu : IsThomClass F E u)
    (p : TopCat.of B ⟶ T.fst) (q : TopCat.of A ⟶ T.snd) (h : TopCat.ofHom f ≫ p = q ≫ T.map)
    (hp : ∀ i, Function.Bijective
      (pull 𝕜 ((thomPair F E).map ≫ thomPairProj F E ≫ p) i))
    (hq : ∀ i, Function.Bijective
      (pull 𝕜 ((thomPair F ((⇑f) *ᵖ E)).map ≫ thomPairProj F ((⇑f) *ᵖ E) ≫ q) i))
    (hT : ∀ i, FiniteDimensional k (Coh k T i)) (n : ℕ) :
    finrank k (Coh k (TopPair.of (TopCat.ofHom f) hf) n) =
      parity (fun i => finrank k (Coh k T i)) n :=
  (@finrank_plane_split k _ (TopPair.of (TopCat.ofHom f) hf) T F _ _ _ E t a m t' fb vb
    hF u hu p q h hp hq hT n).2

end TopComb.CircleRelative
