module

public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase
public import TauCeti.AlgebraicTopology.Singular.SerreClass

import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.AlgebraicTopology.Singular.Contractible

@[expose] public section

/-!
# The low-degree homology edge of a Serre fibration

The skeletal comparison on relative homology gives a surjection one degree
beyond the isomorphism range for a fibration with homologically connected fibers.
-/

noncomputable section

universe u

open AlgebraicTopology CategoryTheory Limits Metric Set TauCeti Topology Topology.RelCWComplex

namespace TopComb.Volovikov

private abbrev homologyFunctor (R : Type u) [Ring R] (j : ℕ) :=
  (singularHomologyFunctor (ModuleCat.{u} R) j).obj (ModuleCat.of R R)

private theorem epi_homologyMap_fst {R : Type u} [Ring R] {P P' : TopPair.{u}}
    (f : P ⟶ P') (m : ℕ)
    (h₁ : Epi (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) (ModuleCat.of R R) m))
    (h₂ : Epi (TopPair.singularHomologyMap f (ModuleCat.of R R) m))
    (h₃ : ∀ i, i + 1 = m → Mono (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f))
      (ModuleCat.of R R) i)) :
    Epi (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) (ModuleCat.of R R) m) := by
  have he := HomologicalComplex.HomologySequence.epi_homologyMap_τ₂
    (SSetPair.chainComplexShortComplexMap (TopPair.toSSetPair.map f) (ModuleCat.of R R))
    ((TopPair.toSSetPair.obj P).shortExact_chainComplexShortComplex (ModuleCat.of R R))
    ((TopPair.toSSetPair.obj P').shortExact_chainComplexShortComplex (ModuleCat.of R R)) m
  simp only [SSetPair.chainComplexShortComplexMap_τ₁, SSetPair.chainComplexShortComplexMap_τ₂,
    SSetPair.chainComplexShortComplexMap_τ₃, ComplexShape.down_Rel] at he
  exact he h₁ h₂ h₃

private theorem epi_homologyMap_fst_of_isEmpty {R : Type u} [Ring R] {P P' : TopPair.{u}}
    [IsEmpty P'.snd] (f : P ⟶ P') (m : ℕ)
    (hrel : Epi (TopPair.singularHomologyMap f (ModuleCat.of R R) m)) :
    Epi (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) (ModuleCat.of R R) m) := by
  have : IsEmpty P.snd := ⟨fun a => isEmptyElim (TopPair.Hom.snd f a)⟩
  have hπ : IsIso (P.singularHomologyπ (ModuleCat.of R R) m) := inferInstance
  have hπ' : IsIso (P'.singularHomologyπ (ModuleCat.of R R) m) := inferInstance
  have hcomp : Epi (P.singularHomologyπ (ModuleCat.of R R) m ≫
      TopPair.singularHomologyMap f (ModuleCat.of R R) m) := epi_comp' (IsIso.epi_of_iso _) hrel
  rw [← TopPair.singularHomologyπ_naturality f (ModuleCat.of R R) m] at hcomp
  exact (@epi_comp_iff_of_isIso _ _ _ _ _ _ _ hπ').mp hcomp

private theorem epi_sigmaMap {R : Type u} [Ring R] {ι : Type u} {A B : ι → ModuleCat.{u} R}
    (f : ∀ i, A i ⟶ B i) (hf : ∀ i, Epi (f i)) : Epi (Limits.Sigma.map f) := by
  constructor
  intro Z a b h
  apply Limits.Sigma.hom_ext
  intro i
  let : Epi (f i) := hf i
  apply (cancel_epi (f i)).mp
  simpa only [Limits.Sigma.ι_map_assoc, Category.assoc] using
    congrArg (fun v => Limits.Sigma.ι A i ≫ v) h

section Skeleta

variable {E E' B : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'}
  [T2Space B] {C : Set B} [CWComplex C]
  (hp : TauCeti.TopCat.serreFibrations p) (hp' : TauCeti.TopCat.serreFibrations p')
  (R : Type u) [Ring R] (hf : f ≫ p' = p) {n : ℕ}
  (hfepi : ∀ (b : B) (q : ℕ), Epi (((singularHomologyFunctor (ModuleCat.{u} R) q).obj
    (ModuleCat.of R R)).map (TopCat.Hom.preimageMap f (p := p) (p' := p') hf {b})))
  (hfiso : ∀ (b : B) (q : ℕ), q ≤ n → IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj
    (ModuleCat.of R R)).map (TopCat.Hom.preimageMap f (p := p) (p' := p') hf {b})))

include hp hp' hfepi hfiso in
private theorem skeletalPair_homologyMap (i m : ℕ) :
    let v := TopPair.singularHomologyMap
      (TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C i))
        (ModuleCat.of R R) m
    Epi v ∧ (m ≤ n + i → IsIso v) := by
  rcases Nat.lt_or_ge m i with hmi | hmi
  · have hz {X : TopCat.{u}} {r : X ⟶ B} (hr : TauCeti.TopCat.serreFibrations r) :
        IsZero ((TauCeti.TopCat.preimageSkeletonPair r C i).singularHomology (ModuleCat.of R R) m) := by
      rw [IsZero.iff_id_eq_zero]
      exact (TauCeti.TopCat.isColimitCofanSingularHomologyPreimageSkeletonPair C hr R i m).hom_ext
        fun ⟨j⟩ =>
        (TauCeti.TopCat.isZero_singularHomology_preimage_sphere (ModuleCat.of R R)
          (TauCeti.TopCat.mem_serreFibrations_pullbackFst hr (TauCeti.TopCat.cellULiftMap C i j))
          (by simpa using hmi)).eq_of_src _ _
    have hi : IsIso (TopPair.singularHomologyMap
        (TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C i))
          (ModuleCat.of R R) m) :=
      (hz hp).isIso (hz hp') _
    exact ⟨inferInstance, fun _ => hi⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hmi
  have hnaturality := TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma_hom_naturality
    (C := C) hp R hp' hf i q (fun j => f.preimageMap hf {map i j 0})
    (fun j x => f.coe_preimageMap_apply hf {map i j 0} x)
  rw [← Iso.eq_comp_inv, Category.assoc] at hnaturality
  dsimp only
  rw [hnaturality]
  let g (j : cell C i) := (homologyFunctor R q).map (f.preimageMap hf {map i j 0})
  have he : Epi (Limits.Sigma.map g) := epi_sigmaMap g fun j => hfepi (map i j 0) q
  change Epi (_ ≫ Limits.Sigma.map g ≫ _) ∧ (q + i ≤ n + i → IsIso (_ ≫ Limits.Sigma.map g ≫ _))
  refine ⟨inferInstance, fun hm => ?_⟩
  let e (j : cell C i) :=
    have : IsIso (g j) := hfiso (map i j 0) q (by omega)
    asIso (g j)
  have : IsIso (Limits.Sigma.map g) := by
    change IsIso (Limits.Sigma.mapIso e).hom
    infer_instance
  infer_instance

set_option maxHeartbeats 350000 in
include hp hp' hfepi hfiso in
private theorem skeletal_homologyMap (i : ℕ) :
    (∀ m, m ≤ n + 1 → Epi (SSet.homologyMap (TopCat.toSSet.map
      (f.preimageMap hf (skeletonLT C ((i + 1 : ℕ) : ℕ∞) : Set B))) (ModuleCat.of R R) m)) ∧
    (∀ m, m ≤ n → IsIso (SSet.homologyMap (TopCat.toSSet.map
      (f.preimageMap hf (skeletonLT C ((i + 1 : ℕ) : ℕ∞) : Set B))) (ModuleCat.of R R) m)) := by
  induction i with
  | zero =>
    let v := TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C 0)
    have hempty {X : TopCat.{u}} (r : X ⟶ B) :
        IsEmpty (r ⁻¹' (skeletonLT C ((0 : ℕ) : ℕ∞) : Set B)) := by
      have hD : (skeletonLT C ((0 : ℕ) : ℕ∞) : Set B) = ∅ := CWComplex.skeletonLT_zero_eq_empty
      rw [hD, preimage_empty]
      infer_instance
    have : IsEmpty (TopPair.ofInclusion (X := E) (preimage_mono (f := p)
        (skeletonLT_subset_skeletonLT_succ C 0))).snd := hempty p
    have : IsEmpty (TopPair.ofInclusion (X := E') (preimage_mono (f := p')
        (skeletonLT_subset_skeletonLT_succ C 0))).snd := hempty p'
    constructor
    · intro m _
      have he := epi_homologyMap_fst_of_isEmpty v m
        (skeletalPair_homologyMap (C := C) hp hp' R hf hfepi hfiso 0 m).1
      dsimp only [v] at he
      rwa [TopCat.Hom.preimagePairMap_fst] at he
    · intro m hm
      have hi := TopPair.isIso_homologyMap_fst_of_isEmpty (ModuleCat.{u} R) (ModuleCat.of R R) v m
        ((skeletalPair_homologyMap (C := C) hp hp' R hf hfepi hfiso 0 m).2 (by omega))
      dsimp only [v] at hi
      rwa [TopCat.Hom.preimagePairMap_fst] at hi
  | succ i ih =>
    let v := TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C (i + 1))
    have hrel (m : ℕ) := skeletalPair_homologyMap (C := C) hp hp' R hf hfepi hfiso (i + 1) m
    have hsnd (m : ℕ) (hm : m ≤ n) : IsIso (SSet.homologyMap
        (TopCat.toSSet.map (TopPair.Hom.snd v)) (ModuleCat.of R R) m) := by
      dsimp only [v]
      rw [TopCat.Hom.preimagePairMap_snd]
      exact ih.2 m hm
    have hsndEpi (m : ℕ) (hm : m ≤ n + 1) : Epi (SSet.homologyMap
        (TopCat.toSSet.map (TopPair.Hom.snd v)) (ModuleCat.of R R) m) := by
      dsimp only [v]
      rw [TopCat.Hom.preimagePairMap_snd]
      exact ih.1 m hm
    constructor
    · intro m hm
      have he := epi_homologyMap_fst v m (hsndEpi m hm) (hrel m).1 (fun j hj =>
        have := hsnd j (by omega)
        inferInstance)
      dsimp only [v] at he
      rwa [TopCat.Hom.preimagePairMap_fst] at he
    · intro m hm
      have hi := TopPair.isIso_homologyMap_fst_of_isIso (ModuleCat.of R R) v m
        (hrel (m + 1)).1 (hsnd m hm) ((hrel m).2 (by omega)) fun j hj =>
          have := hsnd j (by omega)
          inferInstance
      dsimp only [v] at hi
      rwa [TopCat.Hom.preimagePairMap_fst] at hi

end Skeleta

private theorem epi_homologyMap_of_cw_fiber_maps {E E' B : TopCat.{u}} [T2Space B]
    [CWComplex (univ : Set B)] {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'}
    (hp : TauCeti.TopCat.serreFibrations p) (hp' : TauCeti.TopCat.serreFibrations p')
    (R : Type u) [Ring R] (hf : f ≫ p' = p) {n m : ℕ}
    (hfepi : ∀ b q, Epi ((homologyFunctor R q).map (f.preimageMap hf {b})))
    (hfiso : ∀ b q, q ≤ n → IsIso ((homologyFunctor R q).map (f.preimageMap hf {b})))
    (hm : m ≤ n + 1) : Epi ((homologyFunctor R m).map f) := by
  let hST : (skeletonLT (univ : Set B) ((m : ℕ∞) + 1) : Set B) ⊆
      (skeletonLT (univ : Set B) ⊤ : Set B) := skeletonLT_mono le_top
  let v := TopCat.Hom.preimagePairMap f hf hST
  have hz := TauCeti.TopCat.isZero_singularHomology_preimage_skeletonLT (C := (univ : Set B))
    hp' R (i := m) (k := ⊤) le_top (le_refl m)
  have hrel := hz.epi (TopPair.singularHomologyMap v (ModuleCat.of R R) m)
  have hsk := skeletal_homologyMap (C := (univ : Set B)) hp hp' R hf hfepi hfiso m
  rw [Nat.cast_succ m] at hsk
  have he : Epi (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd v)) (ModuleCat.of R R) m) := by
    dsimp only [v]
    rw [TopCat.Hom.preimagePairMap_snd]
    exact hsk.1 m hm
  have hmono (j : ℕ) (hj : j + 1 = m) : Mono (SSet.homologyMap
      (TopCat.toSSet.map (TopPair.Hom.snd v)) (ModuleCat.of R R) j) := by
    dsimp only [v]
    rw [TopCat.Hom.preimagePairMap_snd]
    exact @IsIso.mono_of_iso _ _ _ _ _ (hsk.2 j (by omega))
  have hpre : Epi ((homologyFunctor R m).map (f.preimageMap hf univ)) := by
    have h := epi_homologyMap_fst v m he hrel hmono
    dsimp only [v] at h
    rw [TopCat.Hom.preimagePairMap_fst] at h
    exact (congrArg (fun S : Set B => Epi ((homologyFunctor R m).map (f.preimageMap hf S)))
      (skeletonLT_top (C := (univ : Set B)))) ▸ h
  let H := homologyFunctor R m
  let ι (X : TopCat.{u}) (q : X ⟶ B) : TopCat.of (q ⁻¹' univ) ≅ X :=
    TopCat.isoOfHomeo (Homeomorph.Set.univ X)
  have hcomm : (ι E p).hom ≫ f = f.preimageMap hf univ ≫ (ι E' p').hom := by
    ext x
    exact (f.coe_preimageMap_apply hf univ x).symm
  have : Epi (H.map (f.preimageMap hf univ) ≫ H.map (ι E' p').hom) := inferInstance
  exact epi_of_epi_fac (f := H.map (ι E p).hom) (by rw [← H.map_comp, hcomm, H.map_comp])

private theorem epi_singularHomologyMap_of_isZero_fiber_cw {E B : TopCat.{u}} [T2Space B]
    [CWComplex (univ : Set B)] {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p)
    (R : Type u) [Ring R] {n m : ℕ} (hconn : ∀ b, PathConnectedSpace (p.fiber b))
    (hfib : ∀ b q, q ≠ 0 → q ≤ n → IsZero ((homologyFunctor R q).obj (p.fiber b)))
    (hm : m ≤ n + 1) : Epi ((homologyFunctor R m).map p) := by
  let f (b : B) := p.preimageMap (Category.comp_id p) {b}
  have hc (b : B) : ContractibleSpace ((𝟙 B : B ⟶ B).fiber b) := by
    let : Unique ((𝟙 B : B ⟶ B).fiber b) := ⟨⟨⟨b, rfl⟩⟩, fun x => Subtype.ext x.2⟩
    infer_instance
  have h₀ (b : B) : IsIso ((homologyFunctor R 0).map (f b)) := by
    have := hconn b
    have := hc b
    exact IsIso.of_isIso_fac_right (singularHomologyMap_singularHomology₀ε (ModuleCat.of R R) (f b))
  have hz (b : B) (q : ℕ) (hq : q ≠ 0) :
      IsZero ((homologyFunctor R q).obj ((𝟙 B : B ⟶ B).fiber b)) := by
    have := hc b
    exact isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of R R) _ hq
  refine epi_homologyMap_of_cw_fiber_maps (f := p) hp (MorphismProperty.id_mem _ B) R
    (Category.comp_id p) (fun b q => ?_) (fun b q hq => ?_) hm
  · rcases eq_or_ne q 0 with rfl | hq
    · have := h₀ b
      exact inferInstanceAs (Epi ((homologyFunctor R 0).map (f b)))
    · exact (hz b q hq).epi _
  · rcases eq_or_ne q 0 with rfl | hq'
    · exact h₀ b
    · exact (hfib b q hq' hq).isIso (hz b q hq') _

/-- A Serre fibration with path-connected fibers and vanishing fiber homology
in positive degrees through `n` induces a homology epimorphism through degree `n + 1`. -/
theorem epi_singularHomologyMap_of_isZero_fiber {E B : TopCat.{u}} {p : E ⟶ B}
    (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [Ring R] {n m : ℕ}
    (hconn : ∀ b, PathConnectedSpace (p.fiber b))
    (hfib : ∀ b q, q ≠ 0 → q ≤ n → IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).obj (p.fiber b))) (hm : m ≤ n + 1) :
    Epi (((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).map p) := by
  let g := sigmaCWApproximationMap B
  have hg := isWeakHomotopyEquivalence_sigmaCWApproximationMap B
  let H := homologyFunctor R m
  let p₀ := TopCat.pullbackFst g p
  let s := TopCat.pullbackSnd g p
  have hconn₀ (b : sigmaCWApproximation B) : PathConnectedSpace (p₀.fiber b) := by
    have := hconn (g b)
    exact (TopCat.homeoOfIso (p.fiberPullbackFstIso g b)).symm.pathConnectedSpace
  have hfib₀ (b : sigmaCWApproximation B) (q : ℕ) (hq : q ≠ 0) (hqn : q ≤ n) :
      IsZero ((homologyFunctor R q).obj (p₀.fiber b)) :=
    (hfib (g b) q hq hqn).of_iso ((homologyFunctor R q).mapIso (p.fiberPullbackFstIso g b))
  have he : Epi (H.map p₀) := epi_singularHomologyMap_of_isZero_fiber_cw
    (TauCeti.TopCat.mem_serreFibrations_pullbackFst hp g) R hconn₀ hfib₀ hm
  have : IsIso (H.map g) := hg.isIso_singularHomologyMap (ModuleCat.of R R) m
  have : Epi (H.map p₀ ≫ H.map g) := inferInstance
  have hs : s ≫ p = p₀ ≫ g := (TopCat.pullbackCone g p).condition.symm
  exact epi_of_epi_fac (f := H.map s) (by rw [← H.map_comp, hs, H.map_comp])

end TopComb.Volovikov
