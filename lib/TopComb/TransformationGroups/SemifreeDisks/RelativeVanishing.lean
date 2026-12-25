module

public import DifferentialGeometry.Topology.Homology.Relative.PairVanishing
public import DifferentialGeometry.Topology.Homology.Relative.SingularExcision
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Relative

/-!
# Pairs of spaces with vanishing integral homology

Statements about pairs `(X, A)` with `H_*(X, A; ℤ) = 0`: retracts of pairs and homeomorphic pairs,
pairs of contractible spaces, excision, and the removal of a closed set `F` that has an open
neighbourhood `U` such that `(U ∖ F, A ∩ (U ∖ F))` has vanishing homology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homology

namespace TopComb.SemifreeDisks

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}

/-- The two forms of the coefficients `ℤ` give the same vanishing condition. -/
theorem relHomologyVanishes_iff (X : Type) [TopologicalSpace X] (A : Set X) :
    relHomologyVanishes X A ↔
      ∀ n, IsZero ((TopPair.ofSubset (X := TopCat.of X) A).singularHomology
        (ModuleCat.of ℤ ℤ) n) := by
  let e : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ :=
    LinearEquiv.toModuleIso ULift.moduleEquiv
  let i := ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso e).app
    (Homology.pair (TopCat.of X) A)
  refine forall_congr' fun n => Iso.isZero_iff ?_
  exact (HomologicalComplex.homologyFunctor _ _ n).mapIso i

/-- **Retracts of pairs.** If `(X, A)` is a retract of `(Y, B)` and the homology of `(Y, B)`
vanishes, so does the homology of `(X, A)`. -/
theorem relHomologyVanishes_of_retract (i : C(X, Y)) (r : C(Y, X)) (hri : ∀ x, r (i x) = x)
    (hi : MapsTo i A B) (hr : MapsTo r B A) (h : relHomologyVanishes Y B) :
    relHomologyVanishes X A := by
  rw [relHomologyVanishes_iff] at h ⊢
  intro n
  have hc : TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of Y) (TopCat.ofHom i) hi ≫
      TopPair.ofSubsetMap (X := TopCat.of Y) (Y := TopCat.of X) (TopCat.ofHom r) hr = 𝟙 _ := by
    refine TopPair.hom_ext_of_fst _ ?_
    ext x
    change TopPair.Hom.fst (TopPair.ofSubsetMap (TopCat.ofHom r) hr)
      (TopPair.Hom.fst (TopPair.ofSubsetMap (TopCat.ofHom i) hi) x) = x
    rw [TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply]
    exact hri x
  have hm := TopPair.singularHomologyMap_comp (R := ModuleCat.of ℤ ℤ) _ _ n |>.symm.trans
    (congrArg (TopPair.singularHomologyMap · (ModuleCat.of ℤ ℤ) n) hc)
  rw [TopPair.singularHomologyMap_id] at hm
  refine (IsZero.iff_id_eq_zero _).2 (hm.symm.trans ?_)
  rw [(h n).eq_of_tgt (TopPair.singularHomologyMap _ _ n) 0, zero_comp]

/-- Homeomorphic pairs have vanishing homology together. -/
theorem relHomologyVanishes_of_homeomorph (e : X ≃ₜ Y) (he : ∀ x, x ∈ A ↔ e x ∈ B)
    (h : relHomologyVanishes Y B) : relHomologyVanishes X A :=
  relHomologyVanishes_of_retract (e : C(X, Y)) (e.symm : C(Y, X)) e.symm_apply_apply
    (fun x hx => (he x).1 hx) (fun y hy => (he _).2 (by simpa using hy)) h

/-- The homology of the pair `(T, S)` of nested subsets of `X`, in the form used by the
Mayer–Vietoris sequence. -/
theorem relHomologyVanishes_iff_ofInclusion {S T : Set X} (hST : S ⊆ T) :
    relHomologyVanishes T (Subtype.val ⁻¹' S) ↔
      ∀ n, IsZero ((TopPair.ofInclusion (X := TopCat.of X) hST).singularHomology
        (ModuleCat.of ℤ ℤ) n) := by
  rw [relHomologyVanishes_iff]
  exact forall_congr' fun n => (TopPair.singularHomologyMapIso (R := ModuleCat.of ℤ ℤ)
    (TopPair.ofSubsetPreimageValIso (X := TopCat.of X) hST) n).isZero_iff

/-- Two maps into a contractible space are homotopic. -/
theorem homotopic_of_contractible [ContractibleSpace Y] (f g : C(X, Y)) : f.Homotopic g := by
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  have h (k : C(X, Y)) : k.Homotopic (ContinuousMap.const X y) := by
    have := hy.comp (ContinuousMap.Homotopic.refl k)
    exact this
  exact (h f).trans (h g).symm

/-- A pair of contractible spaces has vanishing homology. -/
theorem relHomologyVanishes_of_contractible [ContractibleSpace X] (hA : ContractibleSpace A) :
    relHomologyVanishes X A := by
  have h : isHomotopyEquivInclusion A (univ : Set X) := by
    let e₀ : A ≃ₕ X := (ContractibleSpace.hequiv A X).some
    let j : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    let e₁ : A ≃ₕ X :=
      { toFun := j
        invFun := e₀.invFun
        left_inv := homotopic_of_contractible _ _
        right_inv := homotopic_of_contractible _ _ }
    exact ⟨e₁.trans (Homeomorph.Set.univ X).symm.toHomotopyEquiv, fun x => rfl⟩
  exact relHomologyVanishes_of_homeomorph (Homeomorph.Set.univ X).symm (fun x => Iff.rfl)
    h.relHomologyVanishes

/-- **Excision** for vanishing homology: if the interiors of `U` and `V` cover `X` and the homology
of `(X, V)` vanishes, so does the homology of `(U, U ∩ V)`. -/
theorem relHomologyVanishes_excision {U V : Set X} (hUV : interior U ∪ interior V = univ)
    (h : relHomologyVanishes X V) : relHomologyVanishes U (Subtype.val ⁻¹' V) := fun n =>
  (Relative.excisionIso (X := TopCat.of X) integerCoefficients hUV n).isZero_iff.2 (h n)

/-- **Removing a closed set from a pair.** Let `F` be closed in `X`, let `U ⊇ F` be open and
`W ⊆ X`. If the homology of `(X, W)` and of `(U ∖ F, W ∩ (U ∖ F))` vanishes, so does the homology
of `(X ∖ F, W ∖ F)`. -/
theorem relHomologyVanishes_compl {F U W : Set X} (hF : IsClosed F) (hU : IsOpen U) (hFU : F ⊆ U)
    (h : relHomologyVanishes X W)
    (h' : relHomologyVanishes ↥(Fᶜ ∩ U) (Subtype.val ⁻¹' W)) :
    relHomologyVanishes ↥Fᶜ (Subtype.val ⁻¹' W) := by
  have hun : Fᶜ ∪ U = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ F
    · exact Or.inr (hFU hx)
    · exact Or.inl hx
  have hCA : W ∩ Fᶜ ⊆ Fᶜ := inter_subset_right
  have hDB : W ∩ U ⊆ U := inter_subset_right
  have hopen {O : Set X} (hO : IsOpen O) (hW : ∀ x ∈ W ∩ Fᶜ ∪ W ∩ U, x ∈ O → x ∈ W ∩ O) :
      IsOpen (Subtype.val ⁻¹' (W ∩ O) : Set ↥(W ∩ Fᶜ ∪ W ∩ U)) := by
    convert hO.preimage (continuous_subtype_val (p := (· ∈ W ∩ Fᶜ ∪ W ∩ U))) using 1
    ext x
    exact ⟨fun hx => hx.2, fun hx => hW x x.2 hx⟩
  have h₁ := (relHomologyVanishes_iff_ofInclusion (inter_subset_inter hCA hDB)).1
    (by
      convert h' using 1
      ext x
      exact ⟨fun hx => hx.1.1, fun hx => ⟨⟨hx, x.2.1⟩, hx, x.2.2⟩⟩)
  have h₂ := (relHomologyVanishes_iff_ofInclusion (union_subset_union hCA hDB)).1
    (relHomologyVanishes_of_homeomorph
      ((Homeomorph.setCongr hun).trans (Homeomorph.Set.univ X)) (B := W) (fun x => by
        have := x.2
        exact ⟨fun hx => hx.elim (·.1) (·.1), fun hx => this.imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩) h)
  have h₃ : relHomologyVanishes ↥Fᶜ (Subtype.val ⁻¹' (W ∩ Fᶜ)) := by
    refine (relHomologyVanishes_iff_ofInclusion hCA).2 fun n => ?_
    have hex := TopCat.pairMayerVietoris_exact₂ (X := TopCat.of X) (ModuleCat.of ℤ ℤ) hCA hDB
      (hF.isOpen_compl.preimage continuous_subtype_val) (hU.preimage continuous_subtype_val)
      (hopen hF.isOpen_compl fun x hx hx' => ⟨hx.elim (·.1) (·.1), hx'⟩)
      (hopen hU fun x hx hx' => ⟨hx.elim (·.1) (·.1), hx'⟩) n
    exact ((biprod_isZero_iff _ _).1 (hex.isZero_of_both_zeros
      ((h₁ n).eq_of_src _ _) ((h₂ n).eq_of_tgt _ _))).1
  convert h₃ using 1
  ext x
  exact ⟨fun hx => ⟨hx, x.2⟩, fun hx => hx.1⟩

end TopComb.SemifreeDisks
