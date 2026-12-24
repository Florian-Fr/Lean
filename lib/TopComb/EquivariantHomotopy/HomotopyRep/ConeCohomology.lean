module

public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TopComb.EquivariantHomotopy.HomotopyRep.PairJoinAssoc

/-!
# Cohomology of the cone relative to its base

For a space `X` let `CX` be the cone on `X`, a point if `X` is empty. The groups
`H^n(CX, X; ℤ)` of tom Dieck, *Transformation Groups*, II §10, p. 168, are functors on the
homotopy category. This file proves the suspension isomorphism
`H^k(CX, X) ≃ H^{k+1}(C(X * S⁰), X * S⁰)`, natural in `X` and valid for every space, including
the empty one.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory TauCeti Limits
open scoped unitInterval

universe u w v

namespace TopComb

namespace ConeCohomology

/-! ### An isomorphism from a contractible pair of outer spaces -/

section Connecting

variable {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)
  {Y A : TopCat.{u}} (i : A ⟶ Y) (hi : IsEmbedding i) (B : Set A)

/-- The inclusion of a subspace. -/
def subIncl : TopCat.of B ⟶ A := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The map `H^n(A, B) → H^n(A)`. -/
def toAbs (n : ℕ) : (TopPair.ofSubset B).singularCohomology R k M n ⟶
    A.singularCohomology R k M n :=
  (TopPair.ofSubset B).singularCohomologyπ R k M n

/-- The map `H^n(A) → H^{n+1}(Y, A)`. -/
def delta (n : ℕ) : A.singularCohomology R k M n ⟶
    (TopPair.of i hi).singularCohomology R k M (n + 1) :=
  (TopPair.of i hi).singularCohomologyδ R k M n (n + 1) rfl

/-- The map `H^n(A, B) → H^n(A) → H^{n+1}(Y, A)`. -/
def connecting (n : ℕ) : (TopPair.ofSubset B).singularCohomology R k M n ⟶
    (TopPair.of i hi).singularCohomology R k M (n + 1) :=
  toAbs R k M B n ≫ delta R k M i hi n

theorem connecting_apply (n : ℕ) (x) : connecting R k M i hi B n x =
    delta R k M i hi n (toAbs R k M B n x) := ConcreteCategory.comp_apply _ _ x

variable {i B}

/-- If `B → Y` induces isomorphisms in cohomology, then so does the connecting map
`H^n(A, B) → H^{n+1}(Y, A)`. -/
theorem isIso_connecting (hB : ∀ n, IsIso (TopCat.singularCohomologyMap (R := R) (k := k)
    (M := M) (subIncl B ≫ i) n)) (n : ℕ) :
    IsIso (connecting R k M i hi B n) := by
  let P := TopPair.of i hi
  let Q := TopPair.ofSubset B
  let r (m : ℕ) : A.singularCohomology R k M m ⟶ (TopCat.of B).singularCohomology R k M m :=
    TopCat.singularCohomologyMap (subIncl B) m
  let s (m : ℕ) : Y.singularCohomology R k M m ⟶ A.singularCohomology R k M m :=
    TopCat.singularCohomologyMap i m
  have hbij : ∀ m, Function.Bijective fun y => r m (s m y) := fun m => by
    have h := ConcreteCategory.bijective_of_isIso (TopCat.singularCohomologyMap (R := R) (k := k)
      (M := M) (subIncl B ≫ i) m)
    rw [TopCat.singularCohomologyMap_comp] at h
    exact h
  have hPs : ∀ (m) (x : A.singularCohomology R k M m), delta R k M i hi m x = 0 →
      ∃ y, s m y = x := fun m => (ShortComplex.moduleCat_exact_iff _).mp
        (P.singularCohomology_exact_subspace R k M m (m + 1) rfl)
  have hPt : ∀ (m) (x : Y.singularCohomology R k M m), delta R k M i hi m (s m x) = 0 :=
    fun m x => ConcreteCategory.congr_hom
      (P.singularCohomologyMap_comp_singularCohomologyδ R k M m (m + 1) rfl) x
  have hQs : ∀ (m) (x : A.singularCohomology R k M m), r m x = 0 →
      ∃ y, toAbs R k M B m y = x := fun m =>
    (ShortComplex.moduleCat_exact_iff _).mp (Q.singularCohomology_exact_space R k M m)
  have hQt : ∀ (m) (x), r m (toAbs R k M B m x) = 0 :=
    fun m x => ConcreteCategory.congr_hom
      (Q.singularCohomologyπ_comp_singularCohomologyMap R k M m) x
  have hQi : Function.Injective (toAbs R k M B n) := by
    cases n with
    | zero => exact (ModuleCat.mono_iff_injective (Q.singularCohomologyπ R k M 0)).mp inferInstance
    | succ m =>
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨b, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).mp
        (Q.singularCohomology_exact_relative R k M m (m + 1) rfl) x hx
      obtain ⟨y, rfl⟩ := (hbij m).2 b
      exact ConcreteCategory.congr_hom
        (Q.singularCohomologyMap_comp_singularCohomologyδ R k M m (m + 1) rfl) (s m y)
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [connecting_apply] at hx
    obtain ⟨y, hy⟩ := hPs n (toAbs R k M B n x) hx
    have h0 := hQt n x
    rw [← hy] at h0
    have hy0 : y = 0 := (hbij n).1 (h0.trans (by simp))
    apply hQi
    rw [← hy, hy0, map_zero, map_zero]
  · intro z
    let q : (TopPair.of i hi).singularCohomology R k M (n + 1) ⟶
      Y.singularCohomology R k M (n + 1) := P.singularCohomologyπ R k M (n + 1)
    have h1 : s (n + 1) (q z) = 0 := ConcreteCategory.congr_hom
      (P.singularCohomologyπ_comp_singularCohomologyMap R k M (n + 1)) z
    have h2 : q z = 0 := by
      apply (hbij (n + 1)).1
      change r _ (s _ (q z)) = r _ (s _ 0)
      rw [h1, map_zero, map_zero, map_zero]
    obtain ⟨v, hv⟩ : ∃ v, delta R k M i hi n v = z := (ShortComplex.moduleCat_exact_iff _).mp
      (P.singularCohomology_exact_relative R k M n (n + 1) rfl) z h2
    obtain ⟨y, hy⟩ := (hbij n).2 (r n v)
    obtain ⟨x, hx⟩ := hQs n (v - s n y) (by
      rw [map_sub]
      exact sub_eq_zero.mpr hy.symm)
    refine ⟨x, ?_⟩
    rw [connecting_apply, hx, map_sub, hPt, sub_zero, hv]

/-- Naturality of the connecting map. -/
theorem connecting_naturality {Y' A' : TopCat.{u}} {i' : A' ⟶ Y'} (hi' : IsEmbedding i')
    {B' : Set A'} (f : A ⟶ A') (g : Y ⟶ Y') (hf : MapsTo f B B') (hw : f ≫ i' = i ≫ g) (n : ℕ) :
    connecting R k M i' hi' B' n ≫ TopPair.singularCohomologyMap (TopPair.ofHom
        (X := TopPair.of i hi) (Y := TopPair.of i' hi') g f hw) (n + 1) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hf) n ≫
        connecting R k M i hi B n := by
  have h₁ : delta R k M i' hi' n ≫ TopPair.singularCohomologyMap (TopPair.ofHom
        (X := TopPair.of i hi) (Y := TopPair.of i' hi') g f hw) (n + 1) =
      TopCat.singularCohomologyMap f n ≫ delta R k M i hi n :=
    TopPair.singularCohomologyδ_naturality (R := R) (k := k) (M := M) (TopPair.ofHom
      (X := TopPair.of i hi) (Y := TopPair.of i' hi') g f hw) n (n + 1) rfl
  have h₂ : toAbs R k M B' n ≫ TopCat.singularCohomologyMap f n =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hf) n ≫ toAbs R k M B n := by
    have h := TopPair.singularCohomologyπ_naturality (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap f hf) n
    rw [TopPair.ofSubsetMap_fst] at h
    exact h
  rw [connecting, connecting, Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc]

end Connecting

/-! ### Cones -/

section Cones

open PairJoin

variable {X X' Y : Type u} [TopologicalSpace X] [TopologicalSpace X'] {Z : Type}
  [TopologicalSpace Z]

/-- The inclusion of the first factor in a join. -/
def inFst (X : Type u) (Z : Type) [TopologicalSpace X] [TopologicalSpace Z] :
    C(X, PairJoin X Z) where
  toFun x := ⟨1, fun _ => x, fun h => (lt_irrefl _ h).elim⟩
  continuous_toFun := continuous_of continuous_const continuous_subtype_val
    (continuous_iff_continuousAt.mpr fun w => (lt_irrefl _ w.2).elim)

theorem isEmbedding_inFst : IsEmbedding (inFst X Z) := by
  have hc : Continuous fun p : range (inFst X Z) =>
      p.1.fst (by obtain ⟨x, hx⟩ := p.2; rw [← hx]; exact zero_lt_one) :=
    fst_comp continuous_subtype_val _
  refine (IsEmbedding.subtypeVal (p := (· ∈ range (inFst X Z)))).comp
    (Function.LeftInverse.isEmbedding (f := fun p : range (inFst X Z) => p.1.fst _)
      (g := fun x => ⟨inFst X Z x, x, rfl⟩) (fun _ => rfl) hc ?_)
  exact (inFst X Z).continuous.subtype_mk _

/-- The part of the join with second coordinate `z`, a cone on `X`. -/
def coneAt (X : Type u) (z : Z) : Set (PairJoin X Z) := {p | ∀ h, p.snd h = z}

theorem contractibleSpace_coneAt (z : Z) : ContractibleSpace (coneAt X z) := by
  let c : coneAt X z := ⟨⟨0, fun h => (lt_irrefl _ h).elim, fun _ => z⟩, fun _ => rfl⟩
  have hpos {r t : I} (h : 0 < σ r * t) : 0 < t :=
    unitInterval.pos_iff_ne_zero.mpr fun h0 => by simp [h0] at h
  let F : I × coneAt X z → coneAt X z := fun q =>
    ⟨⟨σ q.1 * q.2.1.wt, fun h => q.2.1.fst (hpos h), fun _ => z⟩, fun _ => rfl⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk (continuous_of (f := fun q : I × coneAt X z =>
      (⟨σ q.1 * q.2.1.wt, fun h => q.2.1.fst (hpos h), fun _ => z⟩ : PairJoin X Z))
      (by fun_prop) ?_ continuous_const) _
    exact fst_comp (continuous_subtype_val.comp (_root_.continuous_snd.comp
      continuous_subtype_val)) fun q => hpos q.2
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨c, ⟨⟨⟨F, hF⟩, fun p => ?_, fun p => ?_⟩⟩⟩
  · exact Subtype.ext (ext (by simp [F]) (fun _ _ => rfl) fun _ h => (p.2 h).symm)
  · refine Subtype.ext (ext (by simp [F, c]) (fun _ h => (lt_irrefl _ h).elim) fun _ _ => rfl)

instance contractibleSpace_cone : ContractibleSpace (PairJoin X Unit) := by
  have := contractibleSpace_coneAt (X := X) (z := ())
  have h : coneAt X () = univ := eq_univ_of_forall fun _ _ => rfl
  exact ((Homeomorph.setCongr h).trans (Homeomorph.Set.univ _)).symm.contractibleSpace

/-- The cone on `X` as a pair `(CX, X)`; `CX` is a point if `X` is empty. -/
abbrev conePair (X : Type u) [TopologicalSpace X] : TopPair.{u} :=
  TopPair.of (A := TopCat.of X) (X := TopCat.of (PairJoin X Unit)) (TopCat.ofHom (inFst X Unit))
    isEmbedding_inFst

/-- The map of cones on their bases induced by a continuous map. -/
def coneMap (f : C(X, X')) : conePair X ⟶ conePair X' :=
  TopPair.ofHom (X := conePair X) (Y := conePair X')
    (TopCat.ofHom (map f (ContinuousMap.id Unit))) (TopCat.ofHom f) (by
      ext x
      exact PairJoin.ext rfl (fun _ _ => rfl) fun h _ => (lt_irrefl _ h).elim)

theorem coneMap_id : coneMap (ContinuousMap.id X) = 𝟙 (conePair X) := rfl

theorem coneMap_comp {X'' : Type u} [TopologicalSpace X''] (f : C(X, X')) (g : C(X', X'')) :
    coneMap (g.comp f) = coneMap f ≫ coneMap g := rfl

theorem coneMap_homotopy {f g : C(X, X')} (h : f.Homotopic g) :
    Nonempty (TopPair.Homotopy (coneMap f) (coneMap g)) := by
  obtain ⟨F⟩ := h
  let K : (map f (ContinuousMap.id Unit)).Homotopy (map g (ContinuousMap.id Unit)) :=
    ⟨mapHomotopy F.toContinuousMap ContinuousMap.snd,
      fun p => PairJoin.ext rfl (fun _ _ => F.apply_zero _) fun _ _ => rfl,
      fun p => PairJoin.ext rfl (fun _ _ => F.apply_one _) fun _ _ => rfl⟩
  refine ⟨⟨K, F, ?_⟩⟩
  ext p
  exact PairJoin.ext rfl (fun _ _ => rfl) fun h _ => (lt_irrefl _ h).elim

end Cones

end ConeCohomology

end TopComb
