module

public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.Fibration.Comparison
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.Topology.Homotopy.HomotopyEquiv
public import TauCeti.Topology.PathSpace.Moore.Between.Append
public import TauCeti.Topology.PathSpace.Moore.From
public import TauCeti.Topology.PathSpace.Moore.Replacement.Equiv

@[expose] public section

/-!
# The homology of a loop space and a cover by two contractible open sets

Let `X` be a space with base point `b`, let `Y` be the monoid of Moore loops at `b`, and let
`p : P → X` be the end point map on the contractible space `P` of Moore paths that start at `b`.

* `actionMap g hg`: for a continuous family `g` of paths `g u` from `b` to `u`, `u ∈ B`, the map
  `Y × B → p⁻¹(B)`, `(ω, u) ↦ ω · g u`. It is an isomorphism on homology
  (`bijective_actionMap`), since `p` is a fibration.
* `clutchingLoop`: for two families `g` on `U` and `h` on `V`, the family of loops
  `ℓ(u) = g u · (h u)⁻¹`, `u ∈ U ∩ V`.
* `bijective_clutching`: **if `X = U ∪ V` with `U` and `V` open and contractible, then**
  `Hₙ(Y × (U ∩ V)) → Hₙ(Y) × Hₙ(Y)`, given by `(ω, u) ↦ ω` and `(ω, u) ↦ ω · ℓ(u)`, **is
  bijective** for `n ≥ 1`. This is the Mayer–Vietoris sequence of `p⁻¹(U)` and `p⁻¹(V)`.
* `exists_pathFamily`: such a family exists on every subset with null-homotopic inclusion.
-/

noncomputable section

open CategoryTheory Set TauCeti Limits
open ContinuousMap (singularHomologyMap singularHomologyMap_comp
  singularHomologyMap_eq_of_homotopic)
open scoped unitInterval NNReal
open CategoryTheory.CommSq

universe u

namespace TopComb.LoopHomology

variable {X : Type u} [TopologicalSpace X] {b : X}

/-! ### Families of paths -/

/-- If the inclusion of `B` into a path-connected space `X` is null-homotopic, then there is a
continuous family of Moore paths from `b` to the points of `B`. -/
theorem exists_pathFamily [PathConnectedSpace X] (b : X) (B : Set X)
    (h : (ContinuousMap.mk (Subtype.val : B → X) continuous_subtype_val).Nullhomotopic) :
    ∃ g : C(B, MoorePathFrom X b), ∀ u, MoorePathFrom.endpoint X b (g u) = u := by
  obtain ⟨c, hc⟩ := h
  have hb : (ContinuousMap.const B b).Homotopic (ContinuousMap.const B c) :=
    ⟨{ toFun := fun q ↦ (PathConnectedSpace.somePath b c) q.1
       continuous_toFun := by fun_prop
       map_zero_left := fun _ ↦ by simp
       map_one_left := fun _ ↦ by simp }⟩
  obtain ⟨H⟩ := hb.trans hc.symm
  let τ : ℝ≥0 → I := fun t ↦ Set.projIcc 0 1 zero_le_one (t : ℝ)
  have hτ : Continuous τ := continuous_projIcc.comp NNReal.continuous_coe
  have h0 : τ 0 = 0 := by simp [τ]
  have h1 (t : ℝ≥0) (ht : 1 ≤ t) : τ t = 1 :=
    Set.projIcc_of_right_le _ (by exact_mod_cast ht)
  let f : B → MoorePath X := fun u ↦
    { length := 1
      toContinuousMap := ⟨fun t ↦ H (τ t, u), by fun_prop⟩
      apply_of_length_le' := fun t ht ↦ by
        change H (τ t, u) = H (τ 1, u)
        rw [h1 t ht, h1 1 le_rfl] }
  have hf (u : B) (t : ℝ≥0) : f u t = H (τ t, u) := rfl
  have hfc : Continuous f := MoorePath.continuous_iff.2
    ⟨continuous_const, by simp only [hf]; fun_prop⟩
  have hs (u : B) : (f u).source = b := by
    rw [MoorePath.source_def, hf, h0, H.apply_zero]
    rfl
  refine ⟨⟨fun u ↦ ⟨f u, hs u⟩, hfc.subtype_mk _⟩, fun u ↦ ?_⟩
  rw [MoorePathFrom.endpoint_apply]
  change (MoorePathFrom.toMoorePath ⟨f u, hs u⟩).target = u
  rw [MoorePathFrom.toMoorePath_mk, MoorePath.target_def, hf, show (f u).length = 1 from rfl,
    h1 1 le_rfl, H.apply_one]
  rfl

/-! ### The fibration over a subset with a family of paths -/

/-- The end point map `p : P → X` on the Moore paths from `b` is a Hurewicz fibration. -/
theorem isHurewiczFibration_endpoint (b : X) :
    IsHurewiczFibration.{u} (MoorePathFrom.endpoint X b) := by
  have h : IsHurewiczFibration.{u} fun γ : MoorePathFrom X b ↦ γ.1.target :=
    MoorePath.isHurewiczFibration_target ({b} : Set X)
  convert h using 1
  funext γ
  exact (MoorePathFrom.endpoint_apply γ).trans
    (congrArg MoorePath.target (MoorePathFrom.toMoorePath_mk γ.1 γ.2))

variable {B : Set X} (g : C(B, MoorePathFrom X b)) (hg : ∀ u, MoorePathFrom.endpoint X b (g u) = u)

/-- The map `Y × B → p⁻¹(B)`, `(ω, u) ↦ ω · g u`, for a family of paths `g u` from `b` to `u`. -/
def actionMap : C(MooreLoopSpace X b × B, MoorePathFrom.endpoint X b ⁻¹' B) where
  toFun q := ⟨q.1 • g q.2, by
    rw [mem_preimage, MoorePathFrom.smul_eq_leftAct, MoorePathFrom.endpoint_leftAct, hg]
    exact q.2.2⟩
  continuous_toFun := by fun_prop

theorem coe_actionMap (q : MooreLoopSpace X b × B) :
    (actionMap g hg q : MoorePathFrom X b) = q.1 • g q.2 := rfl

/-- The path `g u`, as a path with end points `b` and `u`. -/
def pathAt (u : B) : MoorePathBetween X b (u : X) :=
  ⟨(g u).toMoorePath, (g u).source, (MoorePathFrom.endpoint_apply (g u)).symm.trans (hg u)⟩

/-- The fibre of `Y × B → B`. -/
def fibreSnd (Y : Type u) [TopologicalSpace Y] (u : B) :
    ((TopCat.ofHom (ContinuousMap.snd : C(Y × B, B))).fiber u) ≃ₜ Y where
  toFun x := x.1.1
  invFun y := ⟨(y, u), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl (show u = x.1.2 from x.2.symm))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The fibre of `p⁻¹(B) → B` over `u` is the space of paths from `b` to `u`. -/
def fibreEndpoint (b : X) (u : B) :
    MoorePathBetween X b (u : X) ≃ₜ
      ((TopCat.ofHom ((MoorePathFrom.endpoint X b).restrictPreimage B)).fiber u) where
  toFun γ := ⟨⟨⟨γ.toMoorePath, γ.source⟩, by
    rw [mem_preimage, MoorePathFrom.endpoint_apply, MoorePathFrom.toMoorePath_mk, γ.target]
    exact u.2⟩, Subtype.ext ((MoorePathFrom.endpoint_apply _).trans
      ((congrArg MoorePath.target (MoorePathFrom.toMoorePath_mk _ _)).trans γ.target))⟩
  invFun x := ⟨x.1.1.toMoorePath, x.1.1.source,
    (MoorePathFrom.endpoint_apply _).symm.trans (congrArg Subtype.val x.2)⟩
  left_inv _ := MoorePathBetween.ext (by simp)
  right_inv _ := Subtype.ext (Subtype.ext (MoorePathFrom.ext (by simp)))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact MoorePathFrom.continuous_toMoorePath.comp
      (continuous_subtype_val.comp continuous_subtype_val)

/-- **The map `(ω, u) ↦ ω · g u` from `Y × B` to `p⁻¹(B)` is an isomorphism on homology**: it is a
map of fibrations over `B`, and on the fibre over `u` it is `ω ↦ ω · g u`, which is a homotopy
equivalence with inverse `γ ↦ γ · (g u)⁻¹`. -/
theorem bijective_actionMap (R : Type u) [Ring R] (n : ℕ) :
    Function.Bijective (singularHomologyMap R n (actionMap g hg)) := by
  let p : TopCat.of (MooreLoopSpace X b × B) ⟶ TopCat.of B := TopCat.ofHom ContinuousMap.snd
  let q : TopCat.of (MoorePathFrom.endpoint X b ⁻¹' B) ⟶ TopCat.of B :=
    TopCat.ofHom ((MoorePathFrom.endpoint X b).restrictPreimage B)
  have hp : TopCat.serreFibrations p :=
    IsHurewiczFibration.mem_serreFibrations.{u} (p := p)
      ((isHurewiczFibration_fst (MooreLoopSpace X b)).comp_homeomorph (Homeomorph.prodComm _ _))
  have hq : TopCat.serreFibrations q :=
    TopCat.mem_serreFibrations_restrictPreimage (p := TopCat.ofHom (MoorePathFrom.endpoint X b))
      (IsHurewiczFibration.mem_serreFibrations.{u}
        (p := TopCat.ofHom (MoorePathFrom.endpoint X b)) (isHurewiczFibration_endpoint b)) B
  have sq : CommSq (TopCat.ofHom (actionMap g hg)) p q (𝟙 (TopCat.of B)) := by
    refine ⟨TopCat.ext fun x ↦ Subtype.ext ?_⟩
    exact (MoorePathFrom.endpoint_leftAct x.1 (g x.2)).trans (hg x.2)
  have hiso := TauCeti.TopCat.isIso_singularHomologyMap_of_commSq hp hq R sq
    (ContinuousMap.HomotopyEquiv.refl B).isWeakHomotopyEquivalence n fun u m _ ↦ by
      let E := (fibreSnd (MooreLoopSpace X b) u).toHomotopyEquiv.trans
        ((MoorePathBetween.loopAppendHomotopyEquiv (pathAt g hg u)).trans
          (fibreEndpoint b u).toHomotopyEquiv)
      have hE : sq.fiberMap u = TopCat.ofHom E.toFun := by
        refine TopCat.ext fun x ↦ Subtype.ext (Subtype.ext (MoorePathFrom.ext ?_))
        obtain ⟨⟨ω, v⟩, rfl⟩ := x
        have h1 : E.toFun ⟨(ω, v), rfl⟩ = fibreEndpoint b v
            (MoorePathBetween.loopAppendHomotopyEquiv (pathAt g hg v) ω) := by
          simp only [E, ContinuousMap.HomotopyEquiv.trans_apply]
          rfl
        refine (congrArg (fun y ↦ MoorePathFrom.toMoorePath (Subtype.val y))
          (sq.fiberMap_apply_coe (p (ω, v)) ⟨(ω, v), rfl⟩)).trans ?_
        refine Eq.trans ?_ (congrArg (fun y ↦ y.1.1.toMoorePath) h1).symm
        refine (MoorePathFrom.toMoorePath_leftAct ω (g v)).trans
          (Eq.trans ?_ (MoorePathFrom.toMoorePath_mk _ _).symm)
        rw [MoorePathBetween.loopAppendHomotopyEquiv_apply, MoorePathBetween.toMoorePath_leftAct]
        simp only [pathAt, MoorePathBetween.toMoorePath_mk]
      rw [hE]
      exact (ConcreteCategory.isIso_iff_bijective _).2 (E.bijective_singularHomologyMap R m)
  exact ConcreteCategory.bijective_of_isIso
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).map (TopCat.ofHom (actionMap g hg)))

/-! ### Two families of paths -/

variable {U V : Set X} (g : C(U, MoorePathFrom X b))
  (hg : ∀ u, MoorePathFrom.endpoint X b (g u) = u)
  (h : C(V, MoorePathFrom X b)) (hh : ∀ u, MoorePathFrom.endpoint X b (h u) = u)

/-- The family of loops `ℓ(u) = g u · (h u)⁻¹`, `u ∈ U ∩ V`, for two families of paths `g u` and
`h u` from `b` to `u`. -/
def clutchingLoop : C(↥(U ∩ V), MooreLoopSpace X b) where
  toFun u :=
    { toMoorePath := (g ⟨u, u.2.1⟩).toMoorePath.trans (h ⟨u, u.2.2⟩).toMoorePath.symm (by
        rw [MoorePath.source_symm, ← MoorePathFrom.endpoint_apply, ← MoorePathFrom.endpoint_apply,
          hg, hh])
      source_eq := by simp
      target_eq := by simp }
  continuous_toFun := by
    refine MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 ?_
    refine Continuous.moorePath_trans ?_ (Continuous.moorePath_symm ?_) _
    · fun_prop
    · fun_prop

theorem toMoorePath_clutchingLoop (u : ↥(U ∩ V))
    (e : (g ⟨u, u.2.1⟩).toMoorePath.target = (h ⟨u, u.2.2⟩).toMoorePath.symm.source) :
    (clutchingLoop g hg h hh u).toMoorePath =
      (g ⟨u, u.2.1⟩).toMoorePath.trans (h ⟨u, u.2.2⟩).toMoorePath.symm e := rfl

/-- The map `(ω, u) ↦ (ω · ℓ(u), u)` from `Y × (U ∩ V)` to `Y × V`. -/
def shear : C(MooreLoopSpace X b × ↥(U ∩ V), MooreLoopSpace X b × V) where
  toFun q := (q.1 * clutchingLoop g hg h hh q.2, ⟨q.2, q.2.2.2⟩)
  continuous_toFun := by fun_prop

/-- Over `V` the path `ω · g u` is homotopic to `ω · ℓ(u) · h u`, relative to the end points. -/
theorem homotopic_actionMap_shear :
    ((ContinuousMap.inclusion (inter_subset_right (s := MoorePathFrom.endpoint X b ⁻¹' U)
        (t := MoorePathFrom.endpoint X b ⁻¹' V))).comp
      (actionMap (B := U ∩ V) (g.comp (ContinuousMap.inclusion inter_subset_left))
        fun _ ↦ hg _)).Homotopic ((actionMap h hh).comp (shear g hg h hh)) := by
  have e (u : ↥(U ∩ V)) : (g ⟨u, u.2.1⟩).toMoorePath.target =
      (h ⟨u, u.2.2⟩).toMoorePath.symm.source := by
    rw [MoorePath.source_symm, ← MoorePathFrom.endpoint_apply, ← MoorePathFrom.endpoint_apply,
      hg, hh]
  let τ (s : I) (u : ↥(U ∩ V)) : ℝ≥0 :=
    unitInterval.toNNReal s * (h ⟨u, u.2.2⟩).toMoorePath.symm.length
  let r (s : I) (u : ↥(U ∩ V)) : MoorePath X :=
    ((h ⟨u, u.2.2⟩).toMoorePath.symm.truncate (τ s u)).trans
      ((h ⟨u, u.2.2⟩).toMoorePath.symm.truncate (τ s u)).symm (by simp)
  have hr (s : I) (u : ↥(U ∩ V)) : (g ⟨u, u.2.1⟩).toMoorePath.target = (r s u).source := by
    simp only [r, MoorePath.source_trans, MoorePath.source_truncate, e]
  let D (s : I) (u : ↥(U ∩ V)) : MoorePathFrom X b :=
    ⟨(g ⟨u, u.2.1⟩).toMoorePath.trans (r s u) (hr s u), by simp⟩
  have hD (s : I) (u : ↥(U ∩ V)) : (D s u).toMoorePath =
      (g ⟨u, u.2.1⟩).toMoorePath.trans (r s u) (hr s u) := MoorePathFrom.toMoorePath_mk _ _
  have hDc : Continuous fun q : I × ↥(U ∩ V) ↦ D q.1 q.2 := by
    refine Continuous.subtype_mk (Continuous.moorePath_trans (by fun_prop) ?_ _) _
    have h1 : Continuous fun q : I × ↥(U ∩ V) ↦ (h ⟨q.2, q.2.2.2⟩).toMoorePath.symm :=
      Continuous.moorePath_symm (by fun_prop)
    exact h1.moorePath_retrace ((unitInterval.toNNReal_continuous.comp continuous_fst).mul
      (MoorePath.continuous_length.comp h1))
  have hDe (s : I) (u : ↥(U ∩ V)) : MoorePathFrom.endpoint X b (D s u) = u := by
    rw [MoorePathFrom.endpoint_apply, hD]
    simp only [r, MoorePath.target_trans, MoorePath.target_symm, MoorePath.source_truncate,
      MoorePath.source_symm]
    rw [← MoorePathFrom.endpoint_apply, hh]
  have hDm (s : I) (q : MooreLoopSpace X b × ↥(U ∩ V)) :
      q.1 • D s q.2 ∈ MoorePathFrom.endpoint X b ⁻¹' V := by
    rw [mem_preimage, MoorePathFrom.smul_eq_leftAct, MoorePathFrom.endpoint_leftAct, hDe]
    exact q.2.2.2
  refine ⟨{ toFun := fun q ↦ ⟨q.2.1 • D q.1 q.2.2, hDm q.1 q.2⟩
            continuous_toFun := by fun_prop
            map_zero_left := fun q ↦ ?_
            map_one_left := fun q ↦ ?_ }⟩
  · refine Subtype.ext ?_
    change q.1 • D 0 q.2 = q.1 • g ⟨q.2, q.2.2.1⟩
    congr 1
    refine MoorePathFrom.ext ((hD _ _).trans ?_)
    simp [r, τ]
  · refine Subtype.ext ?_
    change q.1 • D 1 q.2 = (q.1 * clutchingLoop g hg h hh q.2) • h ⟨q.2, q.2.2.2⟩
    rw [mul_smul]
    congr 1
    refine MoorePathFrom.ext ((hD _ _).trans ?_)
    rw [MoorePathFrom.smul_eq_leftAct, MoorePathFrom.toMoorePath_leftAct]
    simp only [toMoorePath_clutchingLoop _ _ _ _ _ (e _)]
    have ht : (h ⟨q.2, q.2.2.2⟩).toMoorePath.symm.truncate (τ 1 q.2) =
        (h ⟨q.2, q.2.2.2⟩).toMoorePath.symm := MoorePath.truncate_of_length_le _ (by simp [τ])
    rw [MoorePath.trans_assoc _ _ _ _ (by simp)]
    simp only [r, ht, MoorePath.symm_symm]

/-- Two coordinates of a bijective map into a product, followed by bijections. -/
theorem bijective_pair_of_neg {A A' P Q P' Q' C D : Type*} [AddGroup Q]
    (α : A → P) (β : A → Q) (hαβ : Function.Bijective fun z ↦ (α z, -β z))
    {a : A' → A} (ha : Function.Bijective a) {eU : P' → P} (hU : Function.Bijective eU)
    {eV : Q' → Q} (hV : Function.Bijective eV) {s : A' → P'} {t : A' → Q'}
    (hs : ∀ z, eU (s z) = α (a z)) (ht : ∀ z, eV (t z) = β (a z)) {fU : P' → C}
    (hfU : Function.Bijective fU) {fV : Q' → D} (hfV : Function.Bijective fV) :
    Function.Bijective fun z ↦ (fU (s z), fV (t z)) := by
  have h1 : Function.Bijective (Prod.map eU (fun x ↦ -eV x) ∘ fun z ↦ (s z, t z)) := by
    convert hαβ.comp ha using 1
    funext z
    simp [hs, ht]
  have h2 :=
    (Function.Bijective.of_comp_iff' (hU.prodMap (neg_involutive.bijective.comp hV)) _).1 h1
  exact (hfU.prodMap hfV).comp h2

/-- **The homology of a loop space from a cover by two contractible open sets.** Let
`X = U ∪ V` with `U` and `V` open and contractible, let `g u`, `u ∈ U`, and `h u`, `u ∈ V`, be
families of paths from `b` to `u`, and let `ℓ(u) = g u · (h u)⁻¹`. Then for `n ≥ 1` the map
`Hₙ(Y × (U ∩ V)) → Hₙ(Y) × Hₙ(Y)` that is induced by the projection and by `(ω, u) ↦ ω · ℓ(u)` is
bijective. -/
theorem bijective_clutching (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    [ContractibleSpace U] [ContractibleSpace V] (R : Type u) [Ring R] {n : ℕ} (hn : n ≠ 0) :
    Function.Bijective fun z ↦
      (singularHomologyMap R n (ContinuousMap.fst : C(MooreLoopSpace X b × ↥(U ∩ V), _)) z,
        singularHomologyMap R n (ContinuousMap.fst.comp (shear g hg h hh)) z) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hMV := bijective_singularHomologyMap_inclusion_prod_neg (k := R) (n := n)
    (hU.preimage (MoorePathFrom.endpoint X b).continuous)
    (hV.preimage (MoorePathFrom.endpoint X b).continuous)
    (by rw [← preimage_union, hUV, preimage_univ])
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ _ _)
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ _ _)
  let g' : C(↥(U ∩ V), MoorePathFrom X b) := g.comp (ContinuousMap.inclusion inter_subset_left)
  have hg' (u : ↥(U ∩ V)) : MoorePathFrom.endpoint X b (g' u) = u := hg _
  let ι : C(MooreLoopSpace X b × ↥(U ∩ V), MooreLoopSpace X b × U) :=
    (ContinuousMap.id (MooreLoopSpace X b)).prodMap (ContinuousMap.inclusion inter_subset_left)
  have hs (z) : singularHomologyMap R (n + 1) (actionMap g hg) (singularHomologyMap R (n + 1) ι z) =
      singularHomologyMap R (n + 1) (ContinuousMap.inclusion (inter_subset_left
        (s := MoorePathFrom.endpoint X b ⁻¹' U) (t := MoorePathFrom.endpoint X b ⁻¹' V)))
          (singularHomologyMap R (n + 1) (actionMap g' hg') z) :=
    (singularHomologyMap_comp (actionMap g hg) ι z).symm.trans
      (singularHomologyMap_comp (ContinuousMap.inclusion (inter_subset_left
        (s := MoorePathFrom.endpoint X b ⁻¹' U) (t := MoorePathFrom.endpoint X b ⁻¹' V)))
          (actionMap g' hg') z)
  have ht (z) : singularHomologyMap R (n + 1) (actionMap h hh)
        (singularHomologyMap R (n + 1) (shear g hg h hh) z) =
      singularHomologyMap R (n + 1) (ContinuousMap.inclusion (inter_subset_right
        (s := MoorePathFrom.endpoint X b ⁻¹' U) (t := MoorePathFrom.endpoint X b ⁻¹' V)))
          (singularHomologyMap R (n + 1) (actionMap g' hg') z) :=
    ((singularHomologyMap_comp (actionMap h hh) (shear g hg h hh) z).symm.trans
      (LinearMap.congr_fun (singularHomologyMap_eq_of_homotopic R (n + 1)
        (homotopic_actionMap_shear g hg h hh)) z).symm).trans
      (singularHomologyMap_comp (ContinuousMap.inclusion (inter_subset_right
        (s := MoorePathFrom.endpoint X b ⁻¹' U) (t := MoorePathFrom.endpoint X b ⁻¹' V)))
          (actionMap g' hg') z)
  have hfst (W : Set X) [ContractibleSpace W] : Function.Bijective (singularHomologyMap R (n + 1)
      (ContinuousMap.fst : C(MooreLoopSpace X b × W, MooreLoopSpace X b))) := by
    rw [← ContinuousMap.HomotopyEquiv.prodContractible_toFun]
    exact (ContinuousMap.HomotopyEquiv.prodContractible _ W).bijective_singularHomologyMap R (n + 1)
  have H := bijective_pair_of_neg _ _ hMV (bijective_actionMap g' hg' R (n + 1))
    (bijective_actionMap g hg R (n + 1)) (bijective_actionMap h hh R (n + 1)) hs ht
    (hfst U) (hfst V)
  convert H using 1
  funext z
  exact Prod.ext (singularHomologyMap_comp (ContinuousMap.fst : C(MooreLoopSpace X b × U, _)) ι z)
    (singularHomologyMap_comp (ContinuousMap.fst : C(MooreLoopSpace X b × V, _))
      (shear g hg h hh) z)

end TopComb.LoopHomology
