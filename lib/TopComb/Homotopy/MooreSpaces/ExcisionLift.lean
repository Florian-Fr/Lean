module

public import TopComb.EquivariantHomotopy.Suspension.Excision
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction

/-!
# Homotopy classes of a union which come from one of the two parts

Let `Y = U₁ ∪ U₂` and `Y' = V₁ ∪ V₂` be unions of open subsets and let `c : Y → Y'` be a map with
`c(U₁) ⊆ V₁` and `c(U₂) ⊆ V₂`. Let `U₁ ∩ U₂ → U₁` be `p`-connected and `U₁ ∩ U₂ → U₂` be
`q`-connected, and let `V₂` be contractible. If `n < p + q` and every class in `πₙ(U₁ ∩ U₂)` which
is zero in `πₙ(U₁)` has image zero in `πₙ(V₁ ∩ V₂)`, then the image of `c_* : πₙ₊₁(Y) → πₙ₊₁(Y')`
is contained in the image of `πₙ₊₁(V₁)` (`TopComb.MooreSpace.exists_map_eq_of_cover`).

The proof compares the boundary maps of the path fibrations over `Y` and `Y'` whose total spaces
consist of the paths which begin in `U₁` and in `V₁`; the excision theorem of Blakers and Massey
says that the classes of the fibre become classes of `U₁ ∩ U₂` after the end point is allowed to
move in `U₂`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti CategoryTheory TauCeti.TopCat
open scoped Topology.Homotopy

namespace TopComb.MooreSpace

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {U₁ U₂ : Set Y} {V₁ V₂ : Set Y'}
  {N : Type} [Finite N]

/-- The path fibration over `Y` whose total space consists of the paths which begin in `U`. -/
def startFibration (U : Set Y) :
    TopCat.of (MappingPathSpace (ContinuousMap.subtypeVal U)) ⟶ TopCat.of Y :=
  TopCat.ofHom (MappingPathSpace.endpoint (ContinuousMap.subtypeVal U))

theorem startFibration_apply (U : Set Y) (x : MappingPathSpace (ContinuousMap.subtypeVal U)) :
    startFibration U x = x.1.2 1 := MappingPathSpace.endpoint_apply _ x

theorem startFibration_mem (U : Set Y) : serreFibrations (startFibration U) :=
  (MappingPathSpace.isHurewiczFibration_endpoint.{0}
    (ContinuousMap.subtypeVal U)).mem_serreFibrations

/-- The constant path at a point of `U`, as a point of the fibre. -/
def startBase {U : Set Y} (y : U) : (startFibration U).fiber y.1 :=
  ⟨MappingPathSpace.incl _ y, (startFibration_apply U _).trans (by
    rw [MappingPathSpace.incl_val]; rfl)⟩

/-- The points over `U₂` are the paths from `U₁` to `U₂`. -/
def preimageHomeomorph (U₁ U₂ : Set Y) :
    (startFibration U₁ ⁻¹' U₂ : Set (MappingPathSpace (ContinuousMap.subtypeVal U₁))) ≃ₜ
      PathsFromTo U₁ U₂ where
  toFun x := ⟨x.1.1.2, by
    rw [x.1.2]
    exact x.1.1.1.2, by
    have h : startFibration U₁ x.1 ∈ U₂ := x.2
    rwa [startFibration_apply] at h⟩
  invFun w := ⟨⟨(⟨w.1 0, w.2.1⟩, w.1), rfl⟩, by
    rw [mem_preimage, startFibration_apply]
    exact w.2.2⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext x.1.2) rfl))
  right_inv w := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _) _
    exact Continuous.subtype_mk ((continuous_eval_const (0 : I)).comp continuous_subtype_val) _

/-- A point of the fibre over a point of `U₂` is a path from `U₁` to `U₂`. -/
def fiberToPaths {U₁ U₂ : Set Y} (y : Y) (hy : y ∈ U₂) :
    C((startFibration U₁).fiber y, PathsFromTo U₁ U₂) :=
  (preimageHomeomorph U₁ U₂ : C(_, _)).comp
    (ContinuousMap.inclusion (preimage_mono (singleton_subset_iff.2 hy)))

theorem fiberToPaths_apply {y : Y} (hy : y ∈ U₂) (x : (startFibration U₁).fiber y) :
    (fiberToPaths y hy x).1 = x.1.1.2 := rfl

/-- If `U₂` is contractible, the fibre has the weak homotopy type of the space of paths from `U₁`
to `U₂`. -/
theorem isWeakHomotopyEquivalence_fiberToPaths [ContractibleSpace U₂] {y : Y} (hy : y ∈ U₂) :
    (fiberToPaths (U₁ := U₁) y hy).IsWeakHomotopyEquivalence := by
  have h := isWeakHomotopyEquivalence_inclusion_preimage (startFibration_mem U₁)
    (singleton_subset_iff.2 hy : ({y} : Set Y) ⊆ U₂)
    (ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _)
  exact (preimageHomeomorph U₁ U₂).toHomotopyEquiv.isWeakHomotopyEquivalence.comp h

/-- The starting point of a path from `U₁` to `U₂`. -/
def pathStart (U₁ U₂ : Set Y) : C(PathsFromTo U₁ U₂, U₁) where
  toFun w := ⟨w.1 0, w.2.1⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_eval_const (0 : I)).comp continuous_subtype_val) _

/-- Moving along the paths joins their starting points to their end points. -/
theorem homotopicRel_startFibration (U : Set Y) (y : U) :
    ((ContinuousMap.subtypeVal U).comp (MappingPathSpace.proj (ContinuousMap.subtypeVal U))
      ).HomotopicRel (startFibration U).hom {(startBase y).1} := by
  refine ⟨⟨⟨⟨fun z ↦ z.2.1.2 z.1, by fun_prop⟩, fun x ↦ ?_, fun x ↦ ?_⟩, ?_⟩⟩
  · exact x.2.trans (congrArg _ (MappingPathSpace.proj_apply _ x).symm)
  · exact (startFibration_apply U x).symm
  · rintro t x rfl
    have h (s : I) : (startBase y).1.1.2 s = y := by
      change (MappingPathSpace.incl (ContinuousMap.subtypeVal U) y).1.2 s = y
      rw [MappingPathSpace.incl_val]
      rfl
    refine (h t).trans ((h 0).symm.trans ?_)
    exact (startBase y).1.2.trans (congrArg _ (MappingPathSpace.proj_apply _ _).symm)

omit [Finite N] in
/-- Commutative squares of pointed maps give commutative squares of homotopy groups. -/
theorem map_map_eq_map_map {X W W' Z : Type*} [TopologicalSpace X] [TopologicalSpace W]
    [TopologicalSpace W'] [TopologicalSpace Z] {f : C(X, W)} {g : C(W, Z)} {f' : C(X, W')}
    {g' : C(W', Z)} (h : g.comp f = g'.comp f') {x : X} {w : W} {w' : W'} {z : Z} (hf : f x = w)
    (hg : g w = z) (hf' : f' x = w') (hg' : g' w' = z) (a : HomotopyGroup N X x) :
    HomotopyGroup.map g hg (HomotopyGroup.map f hf a) =
      HomotopyGroup.map g' hg' (HomotopyGroup.map f' hf' a) := by
  rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr h _ _ a

omit [Finite N] in
theorem map_const_class {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] (f : C(X, Z))
    {x : X} {z : Z} (h : f x = z) :
    HomotopyGroup.map (N := N) f h ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ := by
  rw [HomotopyGroup.map_mk, GenLoop.map_const]

/-- **Classes which come from one part of an open cover.** Let `Y = U₁ ∪ U₂` with `U₁` and `U₂`
open, let `U₁ ∩ U₂ → U₁` be `p`-connected and `U₁ ∩ U₂ → U₂` be `q`-connected, and let `n < p + q`.
Let `c : Y → Y'` be a map with `c(U₁) ⊆ V₁` and `c(U₂) ⊆ V₂`, where `V₂` is contractible. If every
class in `πₙ(U₁ ∩ U₂)` which is zero in `πₙ(U₁)` has image zero in `πₙ(V₁ ∩ V₂)`, then `c_*` maps
`πₙ₊₁(Y)` into the image of `πₙ₊₁(V₁)`. -/
theorem exists_map_eq_of_cover [ContractibleSpace V₂] (ho₁ : IsOpen U₁) (ho₂ : IsOpen U₂)
    (hcov : U₁ ∪ U₂ = univ) {p q : ℕ}
    (hp : (ContinuousMap.subtypeVal ((↑) ⁻¹' U₂ : Set U₁)).IsNConnected p)
    (hq : (ContinuousMap.subtypeVal ((↑) ⁻¹' U₁ : Set U₂)).IsNConnected q)
    (hn : Nat.card N < p + q) (c : C(Y, Y')) (h₁ : MapsTo c U₁ V₁) (h₂ : MapsTo c U₂ V₂)
    (y : (U₁ ∩ U₂ : Set Y))
    (hβ : ∀ β : HomotopyGroup N (U₁ ∩ U₂ : Set Y) y,
      HomotopyGroup.map (ContinuousMap.inclusion inter_subset_left) rfl β = ⟦GenLoop.const⟧ →
      HomotopyGroup.map (⟨(h₁.inter_inter h₂).restrict, c.continuous.restrict _⟩ :
        C((U₁ ∩ U₂ : Set Y), (V₁ ∩ V₂ : Set Y'))) rfl β = ⟦GenLoop.const⟧)
    (a : HomotopyGroup (Option N) Y y.1) :
    ∃ b : HomotopyGroup (Option N) V₁ ⟨c y, h₁ y.2.1⟩,
      HomotopyGroup.map (ContinuousMap.subtypeVal V₁) rfl b =
        HomotopyGroup.map c (rfl : c y.1 = c y.1) a := by
  let e : (startFibration U₁).fiber y.1 := startBase ⟨y.1, y.2.1⟩
  let c₁ : C(U₁, V₁) := ⟨h₁.restrict, c.continuous.restrict _⟩
  let cE : C(MappingPathSpace (ContinuousMap.subtypeVal U₁),
      MappingPathSpace (ContinuousMap.subtypeVal V₁)) := MappingPathSpace.map c₁ c rfl
  let sq : CommSq (TopCat.ofHom cE) (startFibration U₁) (startFibration V₁) (TopCat.ofHom c) :=
    ⟨by
      rw [startFibration, startFibration, ← TopCat.ofHom_comp, ← TopCat.ofHom_comp]
      exact congrArg _ (MappingPathSpace.endpoint_comp_map _ _ _)⟩
  let d := fibrationBoundary (startFibration_mem U₁) e a
  have he : fiberToPaths y.1 y.2.2 e = constPath U₁ U₂ y := by
    refine Subtype.ext ?_
    change (MappingPathSpace.incl (ContinuousMap.subtypeVal U₁) ⟨y.1, y.2.1⟩).1.2 = _
    rw [MappingPathSpace.incl_val]
    rfl
  obtain ⟨β, hβd⟩ := (isNConnected_constPath ho₁ ho₂ hcov hp hq hn).map_surjective N le_rfl y
    (HomotopyGroup.map (fiberToPaths y.1 y.2.2) he d)
  -- the class `β` is zero in `U₁`
  have h0 : HomotopyGroup.map (ContinuousMap.inclusion (inter_subset_left : U₁ ∩ U₂ ⊆ U₁)) rfl β =
      ⟦GenLoop.const⟧ := by
    have h1 : HomotopyGroup.map ((startFibration U₁).fiberι y.1).hom
        (TopCat.Hom.fiberι_apply _ _ e) d = ⟦GenLoop.const⟧ :=
      (mem_range_fibrationBoundary_iff (startFibration_mem U₁)).1 ⟨a, rfl⟩
    have h2 : MappingPathSpace.proj (ContinuousMap.subtypeVal U₁) e.1 =
        ContinuousMap.inclusion (inter_subset_left : U₁ ∩ U₂ ⊆ U₁) y := by
      rw [MappingPathSpace.proj_apply]
      change (MappingPathSpace.incl (ContinuousMap.subtypeVal U₁) ⟨y.1, y.2.1⟩).1.1 = _
      rw [MappingPathSpace.incl_val]
      rfl
    have h3 := map_map_eq_map_map (g := pathStart U₁ U₂) (f := fiberToPaths y.1 y.2.2)
      (g' := MappingPathSpace.proj (ContinuousMap.subtypeVal U₁))
      (f' := ((startFibration U₁).fiberι y.1).hom) (ContinuousMap.ext fun x ↦ by
        change _ = MappingPathSpace.proj (ContinuousMap.subtypeVal U₁)
          ((startFibration U₁).fiberι y.1 x)
        rw [TopCat.Hom.fiberι_apply, MappingPathSpace.proj_apply]
        exact Subtype.ext x.1.2) he (rfl : _ = ContinuousMap.inclusion inter_subset_left y)
      (TopCat.Hom.fiberι_apply _ _ e) h2 d
    rw [h1, map_const_class, ← hβd] at h3
    exact (HomotopyGroup.map_comp_apply (pathStart U₁ U₂) _ (constPath U₁ U₂) _ β).symm.trans h3
  -- so the boundary of `c_* a` is zero
  let cP : C(PathsFromTo U₁ U₂, PathsFromTo V₁ V₂) :=
    ⟨fun w ↦ ⟨c.comp w.1, h₁ w.2.1, h₂ w.2.2⟩, by fun_prop⟩
  let c₀ : C((U₁ ∩ U₂ : Set Y), (V₁ ∩ V₂ : Set Y')) :=
    ⟨(h₁.inter_inter h₂).restrict, c.continuous.restrict _⟩
  let j' := fiberToPaths (U₁ := V₁) (c y.1) (h₂ y.2.2)
  let φ := (sq.fiberMap y.1).hom
  have hsq (x : (startFibration U₁).fiber y.1) : j' (φ x) = cP (fiberToPaths y.1 y.2.2 x) := by
    refine Subtype.ext ?_
    change ((sq.fiberMap y.1) x).1.1.2 = c.comp x.1.1.2
    rw [CommSq.fiberMap_apply_coe]
    exact congrArg Prod.snd (MappingPathSpace.map_val c₁ c rfl x.1)
  have hb : cP (constPath U₁ U₂ y) = j' (φ e) := ((hsq e).trans (congrArg cP he)).symm
  have h4 : HomotopyGroup.map j' rfl (HomotopyGroup.map φ rfl d) = ⟦GenLoop.const⟧ := by
    have h1 := map_map_eq_map_map (g := j') (f := φ) (g' := cP)
      (f' := fiberToPaths y.1 y.2.2) (ContinuousMap.ext hsq) rfl rfl he hb d
    have h2 := map_map_eq_map_map (g := cP) (f := constPath U₁ U₂) (g' := constPath V₁ V₂)
      (f' := c₀) rfl rfl hb rfl hb β
    have h3 : HomotopyGroup.map c₀ rfl β = ⟦GenLoop.const⟧ := hβ β h0
    exact h1.trans ((congrArg (HomotopyGroup.map cP hb) hβd).symm.trans
      (h2.trans ((congrArg (HomotopyGroup.map (constPath V₁ V₂) hb) h3).trans
        (map_const_class (constPath V₁ V₂) hb))))
  have h5 := (isWeakHomotopyEquivalence_fiberToPaths (U₁ := V₁) (h₂ y.2.2)).map_bijective N
    ((sq.fiberMap y.1) e)
  have h6 : fibrationBoundary (startFibration_mem V₁) (sq.fiberMap y.1 e)
      (HomotopyGroup.map c rfl a) = ⟦GenLoop.const⟧ :=
    (fibrationBoundary_map sq (startFibration_mem U₁) (startFibration_mem V₁) a).trans
      (h5.1 (h4.trans (map_const_class _ _).symm))
  obtain ⟨z, hz⟩ := (mem_range_homotopyGroupMap_iff_fibrationBoundary_eq
    (startFibration_mem V₁)).2 h6
  -- the class `z` of the total space comes from `V₁`
  let y' : V₁ := ⟨c y.1, h₁ y.2.1⟩
  have hφ : (φ e).1 = (startBase y').1 := by
    refine (CommSq.fiberMap_apply_coe sq y.1 e).trans ?_
    exact DFunLike.congr_fun (MappingPathSpace.map_comp_incl (f := ContinuousMap.subtypeVal U₁)
      (f' := ContinuousMap.subtypeVal V₁) c₁ c rfl) ⟨y.1, y.2.1⟩
  have h7 : MappingPathSpace.proj (ContinuousMap.subtypeVal V₁) (φ e).1 = y' := by
    rw [hφ]
    exact DFunLike.congr_fun (MappingPathSpace.proj_comp_incl (ContinuousMap.subtypeVal V₁)) y'
  refine ⟨HomotopyGroup.map (MappingPathSpace.proj (ContinuousMap.subtypeVal V₁)) h7 z, ?_⟩
  refine (HomotopyGroup.map_comp_apply _ _ _ _ z).trans (Eq.trans ?_ hz)
  exact congrFun (HomotopyGroup.map_eq_of_homotopicRel _ (mem_singleton_iff.2 hφ)
    (homotopicRel_startFibration V₁ y')) z

end TopComb.MooreSpace
