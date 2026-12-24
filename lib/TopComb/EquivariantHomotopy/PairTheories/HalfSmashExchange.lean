module

public import TopComb.EquivariantHomotopy.PairTheories.ConeModels

/-!
# Suspensions and mapping cones of the spaces `E⁺ ∧ Z`

Let `E` be a `K`-space and `Z` a pointed `K`-space. The maps

* `S^m ∧ (E⁺ ∧ Z) → E⁺ ∧ (S^m ∧ Z)`, `s ∧ (e ∧ z) ↦ e ∧ (s ∧ z)` (`TopComb.HalfSmash.sphere`), and
* `C(E⁺ ∧ f) → E⁺ ∧ C(f)`, `[e ∧ x, t] ↦ e ∧ [x, t]` (`TopComb.HalfSmash.cone`)

are bijective pointed `K`-maps. They are homeomorphisms if `E` is locally compact or if the spaces
`Z`, respectively the source and the target of `f`, are compact Hausdorff spaces.

For a subgroup `H` of a finite group `G`, `W = NH/H`, a `W`-space `EW` and a pointed Hausdorff
`G`-space `X` this gives the maps

* `S^m ∧ (EW⁺ ∧ X^H) → EW⁺ ∧ (S^m ∧ X)^H` (`TopComb.weylSphere`), and
* `C(EW⁺ ∧ f^H) → EW⁺ ∧ C(f)^H` (`TopComb.weylCone`),

which identify the exact sequences of the theory `X ↦ ω_nᵂ(EW⁺ ∧ X^H)` of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 153, with sequences of stable homotopy groups of `W`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint

namespace TopComb

/-- The product of a quotient map `q : A → B` with the identity of `E` is a quotient map if `E` is
locally compact, or if `A` is compact and `B` is a Hausdorff space. -/
theorem isQuotientMap_id_prodMap {E A B : Type*} [TopologicalSpace E] [TopologicalSpace A]
    [TopologicalSpace B] {q : A → B} (hq : IsQuotientMap q)
    (h : LocallyCompactSpace E ∨ CompactSpace A ∧ T2Space B) :
    IsQuotientMap (Prod.map (id : E → E) q) := by
  rcases h with h | ⟨h, h'⟩
  · exact (Homeomorph.prodComm B E).isQuotientMap.comp
      ((hq.prodMap_id_of_locallyCompact (C := E)).comp (Homeomorph.prodComm E A).isQuotientMap)
  · have h1 : IsProperMap (Prod.map (id : E → E) q) :=
      isProperMap_id.prodMap hq.continuous.isProperMap
    exact h1.isClosedMap.isQuotientMap h1.continuous (Function.surjective_id.prodMap hq.surjective)

theorem locallyCompactSpace_addBasepoint (E : Type*) [TopologicalSpace E] [LocallyCompactSpace E] :
    LocallyCompactSpace (AddBasepoint E) :=
  have h : LocallyCompactSpace (E ⊕ Unit) := by
    refine ⟨fun z U hU ↦ ?_⟩
    rcases z with e | u
    · obtain ⟨s, hs, hsU, hc⟩ := local_compact_nhds
        ((continuous_inl (Y := Unit)).continuousAt.preimage_mem_nhds hU)
      exact ⟨Sum.inl '' s, (IsOpenEmbedding.inl.image_mem_nhds).2 hs, image_subset_iff.2 hsU,
        hc.image continuous_inl⟩
    · refine ⟨{.inr u}, ?_, singleton_subset_iff.2 (mem_of_mem_nhds hU), isCompact_singleton⟩
      have h1 := (IsOpenEmbedding.inr (X := E)).isOpenMap.image_mem_nhds
        (mem_nhds_discrete.2 (mem_singleton u))
      rwa [image_singleton] at h1
  h

/-! ### The exchange maps -/

namespace HalfSmash

variable {K : Type*} [Group K] (E : Type*) [TopologicalSpace E] [MulAction K E]

section Map

variable {X Y : Type*} [TopologicalSpace X] [MulAction K X] {x₀ : X} [TopologicalSpace Y]
  [MulAction K Y] {y₀ : Y} (hx₀ : ∀ g : K, g • x₀ = x₀) (hy₀ : ∀ g : K, g • y₀ = y₀)

/-- The map `E⁺ ∧ X → E⁺ ∧ Y` of a homeomorphism is a homeomorphism. -/
theorem isHomeomorph_smashMap (f : PointedEquivariantMap K X Y x₀ y₀) (hf : IsHomeomorph f.1) :
    IsHomeomorph (smashMap (AddBasepoint.smul_base (Z := E)) hx₀ hy₀ f).1 := by
  let h := hf.homeomorph
  have h1 : ∀ x, h.symm (f.1 x) = x := h.symm_apply_apply
  have h2 : ∀ y, f.1 (h.symm y) = y := h.apply_symm_apply
  let k : C(HalfSmash E hy₀, HalfSmash E hx₀) := smashFun hy₀ hx₀ (.id _) (h.symm : C(Y, X)) rfl
    ((congrArg h.symm f.2.symm).trans (h1 x₀))
  refine Homeomorph.isHomeomorph ⟨⟨(smashMap (AddBasepoint.smul_base (Z := E)) hx₀ hy₀ f).1, k,
    fun z ↦ ?_, fun z ↦ ?_⟩, ContinuousMap.continuous _, k.continuous⟩
  · induction z using Smash.mk_induction with
    | h e x => exact congrArg (Smash.mk e) (h1 x)
  · induction z using Smash.mk_induction with
    | h e y => exact congrArg (Smash.mk e) (h2 y)

end Map

section Sphere

variable {Z : Type*} [TopologicalSpace Z] [MulAction K Z] {z₀ : Z} (hz₀ : ∀ g : K, g • z₀ = z₀)
  (m : ℕ)

/-- **The pointed map** `S^m ∧ (E⁺ ∧ Z) → E⁺ ∧ (S^m ∧ Z)`, `s ∧ (e ∧ z) ↦ e ∧ (s ∧ z)`. -/
def sphere : PointedEquivariantMap K (RepSuspension K (TrivialRep K m) (HalfSmash.fix E hz₀))
    (HalfSmash E (trivialBase m hz₀)) Smash.base Smash.base :=
  Smash.desc onePoint_smul_infty (HalfSmash.fix E hz₀) (HalfSmash.fix E (trivialBase m hz₀))
    (fun s ↦ smashFun hz₀ (trivialBase m hz₀) (.id (AddBasepoint E))
      ⟨fun z ↦ Smash.mk s z, Collapse.continuous_mk.comp (.prodMk_right s)⟩ rfl (Smash.mk_right s))
    (AdjunctionSpace.continuous_prod_iff.2 ⟨Collapse.continuous_mk.comp
      ((continuous_fst.comp continuous_snd).prodMk (Collapse.continuous_mk.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))), continuous_const⟩)
    (fun g s u ↦ by
      induction u using Smash.mk_induction with
      | h e z => rfl)
    (fun u ↦ by
      induction u using Smash.mk_induction with
      | h e z => exact (congrArg (Smash.mk e) (Smash.mk_left z)).trans (Smash.mk_right e))
    fun _ ↦ rfl

theorem sphere_mk (s : OnePoint (TrivialRep K m)) (e : AddBasepoint E) (z : Z) :
    (sphere E hz₀ m).1 (Smash.mk s (Smash.mk e z)) = Smash.mk e (Smash.mk s z) := rfl

/-- The map `S^m ∧ (E⁺ ∧ Z) → E⁺ ∧ (S^m ∧ Z)` is a homeomorphism if `E` is locally compact or if `Z`
is a compact Hausdorff space. -/
theorem isHomeomorph_sphere (h : LocallyCompactSpace E ∨ CompactSpace Z ∧ T2Space Z) :
    IsHomeomorph (sphere E hz₀ m).1 := by
  have h1 : LocallyCompactSpace (AddBasepoint E) ∨ CompactSpace (OnePoint (TrivialRep K m) × Z) ∧
      T2Space (RepSuspension K (TrivialRep K m) hz₀) :=
    h.imp (fun h ↦ @locallyCompactSpace_addBasepoint E _ h) fun ⟨_, _⟩ ↦
      ⟨inferInstance, Smash.t2Space _ _⟩
  have hq := isQuotientMap_id_prodMap (E := AddBasepoint E)
    (Smash.isCollapse_mk (onePoint_smul_infty (G := K) (X := TrivialRep K m)) hz₀).isQuotientMap h1
  let F (e : AddBasepoint E) : C(RepSuspension K (TrivialRep K m) hz₀,
      RepSuspension K (TrivialRep K m) (HalfSmash.fix E hz₀)) :=
    smashFun hz₀ (HalfSmash.fix E hz₀) (.id _) ⟨fun z ↦ Smash.mk e z,
      Collapse.continuous_mk.comp (.prodMk_right e)⟩ rfl (Smash.mk_right e)
  have hF : Continuous fun p : AddBasepoint E × RepSuspension K (TrivialRep K m) hz₀ ↦ F p.1 p.2 :=
    hq.continuous_iff.2 (Collapse.continuous_mk.comp ((continuous_fst.comp continuous_snd).prodMk
      (Collapse.continuous_mk.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
  let k := Smash.desc (AddBasepoint.smul_base (Z := E)) (trivialBase m hz₀)
    (trivialBase m (HalfSmash.fix E hz₀)) (fun e ↦ F e) hF
    (fun g e u ↦ by
      induction u using Smash.mk_induction with
      | h s z => rfl)
    (fun u ↦ by
      induction u using Smash.mk_induction with
      | h s z => exact (congrArg (Smash.mk s) (Smash.mk_left z)).trans (Smash.mk_right s))
    fun _ ↦ rfl
  refine Homeomorph.isHomeomorph ⟨⟨(sphere E hz₀ m).1, k.1, fun z ↦ ?_, fun z ↦ ?_⟩,
    ContinuousMap.continuous _, k.1.continuous⟩
  · induction z using Smash.mk_induction with
    | h s u =>
      induction u using Smash.mk_induction with
      | h e z => rfl
  · induction z using Smash.mk_induction with
    | h e u =>
      induction u using Smash.mk_induction with
      | h s z => rfl

end Sphere

section Cone

variable {X Y : Type*} [TopologicalSpace X] [MulAction K X] {x₀ : X} [TopologicalSpace Y]
  [MulAction K Y] {y₀ : Y} (hx₀ : ∀ g : K, g • x₀ = x₀) (hy₀ : ∀ g : K, g • y₀ = y₀)
  (f : PointedEquivariantMap K X Y x₀ y₀)

/-- The map `E⁺ ∧ X → E⁺ ∧ C(f)`, `e ∧ x ↦ e ∧ [x, t]`, for `t ∈ [0, 1]`. -/
def coneFun (t : I) : C(HalfSmash E hx₀, HalfSmash E (MappingCone.smul_base hx₀ f)) :=
  smashFun hx₀ (MappingCone.smul_base hx₀ f) (.id (AddBasepoint E))
    ⟨fun x ↦ MappingCone.cone hx₀ f x t, (MappingCone.continuous_cone hx₀ f).comp
      (.prodMk_left t)⟩ rfl (MappingCone.cone_pt hx₀ f t)

theorem continuous_coneFun : Continuous fun p : I × HalfSmash E hx₀ ↦ coneFun E hx₀ f p.1 p.2 := by
  refine AdjunctionSpace.continuous_prod_iff.2 ⟨?_, continuous_const⟩
  exact Collapse.continuous_mk.comp ((continuous_fst.comp continuous_snd).prodMk
    ((MappingCone.continuous_cone hx₀ f).comp ((continuous_snd.comp continuous_snd).prodMk
      continuous_fst)))

/-- **The pointed map** `C(E⁺ ∧ f) → E⁺ ∧ C(f)`, `[e ∧ x, t] ↦ e ∧ [x, t]`. -/
def cone : PointedEquivariantMap K
    (MappingCone (HalfSmash.fix E hx₀) (smashMap (AddBasepoint.smul_base (Z := E)) hx₀ hy₀ f))
    (HalfSmash E (MappingCone.smul_base hx₀ f)) (MappingCone.base _ _) Smash.base :=
  MappingCone.desc _ _ (fun u t ↦ coneFun E hx₀ f t u)
    (smashMap (AddBasepoint.smul_base (Z := E)) hy₀ (MappingCone.smul_base hx₀ f)
      (MappingCone.incl hx₀ f)).1
    (fun u ↦ by
      induction u using Smash.mk_induction with
      | h e x =>
        exact (congrArg (Smash.mk e) (MappingCone.cone_zero hx₀ f x)).trans (Smash.mk_right e))
    (fun _ ↦ rfl)
    (fun u ↦ by
      induction u using Smash.mk_induction with
      | h e x => exact congrArg (Smash.mk e) (MappingCone.cone_one hx₀ f x))
    ((continuous_coneFun E hx₀ f).comp continuous_swap)
    (ContinuousMap.continuous _)
    (fun g u t ↦ by
      induction u using Smash.mk_induction with
      | h e x => rfl)
    (fun g u ↦ EquivariantMap.map_smul _ g u) rfl

theorem cone_mk (e : AddBasepoint E) (x : X) (t : I) :
    (cone E hx₀ hy₀ f).1 (MappingCone.cone _ _ (Smash.mk e x) t) =
      Smash.mk e (MappingCone.cone hx₀ f x t) := rfl

/-- The map `C(E⁺ ∧ f) → E⁺ ∧ C(f)` is a homeomorphism if `E` is locally compact or if `f` is a map
of compact Hausdorff spaces. -/
theorem isHomeomorph_cone (h : LocallyCompactSpace E ∨
      (CompactSpace X ∧ T2Space X) ∧ CompactSpace Y ∧ T2Space Y) :
    IsHomeomorph (cone E hx₀ hy₀ f).1 := by
  have h1 : LocallyCompactSpace (AddBasepoint E) ∨ CompactSpace (ConeCylinder X ⊕ Y) ∧
      T2Space (MappingCone hx₀ f) :=
    h.imp (fun h ↦ @locallyCompactSpace_addBasepoint E _ h) fun ⟨⟨_, _⟩, _, _⟩ ↦
      have : CompactSpace (ConeCylinder X) := inferInstanceAs (CompactSpace (X × I))
      ⟨inferInstance, MappingCone.t2Space hx₀ f⟩
  have hq := isQuotientMap_id_prodMap (E := AddBasepoint E) (AdjunctionSpace.isQuotientMap_mk
    (A := ConeCylinder.ends x₀) (f := ConeCylinder.glue f)) h1
  let D := MappingCone (HalfSmash.fix E hx₀)
    (smashMap (AddBasepoint.smul_base (Z := E)) hx₀ hy₀ f)
  let F (e : AddBasepoint E) : MappingCone hx₀ f → D :=
    MappingCone.lift hx₀ f (fun x t ↦ MappingCone.cone _ _ (Smash.mk e x) t)
      (fun y ↦ (MappingCone.incl _ _).1 (Smash.mk e y))
      (fun x ↦ (MappingCone.cone_zero _ _ _).trans
        (congrArg (MappingCone.incl _ _).1 (Smash.mk_right e)).symm)
      (fun t ↦ ((congrArg (MappingCone.cone _ _ · t) (Smash.mk_right e)).trans
        (MappingCone.cone_pt _ _ t)).trans
          (congrArg (MappingCone.incl _ _).1 (Smash.mk_right e)).symm)
      fun x ↦ MappingCone.cone_one _ _ _
  have hF : Continuous fun p : AddBasepoint E × MappingCone hx₀ f ↦ F p.1 p.2 := by
    refine hq.continuous_iff.2 (continuous_prod_sum_iff.2 ⟨?_, ?_⟩)
    · exact (MappingCone.continuous_cone _ _).comp ((Collapse.continuous_mk.comp
        (continuous_fst.prodMk ((continuous_fst (X := X) (Y := I)).comp continuous_snd))).prodMk
          ((continuous_snd (X := X) (Y := I)).comp continuous_snd))
    · exact (MappingCone.incl _ _).1.continuous.comp (Collapse.continuous_mk.comp continuous_id)
  let k := Smash.desc (AddBasepoint.smul_base (Z := E)) (MappingCone.smul_base hx₀ f)
    (MappingCone.smul_base _ _) F hF
    (fun g e u ↦ by
      induction u using MappingCone.induction with
      | hcone x t => rfl
      | hincl y => rfl)
    (fun u ↦ by
      induction u using MappingCone.induction with
      | hcone x t =>
        exact (congrArg (MappingCone.cone _ _ · t) (Smash.mk_left x)).trans
          (MappingCone.cone_pt _ _ t)
      | hincl y => exact congrArg (MappingCone.incl _ _).1 (Smash.mk_left y))
    fun e ↦ congrArg (MappingCone.incl _ _).1 (Smash.mk_right e)
  refine Homeomorph.isHomeomorph ⟨⟨(cone E hx₀ hy₀ f).1, k.1, fun z ↦ ?_, fun z ↦ ?_⟩,
    ContinuousMap.continuous _, k.1.continuous⟩
  · induction z using MappingCone.induction with
    | hcone u t =>
      induction u using Smash.mk_induction with
      | h e x => rfl
    | hincl u =>
      induction u using Smash.mk_induction with
      | h e y => rfl
  · induction z using Smash.mk_induction with
    | h e u =>
      induction u using MappingCone.induction with
      | hcone x t => rfl
      | hincl y => rfl

end Cone

end HalfSmash

end TopComb
