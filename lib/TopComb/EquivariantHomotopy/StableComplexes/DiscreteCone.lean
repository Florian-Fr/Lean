module

public import TopComb.EquivariantHomotopy.StableComplexes.Vanishing
public import TopComb.EquivariantHomotopy.StableSplitting.ConeModel

/-!
# The mapping cone of a map from a discrete `G`-set

Let `G` be a finite group, `i : S → X` a `G`-map from a discrete `G`-set to a Hausdorff `G`-space
such that each point of `X^H` is the image of a point of `S^H`, for all subgroups `H`; for example
`S` can be the space `X` with the discrete topology (`TopComb.DiscreteCopy`).
The mapping cone `C` of `S⁺ → X⁺` is a Hausdorff space, its fixed point sets are path connected,
and the base point is well pointed. Therefore `ω₀ᴳ(S⁰; C) = 0`, and the exact sequence of the
mapping cone gives a surjective homomorphism `ω₀ᴳ(S⁰; S⁺) → ω₀ᴳ(S⁰; X⁺)`
(`TopComb.StableClasses.surjective_plusHom_of_discrete`).
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti unitInterval

namespace TopComb

/-! ### The discrete copy of a space -/

/-- The set `X` with the discrete topology. -/
def DiscreteCopy (X : Type*) : Type _ := X

namespace DiscreteCopy

variable (X : Type*)

instance : TopologicalSpace (DiscreteCopy X) := ⊥

instance : DiscreteTopology (DiscreteCopy X) := ⟨rfl⟩

instance {G : Type*} [Group G] [MulAction G X] : MulAction G (DiscreteCopy X) :=
  inferInstanceAs (MulAction G X)

/-- The identity map from the discrete copy of `X` to `X`. -/
def toSpace (G : Type*) [Group G] [MulAction G X] [TopologicalSpace X] :
    EquivariantMap G (DiscreteCopy X) X :=
  ⟨⟨fun x ↦ x, continuous_of_discreteTopology⟩, fun _ _ ↦ rfl⟩

end DiscreteCopy

/-! ### The cone -/

variable {G : Type*} [Group G] {S X : Type*} [TopologicalSpace S] [DiscreteTopology S]
  [MulAction G S] [TopologicalSpace X] [MulAction G X] (i : EquivariantMap G S X)

/-- The mapping cone of `i⁺ : S⁺ → X⁺`. -/
abbrev PlusCone : Type _ :=
  MappingCone (AddBasepoint.smul_base (G := G) (Z := S)) (AddBasepoint.map i)

namespace PlusCone

/-- The base point of the cone. -/
abbrev pt : PlusCone i := MappingCone.base _ _

section Lift

variable {Z : Type*} (p : S → I → Z) (q : X → Z) (b : Z) (h0 : ∀ s, p s 0 = b)
  (h1 : ∀ s, p s 1 = q (i s))

/-- The function on the cone given by functions on `S × [0, 1]` and `X`. -/
def lift : PlusCone i → Z :=
  MappingCone.lift _ _ (fun x t ↦ Sum.elim (fun s ↦ p s t) (fun _ ↦ b) x)
    (Sum.elim q fun _ ↦ b) (fun x ↦ by rcases x with s | s; exacts [h0 s, rfl]) (fun _ ↦ rfl)
    fun x ↦ by rcases x with s | s; exacts [h1 s, rfl]

theorem continuous_lift [TopologicalSpace Z] (hp : ∀ s, Continuous (p s)) (hq : Continuous q) :
    Continuous (lift i p q b h0 h1) := by
  refine MappingCone.continuous_lift _ _ _ _ _ ?_ (hq.sumElim continuous_const)
  refine (Homeomorph.sumProdDistrib (X := S) (Y := Unit) (Z := I)).symm.isQuotientMap
    |>.continuous_iff.2 (continuous_sum_dom.2 ⟨?_, continuous_const⟩)
  exact continuous_prod_of_discrete_left.2 hp

end Lift

omit [DiscreteTopology S] in
/-- A point of the cone is the base point, a point `[s, t]` with `0 < t < 1`, or a point of `X`. -/
@[elab_as_elim]
theorem induction {i : EquivariantMap G S X} {P : PlusCone i → Prop} (hb : P (pt i))
    (hc : ∀ s (t : I), 0 < t → t < 1 → P (MappingCone.cone _ _ (Sum.inl s) t))
    (hx : ∀ x : X, P ((MappingCone.incl _ (AddBasepoint.map i)).1 (Sum.inl x))) (z) : P z := by
  induction z using MappingCone.induction with
  | hcone y t =>
    rcases y with s | ⟨⟩
    · rcases eq_or_ne t 0 with rfl | h0
      · rwa [MappingCone.cone_zero]
      rcases eq_or_ne t 1 with rfl | h1
      · rw [MappingCone.cone_one]
        exact hx _
      exact hc s t (unitInterval.pos_iff_ne_zero.2 h0) (unitInterval.lt_one_iff_ne_one.2 h1)
    · rwa [MappingCone.cone_pt]
  | hincl y =>
    rcases y with x | ⟨⟩
    exacts [hx x, hb]

/-- The height on the cone: `[s, t] ↦ t`, and `x ↦ 1` for `x ∈ X`. -/
def height : C(PlusCone i, I) :=
  ⟨lift i (fun _ t ↦ t) (fun _ ↦ 1) 0 (fun _ ↦ rfl) fun _ ↦ rfl,
    continuous_lift i _ _ _ _ _ (fun _ ↦ continuous_id) continuous_const⟩

theorem height_cone (s : S) (t : I) : height i (MappingCone.cone _ _ (Sum.inl s) t) = t := rfl

theorem height_incl (x : X) : height i ((MappingCone.incl _ _).1 (Sum.inl x)) = 1 := rfl

theorem height_pt : height i (pt i) = 0 := rfl

theorem height_eq_zero_iff (z : PlusCone i) : height i z = 0 ↔ z ∈ ({pt i} : Set (PlusCone i)) := by
  constructor
  · intro h
    induction z using PlusCone.induction with
    | hb => rfl
    | hc s t h0 _ => exact absurd h h0.ne'
    | hx x => exact absurd h one_ne_zero
  · rintro rfl
    rfl

/-- The cone is a Hausdorff space. -/
instance [T2Space X] : T2Space (PlusCone i) := by
  classical
  -- the open set of the points `[s, t]`, `t > 0`, over an open set `U` of `X`
  let O (U : Set X) : PlusCone i → Prop :=
    lift i (fun s t ↦ 0 < t ∧ i s ∈ U) (· ∈ U) False (fun _ ↦ by simp) fun _ ↦ by simp
  have hO (U : Set X) (hU : IsOpen U) : IsOpen {z | O U z} := continuous_Prop.1
    (continuous_lift i _ _ _ _ _ (fun s ↦ continuous_Prop.2 (by
      by_cases h : i s ∈ U
      · simpa [h] using isOpen_lt continuous_const continuous_id
      · simp [h])) (continuous_Prop.2 hU))
  have hd (U V : Set X) (h : Disjoint U V) : Disjoint {z | O U z} {z | O V z} := by
    refine disjoint_left.2 fun z hz hz' ↦ ?_
    induction z using PlusCone.induction with
    | hb => exact hz
    | hc s t _ _ => exact disjoint_left.1 h hz.2 hz'.2
    | hx x => exact disjoint_left.1 h hz hz'
  refine ⟨fun z w hzw ↦ ?_⟩
  by_cases h : height i z = height i w
  swap
  · exact separated_by_continuous (height i).continuous h
  -- the separation of the points `[s, t]` and `[s', t]`
  have hcone (s s' : S) (t : I) (h0 : 0 < t) (h1 : t < 1) (hs : s ≠ s') :
      ∃ U V : Set (PlusCone i), IsOpen U ∧ IsOpen V ∧ MappingCone.cone _ _ (Sum.inl s) t ∈ U ∧
        MappingCone.cone _ _ (Sum.inl s') t ∈ V ∧ Disjoint U V := by
    let v : PlusCone i → ℝ := lift i (fun a t ↦ if a = s then t * (1 - t) else 0) (fun _ ↦ 0) 0
      (fun _ ↦ by simp) fun _ ↦ by simp
    have hv : Continuous v := continuous_lift i _ _ _ _ _ (fun a ↦ by
      by_cases h : a = s
      · simp only [h, ite_true]
        fun_prop
      · simp only [h, ite_false]
        fun_prop) continuous_const
    refine separated_by_continuous hv ?_
    have h2 : v (MappingCone.cone _ _ (Sum.inl s) t) = t * (1 - t) := ite_eq_left rfl
    have h3 : v (MappingCone.cone _ _ (Sum.inl s') t) = 0 := ite_eq_right hs.symm
    rw [h2, h3]
    exact (mul_pos (show (0 : ℝ) < t from h0) (sub_pos.2 (show (t : ℝ) < 1 from h1))).ne'
  induction z using PlusCone.induction with
  | hb => exact absurd ((height_eq_zero_iff i w).1 h.symm).symm hzw
  | hc s t h0 h1 =>
    induction w using PlusCone.induction with
    | hb => exact absurd h h0.ne'
    | hc s' t' _ _ =>
      obtain rfl : t = t' := h
      exact hcone s s' t h0 h1 fun h ↦ hzw (h ▸ rfl)
    | hx x => exact absurd h h1.ne
  | hx x =>
    induction w using PlusCone.induction with
    | hb => exact absurd h one_ne_zero
    | hc s' t' _ h1 => exact absurd h h1.ne'
    | hx x' =>
      obtain ⟨U, V, hU, hV, hx, hx', hUV⟩ := t2_separation fun h : x = x' ↦ hzw (h ▸ rfl)
      exact ⟨_, _, hO U hU, hO V hV, hx, hx', hd U V hUV⟩

/-! ### The base point -/

/-- The function `(r, t) ↦ max(0, t - r (1 - t))`. -/
def shrink (r t : I) : I := projIcc 0 1 zero_le_one ((t : ℝ) - r * (1 - t))

theorem continuous_shrink : Continuous fun p : I × I ↦ shrink p.1 p.2 :=
  continuous_projIcc.comp (by fun_prop)

theorem shrink_one_right (r : I) : shrink r 1 = 1 :=
  projIcc_of_right_le _ (by simp)

theorem shrink_zero_right (r : I) : shrink r 0 = 0 :=
  projIcc_of_le_left _ (by simpa using r.2.1)

theorem shrink_zero_left (t : I) : shrink 0 t = t := by
  rw [shrink, Icc.coe_zero, zero_mul, sub_zero, projIcc_val]

/-- The deformation `([s, t], r) ↦ [s, max(0, t - r (1 - t))]` of the cone. -/
def deform (r : I) : PlusCone i → PlusCone i :=
  MappingCone.lift _ _ (fun x t ↦ MappingCone.cone _ _ x (shrink r t)) (MappingCone.incl _ _).1
    (fun x ↦ by rw [shrink_zero_right, MappingCone.cone_zero]; rfl)
    (fun t ↦ by rw [MappingCone.cone_pt]; rfl)
    fun x ↦ by rw [shrink_one_right, MappingCone.cone_one]

omit [DiscreteTopology S] in
theorem continuous_deform : Continuous fun p : I × PlusCone i ↦ deform i p.1 p.2 :=
  (MappingCone.continuous_prod_iff _ _).2 ⟨(MappingCone.continuous_cone _ _).comp
    ((continuous_fst.comp continuous_snd).prodMk (continuous_shrink.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))),
    (MappingCone.incl _ _).1.continuous.comp continuous_snd⟩

omit [DiscreteTopology S] in
theorem deform_smul (r : I) (g : G) (z : PlusCone i) : deform i r (g • z) = g • deform i r z := by
  induction z using MappingCone.induction with
  | hcone x t => rfl
  | hincl y => rfl

/-- The base point of the cone is an NDR. -/
def ndrPair : NDRPair ({pt i} : Set (PlusCone i)) where
  control := ⟨fun z ↦ projIcc 0 1 zero_le_one (2 * (height i z : ℝ)),
    continuous_projIcc.comp (by fun_prop)⟩
  control_eq_zero_iff z := by
    rw [← height_eq_zero_iff]
    refine projIcc_eq_zero.trans ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by simp [h]⟩
    have h1 := (height i z).2.1
    exact (show (height i z : ℝ) = 0 by linarith)
  deformation := ⟨_, continuous_deform i⟩
  deformation_zero z := by
    induction z using MappingCone.induction with
    | hcone x t => exact congrArg (MappingCone.cone _ _ x) (shrink_zero_left t)
    | hincl y => rfl
  deformation_of_mem r z hz := by
    obtain rfl : z = pt i := hz
    rfl
  deformation_one_mem {z} hz := by
    have hz' : 2 * (height i z : ℝ) < 1 := by
      by_contra h
      exact absurd (projIcc_of_right_le zero_le_one (not_lt.1 h)) hz.ne
    induction z using PlusCone.induction with
    | hb => rfl
    | hc s t _ _ =>
      rw [height_cone] at hz'
      have h : shrink 1 t = 0 := projIcc_of_le_left _ (by rw [Icc.coe_one]; linarith)
      exact (congrArg (MappingCone.cone _ _ (Sum.inl s)) h).trans (MappingCone.cone_zero _ _ _)
    | hx x =>
      rw [height_incl, Icc.coe_one] at hz'
      norm_num at hz'

/-- The base point of the fixed point sets of the cone has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty (H : Subgroup G) :
    HasHomotopyExtensionProperty ({fixedBase H (MappingCone.smul_base _ (AddBasepoint.map i))} :
      Set (MulAction.fixedPoints H (PlusCone i))) := by
  have hY (r : I) (z : PlusCone i) (hz : z ∈ MulAction.fixedPoints H (PlusCone i)) :
      (ndrPair i).deformation (r, z) ∈ MulAction.fixedPoints H (PlusCone i) := fun k ↦
    (deform_smul i r (k : G) z).symm.trans (congrArg (deform i r) (hz k))
  have h := ((ndrPair i).restrict hY).hasHomotopyExtensionProperty
  convert h using 1
  ext z
  exact Subtype.ext_iff

omit [DiscreteTopology S] in
/-- The fixed point sets of the cone are path connected. -/
theorem pathConnectedSpace (H : Subgroup G)
    (hi : ∀ x : X, (∀ k ∈ H, k • x = x) → ∃ s : S, (∀ k ∈ H, k • s = s) ∧ i s = x) :
    PathConnectedSpace (MulAction.fixedPoints H (PlusCone i)) := by
  refine isPathConnected_iff_pathConnectedSpace.1 ⟨pt i, fun k ↦ MappingCone.smul_base _ _ _,
    fun {z} hz ↦ ?_⟩
  have key (x : AddBasepoint S) (t : I) (hx : ∀ k ∈ H, k • x = x) :
      JoinedIn (MulAction.fixedPoints H (PlusCone i)) (pt i) (MappingCone.cone _ _ x t) := by
    refine ⟨⟨⟨fun r ↦ MappingCone.cone _ _ x (r * t), (MappingCone.continuous_cone _ _).comp
      (continuous_const.prodMk (continuous_id.mul continuous_const))⟩, ?_, ?_⟩, fun r k ↦ ?_⟩
    · change MappingCone.cone _ _ x (0 * t) = _
      rw [zero_mul, MappingCone.cone_zero]
    · change MappingCone.cone _ _ x (1 * t) = _
      rw [one_mul]
    · exact congrArg (MappingCone.cone _ _ · (r * t)) (hx k k.2)
  rcases MappingCone.fixed_cases (J := H) (z := z) fun k hk ↦ hz ⟨k, hk⟩ with
    ⟨x, t, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · exact key x t hx
  · rcases y with x | ⟨⟩
    · obtain ⟨s, hs, rfl⟩ := hi x fun k hk ↦ Sum.inl_injective (hy k hk)
      have h := key (Sum.inl s) 1 fun k hk ↦ congrArg Sum.inl (hs k hk)
      rwa [MappingCone.cone_one] at h
    · exact JoinedIn.refl fun k ↦ MappingCone.smul_base _ _ _

end PlusCone

/-! ### Surjectivity -/

namespace StableClasses

/-- **Each element of** `ω₀ᴳ(S⁰; X⁺)` **comes from** `ω₀ᴳ(S⁰; S⁺)`, for a `G`-map `i : S → X` from a
discrete `G`-set to a Hausdorff `G`-space such that `S^H → X^H` is surjective for all subgroups `H`
of the finite group `G`. -/
theorem surjective_plusHom_of_discrete [Finite G] [T2Space X] [ContinuousConstSMul G X]
    (hi : ∀ (H : Subgroup G) (x : X), (∀ k ∈ H, k • x = x) →
      ∃ s : S, (∀ k ∈ H, k • s = s) ∧ i s = x) :
    Function.Surjective (plusHom i) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hS : ContinuousConstSMul G S := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have h2 : ContinuousConstSMul G (AddBasepoint S) := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have h3 : ContinuousConstSMul G (AddBasepoint X) := ⟨fun g ↦ continuous_sum_dom.2
    ⟨continuous_inl.comp (continuous_const_smul g),
      (continuous_const (y := (Sum.inr () : AddBasepoint X)))⟩⟩
  have h4 : ContinuousConstSMul G (PlusCone i) := MappingCone.continuousConstSMul _ _
  have h5 : ContinuousSMul G (PlusCone i) := continuousSMul_of_discreteTopology G _
  intro z
  refine (exact_right (AddBasepoint.map i) z).1 ?_
  exact eq_zero_of_pathConnected _ (PlusCone.hasHomotopyExtensionProperty i)
    (fun H ↦ PlusCone.pathConnectedSpace i H (hi H)) _

end StableClasses

end TopComb
