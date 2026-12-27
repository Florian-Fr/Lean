module

public import TopComb.EquivariantGoreskyMacPherson.ChainPushing

/-!
# The components of the cohomology of a union of subspaces

Let `W` be a system of subspaces of `V`, indexed by a finite lattice `L` with `W ⊤ = V`, and let
`U` be the union of the `W a`, `a < ⊤`, and `U_x ⊆ U`, for `x ∈ L`, the union of the `W a` with
`x ≤ a < ⊤`. The cone model of the system splits `Ȟⁿ(V⁺, U⁺; M)` into the components
`component z`, `z ∈ L` (`TopComb.FlatSystem.bijective_component`). A class is mapped to zero in
`Ȟⁿ(V⁺, U_x⁺; M)` if and only if its components at all `z ≥ x` vanish
(`TopComb.FlatSystem.flatRestrict_eq_zero_iff`).

The classes of `Ȟⁿ(V⁺, U_x⁺; M)` that are mapped to zero in `Ȟⁿ(V⁺, U_y⁺; M)` for all `y > x` form
the submodule `flatKernel x`. It is defined without choices, and it is isomorphic to the component
at `x` (`TopComb.FlatSystem.bijective_component_flatKernel`). The group `Ȟⁿ(V⁺, U⁺; M)` is the
product of the modules `flatKernel x` (`TopComb.FlatSystem.exists_equiv_pi_flatKernel`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory
open scoped OnePoint

namespace TopComb.FlatSystem

open Cech EquivariantGM

variable {L V : Type} [Lattice L] [Fintype L] [OrderTop L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : FlatSystem L V) [TopologicalSpace L]
  [DiscreteTopology L] {R : Type} [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- The cohomology of `V⁺` relative to the union of the subspaces `W a`, `a ∈ G`, and `∞`. -/
abbrev PairClasses (G : Set L) : ModuleCat.{0} R :=
  cohomology PUnit.{1} (OnePoint V) (A.unionPart G) M n

/-- The cohomology of the piece of the model over `z`, relative to the part over `G`. -/
abbrev PieceClasses (z : L) (G : Set L) : ModuleCat.{0} R :=
  cohomology PUnit.{1} (A.fibre z) (Subtype.val ⁻¹' A.part G) M n

omit [FiniteDimensional ℝ V] [TopologicalSpace L] [DiscreteTopology L] [OrderTop L] [Fintype L] in
variable {A} in
theorem mapsTo_id_unionPart {G G' : Set L} (h : G' ⊆ G) :
    MapsTo (ContinuousMap.id (OnePoint V)) (A.unionPart G') (A.unionPart G) :=
  A.unionPart_mono h

/-- The restriction to a smaller union of subspaces. -/
def flatRestrict {G G' : Set L} (h : G' ⊆ G) : A.PairClasses M n G →ₗ[R] A.PairClasses M n G' :=
  pairPull M n (ContinuousMap.id _) (mapsTo_id_unionPart h)

/-- The map from the piece of the model over `z` to the one-point compactification of `V`. -/
def fibreMap (z : L) : C(A.fibre z, OnePoint V) :=
  ⟨fun p => A.toOnePoint p.1, A.continuous_toOnePoint.comp continuous_subtype_val⟩

omit [DiscreteTopology L] [OrderTop L] in
theorem mapsTo_fibreMap (z : L) (G : Set L) :
    MapsTo (A.fibreMap z) (Subtype.val ⁻¹' A.part G) (A.unionPart G) :=
  fun _ hp => A.mapsTo_part G hp

/-- **The component** at `z` of a class of the pair `(V⁺, U_G⁺)`. -/
def component (G : Set L) (z : L) : A.PairClasses M n G →ₗ[R] A.PieceClasses M n z G :=
  pairPull M n (A.fibreMap z) (A.mapsTo_fibreMap z G)

/-- The restriction to a smaller part, for the piece of the model over `z`. -/
def pieceRestrict (z : L) {G G' : Set L} (h : G' ⊆ G) :
    A.PieceClasses M n z G →ₗ[R] A.PieceClasses M n z G' :=
  pairPull M n (ContinuousMap.id _) fun _ hp => A.part_mono h hp

variable {M n}

omit [DiscreteTopology L] [OrderTop L] in
theorem component_flatRestrict {G G' : Set L} (h : G' ⊆ G) (z : L) (w : A.PairClasses M n G) :
    A.component M n G' z (A.flatRestrict M n h w) =
      A.pieceRestrict M n z h (A.component M n G z w) := by
  have h₁ : MapsTo (A.fibreMap z) (Subtype.val ⁻¹' A.part G') (A.unionPart G) :=
    fun p hp => A.unionPart_mono h (A.mapsTo_part G' hp)
  exact (pairPull_pairPull (k := A.fibreMap z) (fun _ => rfl) _ _ h₁ w).trans
    (pairPull_pairPull (k := A.fibreMap z) (fun _ => rfl) _ _ h₁ w).symm

omit [FiniteDimensional ℝ V] [TopologicalSpace L] [DiscreteTopology L] in
omit [OrderTop L] [Fintype L] in
theorem flatRestrict_flatRestrict {G G' G'' : Set L} (h : G' ⊆ G) (h' : G'' ⊆ G')
    (w : A.PairClasses M n G) :
    A.flatRestrict M n h' (A.flatRestrict M n h w) = A.flatRestrict M n (h'.trans h) w :=
  pairPull_pairPull (fun _ => rfl) _ _ _ w

variable (M n) in
/-- **The components determine the class**: for a lower set `G` of `L` the components
`Ȟⁿ(V⁺, U_G⁺; M) → ∏_z Ȟⁿ(piece z, part G; M)` form a bijection. -/
theorem bijective_component (htop : A.space ⊤ = ⊤) {G : Set L} (hG : IsLowerSet G) :
    Function.Bijective (LinearMap.pi fun z => A.component M n G z) := by
  have h₁ := bijective_pairRestrict_pi (M := M) (n := n) (Finset.univ : Finset L) A.fibre
    (A.isClosed_part G) (fun z _ => A.isClosed_fibre z)
    (fun x _ y _ hxy => disjoint_left.2 fun p hx hy => hxy (hx.symm.trans hy))
    (eq_univ_of_forall fun p => mem_iUnion₂.2 ⟨p.1.1, Finset.mem_univ _, rfl⟩)
  have h₂ := A.bijective_cohomologyMap_part M htop hG n
  let f : C(A.model, OnePoint V) := ⟨A.toOnePoint, A.continuous_toOnePoint⟩
  have hf : MapsTo f (A.part G) (A.unionPart G) := A.mapsTo_part G
  have h₂' : Function.Bijective (pairPull M n f hf) := h₂
  have key : ∀ (z : L) (w : A.PairClasses M n G),
      EquivariantGM.pairRestrict M n (A.fibre z) (A.part G) (pairPull M n f hf w) =
        A.component M n G z w := fun z w =>
    pairPull_pairPull (k := A.fibreMap z) (fun _ => rfl) _ hf (A.mapsTo_fibreMap z G) w
  constructor
  · intro w w' h
    refine h₂'.1 (h₁.1 (funext fun z => ?_))
    exact (key z.1 w).trans ((congrFun h z.1).trans (key z.1 w').symm)
  · intro c
    obtain ⟨u, hu⟩ := h₁.2 fun z => c z.1
    obtain ⟨w, rfl⟩ := h₂'.2 u
    exact ⟨w, funext fun z => (key z w).symm.trans (congrFun hu ⟨z, Finset.mem_univ z⟩)⟩

omit [FiniteDimensional ℝ V] [TopologicalSpace L] [DiscreteTopology L] in
/-- Over an element `z ≥ x` the parts over `belowSet x` and over `L ∖ {⊤}` agree. -/
theorem preimage_part_belowSet {x z : L} (h : x ≤ z) :
    (Subtype.val ⁻¹' A.part (belowSet x) : Set (A.fibre z)) = Subtype.val ⁻¹' A.part (Iio ⊤) := by
  refine (preimage_mono (A.part_mono (belowSet_subset_Iio x))).antisymm ?_
  rintro ⟨p, hp⟩ (h' | ⟨h₁, h₂⟩)
  · exact Or.inl h'
  · have hz : x ≤ p.1.1 := h.trans (le_of_eq (show p.1.1 = z from hp).symm)
    exact Or.inr ⟨mem_belowSet_of_le hz h₁,
      fun a ha => mem_belowSet_of_le (hz.trans (p.2.1.lt a ha).le) (h₂ a ha)⟩

omit [FiniteDimensional ℝ V] [DiscreteTopology L] in
/-- For `z ≥ x` the restriction from the part over `L ∖ {⊤}` to the part over `belowSet x` is
bijective on the piece over `z`. -/
theorem bijective_pieceRestrict {x z : L} (h : x ≤ z) :
    Function.Bijective (A.pieceRestrict M n z (belowSet_subset_Iio x)) :=
  bijective_pairPull_homeomorph (Homeomorph.refl _)
    (preimage_mono (A.part_mono (belowSet_subset_Iio x))) (A.preimage_part_belowSet h).ge

/-- **The restriction to `U_x` and the components**: a class of `Ȟⁿ(V⁺, U⁺; M)` is mapped to zero in
`Ȟⁿ(V⁺, U_x⁺; M)` if and only if its components at the elements `z ≥ x` vanish. -/
theorem flatRestrict_eq_zero_iff (htop : A.space ⊤ = ⊤) (x : L) (w : A.PairClasses M n (Iio ⊤)) :
    A.flatRestrict M n (belowSet_subset_Iio x) w = 0 ↔
      ∀ z, x ≤ z → A.component M n (Iio ⊤) z w = 0 := by
  constructor
  · intro h z hz
    refine (injective_iff_map_eq_zero _).1 (A.bijective_pieceRestrict hz).1 _ ?_
    rw [← component_flatRestrict, h, map_zero]
  · intro h
    refine (injective_iff_map_eq_zero _).1
      (A.bijective_component M n htop (isLowerSet_belowSet x)).1 _ (funext fun z => ?_)
    by_cases hz : x ≤ z
    · change A.component M n (belowSet x) z _ = 0
      rw [component_flatRestrict, h z hz, map_zero]
    · have := A.subsingleton_fibre_belowSet M n hz
      exact Subsingleton.elim _ _

/-- The same statement for the restriction from `U_x` to `U_y`, `x ≤ y`. -/
theorem flatRestrict_belowSet_eq_zero_iff (htop : A.space ⊤ = ⊤) {x y : L} (h : x ≤ y)
    (w : A.PairClasses M n (belowSet x)) :
    A.flatRestrict M n (belowSet_anti h) w = 0 ↔
      ∀ z, y ≤ z → A.component M n (belowSet x) z w = 0 := by
  have hb : ∀ {z}, y ≤ z → Function.Bijective (A.pieceRestrict M n z (belowSet_anti h)) :=
    fun hz => bijective_pairPull_homeomorph (Homeomorph.refl _)
      (preimage_mono (A.part_mono (belowSet_anti h)))
      ((A.preimage_part_belowSet (h.trans hz)).trans (A.preimage_part_belowSet hz).symm).le
  constructor
  · intro h' z hz
    refine (injective_iff_map_eq_zero _).1 (hb hz).1 _ ?_
    rw [← component_flatRestrict, h', map_zero]
  · intro h'
    refine (injective_iff_map_eq_zero _).1
      (A.bijective_component M n htop (isLowerSet_belowSet y)).1 _ (funext fun z => ?_)
    by_cases hz : y ≤ z
    · change A.component M n (belowSet y) z _ = 0
      rw [component_flatRestrict, h' z hz, map_zero]
    · have := A.subsingleton_fibre_belowSet M n hz
      exact Subsingleton.elim _ _

variable (M n) in
/-- **The classes that are concentrated at `x`**: the classes of `Ȟⁿ(V⁺, U_x⁺; M)` that are mapped
to zero in `Ȟⁿ(V⁺, U_y⁺; M)` for all `y > x`. -/
def flatKernel (x : L) : Submodule R (A.PairClasses M n (belowSet x)) :=
  ⨅ y : Ioi x, LinearMap.ker (A.flatRestrict M n (belowSet_anti y.2.le))

omit [FiniteDimensional ℝ V] [TopologicalSpace L] [DiscreteTopology L] [Fintype L] in
theorem mem_flatKernel {x : L} {w : A.PairClasses M n (belowSet x)} :
    w ∈ A.flatKernel M n x ↔
      ∀ y, ∀ h : x < y, A.flatRestrict M n (belowSet_anti h.le) w = 0 := by
  simp only [flatKernel, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall, mem_Ioi]

/-- A class belongs to `flatKernel x` if and only if its components at all `z ≠ x` vanish. -/
theorem mem_flatKernel_iff_component (htop : A.space ⊤ = ⊤) {x : L}
    {w : A.PairClasses M n (belowSet x)} :
    w ∈ A.flatKernel M n x ↔ ∀ z, z ≠ x → A.component M n (belowSet x) z w = 0 := by
  rw [mem_flatKernel]
  constructor
  · intro h z hz
    by_cases hxz : x ≤ z
    · have hlt := lt_of_le_of_ne hxz (Ne.symm hz)
      exact (A.flatRestrict_belowSet_eq_zero_iff htop hlt.le w).1 (h z hlt) z le_rfl
    · have := A.subsingleton_fibre_belowSet M n hxz
      exact Subsingleton.elim _ _
  · intro h y hy
    exact (A.flatRestrict_belowSet_eq_zero_iff htop hy.le w).2 fun z hz =>
      h z (hy.trans_le hz).ne'

/-- **The classes concentrated at `x` are the component at `x`**. -/
theorem bijective_component_flatKernel (htop : A.space ⊤ = ⊤) (x : L) :
    Function.Bijective ((A.component M n (belowSet x) x).comp (A.flatKernel M n x).subtype) := by
  classical
  have hb := A.bijective_component M n htop (isLowerSet_belowSet x)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun w hw => Subtype.ext ?_
    refine (injective_iff_map_eq_zero _).1 hb.1 _ (funext fun z => ?_)
    by_cases hz : z = x
    · subst hz
      exact hw
    · exact (A.mem_flatKernel_iff_component htop).1 w.2 z hz
  · intro c
    obtain ⟨d, hd, hd'⟩ : ∃ d : ∀ z, A.PieceClasses M n z (belowSet x),
        d x = c ∧ ∀ z, z ≠ x → d z = 0 :=
      ⟨fun z => if h : z = x then h ▸ c else 0, by simp, fun z hz => by simp [hz]⟩
    obtain ⟨w, hw⟩ := hb.2 d
    refine ⟨⟨w, (A.mem_flatKernel_iff_component htop).2 fun z hz => ?_⟩, ?_⟩
    · exact (congrFun hw z).trans (hd' z hz)
    · exact (congrFun hw x).trans hd

variable (M n) in
/-- **The decomposition of `Ȟⁿ(V⁺, U⁺; M)`**: it is isomorphic to the product over `x ∈ L` of the
modules of the classes that are concentrated at `x`, such that a class is mapped to zero in
`Ȟⁿ(V⁺, U_y⁺; M)` if and only if its coordinates at all `z ≥ y` vanish, and a class that is
mapped to zero in `Ȟⁿ(V⁺, U_y⁺; M)` for all `y > x` has its image in `Ȟⁿ(V⁺, U_x⁺; M)` as the
coordinate at `x`. -/
theorem exists_equiv_pi_flatKernel (htop : A.space ⊤ = ⊤) :
    ∃ e : A.PairClasses M n (Iio ⊤) ≃ₗ[R] ∀ x, A.flatKernel M n x,
      (∀ w y, A.flatRestrict M n (belowSet_subset_Iio y) w = 0 ↔ ∀ z, y ≤ z → e w z = 0) ∧
      ∀ w x, (∀ y, x < y → A.flatRestrict M n (belowSet_subset_Iio y) w = 0) →
        (e w x : A.PairClasses M n (belowSet x)) =
          A.flatRestrict M n (belowSet_subset_Iio x) w := by
  let e₁ := LinearEquiv.ofBijective _ (A.bijective_component M n htop (IsLowerSet.Iio ⊤))
  let e₂ := fun x => LinearEquiv.ofBijective _ (A.bijective_component_flatKernel (M := M) (n := n)
    htop x)
  let e₃ := fun x => LinearEquiv.ofBijective _ (A.bijective_pieceRestrict (M := M) (n := n)
    (le_refl x))
  let e := e₁ ≪≫ₗ LinearEquiv.piCongrRight fun x => e₃ x ≪≫ₗ (e₂ x).symm
  have he : ∀ w x, e w x = 0 ↔ A.component M n (Iio ⊤) x w = 0 := fun w x => by
    change (e₂ x).symm (e₃ x (A.component M n (Iio ⊤) x w)) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]
  refine ⟨e, fun w y => ?_, fun w x h => ?_⟩
  · rw [A.flatRestrict_eq_zero_iff htop]
    exact forall₂_congr fun z _ => (he w z).symm
  · have hm : A.flatRestrict M n (belowSet_subset_Iio x) w ∈ A.flatKernel M n x :=
      A.mem_flatKernel.2 fun y hy => (A.flatRestrict_flatRestrict _ _ w).trans (h y hy)
    refine congrArg Subtype.val (show e w x = ⟨_, hm⟩ from ?_)
    change (e₂ x).symm (e₃ x (A.component M n (Iio ⊤) x w)) = _
    rw [LinearEquiv.symm_apply_eq]
    exact (A.component_flatRestrict _ _ w).symm

end TopComb.FlatSystem
