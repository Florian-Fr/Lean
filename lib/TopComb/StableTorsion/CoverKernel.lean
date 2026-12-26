module

public import TopComb.Homotopy.MooreSpaces.ExcisionLift
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
# Kernels of maps of homotopy groups for a union of two open sets

* `TopComb.StableTorsion.HasTorsionKernel`: the elements of `πₙ₊₁` which a map sends to `1` have
  finite order, at every base point.
* `TopComb.StableTorsion.exists_map_inclusion_eq`: let `Y = U₁ ∪ U₂` with `U₁`, `U₂` open, let
  `U₁ ∩ U₂ → U₁` be `p`-connected and `U₁ ∩ U₂ → U₂` be `q`-connected. For `n < p + q` a class of
  `πₙ(U₁)` which is zero in `πₙ(Y)` comes from `πₙ(U₁ ∩ U₂)`. This follows from the excision
  theorem of Blakers and Massey.
* `TopComb.StableTorsion.hasTorsionKernel_of_cover`: if moreover `πₙ(U₁ ∩ U₂)` is a torsion group,
  then `U₁ → Y` has torsion kernel on `πₙ`.
* `TopComb.StableTorsion.subsingleton_homotopyGroup_of_cover`: the vanishing of a homotopy group
  of the union.
* `TopComb.StableTorsion.connectedBelow_and_hasTorsionKernel_of_cover`: both statements for a
  contractible `U₂`, in terms of the connectivity of `U₁` and `U₁ ∩ U₂`.
-/

noncomputable section

open Set Topology unitInterval TauCeti
open scoped Topology.Homotopy

namespace TopComb.StableTorsion

section Kernel

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}

/-- A map has **torsion kernel on `πₙ₊₁`** if at every base point the elements of `πₙ₊₁` with
trivial image have finite order. -/
def HasTorsionKernel (f : C(X, Y)) (n : ℕ) : Prop :=
  ∀ (x : X) (a : HomotopyGroup (Fin (n + 1)) X x),
    HomotopyGroup.map f (rfl : f x = f x) a = 1 → IsOfFinOrder a

/-- A map with injective maps of homotopy groups has torsion kernel. -/
theorem HasTorsionKernel.of_injective {f : C(X, Y)}
    (h : ∀ x, Function.Injective
      (HomotopyGroup.map (N := Fin (n + 1)) f (rfl : f x = f x))) : HasTorsionKernel f n := by
  intro x a ha
  have h1 : a = 1 := h x (ha.trans (map_one (HomotopyGroup.mapHom f rfl)).symm)
  rw [h1]
  exact IsOfFinOrder.one

/-- If the image of a class under a map with torsion kernel has finite order, so has the class. -/
theorem HasTorsionKernel.isOfFinOrder {f : C(X, Y)} (hf : HasTorsionKernel f n) {x : X}
    {a : HomotopyGroup (Fin (n + 1)) X x}
    (ha : IsOfFinOrder (HomotopyGroup.map f (rfl : f x = f x) a)) : IsOfFinOrder a := by
  obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.1 ha
  exact (hf x (a ^ m) ((map_pow (HomotopyGroup.mapHom f rfl) a m).trans h)).of_pow hm.ne'

/-- Maps with torsion kernel can be composed. -/
theorem HasTorsionKernel.comp {g : C(Y, Z)} {f : C(X, Y)} (hg : HasTorsionKernel g n)
    (hf : HasTorsionKernel f n) : HasTorsionKernel (g.comp f) n := fun x a ha ↦
  hf.isOfFinOrder (hg (f x) _ ((HomotopyGroup.map_comp_apply g rfl f rfl a).trans ha))

/-- If the kernel is a torsion group at one base point of a path connected space, then at every
base point. -/
theorem hasTorsionKernel_of_basepoint [PathConnectedSpace X] {f : C(X, Y)} (x₀ : X)
    (h : ∀ a : HomotopyGroup (Fin (n + 1)) X x₀,
      HomotopyGroup.map f (rfl : f x₀ = f x₀) a = 1 → IsOfFinOrder a) : HasTorsionKernel f n := by
  intro x a ha
  let γ := PathConnectedSpace.somePath x x₀
  let e := homotopyGroupMulEquivOfPath (N := Fin (n + 1)) γ
  have h1 : HomotopyGroup.map f rfl (homotopyGroupEquivOfPath γ a) = 1 := by
    rw [map_homotopyGroupEquivOfPath, ha]
    exact (homotopyGroupEquivOfPath_apply _ _).trans
      ((homotopyGroupMulEquivOfPath_apply _ _).symm.trans
        (map_one (homotopyGroupMulEquivOfPath (N := Fin (n + 1)) (γ.map f.continuous))))
  have h2 : e a = homotopyGroupEquivOfPath γ a :=
    (homotopyGroupMulEquivOfPath_apply γ a).trans (homotopyGroupEquivOfPath_apply γ a).symm
  exact (e.injective.isOfFinOrder_iff (f := e.toMonoidHom)).1 (h (e a) (h2 ▸ h1))

end Kernel

section Cover

variable {Y : Type} [TopologicalSpace Y] {U₁ U₂ : Set Y} {n : ℕ}

/-- **Classes of one part of an open cover that vanish in the union.** Let `Y = U₁ ∪ U₂` with `U₁`,
`U₂` open, let `U₁ ∩ U₂ → U₁` be `p`-connected and `U₁ ∩ U₂ → U₂` be `q`-connected, and let
`n < p + q`. A class of `πₙ(U₁)` at a point of `U₁ ∩ U₂` which is zero in `πₙ(Y)` is the image of
a class of `πₙ(U₁ ∩ U₂)`. -/
theorem exists_map_inclusion_eq (ho₁ : IsOpen U₁) (ho₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ)
    {p q : ℕ} (hp : (ContinuousMap.subtypeVal ((↑) ⁻¹' U₂ : Set U₁)).IsNConnected p)
    (hq : (ContinuousMap.subtypeVal ((↑) ⁻¹' U₁ : Set U₂)).IsNConnected q) (hn : n < p + q)
    (y : (U₁ ∩ U₂ : Set Y)) (a : HomotopyGroup (Fin n) U₁ ⟨y, y.2.1⟩)
    (ha : HomotopyGroup.map (x := (⟨y, y.2.1⟩ : U₁)) (y := (y : Y))
      (ContinuousMap.subtypeVal U₁) rfl a =
      ⟦GenLoop.const⟧) :
    ∃ b : HomotopyGroup (Fin n) (U₁ ∩ U₂ : Set Y) y,
      HomotopyGroup.map (ContinuousMap.inclusion (inter_subset_left : U₁ ∩ U₂ ⊆ U₁)) rfl b = a := by
  induction a using Quotient.inductionOn with
  | h f =>
  obtain ⟨H⟩ := Quotient.exact ha
  have h0 (z : Fin n → I) : H (0, z) = f z :=
    (H.apply_zero z).trans (GenLoop.map_apply (ContinuousMap.subtypeVal U₁) rfl f z)
  have h₀ (z : Fin n → I) : H (0, z) ∈ U₁ := h0 z ▸ (f z).2
  have h₁ (z : Fin n → I) : H (1, z) ∈ U₂ := (H.apply_one z).symm ▸ y.2.2
  -- the homotopy, read as a family of paths from `U₁` to `y ∈ U₂`
  let c : C(Fin n → I, C(I, Y)) := (H.toContinuousMap.comp ContinuousMap.prodSwap).curry
  let w : Ω^ (Fin n) (PathsFromTo U₁ U₂) (constPath U₁ U₂ y) :=
    ⟨⟨fun z ↦ ⟨c z, h₀ z, h₁ z⟩, c.continuous.subtype_mk _⟩, fun z hz ↦ by
      refine Subtype.ext (ContinuousMap.ext fun t ↦ (H.eq_fst t hz).trans ?_)
      exact (GenLoop.map_apply (ContinuousMap.subtypeVal U₁) rfl f z).trans
        (congrArg Subtype.val (GenLoop.boundary f z hz))⟩
  obtain ⟨b, hb⟩ := (isNConnected_constPath ho₁ ho₂ hcov hp hq hn).surjective n le_rfl y ⟦w⟧
  refine ⟨b, ?_⟩
  have h1 := HomotopyGroup.map_comp_apply (MooreSpace.pathStart U₁ U₂)
    (rfl : MooreSpace.pathStart U₁ U₂ (constPath U₁ U₂ y) = _) (constPath U₁ U₂) rfl b
  refine h1.symm.trans ((congrArg _ hb).trans ?_)
  rw [HomotopyGroup.map_mk]
  refine congrArg _ (GenLoop.ext _ _ fun z ↦ Subtype.ext ?_)
  exact (congrArg Subtype.val (GenLoop.map_apply (MooreSpace.pathStart U₁ U₂) rfl w z)).trans
    (h0 z)

/-- **Torsion kernels from an open cover.** Let `Y = U₁ ∪ U₂` with `U₁`, `U₂` open and `U₁` path
connected, let `U₁ ∩ U₂ → U₁` be `p`-connected and `U₁ ∩ U₂ → U₂` be `q`-connected, and let
`n + 1 < p + q`. If `πₙ₊₁(U₁ ∩ U₂)` is a torsion group, then `U₁ → Y` has torsion kernel on
`πₙ₊₁`. -/
theorem hasTorsionKernel_of_cover [PathConnectedSpace U₁] (ho₁ : IsOpen U₁) (ho₂ : IsOpen U₂)
    (hcov : U₁ ∪ U₂ = univ) {p q : ℕ}
    (hp : (ContinuousMap.subtypeVal ((↑) ⁻¹' U₂ : Set U₁)).IsNConnected p)
    (hq : (ContinuousMap.subtypeVal ((↑) ⁻¹' U₁ : Set U₂)).IsNConnected q) (hn : n + 1 < p + q)
    (y : (U₁ ∩ U₂ : Set Y))
    (hy : ∀ b : HomotopyGroup (Fin (n + 1)) (U₁ ∩ U₂ : Set Y) y, IsOfFinOrder b) :
    HasTorsionKernel (ContinuousMap.subtypeVal U₁) n := by
  refine hasTorsionKernel_of_basepoint ⟨y, y.2.1⟩ fun a ha ↦ ?_
  obtain ⟨b, rfl⟩ := exists_map_inclusion_eq ho₁ ho₂ hcov hp hq hn y a
    (ha.trans HomotopyGroup.one_def)
  exact (HomotopyGroup.mapHom (ContinuousMap.inclusion inter_subset_left) rfl).isOfFinOrder (hy b)

/-- **Vanishing of a homotopy group of a union.** Let `Y = U₁ ∪ U₂` with `U₁`, `U₂` open and `U₂`
contractible, let `U₁ ∩ U₂ → U₁` be `p`-connected and `U₁ ∩ U₂ → U₂` be `q`-connected, and let
`m < p + q`. If `πₘ(U₁ ∩ U₂) = 0` and `πₘ₊₁(U₁) = 0`, then `πₘ₊₁(Y) = 0` at a point of
`U₁ ∩ U₂`. -/
theorem subsingleton_homotopyGroup_of_cover [ContractibleSpace U₂] (ho₁ : IsOpen U₁)
    (ho₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ) {p q m : ℕ}
    (hp : (ContinuousMap.subtypeVal ((↑) ⁻¹' U₂ : Set U₁)).IsNConnected p)
    (hq : (ContinuousMap.subtypeVal ((↑) ⁻¹' U₁ : Set U₂)).IsNConnected q) (hm : m < p + q)
    (y : (U₁ ∩ U₂ : Set Y)) (h₀ : Subsingleton (HomotopyGroup (Fin m) (U₁ ∩ U₂ : Set Y) y))
    (h₁ : Subsingleton (HomotopyGroup (Fin (m + 1)) U₁ ⟨y, y.2.1⟩)) :
    Subsingleton (HomotopyGroup (Fin (m + 1)) Y y) := by
  let e : Option (Fin m) ≃ Fin (m + 1) := Fintype.equivOfCardEq (by simp)
  have h₂ : Subsingleton (HomotopyGroup (Option (Fin m)) U₁ ⟨y, y.2.1⟩) :=
    (HomotopyGroup.congrEquiv e).subsingleton_congr.2 h₁
  refine (HomotopyGroup.congrEquiv e).subsingleton_congr.1 (subsingleton_of_forall_eq
    (HomotopyGroup.map (x := (⟨y, y.2.1⟩ : U₁)) (y := (y : Y))
      (ContinuousMap.subtypeVal U₁) rfl ⟦GenLoop.const⟧) fun a ↦ ?_)
  obtain ⟨b, hb⟩ := MooreSpace.exists_map_eq_of_cover (N := Fin m) ho₁ ho₂ hcov hp hq
    (by simpa using hm) (ContinuousMap.id Y) (fun _ h ↦ h) (fun _ h ↦ h) y
    (fun β _ ↦ by rw [h₀.elim β ⟦GenLoop.const⟧, MooreSpace.map_const_class]) a
  rw [HomotopyGroup.map_id_apply] at hb
  exact hb.symm.trans (congrArg _ (h₂.elim _ _))

end Cover

section ConnectedBelow

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {N : ℕ}

/-- A space is **connected below the degree `N`** if it is nonempty and `πₖ(X, x) = 0` for all
`k < N` and all `x`; here `π₀` is the set of path components. For `N ≥ 1` this says that `X` is
`(N - 1)`-connected. -/
structure ConnectedBelow (N : ℕ) (X : Type*) [TopologicalSpace X] : Prop where
  /-- The space has a point. -/
  nonempty : Nonempty X
  /-- The homotopy groups below the degree `N` vanish. -/
  subsingleton : ∀ k < N, ∀ x : X, Subsingleton (HomotopyGroup (Fin k) X x)

/-- A space connected below a positive degree is path connected. -/
theorem ConnectedBelow.pathConnectedSpace (h : ConnectedBelow N X) (hN : 0 < N) :
    PathConnectedSpace X := by
  obtain ⟨x⟩ := h.nonempty
  exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).2 (h.subsingleton 0 hN x)

/-- In a path connected space the vanishing of the homotopy groups at one point suffices. -/
theorem ConnectedBelow.of_basepoint [PathConnectedSpace X] (x : X)
    (h : ∀ k < N, Subsingleton (HomotopyGroup (Fin k) X x)) : ConnectedBelow N X :=
  ⟨⟨x⟩, fun k hk y ↦ (homotopyGroupEquivOfPath
    (PathConnectedSpace.somePath x y)).subsingleton_congr.1 (h k hk)⟩

/-- Connectedness below a degree is invariant under homotopy equivalence. -/
theorem ConnectedBelow.of_homotopyEquiv (h : ConnectedBelow N X) (e : ContinuousMap.HomotopyEquiv
    Y X) : ConnectedBelow N Y :=
  ⟨h.nonempty.map e.invFun, fun k hk y ↦
    (HomotopyGroup.equivOfHomotopyEquiv e y).subsingleton_congr.2 (h.subsingleton k hk _)⟩

/-- A contractible space is connected below every degree. -/
theorem ConnectedBelow.of_contractibleSpace [ContractibleSpace X] : ConnectedBelow N X :=
  ⟨inferInstance, fun _ _ _ ↦ HomotopyGroup.subsingleton_of_contractibleSpace⟩

/-- A map from a space connected below the degree `N` to a space connected below the degree `N + 1`
is `N`-connected. -/
theorem ConnectedBelow.isNConnected (hX : ConnectedBelow N X) (hY : ConnectedBelow (N + 1) Y)
    (f : C(X, Y)) : f.IsNConnected N where
  exists_joined y := by
    obtain ⟨x⟩ := hX.nonempty
    have := hY.pathConnectedSpace N.succ_pos
    exact ⟨x, PathConnectedSpace.joined _ _⟩
  injective k hk x := by
    have := hX.subsingleton k hk x
    exact Function.injective_of_subsingleton _
  surjective k hk x b := by
    have := hY.subsingleton k (Nat.lt_succ_of_le hk) (f x)
    exact ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩

/-- Connectedness below a degree implies the same below smaller degrees. -/
theorem ConnectedBelow.mono (h : ConnectedBelow N X) {M : ℕ} (hM : M ≤ N) : ConnectedBelow M X :=
  ⟨h.nonempty, fun k hk ↦ h.subsingleton k (hk.trans_le hM)⟩

end ConnectedBelow

section Union

variable {Y : Type} [TopologicalSpace Y] {U₁ U₂ : Set Y} {N n : ℕ}

/-- The part of `U₂` in `U₁`, as a subspace of `U₁`, is the intersection `U₁ ∩ U₂`. -/
def preimageValHomeomorph {Z : Type*} [TopologicalSpace Z] (U₁ U₂ : Set Z) :
    ((↑) ⁻¹' U₂ : Set U₁) ≃ₜ (U₁ ∩ U₂ : Set Z) where
  toFun z := ⟨z, z.1.2, z.2⟩
  invFun z := ⟨⟨z, z.2.1⟩, z.2.2⟩
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Attaching a contractible open set.** Let `Y = U₁ ∪ U₂` with `U₁`, `U₂` open and `U₂`
contractible, and let `U₁` and `U₁ ∩ U₂` be connected below the degree `N ≥ 1`. Then `Y` is
connected below the degree `N`. If moreover `n + 1 ≤ 2 N - 2` and `πₙ₊₁(U₁ ∩ U₂)` is a torsion
group, then `U₁ → Y` has torsion kernel on `πₙ₊₁`. -/
theorem connectedBelow_and_hasTorsionKernel_of_cover [ContractibleSpace U₂] (ho₁ : IsOpen U₁)
    (ho₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ) (hN : 1 ≤ N) (h₁ : ConnectedBelow N U₁)
    (h₁₂ : ConnectedBelow N (U₁ ∩ U₂ : Set Y)) :
    ConnectedBelow N Y ∧ (n + 1 ≤ 2 * N - 2 →
      (∀ (y : (U₁ ∩ U₂ : Set Y)) (b : HomotopyGroup (Fin (n + 1)) (U₁ ∩ U₂ : Set Y) y),
        IsOfFinOrder b) → HasTorsionKernel (ContinuousMap.subtypeVal U₁) n) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨y⟩ := h₁₂.nonempty
  have hc₁ := h₁.pathConnectedSpace M.succ_pos
  -- the intersection, as a subspace of each of the two parts
  have hi₁ : ConnectedBelow (M + 1) ((↑) ⁻¹' U₂ : Set U₁) := h₁₂.of_homotopyEquiv
    (preimageValHomeomorph U₁ U₂).toHomotopyEquiv
  have hi₂ : ConnectedBelow (M + 1) ((↑) ⁻¹' U₁ : Set U₂) := h₁₂.of_homotopyEquiv
    ((preimageValHomeomorph U₂ U₁).trans
      (Homeomorph.setCongr (inter_comm U₂ U₁))).toHomotopyEquiv
  have hp := (hi₁.mono M.le_succ).isNConnected h₁ (ContinuousMap.subtypeVal _)
  have hq := hi₂.isNConnected (ConnectedBelow.of_contractibleSpace (X := U₂))
    (ContinuousMap.subtypeVal _)
  refine ⟨?_, fun hn hb ↦ hasTorsionKernel_of_cover ho₁ ho₂ hcov hp hq (by omega) y (hb y)⟩
  have hc : PathConnectedSpace Y := by
    rw [pathConnectedSpace_iff_univ, ← hcov]
    exact (isPathConnected_iff_pathConnectedSpace.2 hc₁).union
      (isPathConnected_iff_pathConnectedSpace.2 inferInstance) ⟨y, y.2⟩
  refine ConnectedBelow.of_basepoint (y : Y) fun k hk ↦ ?_
  obtain _ | k := k
  · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (y : Y)).1 hc
  · exact subsingleton_homotopyGroup_of_cover ho₁ ho₂ hcov hp hq (by omega) y
      (h₁₂.subsingleton k (by omega) y) (h₁.subsingleton (k + 1) hk _)

end Union

end TopComb.StableTorsion
