module

public import TopComb.GCW.Whitehead
public import TopComb.GCW.Subcomplex
public import Mathlib.Algebra.Module.PUnit

/-!
# Extending equivariant maps over free cells into highly connected spaces

Let `(C, D)` be a relative `G`-complex whose group acts freely on `C ∖ D`, and let `Y` be a
nonempty `G`-space with `π_k(Y) = 0` for all `k < m`, at every base point. Then every `G`-map
`D → Y` extends to a `G`-map on the `m`-skeleton `X_m` (T. tom Dieck, *Transformation Groups*,
II(3.15)(i): all obstructions below dimension `m + 1` vanish). If the
complex has dimension at most `m`, the map extends to all of `C`.

The extension is `RelGCWComplex.exists_extend_lift` (tom Dieck II(2.5)) for the constant map
`Y → pt`, which has the disk lifting property in dimensions `q ≤ m`
(`TopComb.hasDiskLifting_const_unit`), applied to the subcomplex `X_m`.

* `TopComb.RelGCWComplex.isotropy_eq_bot_of_free`: the cells of a complex that is free off its
  base are free.
* `TopComb.RelGCWComplex.exists_extend_skeletonLT_of_free`: the extension to `X_m`.
* `TopComb.RelGCWComplex.exists_extend_of_free`: the extension to `C` when `X_m = C`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

universe u v

/-- The homotopy groups of a subsingleton space are trivial. -/
theorem HomotopyGroup.subsingleton_of_subsingleton {N X : Type*} [TopologicalSpace X]
    [Subsingleton X] (x : X) : Subsingleton (HomotopyGroup N X x) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  congr 1
  exact Subtype.ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)

variable {Y : Type*} [TopologicalSpace Y]

/-- The constant map `Y → pt` of a nonempty space with `π_k(Y) = 0` for `k < m` is
`m`-connected. -/
theorem isNConnected_const_unit [Nonempty Y] {m : ℕ}
    (hY : ∀ k < m, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y)) :
    (ContinuousMap.const Y ()).IsNConnected m where
  exists_joined y := ⟨Classical.arbitrary Y, by cases y; exact Joined.refl _⟩
  injective k hk x a b _ := (hY k hk x).elim a b
  surjective k _ x a := by
    have := HomotopyGroup.subsingleton_of_subsingleton (N := Fin k) (() : Unit)
    obtain ⟨b⟩ : Nonempty (HomotopyGroup (Fin k) Y x) := ⟨Quotient.mk _ (GenLoop.const)⟩
    exact ⟨b, Subsingleton.elim _ _⟩

/-- The constant map `Y → pt` of a nonempty space with `π_k(Y) = 0` for `k < m` has the disk
lifting property in dimensions `q ≤ m`: every map `S^{q-1} → Y` extends over `Dᵠ`. -/
theorem hasDiskLifting_const_unit [Nonempty Y] {m : ℕ}
    (hY : ∀ k < m, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y)) {q : ℕ} (hq : q ≤ m) :
    HasDiskLifting (ContinuousMap.const Y ()) q :=
  (isNConnected_const_unit hY).hasDiskLifting hq

namespace RelGCWComplex

variable {G : Type v} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {C D : Set X}

/-- If `G` acts freely on `C ∖ D`, every cell of `(C, D)` is free. -/
theorem isotropy_eq_bot_of_free [TopologicalSpace G] (K : RelGCWComplex G C D)
    (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥) (n : ℕ) (j : K.cell n) :
    K.isotropy n j = ⊥ := by
  rw [← K.stabilizer_charMap_center]
  exact hfree _ (K.skeletonLT_subset _ (K.charMap_center_mem n j).1)
    fun h ↦ (K.charMap_center_mem n j).2 (K.base_subset_skeletonLT n h)

variable [TopologicalSpace G] [ContinuousSMul G X] [MulAction G Y] [ContinuousSMul G Y]

omit [TopologicalSpace G] [ContinuousSMul G Y] in
/-- For the trivial subgroup the map `f^{⊥} : Y^{⊥} → pt^{⊥}` of fixed point sets of the constant
map `Y → pt` has the disk lifting property in dimensions `q ≤ m`. -/
theorem hasDiskLifting_fixedRestrict_bot [Nonempty Y] {m : ℕ}
    (hY : ∀ k < m, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y)) {q : ℕ} (hq : q ≤ m)
    (S : Set Y) (hS : S = univ) :
    HasDiskLifting (fixedRestrict (G := G) (ContinuousMap.const Y ()) (fun _ _ ↦ rfl) S ⊥) q := by
  subst hS
  have h1 : (univ ∩ MulAction.fixedPoints (⊥ : Subgroup G) Y) = univ := by
    ext y
    simp only [mem_inter_iff, mem_univ, true_and, iff_true]
    intro g
    rw [Subsingleton.elim g 1, one_smul]
  have h2 : MulAction.fixedPoints (⊥ : Subgroup G) Unit = univ := eq_univ_of_forall fun _ _ ↦
    Subsingleton.elim _ _
  let e₁ : ↥(univ ∩ MulAction.fixedPoints (⊥ : Subgroup G) Y) ≃ₜ Y :=
    (Homeomorph.setCongr h1).trans (Homeomorph.Set.univ Y)
  let e₂ : Unit ≃ₜ ↥(MulAction.fixedPoints (⊥ : Subgroup G) Unit) :=
    (Homeomorph.Set.univ Unit).symm.trans (Homeomorph.setCongr h2.symm)
  have h := (hasDiskLifting_const_unit hY hq).homeomorph_comp e₁ e₂
  convert h using 1
  ext y

/-- **Extension to the `m`-skeleton.** Let `(C, D)` be a relative `G`-complex on whose complement
`C ∖ D` the group acts freely, and `Y` a nonempty `G`-space with `π_k(Y) = 0` for all `k < m`.
Every `G`-map `κ : D → Y` extends to a `G`-map on the `m`-skeleton `X_m = skeletonLT (m + 1)`. -/
theorem exists_extend_skeletonLT_of_free [Nonempty Y] (K : RelGCWComplex G C D)
    (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥) {m : ℕ}
    (hY : ∀ k < m, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
    (κ : X → Y) (hκ : ContinuousOn κ D) (hκG : ∀ (g : G), ∀ a ∈ D, κ (g • a) = g • κ a) :
    ∃ L : X → Y, ContinuousOn L (K.skeletonLT (m + 1)) ∧
      (∀ (g : G), ∀ x ∈ K.skeletonLT (m + 1), L (g • x) = g • L x) ∧ ∀ a ∈ D, L a = κ a := by
  classical
  have hE := K.isSubcomplex_skeletonLT (m + 1)
  let K' := hE.toRelGCWComplex
  have hfree' : ∀ x ∈ K.skeletonLT (m + 1), x ∉ D → MulAction.stabilizer G x = ⊥ :=
    fun x hx hxD ↦ hfree x (K.skeletonLT_subset _ hx) hxD
  have hdl : ∀ n (j : K'.cell n), HasDiskLifting (fixedRestrict (G := G)
      (ContinuousMap.const Y ()) (fun _ _ ↦ rfl) ((fun _ ↦ univ) n) (K'.isotropy n j)) n := by
    intro n j
    rw [K'.isotropy_eq_bot_of_free hfree' n j]
    by_cases hn : n ≤ m
    · exact hasDiskLifting_fixedRestrict_bot hY hn _ rfl
    · exfalso
      have h1 := (K'.charMap_center_mem n j).1
      have h2 := (K'.charMap_center_mem n j).2
      simp only [K', IsSubcomplex.toRelGCWComplex_skeletonLT] at h1 h2
      exact h2 ⟨h1.1, K.skeletonLT_mono (by omega) h1.1⟩
  obtain ⟨-, L, -, -, -, hLc, hLG, hLD, -, -⟩ := K'.exists_extend_lift
    (ContinuousMap.const Y ()) (fun _ _ ↦ rfl) (S := fun _ ↦ univ) (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ _ ↦ mem_univ _) hdl (fun _ ↦ ()) continuousOn_const (fun _ _ _ _ ↦ rfl)
    κ hκ hκG (fun _ _ ↦ mem_univ _) (fun _ _ ↦ rfl)
  exact ⟨L, hLc, hLG, hLD⟩

/-- **Extension over a complex of dimension at most `m`.** If moreover `X_m = C`, every `G`-map
`D → Y` extends to a `G`-map on `C`. -/
theorem exists_extend_of_free [Nonempty Y] (K : RelGCWComplex G C D)
    (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥) {m : ℕ}
    (hdim : K.skeletonLT (m + 1) = C)
    (hY : ∀ k < m, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
    (κ : X → Y) (hκ : ContinuousOn κ D) (hκG : ∀ (g : G), ∀ a ∈ D, κ (g • a) = g • κ a) :
    ∃ L : X → Y, ContinuousOn L C ∧ (∀ (g : G), ∀ x ∈ C, L (g • x) = g • L x) ∧
      ∀ a ∈ D, L a = κ a := by
  obtain ⟨L, h1, h2, h3⟩ := K.exists_extend_skeletonLT_of_free hfree hY κ hκ hκG
  exact ⟨L, hdim ▸ h1, hdim ▸ h2, h3⟩

end RelGCWComplex

end TopComb
