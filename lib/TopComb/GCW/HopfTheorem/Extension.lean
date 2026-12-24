module

public import TopComb.GCW.HopfTheorem.Gluing
public import TopComb.GCW.FreeExtension

/-!
# Extending equivariant maps without obstructions

Let `(C, D)` be a relative `G`-complex and `Y` a `G`-space. If for each cell `G/L × Dⁿ` the fixed
point space `Y^L` is nonempty and `πₖ(Y^L) = 0` for `k < n`, every `G`-map `D → Y` extends to a
`G`-map `C → Y` (T. tom Dieck, *Transformation Groups*, II(3.15); used for (4.11)(i) and (ii)).

* `TopComb.RelGCWComplex.exists_extend_of_connected`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

variable {G : Type} [Group G] {X Y : Type} [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y]

/-- For a nonempty space `Y^L` with `πₖ(Y^L) = 0`, `k < m`, the map `Y^L → pt` has the disk lifting
property in dimensions `q ≤ m`. -/
theorem hasDiskLifting_fixedRestrict_unit (L : Subgroup G) {m : ℕ}
    (hne : Nonempty (MulAction.fixedPoints L Y))
    (hY : ∀ k < m, ∀ y : MulAction.fixedPoints L Y,
      Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints L Y) y)) {q : ℕ} (hq : q ≤ m) :
    HasDiskLifting (fixedRestrict (G := G) (ContinuousMap.const Y ()) (fun _ _ ↦ rfl) univ L)
      q := by
  have h2 : MulAction.fixedPoints L Unit = univ := eq_univ_of_forall fun _ _ ↦
    Subsingleton.elim _ _
  let e₁ : ↥(univ ∩ MulAction.fixedPoints L Y) ≃ₜ MulAction.fixedPoints L Y :=
    Homeomorph.setCongr (univ_inter _)
  let e₂ : Unit ≃ₜ ↥(MulAction.fixedPoints L Unit) :=
    (Homeomorph.Set.univ Unit).symm.trans (Homeomorph.setCongr h2.symm)
  have h := (hasDiskLifting_const_unit hY hq).homeomorph_comp e₁ e₂
  convert h using 1
  ext y

namespace RelGCWComplex

variable [TopologicalSpace G] [ContinuousSMul G X] [ContinuousSMul G Y] {C D : Set X}

/-- **Extension without obstructions.** A `G`-map `κ : D → Y` extends to `C` if, for each cell
`G/L × Dⁿ` of `(C, D)`, the space `Y^L` is nonempty and `(n - 1)`-connected. -/
theorem exists_extend_of_connected (K : RelGCWComplex.{0, 0} G C D)
    (hne : ∀ n (j : K.cell n), Nonempty (MulAction.fixedPoints (K.isotropy n j) Y))
    (hY : ∀ n (j : K.cell n), ∀ k < n, ∀ y : MulAction.fixedPoints (K.isotropy n j) Y,
      Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints (K.isotropy n j) Y) y))
    (κ : X → Y) (hκ : ContinuousOn κ D) (hκG : ∀ (g : G), ∀ a ∈ D, κ (g • a) = g • κ a) :
    ∃ L : X → Y, ContinuousOn L C ∧ (∀ (g : G), ∀ x ∈ C, L (g • x) = g • L x) ∧
      ∀ a ∈ D, L a = κ a := by
  obtain ⟨-, L, -, -, -, hLc, hLG, hLD, -, -⟩ := K.exists_extend_lift
    (ContinuousMap.const Y ()) (fun _ _ ↦ rfl) (S := fun _ ↦ univ) (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ _ ↦ mem_univ _)
    (fun n j ↦ hasDiskLifting_fixedRestrict_unit _ (hne n j) (hY n j) le_rfl)
    (fun _ ↦ ()) continuousOn_const (fun _ _ _ _ ↦ rfl) κ hκ hκG (fun _ _ ↦ mem_univ _)
    fun _ _ ↦ rfl
  exact ⟨L, hLc, hLG, hLD⟩

end RelGCWComplex

end TopComb
