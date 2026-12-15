module

public import TopComb.Covering.JoinSphere
public import TopComb.Index.CrosspolytopeHomeomorph

@[expose] public section

/-!
# The join sphere for `p = 2` is the round sphere

For `p = 2` and `d + 1` blocks, `joinSphereCx 2 (d + 1) d` is the boundary of the
`(d + 1)`-dimensional cross-polytope, with the vertex `⟨j, t⟩` at `±e_j`. Its realization is
homeomorphic to `Sᵈ` by a homeomorphism that takes the action of the generator of `ℤ/2` to the
antipodal map:

* `toDeletedJoin`: the coordinates `x ↦ (x_{⟨·, 0⟩}, x_{⟨·, 1⟩})`, a homeomorphism onto the
  deleted join `(Δ_d)^{*2}_Δ` (`TopComb.Z2.SimplexDeletedJoin d`);
* `realizationHomeomorphSphere`: its composite with `TopComb.Z2.deletedJoinHomeomorph`, and
  `realizationHomeomorphSphere_smul`: it is equivariant for `ℤ/2` and the antipodal map.
-/

noncomputable section

open Finset AbstractSimplicialComplex TopComb.Examples

namespace TopComb.JoinSphere

variable {d : ℕ}

/-- The coordinates of a point of `|joinSphereCx 2 (d + 1) d|`, as a point of `J 2 d`. -/
def toJ (x : (joinSphereCx 2 (d + 1) d).Realization) : Fin 2 → Fin (d + 1) → ℝ :=
  fun i j => x.1 ⟨j, i⟩

theorem continuous_toJ : Continuous (toJ (d := d)) :=
  continuous_pi fun _ => continuous_pi fun _ =>
    (continuous_apply _).comp (continuous_realization_coe _)

/-- In each block, at most one coordinate of a point of the realization is nonzero. -/
theorem realization_block_eq_zero (x : (joinSphereCx 2 (d + 1) d).Realization) (j : Fin (d + 1)) :
    x.1 ⟨j, 0⟩ = 0 ∨ x.1 ⟨j, 1⟩ = 0 := by
  obtain ⟨t, ht⟩ := (mem_joinSphereCx.mp (support_mem _ x)).2.1 j
  have hz : x.1 ⟨j, t⟩ = 0 := Finsupp.notMem_support_iff.mp ht
  have ht2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases ht2 t with rfl | rfl
  · exact Or.inl hz
  · exact Or.inr hz

theorem toJ_mem_J (x : (joinSphereCx 2 (d + 1) d).Realization) : toJ x ∈ J 2 d := by
  refine ⟨fun i v => Realization.nonneg _ x _, ?_, ?_⟩
  · have h := Realization.sum_eq_one _ x
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sigma] at h
    rw [Finset.sum_comm]
    exact h
  · intro i k hik
    rw [disjoint_supp_iff]
    intro v
    have hik2 : (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) := by revert i k; decide
    rcases hik2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases realization_block_eq_zero x v with h | h <;> simp only [toJ, mul_eq_zero] <;>
      first | exact Or.inl h | exact Or.inr h

theorem toJ_injective : Function.Injective (toJ (d := d)) := by
  intro x y h
  apply Subtype.ext
  ext ⟨j, i⟩
  exact congrFun (congrFun h i) j

theorem toJ_surjective (z : Fin 2 → Fin (d + 1) → ℝ) (hz : z ∈ J 2 d) :
    ∃ x : (joinSphereCx 2 (d + 1) d).Realization, toJ x = z := by
  classical
  obtain ⟨h0, h1, hdis⟩ := hz
  let f : Vert 2 (d + 1) →₀ ℝ := Finsupp.equivFunOnFinite.symm fun v => z v.2 v.1
  have hf : ∀ v, f v = z v.2 v.1 := fun v => rfl
  have hsum : f.sum (fun _ r => r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sigma, ← h1, Finset.sum_comm]
    rfl
  have hblock : ∀ j, ∃ t, (⟨j, t⟩ : Vert 2 (d + 1)) ∉ f.support := by
    intro j
    have hd := disjoint_supp_iff.mp (hdis 0 1 (by decide)) j
    rcases mul_eq_zero.mp hd with h | h
    · exact ⟨0, Finsupp.notMem_support_iff.mpr h⟩
    · exact ⟨1, Finsupp.notMem_support_iff.mpr h⟩
  have hne : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [Finsupp.sum, he, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hmem : f.support ∈ joinSphereCx 2 (d + 1) d := by
    refine mem_joinSphereCx.mpr ⟨hne, hblock, ?_⟩
    have := card_le_of_forall_exists_not_mem (p := 2) hblock
    omega
  have hx : f ∈ (standardGeometricComplex (joinSphereCx 2 (d + 1) d)).space := by
    refine mem_realization_iff.mpr ⟨f.support, hmem, ?_⟩
    have h := (mem_standardSimplex_iff (σ := f.support) (x := f)).mpr
      ⟨fun v => h0 _ _, hsum, subset_rfl⟩
    convert h using 2
    simp
  exact ⟨⟨f, hx⟩, rfl⟩

instance : CompactSpace (joinSphereCx 2 (d + 1) d).Realization :=
  (compactSpace_realization_iff_finite _).mpr inferInstance

/-- The coordinates, a homeomorphism `|joinSphereCx 2 (d + 1) d| ≃ₜ (Δ_d)^{*2}_Δ`. -/
def toDeletedJoin (d : ℕ) : (joinSphereCx 2 (d + 1) d).Realization ≃ₜ Z2.SimplexDeletedJoin d :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x => Z2.SimplexDeletedJoin.mk ⟨toJ x, toJ_mem_J x⟩)
      ⟨fun x y h => toJ_injective (congrArg Subtype.val h), fun z => by
        obtain ⟨x, hx⟩ := toJ_surjective z.1 z.2
        exact ⟨x, Subtype.ext hx⟩⟩)
    (continuous_toJ.subtype_mk _)

theorem toDeletedJoin_pt (x : (joinSphereCx 2 (d + 1) d).Realization) :
    (toDeletedJoin d x).pt = toJ x := rfl

/-- The realization of `joinSphereCx 2 (d + 1) d`, the boundary of the cross-polytope, is
homeomorphic to the round sphere `Sᵈ`. -/
def realizationHomeomorphSphere (d : ℕ) :
    (joinSphereCx 2 (d + 1) d).Realization ≃ₜ Sphere d :=
  (toDeletedJoin d).trans (Z2.deletedJoinHomeomorph d)

/-- The homeomorphism `|joinSphereCx 2 (d + 1) d| ≃ₜ Sᵈ` takes the generator of `ℤ/2` to the
antipodal map. -/
theorem realizationHomeomorphSphere_smul (x : (joinSphereCx 2 (d + 1) d).Realization) :
    let _ := (joinSphereCx 2 (d + 1) d).realizationMulAction (Cyc 2)
    realizationHomeomorphSphere d (Multiplicative.ofAdd (1 : ZMod 2) • x) =
      -realizationHomeomorphSphere d x := by
  intro _
  have hswap : toDeletedJoin d (Multiplicative.ofAdd (1 : ZMod 2) • x) =
      (-1 : ℤˣ) • toDeletedJoin d x := by
    apply Subtype.ext
    funext i j
    change toJ (Multiplicative.ofAdd (1 : ZMod 2) • x) i j =
      ((-1 : ℤˣ) • toDeletedJoin d x).pt i j
    rw [Z2.SimplexDeletedJoin.pt_neg_one_smul, toDeletedJoin_pt]
    simp only [toJ]
    rw [realizationMulAction_smul_val]
    have hv : (⟨j, i⟩ : Vert 2 (d + 1)) =
        Multiplicative.ofAdd (1 : ZMod 2) • ⟨j, Equiv.swap 0 1 i⟩ := by
      have h2 : ∀ i : Fin 2, i = 1 + Equiv.swap 0 1 i := by decide
      rw [ofAdd_smul_vert]
      exact Sigma.ext rfl (heq_of_eq (h2 i))
    rw [hv, Finsupp.mapDomain_apply_of_injective (MulAction.injective _)]
    rfl
  change Z2.deletedJoinToSphere d (toDeletedJoin d (Multiplicative.ofAdd (1 : ZMod 2) • x)) =
    -Z2.deletedJoinToSphere d (toDeletedJoin d x)
  rw [hswap, Z2.deletedJoinToSphere_neg_one_smul]

end TopComb.JoinSphere

end
