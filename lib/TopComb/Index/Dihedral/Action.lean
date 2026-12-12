module

public import TopComb.Index.Dihedral.Join

@[expose] public section

/-!
# The `D₄`-action on the target and equivariance of the joined map

`D₄` acts on the target `W₂ ⊕ U₂^{⊕m} ⊕ (ℝ^e)²` of the joined map linearly. In the Walsh
coordinates of `coordMap`, the antipodal map of factor `i` multiplies the Walsh coordinate at
`S` by the value `(−1)^{[i ∈ S]}` of the character `S` at `eᵢ` (`Products.walsh_translate`) and
the `i`-th copy of `ℝ^e` by `−1`, and fixes `W₂`; the swap exchanges the Walsh coordinates at
`{0}` and `{1}` and the two copies of `ℝ^e`, and acts on `W₂` by `−1`. For a `D₄`-map `(F, G)`,
the joined map is equivariant: `joinMap_update_neg`, `joinMap_comp_swap`.
-/

noncomputable section

open Finset

namespace TopComb.Dihedral

open Products

variable {n m e : ℕ}

/-- The coordinates `U₂^{⊕m} ⊕ (ℝ^e)²` of `coordMap`. -/
abbrev Crd (m e : ℕ) := (Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ)

/-- The transposition of the Walsh coordinates at `{0}` and `{1}`. -/
def swap3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- The antipodal map of factor `i` on the coordinates. -/
def crdNeg (m e : ℕ) (i : Fin 2) : Crd m e ≃L[ℝ] Crd m e :=
  (LinearEquiv.ofInvolutive
    ({ toFun := fun v => (fun l k => (if i ∈ walshSet k then -1 else 1) * v.1 l k,
          fun i' k => (if i' = i then -1 else 1) * v.2 i' k)
       map_add' := fun v w => by ext <;> simp <;> split_ifs <;> ring
       map_smul' := fun c v => by ext <;> simp } : Crd m e →ₗ[ℝ] Crd m e)
    fun v => by ext <;> simp <;> split_ifs <;> ring).toContinuousLinearEquiv

/-- The swap on the coordinates. -/
def crdSwap (m e : ℕ) : Crd m e ≃L[ℝ] Crd m e :=
  (LinearEquiv.ofInvolutive
    ({ toFun := fun v => (fun l k => v.1 l (swap3 k), fun i' k => v.2 (Equiv.swap 0 1 i') k)
       map_add' := fun v w => by ext <;> simp
       map_smul' := fun c v => by ext <;> simp } : Crd m e →ₗ[ℝ] Crd m e)
    fun v => by ext <;> simp [swap3]).toContinuousLinearEquiv

/-- The antipodal map of factor `i` on the target. -/
def tgtNeg (m e : ℕ) (i : Fin 2) : Tgt m e ≃L[ℝ] Tgt m e :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (crdNeg m e i)

/-- The swap on the target. -/
def tgtSwap (m e : ℕ) : Tgt m e ≃L[ℝ] Tgt m e :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (crdSwap m e)

theorem crdNeg_apply (i : Fin 2) (v : Crd m e) :
    crdNeg m e i v = (fun l k => (if i ∈ walshSet k then -1 else 1) * v.1 l k,
      fun i' k => (if i' = i then -1 else 1) * v.2 i' k) := rfl

theorem crdSwap_apply (v : Crd m e) :
    crdSwap m e v = (fun l k => v.1 l (swap3 k), fun i' k => v.2 (Equiv.swap 0 1 i') k) := rfl

theorem tgtNeg_apply (i : Fin 2) (v : Tgt m e) : tgtNeg m e i v = (v.1, crdNeg m e i v.2) := rfl

theorem tgtSwap_apply (v : Tgt m e) : tgtSwap m e v = (-v.1, crdSwap m e v.2) := rfl

/-- Precomposition with the swap of the two coordinates of `(ℤ/2)²` moves the Walsh coordinate
at `S` to the swapped set. -/
theorem walsh_comp_swap (y : (Fin 2 → ZMod 2) → ℝ) (S : Finset (Fin 2)) :
    walsh (fun β => y (β ∘ Equiv.swap 0 1)) S =
      walsh y (S.map (Equiv.swap (0 : Fin 2) 1).toEmbedding) := by
  let σ : (Fin 2 → ZMod 2) ≃ (Fin 2 → ZMod 2) :=
    { toFun := fun β => β ∘ Equiv.swap 0 1
      invFun := fun β => β ∘ Equiv.swap 0 1
      left_inv := fun β => by ext i; simp
      right_inv := fun β => by ext i; simp }
  rw [walsh, walsh, ← Fintype.sum_equiv σ _ _ fun _ => rfl]
  refine sum_congr rfl fun β _ => ?_
  have hβ : (β ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = β := by ext i; simp
  simp [σ, sum_map, hβ]

theorem walshSet_map_swap (k : Fin 3) :
    (walshSet k).map (Equiv.swap (0 : Fin 2) 1).toEmbedding = walshSet (swap3 k) := by
  fin_cases k <;> decide

/-- The coordinates of a `D₄`-map are equivariant for the antipodal maps. -/
theorem coordMap_update_neg {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (h : IsD4Map F G) (x : Pt n) (i : Fin 2) :
    coordMap F G (Function.update x i (-x i)) = crdNeg m e i (coordMap F G x) := by
  rw [crdNeg_apply]
  ext l k
  · simp only [coordMap]
    rw [show F (Function.update x i (-x i)) l = fun β => F x l (β + Pi.single i 1) from
      funext fun β => h.F_negAt x i l β, walsh_translate]
  · exact h.G_negAt x i l k

/-- The coordinates of a `D₄`-map are equivariant for the swap. -/
theorem coordMap_comp_swap {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (h : IsD4Map F G) (x : Pt n) :
    coordMap F G (x ∘ Equiv.swap 0 1) = crdSwap m e (coordMap F G x) := by
  rw [crdSwap_apply]
  ext l k
  · simp only [coordMap]
    rw [show F (x ∘ Equiv.swap 0 1) l = fun β => F x l (β ∘ Equiv.swap 0 1) from
      funext fun β => h.F_swap x l β, walsh_comp_swap, walshSet_map_swap]
  · exact h.G_swap x l k

theorem ptOf_update {z : Amb n} (i : Fin 2) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ptOf (Function.update z i v) = Function.update (ptOf z) i (normalize v) := by
  ext1 j
  by_cases hj : j = i
  · subst hj; simp [ptOf]
  · simp [ptOf, hj]

theorem norm_update_neg (z : Amb n) (i j : Fin 2) :
    ‖Function.update z i (-z i) j‖ = ‖z j‖ := by
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- **Equivariance of the joined map** for the antipodal map of factor `i`. -/
theorem joinMap_update_neg {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (h : IsD4Map F G) (z : Amb n) (i : Fin 2) :
    joinMap F G (Function.update z i (-z i)) = tgtNeg m e i (joinMap F G z) := by
  rw [tgtNeg_apply]
  simp only [joinMap, norm_update_neg, map_smul]
  congr 1
  by_cases hz : z i = 0
  · have : ‖z 0‖ * ‖z 1‖ = 0 := by
      fin_cases i
      · simp [show z 0 = 0 from hz]
      · simp [show z 1 = 0 from hz]
    rw [this, zero_smul, zero_smul]
  · rw [ptOf_update, normalize_neg _ hz]
    congr 1
    exact coordMap_update_neg h (ptOf z) i

/-- **Equivariance of the joined map** for the swap. -/
theorem joinMap_comp_swap {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (h : IsD4Map F G) (z : Amb n) :
    joinMap F G (z ∘ Equiv.swap 0 1) = tgtSwap m e (joinMap F G z) := by
  rw [tgtSwap_apply]
  simp only [joinMap, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    map_smul]
  refine Prod.ext (by simp) ?_
  simp only
  rw [mul_comm, show ptOf (z ∘ Equiv.swap 0 1) = ptOf z ∘ Equiv.swap 0 1 from rfl,
    coordMap_comp_swap h]

end TopComb.Dihedral
