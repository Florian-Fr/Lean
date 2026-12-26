module

public import TopComb.IndexClasses.Cycles
public import TopComb.IndexClasses.HurewiczPairing

@[expose] public section

/-!
# Cycles on the cube and the homotopy groups of the Thom space

Let `ξ` be a normalized bundle of rank `r` and let `L = d + r`. A *cube cycle* is a cycle on `ℝᴸ`
with the value `∞` outside the open cube. It represents an element of `π_L(Th(ξ))`. The products and
the inverses of the elements that are represented by cube cycles are represented by cube cycles, and
the index and the functional of cube cycles are additive for these operations
(`TopComb.IndexClasses.exists_mul`, `TopComb.IndexClasses.exists_inv`).
-/

noncomputable section

open Set Function Topology Module Bornology TauCeti
open TopComb.FramedManifolds TopComb.BaseBordism
open scoped Topology.Homotopy unitInterval

namespace TopComb.IndexClasses

section Coordinates

variable {L : ℕ}

/-- The linear isomorphism `x ↦ (…, a xᵢ, …)`. -/
def coordLin (i : Fin L) {a : ℝ} (ha : a ≠ 0) : (Fin L → ℝ) ≃L[ℝ] (Fin L → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ update x i (a * x i)
      invFun := fun x ↦ update x i (a⁻¹ * x i)
      map_add' := fun x y ↦ by
        ext j
        rcases eq_or_ne j i with rfl | h
        · simp [mul_add]
        · simp [h]
      map_smul' := fun t x ↦ by
        ext j
        rcases eq_or_ne j i with rfl | h
        · simp [mul_left_comm]
        · simp [h]
      left_inv := fun x ↦ by simp [ha]
      right_inv := fun x ↦ by simp [ha] }

theorem coordLin_apply (i : Fin L) {a : ℝ} (ha : a ≠ 0) (x : Fin L → ℝ) :
    coordLin i ha x = update x i (a * x i) := rfl

theorem det_coordLin (i : Fin L) {a : ℝ} (ha : a ≠ 0) :
    (coordLin i ha : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)).det = a := by
  have h : ((coordLin i ha : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)) : (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)) =
      Matrix.toLin' (Matrix.diagonal (update 1 i a)) := by
    refine LinearMap.ext fun x ↦ funext fun j ↦ ?_
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    change update x i (a * x i) j = _
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]
  rw [ContinuousLinearMap.det, h, LinearMap.det_toLin', Matrix.det_diagonal,
    Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp

theorem linPull_coordLin_of_pos (i : Fin L) {a : ℝ} (ha : 0 < a) {n : ℕ}
    (u : PairH ℝ (Fin L → ℝ) {0}ᶜ n) : linPull (coordLin i ha.ne') n u = u := by
  refine (pairPull_linear (coordLin i ha.ne') (mapsTo_linear _) u).trans ?_
  rw [det_coordLin, sign_pos ha]
  simp

theorem linPull_coordLin_of_neg (i : Fin L) {a : ℝ} (ha : a < 0) {n : ℕ}
    (u : PairH ℝ (Fin L → ℝ) {0}ᶜ n) : linPull (coordLin i ha.ne) n u = -u := by
  refine (pairPull_linear (coordLin i ha.ne) (mapsTo_linear _) u).trans ?_
  rw [det_coordLin, sign_neg ha]
  simp

theorem coordHomeo_eq (i : Fin L) {a : ℝ} (ha : a ≠ 0) (b : ℝ) (x : Fin L → ℝ) :
    coordHomeo i ha b x = coordLin i ha x + Pi.single i b := by
  change update x i (a * x i + b) = update x i (a * x i) + _
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

end Coordinates

/-- **Cube cycles**: cycles on `ℝᴸ` with the value `∞` outside the open cube. -/
structure IsCubeCycle {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : C(K, E →L[ℝ] E)} {L : ℕ} (c : C(Fin L → ℝ, ThomSpace P)) : Prop where
  isTransverse : IsTransverse c
  eq_infty : ∀ x ∉ openCube L, c x = ThomSpace.infty

section Loops

variable {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : C(K, E →L[ℝ] E)} {L : ℕ} {c c₀ c₁ : C(Fin L → ℝ, ThomSpace P)}

theorem IsCubeCycle.subset (hc : IsCubeCycle c) : finiteSet c ⊆ openCube L := fun x hx ↦ by
  by_contra h
  exact hx (hc.eq_infty x h)

theorem IsCubeCycle.isCycle (hc : IsCubeCycle c) : IsCycle c :=
  ⟨hc.isTransverse, (isBounded_openCube L).subset hc.subset⟩

/-- The class of a cube cycle in the homotopy group of the Thom space. -/
def IsCubeCycle.cls (hc : IsCubeCycle c) : HomotopyGroup (Fin L) (ThomSpace P) ThomSpace.infty :=
  loopClass (cubeLoop c hc.eq_infty)

/-- A loop as a map on `ℝᴸ`. -/
def loopMap (p : Ω^ (Fin L) (ThomSpace P) ThomSpace.infty) : C(Fin L → ℝ, ThomSpace P) :=
  (p : C(Fin L → I, ThomSpace P)).comp (clamp L)

theorem loopMap_cubeLoop (hc : IsCubeCycle c) : loopMap (cubeLoop c hc.eq_infty) = c :=
  ContinuousMap.ext fun x ↦ cubeLoop_clamp c hc.eq_infty x

theorem loopMap_eq_infty (p : Ω^ (Fin L) (ThomSpace P) ThomSpace.infty) (x) (hx : x ∉ openCube L) :
    loopMap p x = ThomSpace.infty := GenLoop.boundary p _ (clamp_mem_boundary hx)

theorem cubeLoop_loopMap (p : Ω^ (Fin L) (ThomSpace P) ThomSpace.infty) :
    cubeLoop (loopMap p) (loopMap_eq_infty p) = p := by
  ext t
  exact congrArg p (funext fun j ↦ projIcc_of_mem zero_le_one (t j).2)

end Loops

section Group

open OrBundle

variable {K : Type} [TopologicalSpace K] {ξ : OrBundle K} {L d : ℕ}
  {c c₀ c₁ : C(Fin L → ℝ, ThomSpace ξ.P)}

/-- The product of two loops consists of two copies of the loops. -/
theorem isCopies_transAt (i : Fin L) (p : Bool → Ω^ (Fin L) (ThomSpace ξ.P) ThomSpace.infty) :
    IsCopies (loopMap (GenLoop.transAt i (p false) (p true))) (fun j ↦ loopMap (p j))
      (fun _ ↦ openCube L) (fun j ↦ coordHomeo i one_half_pos.ne' (cond j (1 / 2) 0))
      (fun _ ↦ coordLin i one_half_pos.ne') (fun j ↦ Pi.single i (cond j (1 / 2) 0)) := by
  -- the two halves
  have h₁ (x) (hx : x ∈ openCube L) (hx' : x i ≤ 1 / 2) :
      loopMap (GenLoop.transAt i (p false) (p true)) x = loopMap (p false) (coordMap i 2 0 x) := by
    change GenLoop.transAt i _ _ (clamp L x) = p false (clamp L (coordMap i 2 0 x))
    rw [GenLoop.transAt, GenLoop.coe_copy, coe_clamp hx, ite_eq_left hx', ← update_clamp, add_zero]
  have h₂ (x) (hx : x ∈ openCube L) (hx' : 1 / 2 < x i) :
      loopMap (GenLoop.transAt i (p false) (p true)) x =
        loopMap (p true) (coordMap i 2 (-1) x) := by
    change GenLoop.transAt i _ _ (clamp L x) = p true (clamp L (coordMap i 2 (-1) x))
    rw [GenLoop.transAt, GenLoop.coe_copy, coe_clamp hx, ite_eq_right hx'.not_ge, ← update_clamp,
      ← sub_eq_add_neg]
  have hT (j x) : coordHomeo i one_half_pos.ne' (cond j (1 / 2) 0) x =
    coordMap i (1 / 2) (cond j (1 / 2) 0) x := rfl
  have h₃ (x) (hx : x ∈ openCube L) : 1 / 2 < coordMap i (1 / 2) (1 / 2) x i := by
    rw [coordMap_same]
    linarith [(hx i).1]
  have h₄ (x) (hx : x ∈ openCube L) : coordMap i (1 / 2) 0 x i < 1 / 2 := by
    rw [coordMap_same]
    linarith [(hx i).2]
  have hmem (j : Bool) (x) (hx : x ∈ openCube L) :
      coordMap i (1 / 2) (cond j (1 / 2) 0) x ∈ openCube L := by
    intro k
    rcases eq_or_ne k i with rfl | hk
    · rw [coordMap_same]
      cases j
      · exact ⟨by linarith [(hx k).1, show cond false (1 / 2 : ℝ) 0 = 0 from rfl],
          by linarith [(hx k).2, show cond false (1 / 2 : ℝ) 0 = 0 from rfl]⟩
      · exact ⟨by linarith [(hx k).1, show cond true (1 / 2 : ℝ) 0 = 1 / 2 from rfl],
          by linarith [(hx k).2, show cond true (1 / 2 : ℝ) 0 = 1 / 2 from rfl]⟩
    · rw [coordMap_of_ne hk]
      exact hx k
  refine ⟨fun _ ↦ isOpen_openCube L, fun j x hx ↦ ?_, fun j x ↦ coordHomeo_eq i _ _ x, ?_, ?_, ?_⟩
  · by_contra h
    exact hx (loopMap_eq_infty (p j) x h)
  · intro j k x hx y hy h
    have h' : coordMap i (1 / 2) (cond j (1 / 2) 0) x i =
      coordMap i (1 / 2) (cond k (1 / 2) 0) y i := congrFun h i
    cases j <;> cases k
    · rfl
    · exact absurd h' ((h₄ x hx).trans (h₃ y hy)).ne
    · exact absurd h' ((h₄ y hy).trans (h₃ x hx)).ne'
    · rfl
  · intro j x hx
    rw [hT]
    cases j
    · refine (h₁ _ (hmem false x hx) (h₄ x hx).le).trans (congrArg (loopMap (p false)) ?_)
      change coordMap i 2 0 (coordMap i (1 / 2) 0 x) = x
      rw [coordMap_coordMap]
      norm_num [coordMap_one_zero]
    · refine (h₂ _ (hmem true x hx) (h₃ x hx)).trans (congrArg (loopMap (p true)) ?_)
      change coordMap i 2 (-1) (coordMap i (1 / 2) (1 / 2) x) = x
      rw [coordMap_coordMap]
      norm_num [coordMap_one_zero]
  · intro x hx
    have hx' : x ∈ openCube L := by
      by_contra h
      exact hx (loopMap_eq_infty _ x h)
    rcases le_or_gt (x i) (1 / 2) with hi | hi
    · rw [h₁ x hx' hi] at hx
      refine ⟨false, coordMap i 2 0 x, ?_, ?_⟩
      · by_contra h
        exact hx (loopMap_eq_infty _ _ h)
      · change coordMap i (1 / 2) 0 (coordMap i 2 0 x) = x
        rw [coordMap_coordMap]
        norm_num [coordMap_one_zero]
    · rw [h₂ x hx' hi] at hx
      refine ⟨true, coordMap i 2 (-1) x, ?_, ?_⟩
      · by_contra h
        exact hx (loopMap_eq_infty _ _ h)
      · change coordMap i (1 / 2) (1 / 2) (coordMap i 2 (-1) x) = x
        rw [coordMap_coordMap]
        norm_num [coordMap_one_zero]

/-- The inverse of a loop is the composition with a reflection. -/
theorem isCopies_symmAt (i : Fin L) (p : Ω^ (Fin L) (ThomSpace ξ.P) ThomSpace.infty) :
    IsCopies (loopMap (GenLoop.symmAt i p)) (fun _ : Unit ↦ loopMap p)
      (fun _ ↦ openCube L) (fun _ ↦ coordHomeo i (neg_ne_zero.2 (one_ne_zero (α := ℝ))) 1)
      (fun _ ↦ coordLin i (neg_ne_zero.2 (one_ne_zero (α := ℝ)))) (fun _ ↦ Pi.single i 1) := by
  have hmem (x) (hx : x ∈ openCube L) : coordMap i (-1) 1 x ∈ openCube L := by
    intro k
    rcases eq_or_ne k i with rfl | hk
    · rw [coordMap_same]
      exact ⟨by linarith [(hx k).2], by linarith [(hx k).1]⟩
    · rw [coordMap_of_ne hk]
      exact hx k
  have hinv (x) : coordMap i (-1) 1 (coordMap i (-1) 1 x) = x := by
    rw [coordMap_coordMap]
    norm_num [coordMap_one_zero]
  have h₁ (x) (hx : x ∈ openCube L) :
      loopMap (GenLoop.symmAt i p) x = loopMap p (coordMap i (-1) 1 x) := by
    refine congrArg p (funext fun j ↦ Subtype.ext ?_)
    rw [coe_clamp (hmem x hx)]
    rcases eq_or_ne j i with rfl | hj
    · rw [coordMap_same, ite_eq_left rfl, unitInterval.coe_symm_eq, coe_clamp hx]
      ring
    · rw [coordMap_of_ne hj, ite_eq_right hj, coe_clamp hx]
  refine ⟨fun _ ↦ isOpen_openCube L, fun j x hx ↦ ?_, fun j x ↦ coordHomeo_eq i _ _ x,
    fun _ _ _ _ _ _ _ ↦ rfl, fun _ x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_contra h
    exact hx (loopMap_eq_infty p x h)
  · exact (h₁ _ (hmem x hx)).trans (congrArg (loopMap p) (hinv x))
  · have hx' : x ∈ openCube L := by
      by_contra h
      exact hx (loopMap_eq_infty _ x h)
    exact ⟨(), _, hmem x hx', hinv x⟩

variable {u : PairH ℝ (Fin L → ℝ) {0}ᶜ L} (hu : IsGenerator u) (h : d + ξ.rk = L)

include hu

/-- **Products**: the product of the classes of two cube cycles is the class of a cube cycle, whose
index is the sum of the indices. -/
theorem exists_mul [Nonempty (Fin L)] (hc₀ : IsCubeCycle c₀) (hc₁ : IsCubeCycle c₁) :
    ∃ (c : C(Fin L → ℝ, ThomSpace ξ.P)) (hc : IsCubeCycle c), hc.cls = hc₁.cls * hc₀.cls ∧
      ξ.idx h u c = ξ.idx h u c₀ + ξ.idx h u c₁ := by
  let i : Fin L := Classical.arbitrary _
  let p : Bool → Ω^ (Fin L) (ThomSpace ξ.P) ThomSpace.infty :=
    fun j ↦ cond j (cubeLoop c₁ hc₁.eq_infty) (cubeLoop c₀ hc₀.eq_infty)
  have H := isCopies_transAt i p
  have hp (j) : IsCycle (loopMap (p j)) := by
    cases j
    · exact (loopMap_cubeLoop hc₀).symm ▸ hc₀.isCycle
    · exact (loopMap_cubeLoop hc₁).symm ▸ hc₁.isCycle
  refine ⟨_, ⟨(H.isCycle hp).isTransverse, loopMap_eq_infty _⟩, ?_, ?_⟩
  · refine (congrArg loopClass (cubeLoop_loopMap _)).trans ?_
    exact (HomotopyGroup.mul_spec (i := i) (p := cubeLoop c₁ hc₁.eq_infty)
      (q := cubeLoop c₀ hc₀.eq_infty)).symm
  · rw [H.idx_eq_sum hu hp h, Fintype.sum_bool, linPull_coordLin_of_pos i one_half_pos, add_comm]
    exact congrArg₂ _ (congrArg (ξ.idx h u) (loopMap_cubeLoop hc₀))
      (congrArg (ξ.idx h u) (loopMap_cubeLoop hc₁))

/-- **Inverses**: the inverse of the class of a cube cycle is the class of a cube cycle, whose index
has the opposite sign. -/
theorem exists_inv [Nonempty (Fin L)] (hc : IsCubeCycle c) :
    ∃ (c' : C(Fin L → ℝ, ThomSpace ξ.P)) (hc' : IsCubeCycle c'), hc'.cls = hc.cls⁻¹ ∧
      ξ.idx h u c' = -ξ.idx h u c := by
  let i : Fin L := Classical.arbitrary _
  have H := isCopies_symmAt i (cubeLoop c hc.eq_infty)
  have hp : IsCycle (loopMap (cubeLoop c hc.eq_infty)) :=
    (loopMap_cubeLoop hc).symm ▸ hc.isCycle
  refine ⟨_, ⟨(H.isCycle fun _ ↦ hp).isTransverse, loopMap_eq_infty _⟩, ?_, ?_⟩
  · refine (congrArg loopClass (cubeLoop_loopMap _)).trans ?_
    exact (HomotopyGroup.inv_spec (i := i) (p := cubeLoop c hc.eq_infty)).symm
  · rw [H.idx_eq_sum hu (fun _ ↦ hp) h, Fintype.sum_unique,
      linPull_coordLin_of_neg i (neg_lt_zero.2 one_pos), idx_neg hu hp h, loopMap_cubeLoop hc]

end Group

end TopComb.IndexClasses
