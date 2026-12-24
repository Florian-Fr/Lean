module

public import TopComb.EquivariantHopf.SimpleDifferences.PrismSphere

/-!
# Relations between values on the boundaries of prisms

T. tom Dieck, *Transformation Groups*, II(3.13), for path connected `n`-simple targets,
`n = d + 2 ≥ 2`. Let `S ⊆ I` and let `F` be a map on `S × Iⁿ ∪ I × ∂Iⁿ`. A path `w` in `I` with end
points in `S` gives the map `F ∘ (w × id)` on `∂(I × Iⁿ)`, whose class lies in `πₙ(Z)`. For a square
`τ : I × I → I` with corners in `S` the classes of the four edges satisfy one relation
(`TopComb.SimpleTarget.edgeValue_square`). The additivity of difference cochains and their behaviour
under the reversal of the homotopy are special cases.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti TauCeti.RelHomotopyGroup unitInterval CategoryTheory
open scoped Topology.Homotopy

namespace TopComb.SimpleTarget

variable {d : ℕ} {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z]
  (hZ : TopologicalSpace.IsNSimple (d + 2) Z) (z₀ : Z) {S : Set I}

/-- The subspace `S × Iⁿ ∪ I × ∂Iⁿ` of `I × Iⁿ`. -/
def slab (S : Set I) (n : ℕ) : Set (I × (Fin n → I)) :=
  {p | p.1 ∈ S ∨ p.2 ∈ Cube.boundary (Fin n)}

/-- The map `w × id` from `∂(I × Iⁿ)`, read on `∂Iⁿ⁺¹`, to `S × Iⁿ ∪ I × ∂Iⁿ`, for a path `w` in `I`
with end points in `S`. -/
def edgeMap (n : ℕ) (w : C(I, I)) (h₀ : w 0 ∈ S) (h₁ : w 1 ∈ S) :
    C(Cube.boundary (Fin (n + 1)), slab S n) :=
  ⟨fun y ↦ ⟨(w (y.1 0), Fin.tail y.1), by
    rcases Cube.boundary_fin_succ_iff.1 y.2 with (h | h) | h
    · exact .inl (by rw [h]; exact h₀)
    · exact .inl (by rw [h]; exact h₁)
    · exact .inr h⟩, by
    have hy (i : Fin (n + 1)) : Continuous fun y : Cube.boundary (Fin (n + 1)) ↦ y.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    exact ((w.continuous.comp (hy 0)).prodMk
      (continuous_pi fun i : Fin n ↦ hy i.succ)).subtype_mk _⟩

/-- The class of `F ∘ (w × id)` in `πₙ(Z)`, `n = d + 2`. -/
def edgeValue (F : C(slab S (d + 2), Z)) (w : C(I, I)) (h₀ : w 0 ∈ S) (h₁ : w 1 ∈ S) :
    Additive (π_ (d + 2) Z z₀) :=
  .ofMul (cubeBoundaryValue hZ z₀ (F.comp (edgeMap (d + 2) w h₀ h₁)))

/-- A constant path in `S` has the value zero. -/
theorem edgeValue_const (F : C(slab S (d + 2), Z)) (t : I) (ht : t ∈ S) :
    edgeValue hZ z₀ F (.const _ t) ht ht = 0 := by
  refine congrArg Additive.ofMul (cubeBoundaryValue_of_nullhomotopic hZ z₀ ?_)
  let F' : C(Fin (d + 2) → I, Z) := F.comp ⟨fun x ↦ ⟨(t, x), .inl ht⟩, by fun_prop⟩
  obtain ⟨z, hz⟩ := (id_nullhomotopic (Fin (d + 2) → I)).comp_right F'
  exact ⟨z, hz.comp (.refl (⟨fun y : Cube.boundary (Fin (d + 3)) ↦ Fin.tail y.1,
    continuous_pi fun i ↦ (continuous_apply _).comp continuous_subtype_val⟩ : C(_, _)))⟩

/-- **The relation of a square.** For `τ : I × I → I` with corners in `S`, the classes of the four
edges satisfy `[τ(0, ·)] - [τ(1, ·)] = [τ(·, 0)] - [τ(·, 1)]`. -/
theorem edgeValue_square (F : C(slab S (d + 2), Z)) (τ : C(I × I, I)) (h₀₀ : τ (0, 0) ∈ S)
    (h₀₁ : τ (0, 1) ∈ S) (h₁₀ : τ (1, 0) ∈ S) (h₁₁ : τ (1, 1) ∈ S) :
    edgeValue hZ z₀ F ⟨fun t ↦ τ (0, t), by fun_prop⟩ h₀₀ h₀₁ -
        edgeValue hZ z₀ F ⟨fun t ↦ τ (1, t), by fun_prop⟩ h₁₀ h₁₁ =
      edgeValue hZ z₀ F ⟨fun s ↦ τ (s, 0), by fun_prop⟩ h₀₀ h₁₀ -
        edgeValue hZ z₀ F ⟨fun s ↦ τ (s, 1), by fun_prop⟩ h₀₁ h₁₁ := by
  let Q : TopCat.{0} := TopCat.of (Fin (d + 4) → I)
  let B : Set Q := {z | ((z 0 = 0 ∨ z 0 = 1) ∧ (z 1 = 0 ∨ z 1 = 1)) ∨
    ∃ i : Fin (d + 2), z i.succ.succ = 0 ∨ z i.succ.succ = 1}
  let h : C(B, Z) := F.comp ⟨fun z ↦ ⟨(τ (z.1 0, z.1 1), fun i ↦ z.1 i.succ.succ), by
    rcases z.2 with ⟨h | h, h' | h'⟩ | h
    · exact .inl (by rw [h, h']; exact h₀₀)
    · exact .inl (by rw [h, h']; exact h₀₁)
    · exact .inl (by rw [h, h']; exact h₁₀)
    · exact .inl (by rw [h, h']; exact h₁₁)
    · obtain ⟨i, hi⟩ := h
      exact .inr ⟨i, hi⟩⟩, by
    have hz (i : Fin (d + 4)) : Continuous fun z : B ↦ z.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    exact ((τ.continuous.comp ((hz 0).prodMk (hz 1))).prodMk
      (continuous_pi fun i : Fin (d + 2) ↦ hz i.succ.succ)).subtype_mk _⟩
  let c : SingularCube Q (d + 4) := .id _
  have hB {z : Q} {i j : Fin (d + 4)} (hij : i ≠ j) (hi : z i = 0 ∨ z i = 1)
      (hj : z j = 0 ∨ z j = 1) : z ∈ B := by
    by_cases h2 : ∃ l : Fin (d + 2), i = l.succ.succ ∨ j = l.succ.succ
    · obtain ⟨l, rfl | rfl⟩ := h2
      · exact .inr ⟨l, hi⟩
      · exact .inr ⟨l, hj⟩
    · have h3 (l : Fin (d + 4)) (hl : ∀ m : Fin (d + 2), l ≠ m.succ.succ) : l = 0 ∨ l = 1 := by
        induction l using Fin.cases with
        | zero => exact .inl rfl
        | succ l =>
          induction l using Fin.cases with
          | zero => exact .inr rfl
          | succ l => exact absurd rfl (hl l)
      push Not at h2
      rcases h3 i fun m ↦ (h2 m).1 with rfl | rfl <;> rcases h3 j fun m ↦ (h2 m).2 with rfl | rfl
      · exact absurd rfl hij
      · exact .inl ⟨hi, hj⟩
      · exact .inl ⟨hj, hi⟩
      · exact absurd rfl hij
  have hc : FacesBoundaryIn B c := by
    rintro j t ht z ⟨r, hr⟩
    refine hB (i := j) (j := j.succAbove r) (Fin.succAbove_ne j r).symm ?_ ?_
    · simpa [c] using ht
    · simpa [c] using hr
  have key := sum_faceValue_eq_zero hZ z₀ h hc
  have h2 (j : Fin (d + 2)) (t : I) (ht : t = 0 ∨ t = 1) :
      cubeValue hZ z₀ h (SingularCube.face j.succ.succ t c) = 0 := by
    refine cubeValue_of_range_subset hZ z₀ h ?_
    rintro _ ⟨z, rfl⟩
    exact .inr ⟨j, by simpa [c] using ht⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero] at key
  · have h3 (t : I) (ht : t = 0 ∨ t = 1) (h₀ : τ (t, 0) ∈ S) (h₁ : τ (t, 1) ∈ S) :
        cubeValue hZ z₀ h (SingularCube.face 0 t c) =
          edgeValue hZ z₀ F ⟨fun s ↦ τ (t, s), by fun_prop⟩ h₀ h₁ := by
      rw [cubeValue_of_mapsTo hZ z₀ h (hc 0 t ht)]
      refine congrArg (fun g ↦ Additive.ofMul (cubeBoundaryValue hZ z₀ g)) ?_
      refine ContinuousMap.ext fun z ↦ congrArg F (Subtype.ext ?_)
      refine Prod.ext (congrArg τ (Prod.ext ?_ ?_)) (funext fun i ↦ ?_)
      · exact (congrFun (SingularCube.face_apply 0 t c z.1) _).trans
          (Fin.insertNth_apply_same (α := fun _ ↦ I) 0 t z.1)
      · exact (congrFun (SingularCube.face_apply 0 t c z.1) _).trans
          (Fin.insertNth_apply_succAbove (α := fun _ ↦ I) 0 t z.1 0)
      · exact (congrFun (SingularCube.face_apply 0 t c z.1) _).trans
          (Fin.insertNth_apply_succAbove (α := fun _ ↦ I) 0 t z.1 i.succ)
    have h4 (t : I) (ht : t = 0 ∨ t = 1) (h₀ : τ (0, t) ∈ S) (h₁ : τ (1, t) ∈ S) :
        cubeValue hZ z₀ h (SingularCube.face (Fin.succ 0) t c) =
          edgeValue hZ z₀ F ⟨fun s ↦ τ (s, t), by fun_prop⟩ h₀ h₁ := by
      rw [cubeValue_of_mapsTo hZ z₀ h (hc _ t ht)]
      refine congrArg (fun g ↦ Additive.ofMul (cubeBoundaryValue hZ z₀ g)) ?_
      refine ContinuousMap.ext fun z ↦ congrArg F (Subtype.ext ?_)
      refine Prod.ext (congrArg τ (Prod.ext ?_ ?_)) (funext fun i ↦ ?_)
      · exact (congrFun (SingularCube.face_apply (Fin.succ 0) t c z.1) _).trans
          ((congrArg ((Fin.succ 0).insertNth (α := fun _ ↦ I) t z.1)
            (Fin.succ_succAbove_zero (0 : Fin (d + 3))).symm).trans
              (Fin.insertNth_apply_succAbove (α := fun _ ↦ I) (Fin.succ 0) t z.1 0))
      · exact (congrFun (SingularCube.face_apply (Fin.succ 0) t c z.1) _).trans
          (Fin.insertNth_apply_same (α := fun _ ↦ I) (Fin.succ 0) t z.1)
      · exact (congrFun (SingularCube.face_apply (Fin.succ 0) t c z.1) _).trans
          (Fin.insertNth_apply_succAbove (α := fun _ ↦ I) (Fin.succ 0) t z.1 i.succ)
    rw [h3 0 (.inl rfl) h₀₀ h₀₁, h3 1 (.inr rfl) h₁₀ h₁₁, h4 0 (.inl rfl) h₀₀ h₁₀,
      h4 1 (.inr rfl) h₀₁ h₁₁] at key
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, zero_add, pow_one, neg_smul] at key
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact key)
  · intro j _
    rw [h2 j 0 (.inl rfl), h2 j 1 (.inr rfl), sub_zero, smul_zero]

/-! ### Concatenation and reversal -/

/-- The class of a map on `{0, 1} × Iⁿ ∪ I × ∂Iⁿ` in `πₙ(Z)`, `n = d + 2`. -/
def slabValue (F : C(slab {0, 1} (d + 2), Z)) : Additive (π_ (d + 2) Z z₀) :=
  edgeValue hZ z₀ F (.id I) (.inl rfl) (.inr rfl)

theorem edgeValue_eq_slabValue (F : C(slab S (d + 2), Z)) (w : C(I, I)) (h₀ : w 0 ∈ S)
    (h₁ : w 1 ∈ S) (F' : C(slab {0, 1} (d + 2), Z))
    (h : ∀ (t : I) (x : Fin (d + 2) → I) (hx : (t, x) ∈ slab {0, 1} (d + 2))
      (hx' : (w t, x) ∈ slab S (d + 2)), F ⟨(w t, x), hx'⟩ = F' ⟨(t, x), hx⟩) :
    edgeValue hZ z₀ F w h₀ h₁ = slabValue hZ z₀ F' :=
  congrArg (fun g ↦ Additive.ofMul (cubeBoundaryValue hZ z₀ g))
    (ContinuousMap.ext fun _ ↦ h _ _ _ _)

/-- Reversal of the parameter changes the sign. -/
theorem slabValue_symm {F F' : C(slab {0, 1} (d + 2), Z)}
    (h : ∀ (t : I) (x : Fin (d + 2) → I) (hx : (t, x) ∈ slab {0, 1} (d + 2))
      (hx' : (unitInterval.symm t, x) ∈ slab {0, 1} (d + 2)),
        F ⟨(unitInterval.symm t, x), hx'⟩ = F' ⟨(t, x), hx⟩) :
    slabValue hZ z₀ F' = -slabValue hZ z₀ F := by
  let τ : C(I × I, I) := ⟨fun z ↦ z.2 * unitInterval.symm z.1, by fun_prop⟩
  have h₀₀ : τ (0, 0) = 0 := by simp [τ]
  have h₀₁ : τ (0, 1) = 1 := by simp [τ]
  have h₁₀ : τ (1, 0) = 0 := by simp [τ]
  have h₁₁ : τ (1, 1) = 0 := by simp [τ]
  have key := edgeValue_square hZ z₀ F τ (.inl h₀₀) (.inr h₀₁) (.inl h₁₀) (.inl h₁₁)
  have e1 : edgeValue hZ z₀ F ⟨fun t ↦ τ (0, t), by fun_prop⟩ (.inl h₀₀) (.inr h₀₁) =
      slabValue hZ z₀ F := by
    refine edgeValue_eq_slabValue hZ z₀ F _ _ _ F fun t x hx hx' ↦ congrArg F (Subtype.ext ?_)
    exact Prod.ext (by simp [τ]) rfl
  have e2 : edgeValue hZ z₀ F ⟨fun t ↦ τ (1, t), by fun_prop⟩ (.inl h₁₀) (.inl h₁₁) = 0 := by
    have : (⟨fun t ↦ τ (1, t), by fun_prop⟩ : C(I, I)) = .const _ 0 :=
      ContinuousMap.ext fun t ↦ by simp [τ]
    simp only [this]
    exact edgeValue_const hZ z₀ F 0 (.inl rfl)
  have e3 : edgeValue hZ z₀ F ⟨fun s ↦ τ (s, 0), by fun_prop⟩ (.inl h₀₀) (.inl h₁₀) = 0 := by
    have : (⟨fun s ↦ τ (s, 0), by fun_prop⟩ : C(I, I)) = .const _ 0 :=
      ContinuousMap.ext fun t ↦ by simp [τ]
    simp only [this]
    exact edgeValue_const hZ z₀ F 0 (.inl rfl)
  have e4 : edgeValue hZ z₀ F ⟨fun s ↦ τ (s, 1), by fun_prop⟩ (.inr h₀₁) (.inl h₁₁) =
      slabValue hZ z₀ F' := by
    refine edgeValue_eq_slabValue hZ z₀ F _ _ _ F' fun t x hx hx' ↦ ?_
    have ht : τ (t, 1) = unitInterval.symm t := by simp [τ]
    have hy : (unitInterval.symm t, x) ∈ slab {0, 1} (d + 2) := ht ▸ hx'
    exact (congrArg F (Subtype.ext (Prod.ext ht rfl) :
      (⟨(τ (t, 1), x), hx'⟩ : slab {0, 1} (d + 2)) = ⟨_, hy⟩)).trans (h t x hx hy)
  rw [e1, e2, e3, e4, sub_zero, zero_sub] at key
  exact neg_eq_iff_eq_neg.1 key.symm

/-- A reparametrization which fixes the end points does not change the class. -/
theorem slabValue_reparametrize (w : C(I, I)) (h₀ : w 0 = 0) (h₁ : w 1 = 1)
    {F F' : C(slab {0, 1} (d + 2), Z)}
    (h : ∀ (t : I) (x : Fin (d + 2) → I) (hx : (t, x) ∈ slab {0, 1} (d + 2))
      (hx' : (w t, x) ∈ slab {0, 1} (d + 2)), F ⟨(w t, x), hx'⟩ = F' ⟨(t, x), hx⟩) :
    slabValue hZ z₀ F' = slabValue hZ z₀ F := by
  let τ : C(I × I, I) := ⟨fun z ↦ ⟨(1 - z.1.1) * (w z.2).1 + z.1.1 * z.2.1, by
    have h1 := z.1.2; have h2 := z.2.2; have h3 := (w z.2).2
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]⟩, by fun_prop⟩
  have hτ (s t : I) : (τ (s, t)).1 = (1 - s.1) * (w t).1 + s.1 * t.1 := rfl
  have h0 (s : I) : τ (s, 0) = 0 := Subtype.ext (by simp [hτ, h₀])
  have h1 (s : I) : τ (s, 1) = 1 := Subtype.ext (by simp [hτ, h₁])
  have key := edgeValue_square hZ z₀ F τ (.inl (h0 0)) (.inr (h1 0)) (.inl (h0 1)) (.inr (h1 1))
  have e1 : edgeValue hZ z₀ F ⟨fun t ↦ τ (0, t), by fun_prop⟩ (.inl (h0 0)) (.inr (h1 0)) =
      slabValue hZ z₀ F' := by
    refine edgeValue_eq_slabValue hZ z₀ F _ _ _ F' fun t x hx hx' ↦ ?_
    have ht : τ (0, t) = w t := Subtype.ext (by simp [hτ])
    have hy : (w t, x) ∈ slab {0, 1} (d + 2) := ht ▸ hx'
    exact (congrArg F (Subtype.ext (Prod.ext ht rfl) :
      (⟨(τ (0, t), x), hx'⟩ : slab {0, 1} (d + 2)) = ⟨_, hy⟩)).trans (h t x hx hy)
  have e2 : edgeValue hZ z₀ F ⟨fun t ↦ τ (1, t), by fun_prop⟩ (.inl (h0 1)) (.inr (h1 1)) =
      slabValue hZ z₀ F := by
    refine edgeValue_eq_slabValue hZ z₀ F _ _ _ F fun t x hx hx' ↦ congrArg F (Subtype.ext ?_)
    exact Prod.ext (Subtype.ext (by simp [hτ])) rfl
  have e3 : edgeValue hZ z₀ F ⟨fun s ↦ τ (s, 0), by fun_prop⟩ (.inl (h0 0)) (.inl (h0 1)) = 0 := by
    have : (⟨fun s ↦ τ (s, 0), by fun_prop⟩ : C(I, I)) = .const _ 0 := ContinuousMap.ext h0
    simp only [this]
    exact edgeValue_const hZ z₀ F 0 (.inl rfl)
  have e4 : edgeValue hZ z₀ F ⟨fun s ↦ τ (s, 1), by fun_prop⟩ (.inr (h1 0)) (.inr (h1 1)) = 0 := by
    have : (⟨fun s ↦ τ (s, 1), by fun_prop⟩ : C(I, I)) = .const _ 1 := ContinuousMap.ext h1
    simp only [this]
    exact edgeValue_const hZ z₀ F 1 (.inr rfl)
  rw [e1, e2, e3, e4, sub_zero] at key
  exact sub_eq_zero.1 key

/-- The first half of the parameter interval, stretched to `I`. -/
def stretchFirst : C(I, I) := ⟨fun t ↦ projIcc 0 1 zero_le_one (2 * t.1), by fun_prop⟩

/-- The second half of the parameter interval, stretched to `I`. -/
def stretchSecond : C(I, I) := ⟨fun t ↦ projIcc 0 1 zero_le_one (2 * t.1 - 1), by fun_prop⟩

theorem stretchFirst_zero : stretchFirst 0 = 0 := Subtype.ext (by simp [stretchFirst])

theorem stretchFirst_one : stretchFirst 1 = 1 := by simp [stretchFirst, projIcc_of_right_le]

theorem stretchSecond_one : stretchSecond 1 = 1 := by
  refine Subtype.ext ?_
  simp only [stretchSecond, ContinuousMap.coe_mk]
  norm_num

theorem stretchFirst_apply (t : I) (ht : t.1 ≤ 1 / 2) :
    stretchFirst t = ⟨2 * t.1, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ :=
  projIcc_of_mem zero_le_one _

theorem stretchSecond_apply (t : I) (ht : 1 / 2 < t.1) :
    stretchSecond t = ⟨2 * t.1 - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht.le, t.2.2⟩⟩ :=
  projIcc_of_mem zero_le_one _

/-- **Additivity.** The class of the map `F₃` obtained from `F₁` and `F₂` by concatenation in the
parameter is the sum of the classes. -/
theorem slabValue_trans {F₁ F₂ F₃ : C(slab {0, 1} (d + 2), Z)}
    (h : ∀ x : Fin (d + 2) → I, F₁ ⟨(1, x), .inl (.inr rfl)⟩ = F₂ ⟨(0, x), .inl (.inl rfl)⟩)
    (h₁ : ∀ (t : I) (x : Fin (d + 2) → I) (hx : (t, x) ∈ slab {0, 1} (d + 2))
      (hx' : (stretchFirst t, x) ∈ slab {0, 1} (d + 2)), t.1 ≤ 1 / 2 →
        F₃ ⟨(t, x), hx⟩ = F₁ ⟨(stretchFirst t, x), hx'⟩)
    (h₂ : ∀ (t : I) (x : Fin (d + 2) → I) (hx : (t, x) ∈ slab {0, 1} (d + 2))
      (hx' : (stretchSecond t, x) ∈ slab {0, 1} (d + 2)), 1 / 2 < t.1 →
        F₃ ⟨(t, x), hx⟩ = F₂ ⟨(stretchSecond t, x), hx'⟩) :
    slabValue hZ z₀ F₃ = slabValue hZ z₀ F₁ + slabValue hZ z₀ F₂ := by
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have f0 := stretchFirst_zero
  have f1 := stretchFirst_one
  have fm : stretchFirst m = 1 := by simp [stretchFirst, m]
  have s0 : stretchSecond 0 = 0 := by simp [stretchSecond, projIcc_of_le_left]
  have s1 := stretchSecond_one
  have sm : stretchSecond m = 0 := by simp [stretchSecond, m]
  let S : Set I := {0, m, 1}
  let p : C(slab S (d + 2), slab {0, 1} (d + 2)) := ⟨fun z ↦ ⟨(stretchFirst z.1.1, z.1.2), by
    rcases z.2 with (h | h | h) | h
    · exact .inl (.inl (by rw [h, f0]))
    · exact .inl (.inr (by rw [h, fm]; rfl))
    · exact .inl (.inr (by rw [h, f1]; rfl))
    · exact .inr h⟩, by fun_prop⟩
  let q : C(slab S (d + 2), slab {0, 1} (d + 2)) := ⟨fun z ↦ ⟨(stretchSecond z.1.1, z.1.2), by
    rcases z.2 with (h | h | h) | h
    · exact .inl (.inl (by rw [h, s0]))
    · exact .inl (.inl (by rw [h, sm]))
    · exact .inl (.inr (by rw [h, s1]; rfl))
    · exact .inr h⟩, by fun_prop⟩
  let F : C(slab S (d + 2), Z) :=
    ⟨fun z ↦ if z.1.1.1 ≤ 1 / 2 then F₁ (p z) else F₂ (q z), by
      refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
      intro z hz
      have hz : z.1.1 = m := Subtype.ext hz
      have h3 : p z = ⟨(1, z.1.2), .inl (.inr rfl)⟩ :=
        Subtype.ext (Prod.ext ((congrArg stretchFirst hz).trans fm) rfl)
      have h4 : q z = ⟨(0, z.1.2), .inl (.inl rfl)⟩ :=
        Subtype.ext (Prod.ext ((congrArg stretchSecond hz).trans sm) rfl)
      rw [h3, h4, h]⟩
  have hF₁ (z : slab S (d + 2)) (hz : z.1.1.1 ≤ 1 / 2) : F z = F₁ (p z) := ite_eq_left hz
  have hF₂ (z : slab S (d + 2)) (hz : 1 / 2 < z.1.1.1) : F z = F₂ (q z) := ite_eq_right hz.not_ge
  let τ : C(I × I, I) := ⟨fun z ↦ ⟨z.2.1 + (1 - z.2.1) * (z.1.1 / 2), by
    have h1 := z.1.2; have h2 := z.2.2
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]⟩, by fun_prop⟩
  have hτ (s t : I) : (τ (s, t)).1 = t.1 + (1 - t.1) * (s.1 / 2) := rfl
  have h₀₀ : τ (0, 0) = 0 := Subtype.ext (by simp [hτ])
  have h₀₁ : τ (0, 1) = 1 := Subtype.ext (by simp [hτ])
  have h₁₀ : τ (1, 0) = m := Subtype.ext (by simp [hτ, m])
  have h₁₁ : τ (1, 1) = 1 := Subtype.ext (by simp [hτ])
  have key := edgeValue_square hZ z₀ F τ (.inl h₀₀) (.inr (.inr h₀₁)) (.inr (.inl h₁₀))
    (.inr (.inr h₁₁))
  have e1 : edgeValue hZ z₀ F ⟨fun t ↦ τ (0, t), by fun_prop⟩ (.inl h₀₀) (.inr (.inr h₀₁)) =
      slabValue hZ z₀ F₃ := by
    refine edgeValue_eq_slabValue hZ z₀ F _ _ _ F₃ fun t x hx hx' ↦ ?_
    have ht : τ (0, t) = t := Subtype.ext (by simp [hτ])
    have hy : (t, x) ∈ slab S (d + 2) := ht ▸ hx'
    refine (congrArg F (Subtype.ext (Prod.ext ht rfl) :
      (⟨(τ (0, t), x), hx'⟩ : slab S (d + 2)) = ⟨_, hy⟩)).trans ?_
    rcases le_or_gt t.1 (1 / 2) with h3 | h3
    · exact (hF₁ _ h3).trans (h₁ t x hx (p ⟨(t, x), hy⟩).2 h3).symm
    · exact (hF₂ _ h3).trans (h₂ t x hx (q ⟨(t, x), hy⟩).2 h3).symm
  have e2 : edgeValue hZ z₀ F ⟨fun t ↦ τ (1, t), by fun_prop⟩ (.inr (.inl h₁₀))
      (.inr (.inr h₁₁)) = slabValue hZ z₀ F₂ := by
    refine edgeValue_eq_slabValue hZ z₀ F _ _ _ F₂ fun t x hx hx' ↦ ?_
    have h5 : (τ (1, t)).1 = 1 / 2 + t.1 / 2 := by rw [hτ, Set.Icc.coe_one]; ring
    rcases eq_or_ne t 0 with rfl | h3
    · refine (hF₁ _ (by change (τ (1, 0)).1 ≤ _; rw [h5]; simp)).trans ?_
      have h6 : p ⟨(τ (1, 0), x), hx'⟩ = ⟨(1, x), .inl (.inr rfl)⟩ :=
        Subtype.ext (Prod.ext ((congrArg stretchFirst h₁₀).trans fm) rfl)
      exact (congrArg F₁ h6).trans (h x)
    · have h4 : 0 < t.1 := lt_of_le_of_ne t.2.1 fun h ↦ h3 (Subtype.ext h.symm)
      refine (hF₂ _ (by change _ < (τ (1, t)).1; rw [h5]; linarith)).trans ?_
      refine congrArg F₂ (Subtype.ext (Prod.ext ?_ rfl))
      refine (projIcc_of_mem zero_le_one (x := 2 * (τ (1, t)).1 - 1) ?_).trans (Subtype.ext ?_)
      · rw [h5]; constructor <;> linarith [t.2.1, t.2.2]
      · change 2 * (τ (1, t)).1 - 1 = _
        rw [h5]; ring
  have e3 : edgeValue hZ z₀ F ⟨fun s ↦ τ (s, 0), by fun_prop⟩ (.inl h₀₀) (.inr (.inl h₁₀)) =
      slabValue hZ z₀ F₁ := by
    refine edgeValue_eq_slabValue hZ z₀ F _ _ _ F₁ fun t x hx hx' ↦ ?_
    have h5 : (τ (t, 0)).1 = t.1 / 2 := by rw [hτ, Set.Icc.coe_zero]; ring
    refine (hF₁ _ (by change (τ (t, 0)).1 ≤ _; rw [h5]; linarith [t.2.2])).trans ?_
    refine congrArg F₁ (Subtype.ext (Prod.ext ?_ rfl))
    refine (projIcc_of_mem zero_le_one (x := 2 * (τ (t, 0)).1) ?_).trans (Subtype.ext ?_)
    · rw [h5]; constructor <;> linarith [t.2.1, t.2.2]
    · change 2 * (τ (t, 0)).1 = _
      rw [h5]; ring
  have e4 : edgeValue hZ z₀ F ⟨fun s ↦ τ (s, 1), by fun_prop⟩ (.inr (.inr h₀₁))
      (.inr (.inr h₁₁)) = 0 := by
    have : (⟨fun s ↦ τ (s, 1), by fun_prop⟩ : C(I, I)) = .const _ 1 :=
      ContinuousMap.ext fun t ↦ Subtype.ext (by simp [hτ])
    simp only [this]
    exact edgeValue_const hZ z₀ F 1 (.inr (.inr rfl))
  rw [e1, e2, e3, e4, sub_zero] at key
  exact sub_eq_iff_eq_add.1 key

/-! ### Values on the boundary of the prism over a disk -/

/-- A cube `Iⁿ` with the disk `Dⁿ`: the map from `{0, 1} × Iⁿ ∪ I × ∂Iⁿ` to
`{0, 1} × Dⁿ ∪ I × Sⁿ⁻¹`, `n = d + 2`. -/
def slabDisk (d : ℕ) : C(slab {0, 1} (d + 2), (RelativeSuspension.pair (diskRim d)).snd) :=
  ⟨fun z ↦ ⟨(z.1.1, (diskHomeomorphCube (d + 2)).symm z.1.2), by
    rcases z.2 with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ((diskHomeomorphCube_mem_boundary_iff _).1 ?_))
      rw [Homeomorph.apply_symm_apply]
      exact h⟩, by fun_prop⟩

/-- **Values on the boundary of the prism over a disk.** There is an integer `l` such that for every
map `f` from `∂I × Dⁿ ∪ I × Sⁿ⁻¹` to an `n`-simple space the class of `f` in `πₙ`, read on the
sphere `Sⁿ`, is `l` times the class of `f` on the boundary of the cube. -/
theorem exists_prismValue_eq_smul (d : ℕ) :
    ∃ l : ℤ, ∀ {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z]
      (hZ : TopologicalSpace.IsNSimple (d + 2) Z) (z₀ : Z)
      (f : C((RelativeSuspension.pair (diskRim d)).snd, Z)),
      Additive.ofMul (sphereValue hZ z₀ (.mk (f.comp (prismSphereMap d)))) =
        l • slabValue hZ z₀ (f.comp (slabDisk d)) := by
  let θ : C((RelativeSuspension.pair (diskRim d)).snd, Cube.boundary (Fin (d + 3))) :=
    ⟨fun z ↦ ⟨Fin.cons z.1.1 (diskHomeomorphCube (d + 2) z.1.2), by
      refine Cube.boundary_fin_succ_iff.2 ?_
      rcases z.2 with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr ((diskHomeomorphCube_mem_boundary_iff _).2 h)⟩, by
      refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
      induction i using Fin.cases with
      | zero => fun_prop
      | succ i => fun_prop⟩
  obtain ⟨l, hl⟩ := exists_sphereValue_eq_smul (.mk (θ.comp (prismSphereMap d)))
  refine ⟨l, fun hZ z₀ f ↦ ?_⟩
  let ρ : C(Cube.boundary (Fin (d + 3)), (RelativeSuspension.pair (diskRim d)).snd) :=
    (slabDisk d).comp (edgeMap (d + 2) (.id I) (.inl rfl) (.inr rfl))
  have h1 : ρ.comp θ = .id _ := by
    refine ContinuousMap.ext fun z ↦ Subtype.ext (Prod.ext rfl ?_)
    exact (diskHomeomorphCube (d + 2)).symm_apply_apply _
  refine Eq.trans ?_ (hl hZ z₀ (f.comp ρ))
  refine congrArg (fun g ↦ Additive.ofMul (sphereValue hZ z₀ (.mk g))) ?_
  change f.comp (prismSphereMap d) = f.comp ((ρ.comp θ).comp (prismSphereMap d))
  rw [h1, ContinuousMap.id_comp]

/-- A map on `∂I × Dⁿ ∪ I × Sⁿ⁻¹` which extends over `I × Dⁿ` has the value zero. -/
theorem prismValue_of_extends (f : C((RelativeSuspension.pair (diskRim d)).snd, Z))
    (F : C(I × TopCat.disk.{0} (d + 2), Z))
    (hF : ∀ z : (RelativeSuspension.pair (diskRim d)).snd, F z.1 = f z) :
    sphereValue hZ z₀ (.mk (f.comp (prismSphereMap d))) = 1 := by
  refine (sphereValue_eq_one_iff hZ z₀).2 ?_
  let i : C((RelativeSuspension.pair (diskRim d)).snd, I × TopCat.disk.{0} (d + 2)) :=
    ContinuousMap.subtypeVal _
  have h1 : f.comp (prismSphereMap d) = F.comp (i.comp (prismSphereMap d)) :=
    ContinuousMap.ext fun x ↦ (hF _).symm
  have : ContractibleSpace (I × TopCat.disk.{0} (d + 2)) :=
    ((diskPrismHomeomorph d).symm.trans (diskHomeomorphCube (d + 3)) :
      I × TopCat.disk.{0} (d + 2) ≃ₜ (Fin (d + 3) → I)).contractibleSpace
  have h2 : (i.comp (prismSphereMap d)).Nullhomotopic :=
    (id_nullhomotopic (I × TopCat.disk.{0} (d + 2))).comp_left (i.comp (prismSphereMap d))
  rw [h1]
  exact h2.comp_right F

end TopComb.SimpleTarget
