module

public import TopComb.IndexClasses.ProjectiveClasses

@[expose] public section

/-!
# The normal bundle in the space of operators

The normal bundle of the complex projective space with respect to a smooth retraction of an open set
of operators is isomorphic to the complex bundle of the maps `G` with `PG(1 - P) = 0`
(`TopComb.IndexClasses.normalIso`). So it is a normalized bundle whose stable class is the class of
the complex bundle (`TopComb.IndexClasses.cls_normalR`).
-/

noncomputable section

open Set Function Topology Module Filter PowerSeries
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.Geometry
open scoped ContDiff InnerProductSpace LinearAlgebra.Projectivization

namespace TopComb.IndexClasses

variable {m : ℕ}

section Star

theorem op_star_add (A B : Op m) : star (A + B) = star A + star B := star_add A B

theorem op_star_sub (A B : Op m) : star (A - B) = star A - star B := star_sub A B

theorem op_star_mul (A B : Op m) : star (A * B) = star B * star A := star_mul A B

theorem op_star_star (A : Op m) : star (star A) = A := star_star A

theorem op_star_zero : star (0 : Op m) = 0 := star_zero (Op m)

end Star

/-- The family of the maps `v ↦ (v - Pv) + σ(v - Pv)`. -/
def symmPart {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : C(K, E →L[ℝ] E)) (σ : E →L[ℝ] E) : C(K, E →L[ℝ] E) :=
  ⟨fun x ↦ (.id ℝ E + σ).comp (.id ℝ E - P x), by fun_prop⟩

section Normal

variable {O : Set (Op (m + 1))} {r : Op (m + 1) → Op (m + 1)} {g : C(O, ComplexLines (m + 1))}
  (H : IsSmoothRetraction O r (lineProj (m + 1)) g)

/-- The projections to the normal spaces of the projective space. -/
def nu : C(ComplexLines (m + 1), Op (m + 1) →L[ℝ] Op (m + 1)) :=
  ⟨IsSmoothRetraction.normalOp r (lineProj (m + 1)), H.continuous_normalOp⟩

variable (m) in
/-- The tangential part `PG(1 - P) + (1 - P)G^*P` with the same component in `Hom(L^⊥, L)`. -/
def tangentPart : C(ComplexLines (m + 1), Op (m + 1) →L[ℝ] Op (m + 1)) :=
  symmPart (realFam (famNormal (m + 1))) (starL' ℝ (A := Op (m + 1)) : Op (m + 1) →L[ℝ] Op (m + 1))

theorem tangentPart_apply (L : ComplexLines (m + 1)) (G : Op (m + 1)) : tangentPart m L G =
    (G - famNormal (m + 1) L G) + star (G - famNormal (m + 1) L G) := rfl

theorem tangentPart_of_mem {L : ComplexLines (m + 1)} {G : Op (m + 1)}
    (h : famNormal (m + 1) L G = G) : tangentPart m L G = 0 := by
  rw [tangentPart_apply, h, sub_self, op_star_zero, add_zero]

/-- The tangential part is the identity on the tangent space. -/
theorem tangentPart_of_tangent {L : ComplexLines (m + 1)} {A : Op (m + 1)} (h₁ : star A = A)
    (h₂ : lineProj (m + 1) L * A + A * lineProj (m + 1) L = A) : tangentPart m L A = A := by
  have h₃ : lineProj (m + 1) L * A * lineProj (m + 1) L = 0 := by
    have := congrArg (lineProj (m + 1) L * ·) h₂
    rwa [mul_add, ← mul_assoc, lineProj_mul_self, add_eq_left, ← mul_assoc] at this
  rw [tangentPart_apply, famNormal_apply, h₃, add_zero, sub_sub_cancel, op_star_mul, h₁,
    star_lineProj]
  exact h₂

/-- The tangential part is tangent. -/
theorem star_tangentPart (L : ComplexLines (m + 1)) (G : Op (m + 1)) :
    star (tangentPart m L G) = tangentPart m L G := by
  rw [tangentPart_apply, op_star_add, op_star_star]
  exact add_comm _ _

theorem mul_tangentPart (L : ComplexLines (m + 1)) (G : Op (m + 1)) :
    lineProj (m + 1) L * tangentPart m L G + tangentPart m L G * lineProj (m + 1) L =
      tangentPart m L G := by
  have h := lineProj_mul_self L
  have h' (A : Op (m + 1)) : lineProj (m + 1) L * (lineProj (m + 1) L * A) =
      lineProj (m + 1) L * A := by rw [← mul_assoc, h]
  simp only [tangentPart_apply, famNormal_apply, op_star_sub, op_star_add, op_star_mul,
    star_lineProj, mul_add, mul_sub, add_mul, sub_mul, h, h', mul_assoc]
  abel

/-- **The normal bundle is isomorphic to the complex form.** -/
def normalIso : FibreIso (nu H) (realFam (famNormal (m + 1))) (.id _) where
  T := ⟨fun L ↦ .id ℝ _ - tangentPart m L, by fun_prop⟩
  T' := ⟨fun L ↦ (nu H L).comp (realFam (famNormal (m + 1)) L), by fun_prop⟩
  proj_apply L G := by
    let D : Op (m + 1) →L[ℝ] Op (m + 1) := fderiv ℝ r (lineProj (m + 1) L)
    set N := famNormal (m + 1) L G with hN
    have hNN : famNormal (m + 1) L N = N :=
      congrArg (fun T : Op (m + 1) →L[ℂ] Op (m + 1) ↦ T G) (isIdempotentElem_famNormal L)
    have hD (A) : D (D A) = D A := H.fderiv_fderiv L A
    have h₁ : tangentPart m L (D N) = D N :=
      tangentPart_of_tangent (star_fderiv H L N) (fderiv_mul_add_mul H L N)
    change N = ((N - D N) - D (N - D N)) - tangentPart m L ((N - D N) - D (N - D N))
    rw [map_sub, hD, sub_self, sub_zero, map_sub, tangentPart_of_mem hNN, h₁, zero_sub,
      sub_neg_eq_add, sub_add_cancel]
  inv_apply L G h := by
    let D : Op (m + 1) →L[ℝ] Op (m + 1) := fderiv ℝ r (lineProj (m + 1) L)
    have hG : D G = 0 := sub_eq_self.1 (show G - D G = G from h)
    have h₁ : D (tangentPart m L G) = tangentPart m L G :=
      fderiv_eq_self H L (star_tangentPart L G) (mul_tangentPart L G)
    have h₂ : famNormal (m + 1) L (G - tangentPart m L G) = G - tangentPart m L G := by
      set B := G - famNormal (m + 1) L G with hB
      have e₁ : famNormal (m + 1) L B = 0 := by
        rw [hB, map_sub, sub_eq_zero]
        exact (congrArg (fun T : Op (m + 1) →L[ℂ] Op (m + 1) ↦ T G)
          (isIdempotentElem_famNormal L)).symm
      have e₂ : lineProj (m + 1) L * star B = 0 := by
        have : B * lineProj (m + 1) L = 0 := by
          rw [hB, famNormal_apply, sub_mul, add_mul, sub_mul, mul_assoc (_ * G), lineProj_mul_self]
          abel
        rw [← op_star_star (_ * star B), op_star_mul, op_star_star, star_lineProj, this,
          op_star_zero]
      have e₃ : famNormal (m + 1) L (star B) = star B := by
        rw [famNormal_apply, e₂, zero_mul, sub_zero, add_zero]
      rw [tangentPart_apply, ← hB, map_sub, map_add, e₁, e₃, zero_add, ← sub_sub, hB,
        sub_sub_cancel]
    change famNormal (m + 1) L (G - tangentPart m L G) -
      D (famNormal (m + 1) L (G - tangentPart m L G)) = G
    rw [h₂, map_sub, hG, h₁, zero_sub, sub_neg_eq_add, sub_add_cancel]
  bounded := exists_bound_of_compact _

/-- The complex normal bundle as a normalized bundle. -/
def normalC (m : ℕ) : OrBundle (ComplexLines (m + 1)) :=
  .ofComplex (famNormal (m + 1)) isIdempotentElem_famNormal (exists_bound_of_compact _)
    (k := m * m + m) fun L ↦ by
      have := finrank_range_famNormal L
      linarith [show (m + 1) * (m + 1) = m * m + m + (m + 1) by ring]

/-- The normal bundle as a normalized bundle. -/
def normalR : OrBundle (ComplexLines (m + 1)) :=
  (normalC m).back (normalIso H) H.isIdempotentElem_normalOp (exists_bound_of_compact _)

/-- **The stable class of the normal bundle** is the class of the complex normal bundle. -/
theorem cls_normalR (d : ℕ) :
    (normalR H).cls d = ccls (famNormal (m + 1)) isIdempotentElem_famNormal d :=
  cls_eq_ccls (ξ := normalR H) isIdempotentElem_famNormal (normalIso H) d

end Normal

end TopComb.IndexClasses
