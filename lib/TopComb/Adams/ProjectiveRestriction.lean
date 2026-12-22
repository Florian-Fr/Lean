module

public import TopComb.Adams.OddGL

/-!
# Restriction of the tautological class under an odd map

The outer product of the two unit vectors gives a partial isometry between
the tautological projection on the source and the pulled-back projection.
The orders of the reduced classes on adjacent odd-dimensional projective
spaces therefore bound the order in even dimension by divisibility. We
also identify a specific nonzero element of the kernel that any failure
of the desired divisibility on an even sphere would produce.
-/

@[expose] public section

noncomputable section

namespace TopComb.KTheory

open Examples Matrix TauCeti

variable {m n : ℕ} (f : C(Sphere m, Sphere n)) (hf : ∀ u, f (-u) = -f u)

/-- Projectivization of an odd continuous sphere map. -/
def oddProjectivization : C(RP m, RP n) :=
  let g := RealProjectiveSpace.mk n ∘ f
  have hg : ∀ u, g (-u) = g u := fun u => by
    simp only [g, Function.comp_apply, hf, RealProjectiveSpace.mk_neg]
  ⟨RealProjectiveSpace.lift m g hg, continuous_rpLift hg
    ((RealProjectiveSpace.isQuotientMap_mk n).continuous.comp f.continuous)⟩

theorem oddProjectivization_mk (u : Sphere m) :
    oddProjectivization f hf (RealProjectiveSpace.mk m u) =
      RealProjectiveSpace.mk n (f u) :=
  RealProjectiveSpace.lift_mk m _ _ u

private theorem unitCol_neg {j : ℕ} (v : Fin j → ℂ) : unitCol (-v) = -unitCol v := rfl

/-- The complexified tautological class is natural under projectivization. -/
theorem pull_oddProjectivization_rpLineC :
    pull (oddProjectivization f hf) (rpLineC n).toK = (rpLineC m).toK := by
  rw [pull_toK]
  apply Proj.toK_eq_of_mvnEquiv
  let w (u : Sphere m) := unitCol (complexifyVec u) * (unitCol (complexifyVec (f u)))ᴴ
  have hw : ∀ u, w (-u) = w u := by
    intro u
    simp only [w, hf, complexifyVec_neg, unitCol_neg, conjTranspose_neg, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
  have hc : Continuous w :=
    (continuous_unitCol.comp (continuous_complexifyVec m)).matrix_mul
      (continuous_unitCol.comp ((continuous_complexifyVec n).comp f.continuous)).matrix_conjTranspose
  refine ⟨((rpLineC n).comp _).mul_self, (rpLineC m).mul_self,
    RealProjectiveSpace.lift m w hw, continuous_rpLift hw hc, fun x => ?_, fun x => ?_⟩
  · induction x using RealProjectiveSpace.inductionOn with | h u => ?_
    change (RealProjectiveSpace.lift m w hw (RealProjectiveSpace.mk m u))ᴴ * _ =
      rpLineC n (oddProjectivization f hf (RealProjectiveSpace.mk m u))
    rw [RealProjectiveSpace.lift_mk, oddProjectivization_mk, rpLineC_mk]
    unfold w
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (unitCol _)ᴴ, conjTranspose_unitCol_mul (complexifyVec_dotProduct _),
      Matrix.one_mul, unitCol_mul_conjTranspose]
  · induction x using RealProjectiveSpace.inductionOn with | h u => ?_
    rw [RealProjectiveSpace.lift_mk, rpLineC_mk]
    unfold w
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (unitCol _)ᴴ, conjTranspose_unitCol_mul (complexifyVec_dotProduct _),
      Matrix.one_mul, unitCol_mul_conjTranspose]

/-- Restriction to a smaller projective space can only decrease the
order of the reduced tautological class in the divisibility order. -/
theorem addOrderOf_rpLineC_sub_one_dvd_of_le (h : m ≤ n) :
    addOrderOf ((rpLineC m).toK - 1) ∣ addOrderOf ((rpLineC n).toK - 1) := by
  obtain ⟨g, hg⟩ := Products.exists_sphere_embedding h
  have := addOrderOf_map_dvd (pull (oddProjectivization g hg)).toAddMonoidHom
    ((rpLineC n).toK - 1)
  change addOrderOf (pull (oddProjectivization g hg) ((rpLineC n).toK - 1)) ∣ _ at this
  rwa [map_sub, map_one, pull_oddProjectivization_rpLineC] at this

/-- The order on a positive even-dimensional projective space is one of
the two neighboring orders. -/
theorem addOrderOf_rpLineC_sub_one_even_cases (k : ℕ) :
    addOrderOf ((rpLineC (2 * (k + 1))).toK - 1) = 2 ^ k ∨
    addOrderOf ((rpLineC (2 * (k + 1))).toK - 1) = 2 ^ (k + 1) := by
  have hl := addOrderOf_rpLineC_sub_one_dvd_of_le (show 2 * k + 1 ≤ 2 * (k + 1) by omega)
  have hu := addOrderOf_rpLineC_sub_one_dvd_of_le (show 2 * (k + 1) ≤ 2 * (k + 1) + 1 by omega)
  rw [addOrderOf_rpLineC_sub_one] at hl hu
  obtain ⟨u, he⟩ := hl
  rw [he, pow_succ] at hu
  have h := (Nat.dvd_prime Nat.prime_two).mp
    (Nat.dvd_of_mul_dvd_mul_left (by positivity) hu)
  rcases h with rfl | rfl
  · exact Or.inl (by simpa using he)
  · exact Or.inr (he.trans (pow_succ _ _).symm)

end TopComb.KTheory

namespace TopComb.Adams

open Examples KTheory

/-- Failure of divisibility for a family on an even sphere forces the
nonzero multiple `a([L] - 1)` on the next odd-dimensional projective space
to vanish under every restriction induced by an odd sphere map. -/
theorem OddGL.nonzero_class_killed_by_restriction {k a : ℕ} (M : OddGL ℂ (2 * k) a)
    (ha : ¬ 2 ^ k ∣ a) :
    ∃ x : K (RP (2 * k + 1)), x ≠ 0 ∧
      ∀ (f : C(Sphere (2 * k), Sphere (2 * k + 1))) (hf : ∀ u, f (-u) = -f u),
        pull (oddProjectivization f hf) x = 0 := by
  refine ⟨a • ((rpLineC (2 * k + 1)).toK - 1), ?_, fun f hf => ?_⟩
  · rw [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_rpLineC_sub_one]
    exact ha
  · rw [map_nsmul, map_sub, map_one, pull_oddProjectivization_rpLineC, nsmul_eq_mul]
    exact M.natCast_mul_rpLineC_sub_one

end TopComb.Adams
