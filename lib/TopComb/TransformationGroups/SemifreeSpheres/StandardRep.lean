module

public import TopComb.TransformationGroups.SemifreeDisks.FixedSubspace
public import TopComb.EquivariantHopf.RealSpheres.CharacterCoordinates
public import TauCeti.Analysis.Fourier.AddCircle

/-!
# Semifree orthogonal representations of the circle

The representation `StandardRep r k` of the circle `SO(2)` is the sum of `r` copies of the standard
representation, on `ℝ² = ℂ`, and of the trivial representation on `ℝᵏ`. Each semifree orthogonal
representation of the circle is isometric to one of them
(`exists_standard_coordinates`); see Bredon, *Introduction to Compact Transformation Groups*,
p. 349.
-/

@[expose] public section

noncomputable section

open Set Module
open scoped InnerProductSpace

namespace TopComb.SemifreeSpheres

open SemifreeDisks

/-- **The standard semifree representation**: the circle acts on `ℂʳ × ℝᵏ` by multiplication on the
first factor. -/
def StandardRep (r k : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℂ (Fin r) × EuclideanSpace ℝ (Fin k))

namespace StandardRep

variable {r k : ℕ}

instance : NormedAddCommGroup (StandardRep r k) :=
  inferInstanceAs (NormedAddCommGroup
    (WithLp 2 (EuclideanSpace ℂ (Fin r) × EuclideanSpace ℝ (Fin k))))

instance : InnerProductSpace ℝ (StandardRep r k) :=
  inferInstanceAs (InnerProductSpace ℝ
    (WithLp 2 (EuclideanSpace ℂ (Fin r) × EuclideanSpace ℝ (Fin k))))

/-- The coordinates of a vector. -/
def coords : StandardRep r k ≃L[ℝ] EuclideanSpace ℂ (Fin r) × EuclideanSpace ℝ (Fin k) :=
  WithLp.prodContinuousLinearEquiv 2 ℝ _ _

instance : FiniteDimensional ℝ (StandardRep r k) :=
  coords.symm.toLinearEquiv.finiteDimensional

theorem norm_sq (v : StandardRep r k) : ‖v‖ ^ 2 = ‖(coords v).1‖ ^ 2 + ‖(coords v).2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 v

/-- The dimension of the representation. -/
theorem finrank_eq : finrank ℝ (StandardRep r k) = 2 * r + k := by
  rw [coords.toLinearEquiv.finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
    ← finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin r)), finrank_euclideanSpace_fin,
    Complex.finrank_real_complex]

instance : SMul Circle (StandardRep r k) where
  smul g v := coords.symm ((g : ℂ) • (coords v).1, (coords v).2)

theorem coords_smul (g : Circle) (v : StandardRep r k) :
    coords (g • v) = ((g : ℂ) • (coords v).1, (coords v).2) := coords.apply_symm_apply _

instance : DistribMulAction Circle (StandardRep r k) where
  one_smul v := coords.injective (by simp [coords_smul])
  mul_smul g h v := coords.injective (by simp [coords_smul, mul_smul])
  smul_zero g := coords.injective (by simp [coords_smul])
  smul_add g v w := coords.injective (by simp [coords_smul])

instance : SMulCommClass Circle ℝ (StandardRep r k) where
  smul_comm g c v := coords.injective (by simp [coords_smul, smul_comm (g : ℂ) c])

instance : ContinuousSMul Circle (StandardRep r k) where
  continuous_smul := coords.symm.continuous.comp (by
    have h : Continuous fun p : Circle × StandardRep r k ↦ coords p.2 :=
      coords.continuous.comp continuous_snd
    exact ((continuous_subtype_val.comp continuous_fst).smul h.fst).prodMk h.snd)

theorem norm_smul_eq (g : Circle) (v : StandardRep r k) : ‖g • v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq, norm_sq, coords_smul, norm_smul, Circle.norm_coe, one_mul]

/-- The fixed vectors are those of the trivial summand. -/
theorem mem_fixedSubspace_iff {v : StandardRep r k} :
    v ∈ SemifreeDisks.fixedSubspace (StandardRep r k) ↔ (coords v).1 = 0 := by
  refine ⟨fun h ↦ ?_, fun h g ↦ coords.injective (by rw [coords_smul, h, smul_zero, ← h])⟩
  have h1 := congrArg (fun w ↦ (coords w).1) (h (Circle.exp Real.pi))
  simp only [coords_smul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_smul, one_smul] at h1
  have h2 : (2 : ℂ) • (coords v).1 = 0 := by
    rw [two_smul]
    nth_rw 1 [← h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The dimension of the fixed subspace. -/
theorem finrank_fixedSubspace : finrank ℝ (SemifreeDisks.fixedSubspace (StandardRep r k)) = k := by
  let e : SemifreeDisks.fixedSubspace (StandardRep r k) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearEquiv.ofBijective
      ((LinearMap.snd ℝ _ _ ∘ₗ coords.toLinearEquiv.toLinearMap) ∘ₗ
        (SemifreeDisks.fixedSubspace _).subtype)
      ⟨fun v w hvw ↦ Subtype.ext (coords.injective (Prod.ext
        ((mem_fixedSubspace_iff.1 v.2).trans (mem_fixedSubspace_iff.1 w.2).symm) hvw)),
      fun x ↦ ⟨⟨(coords (r := r)).symm (0, x), mem_fixedSubspace_iff.2 (by simp)⟩,
        congrArg Prod.snd ((coords (r := r)).apply_symm_apply (0, x))⟩⟩
  rw [e.finrank_eq, finrank_euclideanSpace_fin]

end StandardRep

/-! ### Coordinates of a semifree representation -/

/-- A continuous injective endomorphism of the circle is the identity or the inversion. -/
theorem circle_endo_eq {χ : Circle →* Circle} (hc : Continuous χ) (hinj : ∀ g, χ g = 1 → g = 1) :
    (∀ g, χ g = g) ∨ ∀ g, χ g = g⁻¹ := by
  obtain ⟨m, hm, -⟩ := (⟨χ, hc⟩ : Circle →ₜ* Circle).existsUnique_circle_eq_zpow
  have hm (g : Circle) : χ g = g ^ m := hm g
  have hm0 : m ≠ 0 := by
    rintro rfl
    have h1 := hinj (Circle.exp Real.pi) (by rw [hm, zpow_zero])
    have h2 := congrArg (fun z : Circle ↦ (z : ℂ).re) h1
    norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at h2
  have h1 : Circle.exp (2 * Real.pi / m) = 1 := hinj _ (by
    rw [hm, ← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hm0),
      Circle.exp_two_pi])
  obtain ⟨l, hl⟩ := Circle.exp_eq_one.1 h1
  have h2 : (1 : ℝ) = l * m := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
    field_simp at hl
    nlinarith [Real.pi_pos]
  have h3 : (1 : ℤ) = l * m := by exact_mod_cast h2
  rcases Int.isUnit_iff.1 (.of_mul_eq_one_right l h3.symm) with rfl | rfl
  · exact .inl fun g ↦ by rw [hm, zpow_one]
  · exact .inr fun g ↦ by rw [hm, zpow_neg_one]

/-- A complex number or its conjugate. -/
def conjIf (c : Prop) [Decidable c] : ℂ ≃ₗᵢ[ℝ] ℂ := if c then .refl ℝ ℂ else Complex.conjLIE

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction Circle V] [SMulCommClass Circle ℝ V] [ContinuousSMul Circle V]

/-- **Semifree orthogonal representations of the circle** are isometric to a sum of copies of the
standard representation and a trivial representation (Bredon, *Introduction to Compact
Transformation Groups*, p. 349). -/
theorem exists_standard_coordinates (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖)
    (hsemi : ∀ v : V, (∀ g : Circle, g • v = v) ∨ ∀ g : Circle, g • v = v → g = 1) :
    ∃ r, finrank ℝ V = 2 * r + finrank ℝ (SemifreeDisks.fixedSubspace V) ∧
      ∃ e : V ≃ₗᵢ[ℝ] StandardRep r (finrank ℝ (SemifreeDisks.fixedSubspace V)),
        ∀ (g : Circle) v, e (g • v) = g • e v := by
  classical
  let ρ : Circle →* (V ≃ₗᵢ[ℝ] V) :=
    { toFun := fun g ↦ ⟨DistribMulAction.toLinearEquiv ℝ V g, hiso g⟩
      map_one' := LinearIsometryEquiv.ext fun v ↦ one_smul _ v
      map_mul' := fun g h ↦ LinearIsometryEquiv.ext fun v ↦ mul_smul g h v }
  obtain ⟨I, _, χ, e, he, hr⟩ := RealRep.exists_coordinates ρ
  have he (g : Circle) (v : V) (i : I) : e (g • v) i = χ i g * e v i := he g v i
  let P : I → Prop := fun i ↦ ∃ g, χ i g ≠ 1
  have hP {i : I} (hi : ¬ P i) (g : Circle) : χ i g = 1 := by
    by_contra h
    exact hi ⟨g, h⟩
  -- The nontrivial characters are the identity and the inversion.
  have hχ {i : I} (hi : P i) : (∀ g, χ i g = g) ∨ ∀ g, χ i g = g⁻¹ := by
    obtain ⟨v, hv⟩ : EuclideanSpace.single i (1 : ℂ) ∈ range e := (hr _).2 fun j _ ↦ by
      rw [PiLp.single_apply]
      split_ifs <;> simp
    have hχv (g : Circle) : e (g • v) i = χ i g := by
      rw [he, hv, PiLp.single_apply, ite_eq_left rfl, mul_one]
    refine circle_endo_eq (continuous_induced_rng.2 ?_) fun g hg ↦ ?_
    · refine Continuous.congr (f := fun g : Circle ↦ e (g • v) i) ?_ hχv
      exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
        (e.continuous.comp (continuous_id.smul continuous_const)))
    · refine (hsemi v).elim (fun h ↦ ?_) fun h ↦ h g (e.injective (PiLp.ext fun j ↦ ?_))
      · obtain ⟨g', hg'⟩ := hi
        refine (hg' (Circle.ext ?_)).elim
        rw [← hχv, h, hv, PiLp.single_apply, ite_eq_left rfl, Circle.coe_one]
      · rw [he, hv, PiLp.single_apply]
        split_ifs with hj
        · rw [hj, hg, Circle.coe_one, mul_one]
        · rw [mul_zero]
  have hre {i : I} (hi : ¬ P i) (v : V) : ((e v i).re : ℂ) = e v i :=
    Complex.ext rfl ((hr (e v)).1 ⟨v, rfl⟩ i fun g ↦ by rw [hP hi, one_pow]).symm
  let a := Fintype.equivFin {i // P i}
  let b := Fintype.equivFin {i // ¬ P i}
  let c (i : I) : ℂ ≃ₗᵢ[ℝ] ℂ := conjIf (∀ g, χ i g = g)
  let f : V →ₗ[ℝ] StandardRep (Fintype.card {i // P i}) (Fintype.card {i // ¬ P i}) :=
    StandardRep.coords.symm.toLinearEquiv.toLinearMap ∘ₗ
      { toFun := fun v ↦ (WithLp.toLp 2 fun i ↦ c (a.symm i) (e v (a.symm i)),
          WithLp.toLp 2 fun i ↦ (e v (b.symm i)).re)
        map_add' := fun v w ↦ by ext i <;> simp
        map_smul' := fun t v ↦ by
          ext i
          · exact (congrArg (c _) (by simp)).trans ((c (a.symm i)).map_smul t (e v (a.symm i)))
          · simp }
  have hf (v : V) : StandardRep.coords (f v) = (WithLp.toLp 2 fun i ↦ c (a.symm i) (e v (a.symm i)),
      WithLp.toLp 2 fun i ↦ (e v (b.symm i)).re) := StandardRep.coords.apply_symm_apply _
  have hnorm (v : V) : ‖f v‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [StandardRep.norm_sq, hf, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← e.norm_map v, EuclideanSpace.norm_sq_eq, ← Fintype.sum_subtype_add_sum_subtype P]
    congr 1
    · simp only [LinearIsometryEquiv.norm_map]
      exact a.symm.sum_comp fun i ↦ ‖e v i‖ ^ 2
    · refine (b.symm.sum_comp fun i ↦ ‖(e v i).re‖ ^ 2).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← hre i.2 v, Complex.norm_real, Complex.ofReal_re]
  have hsurj : Function.Surjective f := fun w ↦ by
    obtain ⟨v, hv⟩ : (WithLp.toLp 2 fun i ↦ if hi : P i then
        (c i).symm ((StandardRep.coords w).1 (a ⟨i, hi⟩)) else
          (((StandardRep.coords w).2 (b ⟨i, hi⟩) : ℝ) : ℂ) : EuclideanSpace ℂ I) ∈ range e := by
      refine (hr _).2 fun i hi ↦ ?_
      have hPi : ¬ P i := by
        intro hPi
        have h1 : Circle.exp Real.pi ≠ 1 := fun h ↦ by
          have h2 := congrArg (fun z : Circle ↦ (z : ℂ).re) h
          norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at h2
        have h2 := hi (Circle.exp (Real.pi / 2))
        rcases hχ hPi with h | h <;> rw [h] at h2
        · rw [← Circle.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero] at h2
          exact h1 h2
        · rw [inv_pow, inv_eq_one, ← Circle.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
            mul_div_cancel₀ _ two_ne_zero] at h2
          exact h1 h2
      simp [hPi]
    refine ⟨v, StandardRep.coords.injective ?_⟩
    rw [hf]
    ext i
    · simp [hv, (a.symm i).2]
    · simp [hv, (b.symm i).2]
  let F : V ≃ₗᵢ[ℝ] StandardRep (Fintype.card {i // P i}) (Fintype.card {i // ¬ P i}) :=
    .ofSurjective ⟨f, hnorm⟩ hsurj
  have hFG (g : Circle) (v : V) : F (g • v) = g • F v := by
    refine StandardRep.coords.injective ?_
    change StandardRep.coords (f (g • v)) = StandardRep.coords (g • f v)
    rw [StandardRep.coords_smul, hf, hf]
    ext i
    · change c _ (e (g • v) _) = g * c _ (e v _)
      rw [he]
      by_cases hi : ∀ g, χ (a.symm i) g = g
      · have h1 : c (a.symm i) = .refl ℝ ℂ := ite_eq_left hi
        rw [h1, hi]
        rfl
      · have h1 : c (a.symm i) = Complex.conjLIE := ite_eq_right hi
        rw [h1, ((hχ (a.symm i).2).resolve_left hi) g, Circle.coe_inv_eq_conj]
        simp
    · change (e (g • v) _).re = (e v _).re
      rw [he, hP (b.symm i).2, Circle.coe_one, one_mul]
  have hk : finrank ℝ (SemifreeDisks.fixedSubspace V) = Fintype.card {i // ¬ P i} := by
    rw [← StandardRep.finrank_fixedSubspace (r := Fintype.card {i // P i})
      (k := Fintype.card {i // ¬ P i})]
    refine (F.toLinearEquiv.submoduleMap (SemifreeDisks.fixedSubspace V)).finrank_eq.trans
      (congrArg (fun S : Submodule ℝ (StandardRep _ _) ↦ finrank ℝ S) ?_)
    ext w
    refine ⟨?_, fun hw ↦ ⟨F.symm w, fun g ↦ F.injective ?_, F.apply_symm_apply w⟩⟩
    · rintro ⟨v, hv, rfl⟩ g
      exact (hFG g v).symm.trans (congrArg F (hv g))
    · rw [hFG, F.apply_symm_apply, hw g]
  rw [hk]
  exact ⟨_, F.toLinearEquiv.finrank_eq.trans StandardRep.finrank_eq, F, hFG⟩

end TopComb.SemifreeSpheres
