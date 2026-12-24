module

public import TopComb.ClassifyingSpaces.CyclicPeriodicity.PeriodicComplex

/-!
# Recognition of the periodic complex of a finite cyclic group

Let `G` be a finite cyclic group with generator `g`, `T = 1 - g` and `N = 1 + g + ⋯ + g^{m-1}`. Let
`⋯ → C₂ → C₁ → C₀ → ℤ → 0` be an exact complex of `ℤG`-modules, free of rank one with given bases
`(x bₙ)_{x ∈ G}`, such that the augmentation maps `b₀` to `1` and the boundary of `b_{2j+1}` is a
combination of `b_{2j}` and `g b_{2j}` only. Then the complex is, after a choice of the signs of the
generators, the periodic complex `⋯ → ℤG --N→ ℤG --T→ ℤG`
(`TopComb.exists_periodicGenerators`). The same holds over any commutative ring `k` in place of `ℤ`,
with units of `k` in place of the signs.
-/

@[expose] public section

noncomputable section

namespace TopComb

universe u

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G] {g : G}

/-- The augmentation `k[G] → k`. -/
abbrev groupRingAugmentation (k G : Type u) [CommRing k] : MonoidAlgebra k G →ₗ[k] k :=
  (Finsupp.linearCombination k fun _ : G ↦ (1 : k)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

omit [CommGroup G] [Fintype G] in
theorem groupRingAugmentation_single (x : G) (a : k) :
    groupRingAugmentation k G (MonoidAlgebra.single x a) = a := by simp

omit [Fintype G] in
theorem leftRegular_single (x y : G) (a : k) :
    Representation.leftRegular k G x (MonoidAlgebra.single y a) = MonoidAlgebra.single (x * y) a :=
  Representation.ofMulAction_single x y a

omit [Fintype G] in
/-- Equivariant maps on `k[G]` that agree on `1` agree. -/
theorem leftRegular_hom_ext {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    {D E : MonoidAlgebra k G →ₗ[k] V}
    (hD : ∀ x, D ∘ₗ Representation.leftRegular k G x = ρ x ∘ₗ D)
    (hE : ∀ x, E ∘ₗ Representation.leftRegular k G x = ρ x ∘ₗ E)
    (h : D (MonoidAlgebra.single 1 1) = E (MonoidAlgebra.single 1 1)) : D = E := by
  refine (MonoidAlgebra.basis G k).ext fun x ↦ ?_
  have h₁ : MonoidAlgebra.basis G k x =
      Representation.leftRegular k G x (MonoidAlgebra.single 1 1) := by
    rw [leftRegular_single, mul_one, MonoidAlgebra.basis_apply]
  rw [h₁]
  have h₂ := LinearMap.congr_fun (hD x) (MonoidAlgebra.single 1 1)
  have h₃ := LinearMap.congr_fun (hE x) (MonoidAlgebra.single 1 1)
  simp only [LinearMap.comp_apply] at h₂ h₃
  rw [h₂, h₃, h]

omit [Fintype G] in
theorem cyclicDifference_comm (x : G) :
    cyclicDifference (Representation.leftRegular k G) g ∘ₗ Representation.leftRegular k G x =
      Representation.leftRegular k G x ∘ₗ cyclicDifference (Representation.leftRegular k G) g := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, cyclicDifference_apply, map_sub]
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm x g]

omit [Fintype G] in
theorem cyclicNorm_comm (m : ℕ) (x : G) :
    cyclicNorm (Representation.leftRegular k G) g m ∘ₗ Representation.leftRegular k G x =
      Representation.leftRegular k G x ∘ₗ cyclicNorm (Representation.leftRegular k G) g m := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, cyclicNorm, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm x]

/-- `N x = ε(x) N 1`. -/
theorem cyclicNorm_eq_smul (hg : ∀ x, x ∈ Subgroup.zpowers g) (v : MonoidAlgebra k G) :
    cyclicNorm (Representation.leftRegular k G) g (Nat.card G) v = groupRingAugmentation k G v •
      cyclicNorm (Representation.leftRegular k G) g (Nat.card G) (MonoidAlgebra.single 1 1) := by
  have h : cyclicNorm (Representation.leftRegular k G) g (Nat.card G) =
      (groupRingAugmentation k G).smulRight
        (cyclicNorm (Representation.leftRegular k G) g (Nat.card G)
          (MonoidAlgebra.single 1 1)) := by
    refine (MonoidAlgebra.basis G k).ext fun x ↦ ?_
    rw [LinearMap.smulRight_apply, MonoidAlgebra.basis_apply, groupRingAugmentation_single,
      one_smul, cyclicNorm_card _ hg, Representation.norm, LinearMap.sum_apply,
      LinearMap.sum_apply]
    simp only [leftRegular_single, mul_one]
    exact Fintype.sum_equiv (Equiv.mulRight x) _ _ fun _ ↦ rfl
  exact LinearMap.congr_fun h v

theorem coeff_cyclicNorm_one (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (cyclicNorm (Representation.leftRegular k G) g (Nat.card G)
      (MonoidAlgebra.single 1 1)).coeff 1 = 1 := by
  classical
  rw [cyclicNorm_card _ hg, Representation.norm, LinearMap.sum_apply]
  simp only [leftRegular_single, mul_one]
  rw [← MonoidAlgebra.coeffLinearEquiv_apply (R := k), map_sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

omit [Fintype G] in
/-- An equivariant endomorphism `D` of `k[G]` with image the kernel of the augmentation and
`D 1 = a + c g` is a unit multiple of `T`. -/
theorem exists_eq_smul_cyclicDifference
    {D : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G}
    (hD : ∀ x, D ∘ₗ Representation.leftRegular k G x = Representation.leftRegular k G x ∘ₗ D)
    (hr : LinearMap.range D = LinearMap.ker (groupRingAugmentation k G)) {a c : k}
    (h : D (MonoidAlgebra.single 1 1) = a • MonoidAlgebra.single 1 1 +
      c • MonoidAlgebra.single g 1) :
    ∃ s : kˣ, D = (s : k) • cyclicDifference (Representation.leftRegular k G) g := by
  classical
  have h₀ : groupRingAugmentation k G (D (MonoidAlgebra.single 1 1)) = 0 :=
    LinearMap.mem_ker.1 (hr ▸ LinearMap.mem_range_self D _)
  rw [h, map_add, map_smul, map_smul, groupRingAugmentation_single, groupRingAugmentation_single]
    at h₀
  obtain rfl : c = -a := eq_neg_of_add_eq_zero_right (by simpa using h₀)
  have hT : cyclicDifference (Representation.leftRegular k G) g (MonoidAlgebra.single 1 1) =
      MonoidAlgebra.single 1 1 - MonoidAlgebra.single g 1 := by
    rw [cyclicDifference_apply, leftRegular_single, mul_one]
  have h₁ : D = a • cyclicDifference (Representation.leftRegular k G) g := by
    refine leftRegular_hom_ext hD (fun x ↦ ?_) ?_
    · rw [LinearMap.smul_comp, cyclicDifference_comm, LinearMap.comp_smul]
    · rw [h, LinearMap.smul_apply, hT, smul_sub, neg_smul, sub_eq_add_neg]
  by_cases hg₁ : g = 1
  · refine ⟨1, ?_⟩
    have h₂ : cyclicDifference (Representation.leftRegular k G) g = 0 := by
      rw [cyclicDifference, hg₁, map_one]
      exact sub_self _
    rw [h₁, h₂, smul_zero, smul_zero]
  · have h₂ : cyclicDifference (Representation.leftRegular k G) g (MonoidAlgebra.single 1 1) ∈
        LinearMap.range D := by
      rw [hr, LinearMap.mem_ker, hT, map_sub, groupRingAugmentation_single,
        groupRingAugmentation_single, sub_self]
    obtain ⟨v, hv⟩ := h₂
    have h₃ := congrArg (fun w ↦ w.coeff 1) hv
    simp only [hT, h₁, LinearMap.smul_apply] at h₃
    have h₄ : a * (cyclicDifference (Representation.leftRegular k G) g v).coeff 1 = 1 := by
      simpa [Finsupp.single_apply, hg₁] using h₃
    exact ⟨Units.mkOfMulEqOne _ _ h₄, h₁⟩

/-- An equivariant endomorphism `D` of `k[G]` with image the image of `N` is a unit multiple of
`N`. -/
theorem exists_eq_smul_cyclicNorm (hg : ∀ x, x ∈ Subgroup.zpowers g)
    {D : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G}
    (hD : ∀ x, D ∘ₗ Representation.leftRegular k G x = Representation.leftRegular k G x ∘ₗ D)
    (hr : LinearMap.range D =
      LinearMap.range (cyclicNorm (Representation.leftRegular k G) g (Nat.card G))) :
    ∃ s : kˣ, D = (s : k) • cyclicNorm (Representation.leftRegular k G) g (Nat.card G) := by
  obtain ⟨v, hv⟩ : D (MonoidAlgebra.single 1 1) ∈
      LinearMap.range (cyclicNorm (Representation.leftRegular k G) g (Nat.card G)) :=
    hr ▸ LinearMap.mem_range_self D _
  let a := groupRingAugmentation k G v
  have h₁ : D = a • cyclicNorm (Representation.leftRegular k G) g (Nat.card G) := by
    refine leftRegular_hom_ext hD (fun x ↦ ?_) ?_
    · rw [LinearMap.smul_comp, cyclicNorm_comm, LinearMap.comp_smul]
    · rw [← hv, cyclicNorm_eq_smul hg, LinearMap.smul_apply]
  obtain ⟨w, hw⟩ : cyclicNorm (Representation.leftRegular k G) g (Nat.card G)
      (MonoidAlgebra.single 1 1) ∈ LinearMap.range D := hr ▸ LinearMap.mem_range_self _ _
  have h₂ := congrArg (fun w ↦ w.coeff 1) hw
  have h₃ : a * (cyclicNorm (Representation.leftRegular k G) g (Nat.card G) w).coeff 1 = 1 := by
    refine Eq.trans ?_ (h₂.trans (coeff_cyclicNorm_one hg))
    rw [h₁]
    rfl
  exact ⟨Units.mkOfMulEqOne _ _ h₃, h₁⟩

omit [Fintype G] in
theorem ker_units_smul {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (s : kˣ) (f : V →ₗ[k] W) : LinearMap.ker ((s : k) • f) = LinearMap.ker f := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.smul_apply]
  exact s.isUnit.smul_eq_zero

section Complex

variable {C : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
  (ρ : ∀ n, Representation k G (C n)) (b : ∀ n, Module.Basis G k (C n))
  (d : ∀ n, C (n + 1) →ₗ[k] C n)

omit [CommGroup G] [Fintype G] in
/-- The isomorphism `k[G] ≅ Cₙ` of the basis. -/
abbrev groupRingBasisEquiv (n : ℕ) : MonoidAlgebra k G ≃ₗ[k] C n :=
  (MonoidAlgebra.basis G k).equiv (b n) (Equiv.refl G)

omit [CommGroup G] [Fintype G] in
theorem groupRingBasisEquiv_single (n : ℕ) (x : G) :
    groupRingBasisEquiv b n (MonoidAlgebra.single x 1) = b n x := by
  rw [← MonoidAlgebra.basis_apply, Module.Basis.equiv_apply, Equiv.refl_apply]

omit [Fintype G] in
theorem groupRingBasisEquiv_comm (hb : ∀ n x y, ρ n x (b n y) = b n (x * y)) (n : ℕ) (x : G) :
    (groupRingBasisEquiv b n).toLinearMap ∘ₗ Representation.leftRegular k G x =
      ρ n x ∘ₗ (groupRingBasisEquiv b n).toLinearMap := by
  refine (MonoidAlgebra.basis G k).ext fun y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MonoidAlgebra.basis_apply, leftRegular_single,
    LinearEquiv.coe_coe, groupRingBasisEquiv_single, groupRingBasisEquiv_single, hb]

/-- The boundary, read in the given bases. -/
abbrev groupRingBoundary (n : ℕ) : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G :=
  (groupRingBasisEquiv b n).symm.toLinearMap ∘ₗ d n ∘ₗ (groupRingBasisEquiv b (n + 1)).toLinearMap

variable {ρ b d}

omit [Fintype G] in
theorem groupRingBoundary_comm (hb : ∀ n x y, ρ n x (b n y) = b n (x * y))
    (hd : ∀ n x, d n ∘ₗ ρ (n + 1) x = ρ n x ∘ₗ d n) (n : ℕ) (x : G) :
    groupRingBoundary b d n ∘ₗ Representation.leftRegular k G x =
      Representation.leftRegular k G x ∘ₗ groupRingBoundary b d n := by
  refine LinearMap.ext fun v ↦ (groupRingBasisEquiv b n).injective ?_
  have h₁ := LinearMap.congr_fun (groupRingBasisEquiv_comm ρ b hb (n + 1) x) v
  have h₂ := LinearMap.congr_fun (hd n x) (groupRingBasisEquiv b (n + 1) v)
  have h₃ := LinearMap.congr_fun (groupRingBasisEquiv_comm ρ b hb n x) (groupRingBoundary b d n v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    at h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃]

omit [CommGroup G] [Fintype G] in
/-- Exactness of the complex, read in the given bases. -/
theorem range_groupRingBoundary (hex : ∀ n, Function.Exact (d (n + 1)) (d n)) (n : ℕ) :
    LinearMap.range (groupRingBoundary b d (n + 1)) =
      LinearMap.ker (groupRingBoundary b d n) := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_eq, LinearEquiv.map_eq_zero_iff]
  refine Iff.trans ?_ (hex n _).symm
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨_, hw⟩, fun ⟨w, hw⟩ ↦ ⟨(groupRingBasisEquiv b (n + 2)).symm w, by
    rw [LinearEquiv.apply_symm_apply, hw]⟩⟩

omit [CommGroup G] [Fintype G] in
/-- Exactness in degree zero, read in the given bases. -/
theorem range_groupRingBoundary_zero {ε : C 0 →ₗ[k] k} (hε : ∀ x, ε (b 0 x) = 1)
    (hex : Function.Exact (d 0) ε) :
    ε ∘ₗ (groupRingBasisEquiv b 0).toLinearMap = groupRingAugmentation k G ∧
      LinearMap.range (groupRingBoundary b d 0) = LinearMap.ker (groupRingAugmentation k G) := by
  have h : ε ∘ₗ (groupRingBasisEquiv b 0).toLinearMap = groupRingAugmentation k G := by
    refine (MonoidAlgebra.basis G k).ext fun x ↦ ?_
    rw [LinearMap.comp_apply, MonoidAlgebra.basis_apply, groupRingAugmentation_single,
      LinearEquiv.coe_coe, groupRingBasisEquiv_single, hε]
  refine ⟨h, ?_⟩
  ext v
  rw [← h]
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_eq]
  refine Iff.trans ?_ (hex _).symm
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨_, hw⟩, fun ⟨w, hw⟩ ↦ ⟨(groupRingBasisEquiv b 1).symm w, by
    rw [LinearEquiv.apply_symm_apply, hw]⟩⟩

/-- The operator of the periodic complex in degree `n + 1 → n`: `T` for even `n` and `N` for odd
`n`. -/
def periodicOperator (k : Type u) [CommRing k] (g : G) (n : ℕ) :
    MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G :=
  if Even n then cyclicDifference (Representation.leftRegular k G) g
  else cyclicNorm (Representation.leftRegular k G) g (Nat.card G)

omit [Fintype G] in
theorem periodicOperator_two_mul (j : ℕ) :
    periodicOperator k g (2 * j) = cyclicDifference (Representation.leftRegular k G) g :=
  ite_eq_left (even_two_mul j)

omit [Fintype G] in
theorem periodicOperator_two_mul_add_one (j : ℕ) :
    periodicOperator k g (2 * j + 1) =
      cyclicNorm (Representation.leftRegular k G) g (Nat.card G) :=
  ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one j))

/-- In the given bases the boundaries are unit multiples of `T` and `N`. -/
theorem exists_boundary_eq_periodicOperator (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hb : ∀ n x y, ρ n x (b n y) = b n (x * y))
    (hd : ∀ n x, d n ∘ₗ ρ (n + 1) x = ρ n x ∘ₗ d n) {ε : C 0 →ₗ[k] k}
    (hε : ∀ x, ε (b 0 x) = 1) (hex₀ : Function.Exact (d 0) ε)
    (hex : ∀ n, Function.Exact (d (n + 1)) (d n))
    (hs : ∀ j, ∃ a c : k, d (2 * j) (b (2 * j + 1) 1) = a • b (2 * j) 1 + c • b (2 * j) g)
    (n : ℕ) : ∃ s : kˣ, groupRingBoundary b d n = (s : k) • periodicOperator k g n := by
  obtain ⟨hNT, hTN, hTε, -⟩ := exact_periodicComplex k hg
  have hodd (j : ℕ) (hr : LinearMap.range (groupRingBoundary b d (2 * j)) =
      LinearMap.ker (groupRingAugmentation k G)) :
      ∃ s : kˣ, groupRingBoundary b d (2 * j) = (s : k) • periodicOperator k g (2 * j) := by
    obtain ⟨a, c, h⟩ := hs j
    rw [periodicOperator_two_mul]
    refine exists_eq_smul_cyclicDifference (groupRingBoundary_comm hb hd _) hr (a := a)
      (c := c) ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      groupRingBasisEquiv_single, h, LinearEquiv.symm_apply_eq, map_add, map_smul, map_smul,
      groupRingBasisEquiv_single, groupRingBasisEquiv_single]
  induction n with
  | zero => exact hodd 0 (range_groupRingBoundary_zero hε hex₀).2
  | succ n ih =>
    obtain ⟨s, hs'⟩ := ih
    have hr := range_groupRingBoundary (b := b) hex n
    rw [hs', ker_units_smul] at hr
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [periodicOperator_two_mul, LinearMap.exact_iff.1 hNT] at hr
      rw [periodicOperator_two_mul_add_one]
      exact exists_eq_smul_cyclicNorm hg (groupRingBoundary_comm hb hd _) hr
    · rw [periodicOperator_two_mul_add_one, LinearMap.exact_iff.1 hTN,
        ← LinearMap.exact_iff.1 hTε] at hr
      exact hodd (j + 1) hr

/-- **Recognition of the periodic complex.** An augmented exact complex of free `k[G]`-modules of
rank one, with the stated condition on the boundaries of the generators of odd degree, is isomorphic
to the periodic complex; the isomorphisms carry `x ∈ G` to a unit multiple of `x bₙ`, for
`k = ℤ` to `± x bₙ`. -/
theorem exists_periodicGenerators (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hb : ∀ n x y, ρ n x (b n y) = b n (x * y))
    (hd : ∀ n x, d n ∘ₗ ρ (n + 1) x = ρ n x ∘ₗ d n) {ε : C 0 →ₗ[k] k}
    (hε : ∀ x, ε (b 0 x) = 1) (hex₀ : Function.Exact (d 0) ε)
    (hex : ∀ n, Function.Exact (d (n + 1)) (d n))
    (hs : ∀ j, ∃ a c : k, d (2 * j) (b (2 * j + 1) 1) = a • b (2 * j) 1 + c • b (2 * j) g) :
    ∃ φ : ∀ n, (Representation.leftRegular k G).Equiv (ρ n),
      (∀ n, ∃ s : kˣ, ∀ x, φ n (MonoidAlgebra.single x 1) = (s : k) • b n x) ∧
      (∀ v, ε (φ 0 v) = groupRingAugmentation k G v) ∧
      ∀ n v, d n (φ (n + 1) v) = φ n (periodicOperator k g n v) := by
  choose u hu using exists_boundary_eq_periodicOperator hg hb hd hε hex₀ hex hs
  let s : ℕ → kˣ := fun n ↦ ∏ i ∈ Finset.range n, (u i)⁻¹
  let ψ (n : ℕ) : MonoidAlgebra k G ≃ₗ[k] C n :=
    (groupRingBasisEquiv b n).trans (LinearEquiv.smulOfUnit (s n))
  have hψ (n : ℕ) (v : MonoidAlgebra k G) :
      ψ n v = (s n : k) • groupRingBasisEquiv b n v := rfl
  let φ (n : ℕ) : (Representation.leftRegular k G).Equiv (ρ n) :=
    Representation.Equiv.mk (ψ n) fun x ↦ LinearMap.ext fun v ↦ by
      have h := LinearMap.congr_fun (groupRingBasisEquiv_comm ρ b hb n x) v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h ⊢
      rw [hψ, hψ, h, map_smul]
  have hφ (n : ℕ) (v : MonoidAlgebra k G) :
      φ n v = (s n : k) • groupRingBasisEquiv b n v := rfl
  refine ⟨φ, fun n ↦ ⟨s n, fun x ↦ ?_⟩, fun v ↦ ?_, fun n v ↦ ?_⟩
  · rw [hφ, groupRingBasisEquiv_single]
  · have h := LinearMap.congr_fun (range_groupRingBoundary_zero (d := d) hε hex₀).1 v
    rw [hφ, ← h]
    simp [s]
  · have h := congrArg (groupRingBasisEquiv b n) (LinearMap.congr_fun (hu n) v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.smul_apply, map_smul] at h
    have h₁ : (s (n + 1) : k) * (u n : k) = s n := by
      rw [← Units.val_mul]
      simp only [s, Finset.prod_range_succ, inv_mul_cancel_right]
    rw [hφ, hφ, map_smul, h, smul_smul, h₁]

end Complex

end TopComb
