module

public import TopComb.TopObstruction.Primary
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# Alternating cochains

A cochain on ordered faces is *alternating* (`IsAlt`) if reordering a tuple multiplies its value
by the sign of the permutation. Sums, multiples and transfers of alternating cochains are
alternating, and the ray cochain is alternating (`isAlt_rayCochain`). So the transfer argument
yields an alternating equivariant cochain (`exists_isEqv_isAlt_cobdry_eq_on`); this lets the
bubbles of `TopObstruction.Bubble` read the cochain off one enumeration of each face.
-/

noncomputable section

open Finset

namespace TopComb.TopObstruction

variable {U : Type*}

/-- `e` is alternating: `e (x ∘ π) = sign π · e x`. -/
def IsAlt {k : ℕ} (e : (Fin k → U) → ℤ) : Prop :=
  ∀ (x : Fin k → U) (π : Equiv.Perm (Fin k)), e (x ∘ π) = (Equiv.Perm.sign π : ℤ) * e x

theorem IsAlt.add {k : ℕ} {e e' : (Fin k → U) → ℤ} (he : IsAlt e) (he' : IsAlt e') :
    IsAlt (e + e') := by
  intro x π
  simp only [Pi.add_apply, he x π, he' x π]
  ring

theorem IsAlt.zsmul {k : ℕ} {e : (Fin k → U) → ℤ} (he : IsAlt e) (a : ℤ) : IsAlt (a • e) := by
  intro x π
  simp only [Pi.smul_apply, smul_eq_mul, he x π]
  ring

theorem IsAlt.sum {k : ℕ} {ι : Type*} (s : Finset ι) {e : ι → (Fin k → U) → ℤ}
    (he : ∀ i ∈ s, IsAlt (e i)) : IsAlt (∑ i ∈ s, e i) := by
  intro x π
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => he i hi x π

section Transfer

variable {G : Type*} [Group G] [Fintype G] [MulAction G U]

theorem IsAlt.transfer {k : ℕ} (P : Subgroup G) (χ : G →* ℤˣ) {e : (Fin k → U) → ℤ}
    (he : IsAlt e) : IsAlt (transfer P χ e) := by
  intro x π
  simp only [TopObstruction.transfer, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h := he (fun i => q.out⁻¹ • x i) π
  simp only [Function.comp_def] at h ⊢
  rw [h]
  ring

omit [Fintype G] in
theorem exists_int_sum_index_eq_one (P : ℕ → Subgroup G)
    (hP : ∀ p : ℕ, p.Prime → ¬ p ∣ (P p).index) :
    ∃ a : {p : ℕ // p.Prime} →₀ ℤ, ∑ p ∈ a.support, a p * ((P p.1).index : ℤ) = 1 := by
  classical
  let f : {p : ℕ // p.Prime} → ℤ := fun p => ((P p.1).index : ℤ)
  have hI : Ideal.span (Set.range f) = ⊤ := by
    by_contra hI
    set n := Submodule.IsPrincipal.generator (Ideal.span (Set.range f)) with hn
    have hspan : Ideal.span {n} = Ideal.span (Set.range f) :=
      Submodule.IsPrincipal.span_singleton_generator _
    have hnu : ¬ IsUnit n := fun hu =>
      hI (by rw [← hspan, Ideal.span_singleton_eq_top]; exact hu)
    have hn1 : n.natAbs ≠ 1 := fun h => hnu (Int.isUnit_iff_natAbs_eq.2 h)
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    have hmem : f ⟨p, hp⟩ ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨_, rfl⟩
    rw [← hspan, Ideal.mem_span_singleton] at hmem
    have h := (Int.natCast_dvd.2 hpn).trans hmem
    exact hP p hp (Int.natCast_dvd_natCast.1 h)
  have h1 : (1 : ℤ) ∈ Ideal.span (Set.range f) := hI ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h1
  refine ⟨a, ?_⟩
  rw [← ha, Finsupp.sum]
  simp only [smul_eq_mul, f]

/-- **The transfer argument for alternating cochains.** As `exists_isEqv_cobdry_eq_on`, with
alternating cochains. -/
theorem exists_isEqv_isAlt_cobdry_eq_on [DecidableEq U] {k : ℕ} {χ : G →* ℤˣ}
    {T : Set (Fin (k + 2) → U)} (hT : ∀ (g : G), ∀ x ∈ T, (fun i => g • x i) ∈ T)
    {c : (Fin (k + 2) → U) → ℤ} (hc : IsEqv ⊤ χ c)
    (hP : ∀ p : ℕ, p.Prime → ∃ P : Subgroup G, ¬ p ∣ P.index ∧
      ∃ e : (Fin (k + 1) → U) → ℤ, IsEqv P χ e ∧ IsAlt e ∧ ∀ x ∈ T, cobdry e x = c x) :
    ∃ e : (Fin (k + 1) → U) → ℤ, IsEqv ⊤ χ e ∧ IsAlt e ∧ ∀ x ∈ T, cobdry e x = c x := by
  classical
  choose! P hPp e he hea hec using hP
  obtain ⟨a, ha⟩ := exists_int_sum_index_eq_one P hPp
  refine ⟨∑ p ∈ a.support, a p • transfer (P p.1) χ (e p.1), ?_, ?_, fun x hx => ?_⟩
  · exact IsEqv.sum _ fun p _ => (isEqv_transfer (he p.1 p.2)).zsmul _
  · exact IsAlt.sum _ fun p _ => ((hea p.1 p.2).transfer _ _).zsmul _
  · rw [cobdry_sum]
    have hx' : ∀ p ∈ a.support, (cobdry (a p • transfer (P p.1) χ (e p.1))) x =
        a p * ((P p.1).index : ℤ) * c x := by
      intro p _
      rw [cobdry_zsmul, cobdry_transfer]
      have htr : transfer (P p.1) χ (cobdry (e p.1)) x = transfer (P p.1) χ c x := by
        simp only [TopObstruction.transfer]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hec p.1 p.2 _ (hT _ x hx)]
      simp only [Pi.smul_apply, smul_eq_mul, htr, transfer_of_isEqv _ hc]
      ring
    rw [Finset.sum_apply, Finset.sum_congr rfl hx', ← Finset.sum_mul, ha, one_mul]

end Transfer

/-! ## The ray cochain is alternating -/

section Ray

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
  (b : Module.Basis (Fin (m + 1)) ℝ V)

theorem rdet_comp_perm (w : V) (Q : Fin (m + 1) → V) (π : Equiv.Perm (Fin (m + 1))) :
    rdet b w (Q ∘ π) = (Equiv.Perm.sign π : ℝ) * rdet b w Q := by
  set M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    Matrix.of (Matrix.vecCons (vcoord b w) fun i => hcoord b (Q i))
  have hM : (Matrix.of (Matrix.vecCons (vcoord b w) fun i => hcoord b ((Q ∘ π) i))) =
      M.submatrix (Equiv.Perm.decomposeFin.symm (0, π)) id := by
    ext r s
    cases r using Fin.cases with
    | zero => simp [M, Equiv.Perm.decomposeFin_symm_apply_zero]
    | succ r => simp [M, Equiv.Perm.decomposeFin_symm_apply_succ]
  rw [rdet, hM, Matrix.det_permute, Equiv.Perm.decomposeFin.symm_sign]
  simp [rdet, M]

theorem rayHits_comp_perm {w : V} {Q : Fin (m + 1) → V} (π : Equiv.Perm (Fin (m + 1))) :
    RayHits w (Q ∘ π) ↔ RayHits w Q := by
  constructor
  · rintro ⟨t, ht, μ, hμ, hμ1, hμQ⟩
    refine ⟨t, ht, μ ∘ π.symm, fun i => hμ _, ?_, ?_⟩
    · rw [← hμ1]
      exact Equiv.sum_comp π.symm μ
    · rw [← hμQ]
      exact (Equiv.sum_comp π (fun i => (μ ∘ π.symm) i • Q i)).symm.trans (by simp)
  · rintro ⟨t, ht, μ, hμ, hμ1, hμQ⟩
    refine ⟨t, ht, μ ∘ π, fun i => hμ _, ?_, ?_⟩
    · rw [← hμ1]
      exact Equiv.sum_comp π μ
    · rw [← hμQ]
      exact Equiv.sum_comp π (fun i => μ i • Q i)

variable {G : Type*} [Group G] [MulAction G U]

theorem faceTuple_comp_perm {K : Set (Finset U)} {k : ℕ} {x : Fin k → U}
    (π : Equiv.Perm (Fin k)) : FaceTuple K (x ∘ π) ↔ FaceTuple K x := by
  constructor
  · rintro ⟨hinj, c, hc, hxc⟩
    refine ⟨fun i j h => ?_, c, hc, fun i => ?_⟩
    · have := @hinj (π.symm i) (π.symm j) (by simpa using h)
      simpa using this
    · simpa using hxc (π.symm i)
  · rintro ⟨hinj, c, hc, hxc⟩
    exact ⟨hinj.comp π.injective, c, hc, fun i => hxc _⟩

theorem sign_units_mul (s : ℤˣ) (x : ℝ) :
    (SignType.sign (((s : ℤ) : ℝ) * x) : ℤ) = (s : ℤ) * (SignType.sign x : ℤ) := by
  rcases Int.units_eq_one_or s with h | h
  · simp [h]
  · simp [h, Left.sign_neg]

/-- The ray cochain is alternating: reordering a face by `π` multiplies it by `sign π`. -/
theorem isAlt_rayCochain [FiniteDimensional ℝ V] (K : Set (Finset U)) (y : U → V) (w : V) :
    IsAlt (rayCochain b K y w) := by
  classical
  intro z π
  unfold rayCochain
  by_cases h : FaceTuple K z
  · rw [ite_eq_left ((faceTuple_comp_perm π).2 h), ite_eq_left h]
    unfold ray
    have hQ : (fun i => y ((z ∘ π) i)) = (fun i => y (z i)) ∘ π := rfl
    by_cases hr : RayHits w (fun i => y (z i))
    · rw [hQ, ite_eq_left ((rayHits_comp_perm π).2 hr), ite_eq_left hr, rdet_comp_perm,
        show ((Equiv.Perm.sign π : ℤˣ) : ℝ) = (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) from rfl,
        sign_units_mul]
      ring
    · rw [hQ, ite_eq_right (fun h' => hr ((rayHits_comp_perm π).1 h')), ite_eq_right hr,
        mul_zero]
  · rw [ite_eq_right (fun h' => h ((faceTuple_comp_perm π).1 h')), ite_eq_right h, mul_zero]

end Ray

end TopComb.TopObstruction
