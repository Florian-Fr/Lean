module

public import AdmissiblePrescribable.PLTop.GenericCone
public import AdmissiblePrescribable.PLTop.PLVocab
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

/-!
# A generic apex off the affine pieces of a PL map (for C1♭ when `q = d - 2`)

For a PL map `δ : I^q → ℝ^d` with `q < d`, a generic point `a` of `ℝ^d` lies on no affine piece
of `δ`: if `δ = B` on a nonempty open subset of the cube, with `B` affine, then `a ∉ range B`
(`eventually_genericFilter_not_mem_pieces`). The property passes to `δ ∘ T` for a PL bijection
`T` mapping the cube into itself (`not_mem_range_of_comp`).

Tools: a finite closed cover of a nonempty open set has a member with interior in it
(`exists_inter_interior_nonempty`, Baire); affine maps agreeing on a nonempty open set are equal
(`AffineMap.eq_of_eqOn_isOpen`); an affine map injective on a nonempty open set has injective
linear part (`AffineMap.injective_linear_of_injOn_isOpen`).
-/

noncomputable section

open Set Filter Topology Module

namespace AdmissiblePrescribable

variable {k d : ℕ}

/-- A finite closed cover of a nonempty open set of `ℝ^k` has a member whose interior meets the
open set. -/
theorem exists_inter_interior_nonempty {n : ℕ} {C : Fin n → Set (Fin k → ℝ)}
    (hC : ∀ i, IsClosed (C i)) {U : Set (Fin k → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hcov : U ⊆ ⋃ i, C i) : ∃ i, (U ∩ interior (C i)).Nonempty := by
  let f : Option (Fin n) → Set (Fin k → ℝ) := fun j => Option.elim j Uᶜ C
  have hf : ∀ j, IsClosed (f j) := by
    rintro (_ | i)
    · exact hU.isClosed_compl
    · exact hC i
  have hcov' : ⋃ j, f j = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ U
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
      exact mem_iUnion.2 ⟨some i, hi⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  obtain ⟨x, hxU, hx⟩ := (dense_iUnion_interior_of_closed hf hcov').inter_open_nonempty U hU hne
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  rcases j with _ | i
  · exact absurd hxU (interior_subset hj : x ∈ Uᶜ)
  · exact ⟨i, x, hxU, hj⟩

/-- Near a point of an open set, points `x₀ + t • v` with small `t ≠ 0` lie in it. -/
private theorem exists_smul_add_mem {U : Set (Fin k → ℝ)} (hU : IsOpen U) {x₀ : Fin k → ℝ}
    (hx₀ : x₀ ∈ U) (v : Fin k → ℝ) : ∃ t : ℝ, t ≠ 0 ∧ t • v + x₀ ∈ U := by
  have hlim : Tendsto (fun t : ℝ => t • v + x₀) (𝓝[≠] 0) (𝓝 x₀) :=
    (((continuous_id.smul continuous_const).add continuous_const).tendsto' 0 x₀
      (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((hlim.eventually (hU.mem_nhds hx₀)).and self_mem_nhdsWithin).exists
  exact ⟨t, ht0, ht⟩

/-- Affine maps on `ℝ^k` that agree on a nonempty open set are equal. -/
theorem AffineMap.eq_of_eqOn_isOpen {F : Type*} [AddCommGroup F] [Module ℝ F]
    {A B : (Fin k → ℝ) →ᵃ[ℝ] F} {U : Set (Fin k → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : EqOn A B U) : A = B := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine AffineMap.ext_linear (LinearMap.ext fun v => ?_) (h hx₀)
  obtain ⟨t, ht0, ht⟩ := exists_smul_add_mem hU hx₀ v
  have h1 := h ht
  rw [← vadd_eq_add, AffineMap.map_vadd, AffineMap.map_vadd, h hx₀, map_smul, map_smul,
    vadd_eq_add, vadd_eq_add, add_left_inj] at h1
  exact smul_right_injective F ht0 h1

/-- An affine map on `ℝ^k` injective on a nonempty open set has injective linear part. -/
theorem AffineMap.injective_linear_of_injOn_isOpen {F : Type*} [AddCommGroup F] [Module ℝ F]
    {A : (Fin k → ℝ) →ᵃ[ℝ] F} {U : Set (Fin k → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : InjOn A U) : Function.Injective A.linear := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨t, ht0, ht⟩ := exists_smul_add_mem hU hx₀ v
  have h1 : A (t • v + x₀) = A x₀ := by
    rw [← vadd_eq_add, AffineMap.map_vadd, map_smul, hv, smul_zero, zero_vadd]
  have h2 := h ht hx₀ h1
  rw [add_eq_right, smul_eq_zero] at h2
  exact h2.resolve_left ht0

/-- **A generic point lies on no affine piece of a PL map** `δ : I^q → ℝ^d`, `q < d`. -/
theorem eventually_genericFilter_not_mem_pieces {q : ℕ} (hqd : q < d)
    {δ : (Fin q → ℝ) → Fin d → ℝ} (hδ : TauCeti.IsPiecewiseAffineOn δ (unitCube q)) :
    ∀ᶠ a in genericFilter (Fin d → ℝ), ∀ (B : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ)
      (V : Set (Fin q → ℝ)), IsOpen V → V.Nonempty → V ⊆ unitCube q → EqOn δ B V →
        a ∉ Set.range B := by
  obtain ⟨n, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hδ
  have hdir : ∀ i, (AffineSubspace.map (A i).toAffineMap ⊤).direction ≠ ⊤ := by
    intro i htop
    rw [AffineSubspace.map_direction, AffineSubspace.direction_top, Submodule.map_top] at htop
    have h1 := LinearMap.finrank_range_le (A i).toAffineMap.linear
    rw [htop, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
    omega
  filter_upwards [Filter.eventually_all.2 fun i => eventually_genericFilter_not_mem _ (hdir i)]
    with a ha B V hV hne hVI hδB haB
  obtain ⟨i, x, hxV, hxC⟩ := exists_inter_interior_nonempty (fun i => (hC i).isClosed) hV hne
    (hVI.trans hcov)
  have hB : B = (A i).toAffineMap := by
    refine AffineMap.eq_of_eqOn_isOpen (hV.inter isOpen_interior) ⟨x, hxV, hxC⟩
      fun y hy => ?_
    rw [← hδB hy.1]
    exact heq i ⟨hVI hy.1, interior_subset hy.2⟩
  obtain ⟨w, rfl⟩ := haB
  refine ha i ?_
  rw [hB]
  exact AffineSubspace.mem_map.2 ⟨w, AffineSubspace.mem_top ℝ _ w, rfl⟩

/-- **The pieces of `δ ∘ T`**: if a point lies on no affine piece of `δ` on the cube, it lies on
no affine piece of `δ ∘ T`, for `T` PL and injective mapping the cube into the cube. -/
theorem not_mem_range_of_comp {q : ℕ} {δ : (Fin q → ℝ) → Fin d → ℝ}
    {T : (Fin q → ℝ) → Fin q → ℝ} (hT : TauCeti.IsPiecewiseAffineOn T univ)
    (hTinj : Function.Injective T) (hTI : T '' unitCube q ⊆ unitCube q) {c : Fin d → ℝ}
    (hc : ∀ (B : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) (V : Set (Fin q → ℝ)), IsOpen V → V.Nonempty →
      V ⊆ unitCube q → EqOn δ B V → c ∉ Set.range B)
    (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) (U : Set (Fin q → ℝ)) (hU : IsOpen U)
    (hne : U.Nonempty) (hUI : U ⊆ unitCube q) (hA : EqOn (fun v => δ (T v)) A U) :
    c ∉ Set.range A := by
  obtain ⟨n, C, L, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hT
  obtain ⟨i, x, hxU, hxC⟩ := exists_inter_interior_nonempty (fun i => (hC i).isClosed) hU hne
    ((subset_univ _).trans hcov)
  set U' := U ∩ interior (C i)
  have hU' : IsOpen U' := hU.inter isOpen_interior
  have hTL : EqOn T (L i) U' := fun y hy => heq i ⟨mem_univ _, interior_subset hy.2⟩
  -- the piece `L i` of `T` is an affine bijection
  have hinj : Function.Injective (L i).toAffineMap.linear :=
    AffineMap.injective_linear_of_injOn_isOpen hU' ⟨x, hxU, hxC⟩ fun y hy z hz hyz =>
      hTinj ((hTL hy).trans (hyz.trans (hTL hz).symm))
  have hbij : Function.Bijective (L i).toAffineMap := by
    have hsurj : Function.Surjective (L i).toAffineMap.linear :=
      LinearMap.injective_iff_surjective.1 hinj
    exact ⟨(AffineMap.linear_injective_iff _).1 hinj, (AffineMap.linear_surjective_iff _).1 hsurj⟩
  set e := AffineEquiv.ofBijective hbij
  have he : ∀ y, e y = L i y := fun y => rfl
  have hes : Continuous e.symm := e.symm.toAffineMap.continuous_of_finiteDimensional
  -- the open set `V = e(U')`, on which `δ = A ∘ e⁻¹`
  set V := e.symm ⁻¹' U'
  have hV : IsOpen V := hU'.preimage hes
  have hVne : V.Nonempty :=
    ⟨e x, show e.symm (e x) ∈ U' by rw [e.symm_apply_apply]; exact ⟨hxU, hxC⟩⟩
  have hVI : V ⊆ unitCube q := by
    intro w hw
    have : w = T (e.symm w) := by rw [hTL hw, ← he, e.apply_symm_apply]
    rw [this]
    exact hTI ⟨_, hUI hw.1, rfl⟩
  have hδV : EqOn δ (A.comp e.symm.toAffineMap) V := by
    intro w hw
    have : δ w = δ (T (e.symm w)) := by rw [hTL hw, ← he, e.apply_symm_apply]
    rw [this]
    exact hA hw.1
  rintro ⟨y, rfl⟩
  exact hc _ V hV hVne hVI hδV ⟨e y, by simp⟩

end AdmissiblePrescribable
