module

public import TopComb.Cohomology.SpherePeriodForget
public import TauCeti.LinearAlgebra.Trace.Exact

/-!
# Integral trace calculation for a spherical complex

For a nonidentity translation on the chains of a finite free complex, all
chain traces vanish. Additivity over the two short exact sequences of cycles
and boundaries gives the action on top homology, without choosing a field
or assuming the orientation is preserved.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace TopComb.SpherePeriod

variable {G : Type} [Group G]

/-- Trace of a group element on an integral representation. -/
def tr (M : Rep.{0} ℤ G) (g : G) := LinearMap.trace ℤ M.V (M.ρ g)

theorem tr_iso {M N : Rep.{0} ℤ G} (e : M ≅ N) (g : G) : tr M g = tr N g := by
  let u := ((underlying G).mapIso e).toLinearEquiv
  have hu : u.conj (M.ρ g) = N.ρ g := by
    apply LinearMap.ext
    intro x
    have hm : u (M.ρ g (u.symm x)) = N.ρ g (u (u.symm x)) :=
      LinearMap.congr_fun (e.hom.hom.isIntertwining' g) _
    rw [u.apply_symm_apply] at hm
    exact hm
  exact ((LinearMap.trace_conj' (M.ρ g) u).symm.trans (congrArg _ hu))

theorem tr_zero {M : Rep.{0} ℤ G} (h : IsZero M) (g : G) : tr M g = 0 := by
  have hv := (underlying G).map_isZero h
  have : Subsingleton M.V := ModuleCat.isZero_iff_subsingleton.mp hv
  exact (congrArg _ (show M.ρ g = 0 by ext; exact Subsingleton.elim _ _)).trans (map_zero _)

theorem tr_unit (g : G) : tr (𝟙_ (Rep.{0} ℤ G)) g = 1 := by
  change LinearMap.trace ℤ ℤ LinearMap.id = 1
  rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]

theorem tr_exact {S : ShortComplex (Rep.{0} ℤ G)} (h : S.ShortExact)
    (hf : Module.Finite ℤ S.X₂.V) (hl : Module.Free ℤ S.X₁.V) (hr : Module.Free ℤ S.X₃.V)
    (g : G) : tr S.X₂ g = tr S.X₁ g + tr S.X₃ g :=
  LinearMap.trace_eq_add_of_exact (i := S.f.hom.toLinearMap) (π := S.g.hom.toLinearMap)
    ((Rep.mono_iff_injective _).mp h.mono_f) ((Rep.epi_iff_surjective _).mp h.epi_g)
    ((Rep.exact_iff_function_exact S).mp h.exact) (S.f.hom.isIntertwining' g).symm
    (S.g.hom.isIntertwining' g)

/-- On a rank-one integral representation the trace determines the action. -/
theorem action_eq_trace {M : Rep.{0} ℤ G} (e : M.V ≃ₗ[ℤ] ℤ) (g : G) (x : M.V) :
    e (M.ρ g x) = tr M g * e x := by
  let f := e.conj (M.ρ g)
  have hf : f = (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (f 1) :=
    LinearMap.ext_ring (by simp)
  have ht : tr M g = f 1 := by
    calc tr M g = LinearMap.trace ℤ ℤ f := (LinearMap.trace_conj' _ e).symm
         _ = _ := (congrArg (LinearMap.trace ℤ ℤ) hf).trans (LinearMap.trace_smulRight _ _)
  have hx : e (M.ρ g x) = f (e x) := by simp [f, LinearEquiv.conj_apply]
  exact hx.trans ((LinearMap.congr_fun hf _).trans (by
    rw [LinearMap.smulRight_apply, LinearMap.id_apply, smul_eq_mul, ht, mul_comm]))

variable (C : ChainComplex (Rep.{0} ℤ G) ℕ)
  (hfree : ∀ i, Module.Free ℤ (C.X i).V)
  (hfin : ∀ i, Module.Finite ℤ (C.X i).V)
  (g : G) (hg : ∀ i, tr (C.X i) g = 0)

include hfree hfin hg in
private theorem cycle_trace (i : ℕ) :
    tr (C.cycles (i + 1)) g = -tr (boundaries C i) g := by
  have := hfree i
  have := hfree (i + 1)
  have hz := Module.Free.of_injective_of_projective_of_isPrincipalIdealRing
    (C.iCycles (i + 1)).hom.toLinearMap ((Rep.mono_iff_injective _).mp inferInstance)
  exact eq_neg_of_add_eq_zero_left
    ((tr_exact (cycleSequence_exact C (i := i + 1) (j := i) rfl) (hfin _) hz
      (free_boundaries C i) g).symm.trans (hg _))

include hfree hfin in
private theorem homology_trace (i : ℕ) (hh : Module.Free ℤ (C.homology i).V) :
    tr (C.cycles i) g = tr (boundaries C i) g + tr (C.homology i) g := by
  have := hfree i
  have := hfin i
  have hz := Module.Finite.of_injective (C.iCycles i).hom.toLinearMap
    ((Rep.mono_iff_injective _).mp inferInstance)
  exact tr_exact (homologySequence_exact C i) hz (free_boundaries C i) hh g

include hfree hfin hg in
/-- The Lefschetz trace identity for a fixed-point-free permutation of
cellular generators in every degree of a homology sphere. -/
theorem top_trace {n : ℕ} (hn : 0 < n)
    (hb : ∃ m : ℕ, ∀ i > m, IsZero (C.X i))
    (h₀ : C.homology 0 ≅ 𝟙_ (Rep.{0} ℤ G))
    (ht : Module.Free ℤ (C.homology n).V)
    (hv : ∀ i, i ≠ 0 → i ≠ n → IsZero (C.homology i)) :
    tr (C.homology n) g = (-1) ^ (n + 1) := by
  have hprev (i : ℕ) (hi : i < n) : tr (boundaries C i) g = (-1) ^ (i + 1) := by
    induction i with
    | zero =>
      have hz := homology_trace C hfree hfin g 0 (free_oriented h₀)
      rw [tr_iso (asIso (C.iCycles 0)), hg, tr_iso h₀, tr_unit] at hz
      norm_num
      omega
    | succ i ih =>
      rw [tr_iso (boundaryIso C (i + 1) (hv _ (by omega) hi.ne)),
        cycle_trace C hfree hfin g hg, ih (by omega), pow_succ _ (i + 1)]
      ring
  obtain ⟨m, hm⟩ := hb
  have hnext (k i : ℕ) (hi : m ≤ i + k) (hn' : n ≤ i) : tr (boundaries C i) g = 0 := by
    induction k generalizing i with
    | zero =>
      have := C.epi_toBoundaries (i := i + 1) (j := i) rfl
      exact tr_zero (IsZero.of_epi (C.toBoundaries (i + 1) i) (hm _ (by omega))) g
    | succ k ih =>
      have he := ih (i + 1) (by omega) (by omega)
      rw [tr_iso (boundaryIso C (i + 1) (hv _ (by omega) (by omega))),
        cycle_trace C hfree hfin g hg] at he
      exact neg_eq_zero.mp he
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he := homology_trace C hfree hfin g (i + 1) ht
  rw [hnext m _ (by omega) le_rfl, zero_add, cycle_trace C hfree hfin g hg,
    hprev i (by omega)] at he
  rw [← he, pow_succ _ (i + 1)]
  ring

end TopComb.SpherePeriod
