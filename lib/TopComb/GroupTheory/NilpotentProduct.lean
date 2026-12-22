module

public import TopComb.GroupTheory.PGroupDimensions
public import TopComb.GroupTheory.NilpotentExpansion
public import TopComb.GroupTheory.NilpotentSlices
public import TopComb.GroupTheory.NilpotentTensor
public import TopComb.GroupTheory.NilpotentTransport

/-!
# Removing an odd Sylow factor from the realization problem

On an odd p-group A, every nontrivial irreducible complex dimension table is
detected with difference one. Expand each A-slice of a Borel–Smith function
on A × B in this same basis. The coefficient tables on B are differences
across sections of order p, so they are Borel–Smith and even-valued. Complex
realization on B and external tensor product realize all these terms at once.
The constant term is the restriction to subgroups of the form A × K.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti Subgroup CategoryTheory
open scoped Classical

universe u

variable {A : Type u} {B : Type*} [Group A] [Fintype A] [Group B] [Fintype B]
  {p : ℕ} [Fact p.Prime]

/-- Complex tests for an odd p-group have unit drop. -/
theorem complex_test_odd (hA : IsPGroup p A) (ho : p ≠ 2)
    (V : FDRep ℂ A) [Simple V] (hn : V.ρ.ker ≠ ⊤) : HasTest p 1 V := by
  have hb : ∀ (D : Type u) [Group D] [Fintype D] [Nontrivial D], IsPGroup p D →
      ¬ NormalPlane.HasNormalPlane p D → ∀ (U : FDRep ℂ D) [Simple U],
      Function.Injective U.ρ → TestWith p U (fun d _ _ => d = 1) := by
    intro D _ _ _ hd hc U _ hu
    have : IsCyclic D := NormalPlane.cyclic_of_no_normal_plane hd ho hc
    obtain ⟨H, K, h⟩ := hasTest_of_cyclic (d := 1) hd
      (fun W _ _ => NormalPlane.finrank_complex_of_simple_cyclic W) U hu
    exact ⟨1, H, K, by decide, rfl, h⟩
  obtain ⟨d, H, K, _, hd, h⟩ := testWith_induction hA (fun _ _ d _ _ => d = 1)
    (fun _ _ _ _ _ _ he => he) (fun _ _ _ _ _ _ _ he => he) hb V hn
  exact ⟨H, K, hd ▸ h⟩

/-- Simultaneous realization of real dimensions and even tables by complex
representations, with all dimensions counted over the reals. -/
def RealizesTables (G : Type*) [Group G] [Fintype G] : Prop :=
  ∀ f : Subgroup G → ℤ, IsBorelSmith f → f ∈ dimensions ℝ G ∧
    ((∀ H, 2 ∣ f H) → ∃ t ∈ dimensions ℂ G, (2 : ℤ) • t = f)

theorem realizesTables_pgroup (hA : IsPGroup p A) : RealizesTables A := by
  intro f hf
  refine ⟨(real_pgroup hA hf).1, fun he => ?_⟩
  obtain ⟨x, hx⟩ := (complex_pgroup hA hf he).1
  exact ⟨_, LinearMap.mem_range_self _ x, hx⟩

/-- Apart from the trivial A-summand, all terms in the expansion have
even coefficients and are realized by complex external tensor products. -/
theorem complex_remainder (hA : IsPGroup p A) (ho : p ≠ 2) (hB : RealizesTables B)
    {f : Subgroup (A × B) → ℤ} (hf : IsBorelSmith f) :
    ∃ t ∈ dimensions ℂ (A × B), ∀ (H : Subgroup A) (K : Subgroup B),
      f (H.prod K) = f ((⊤ : Subgroup A).prod K) + 2 * t (H.prod K) := by
  obtain ⟨s, w, hw, hex⟩ := expansion_of_tests (complex_test_odd hA ho)
  have col (K : Subgroup B) : (fun H : Subgroup A => f (H.prod K)) ∈ dimensions ℂ A :=
    dimensions_le_baseChange (K := ℝ) (G := A) ℂ
      (real_pgroup hA (isBorelSmith_prod_left K hf)).1
  let c (i : Subgroup A × Subgroup A) (K : Subgroup B) :=
    f (i.1.prod K) - f (i.2.prod K)
  have term (i : Subgroup A × Subgroup A) (hi : i ∈ s) :
      ∃ t ∈ dimensions ℂ (A × B), ∀ (H : Subgroup A) (K : Subgroup B),
        w i H * c i K = 2 * t (H.prod K) := by
    obtain ⟨hle, hidx, hwi⟩ := hw i hi
    have hbs : IsBorelSmith (c i) :=
      (functions B).sub_mem (isBorelSmith_prod_right i.1 hf) (isBorelSmith_prod_right i.2 hf)
    have hd (K : Subgroup B) : 2 ∣ c i K := by
      have hd' := dividesDrop_odd hA ho hle hidx _ (isBorelSmith_prod_left K hf)
        (fun _ => one_dvd _)
      simpa [c] using hd'
    obtain ⟨b, hb, he⟩ := (hB _ hbs).2 hd
    obtain ⟨t, ht, ht'⟩ := dimensions_prod hwi hb
    refine ⟨t, ht, fun H K => ?_⟩
    rw [ht', ← he, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  choose! t ht hval using term
  refine ⟨∑ i ∈ s, t i, (dimensions ℂ (A × B)).sum_mem ht, fun H K => ?_⟩
  rw [Finset.sum_apply, Finset.mul_sum]
  exact (hex _ (col K) H).trans (congrArg (_ + ·) (Finset.sum_congr rfl
    fun i hi => hval i hi H K))

/-- Realization is preserved on adjoining an odd Sylow direct factor. -/
theorem realizesTables_prod (hA : IsPGroup p A) (ho : p ≠ 2)
    (hc : (Nat.card A).Coprime (Nat.card B)) (hB : RealizesTables B) :
    RealizesTables (A × B) := by
  intro f hf
  obtain ⟨t, ht, h⟩ := complex_remainder hA ho hB hf
  obtain ⟨hr, hcm⟩ := hB _ (isBorelSmith_prod_right ⊤ hf)
  constructor
  · obtain ⟨u, hu, he⟩ := dimensions_inflate_right ℝ A hr
    have eq : f = u + (2 : ℤ) • t := by
      funext S
      rw [← prod_projections hc S, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he, h]
    rw [eq]
    exact (dimensions ℝ _).add_mem hu (complex_dimensions_real ht)
  · intro hd
    obtain ⟨v, hv, he⟩ := hcm fun K => hd _
    obtain ⟨u, hu, he'⟩ := dimensions_inflate_right ℂ A hv
    refine ⟨u + t, (dimensions ℂ _).add_mem hu ht, ?_⟩
    funext S
    rw [← prod_projections hc S, smul_add, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, he', h]
    exact congrArg (· + 2 * t _) (congrFun he _)

theorem realizesTables_equiv (e : A ≃* B) (hB : RealizesTables B) : RealizesTables A := by
  intro f hf
  let g (K : Subgroup B) := f (K.map e.symm.toMonoidHom)
  have eq : (fun H : Subgroup A => g (H.map e.toMonoidHom)) = f := by
    funext H
    unfold g
    rw [Subgroup.map_map]
    have he : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id A :=
      MonoidHom.ext fun a => e.symm_apply_apply a
    rw [he, Subgroup.map_id]
  obtain ⟨hr, hc⟩ := hB g (isBorelSmith_map_of_injective _ e.symm.injective hf)
  refine ⟨eq ▸ dimensions_map_equiv e hr, fun hd => ?_⟩
  obtain ⟨u, hu, he⟩ := hc (fun _ => hd _)
  refine ⟨_, dimensions_map_equiv e hu, ?_⟩
  funext H
  exact (congrFun he (H.map e.toMonoidHom)).trans (congrFun eq H)

end TopComb.BorelSmith
