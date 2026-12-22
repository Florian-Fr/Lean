module

public import TopComb.GroupTheory.AbelianDimensions
public import TauCeti.RepresentationTheory.RestrictScalars

/-!
# Complex representations with prescribed real dimensions

Tom Dieck, *Transformation Groups*, III(5.14). Restriction of scalars doubles
the dimension of every fixed subspace. Conversely, over an abelian group the
indicator expansion of an even-valued Borel–Smith function has even coefficients,
so it can be realized by complex lines with integral multiplicities. For abelian
p-groups, monotonicity gives a sum with nonnegative multiplicities.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti
open scoped Classical

section Realification

variable {G : Type*} [Group G] [Fintype G]

/-- Every complex representation contributes twice its complex dimensions to
the real dimension monoid. -/
theorem complex_realification (V : FDRep ℂ G) :
    (2 : ℤ) • dim ℂ G (SplitK0.of V) ∈ effectiveDimensions ℝ G := by
  let : Module ℝ V := Module.compHom V (algebraMap ℝ ℂ)
  let : IsScalarTower ℝ ℂ V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module.Finite ℝ V := Module.Finite.trans ℂ V
  refine ⟨FDRep.of (Representation.restrictScalars ℝ V.ρ), ?_⟩
  funext H
  rw [dim_of, Pi.smul_apply, smul_eq_mul, dim_of]
  have e := Module.finrank_mul_finrank ℝ ℂ (Representation.invariants (V.ρ.comp H.subtype))
  rw [Complex.finrank_real_complex] at e
  have he : Representation.invariants ((FDRep.of (Representation.restrictScalars ℝ V.ρ)).ρ.comp
      H.subtype) = (Representation.invariants (V.ρ.comp H.subtype)).restrictScalars ℝ := by
    ext v
    change (∀ g : H, Representation.restrictScalars ℝ V.ρ g.val v = v) ↔
      ∀ g : H, V.ρ g.val v = v
    simp only [Representation.restrictScalars_apply]
  rw [he]
  exact_mod_cast e.symm

theorem complex_virtual_realification (x : repRing ℂ G) :
    (2 : ℤ) • dim ℂ G x ∈ functions G := by
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub x
  rw [map_sub, smul_sub]
  exact (functions G).sub_mem
    (dimensions_le_functions (effectiveDimensions_le ℝ G (complex_realification V)))
    (dimensions_le_functions (effectiveDimensions_le ℝ G (complex_realification W)))

end Realification

variable {G : Type*} [CommGroup G] [Fintype G] {w : Subgroup G → ℤ}

theorem expand_mem_complex (hw : ∀ H, w H ≠ 0 → IsCyclic (G ⧸ H)) :
    expand w ∈ dimensions ℂ G := by
  apply expand_mem (dimensions ℂ G).toAddSubmonoid
  intro H hn
  have := hw H hn
  obtain ⟨V, hv⟩ := exists_complex_indicator H
  have he : expand (Pi.single H (w H)) = w H • dim ℂ G (SplitK0.of V) := by
    funext K
    rw [expand_single, Pi.smul_apply, hv, smul_eq_mul]
    split <;> simp
  rw [he]
  exact (dimensions ℂ G).smul_mem _ (LinearMap.mem_range_self _ _)

private theorem halve (hd : ∀ H, 2 ∣ expand w H) :
    (2 : ℤ) • expand (fun H => w H / 2) = expand w := by
  funext K
  rw [Pi.smul_apply, smul_eq_mul, expand, Finset.mul_sum, expand]
  refine Finset.sum_congr rfl fun H _ => ?_
  split
  · exact Int.mul_ediv_cancel' (dvd_coefficients hd H)
  · exact mul_zero _

omit [Fintype G] in
private theorem halve_cyclic (hw : ∀ H, w H ≠ 0 → IsCyclic (G ⧸ H))
    (H : Subgroup G) (h : w H / 2 ≠ 0) : IsCyclic (G ⧸ H) :=
  hw H (fun he => h (by rw [he]; decide))

/-- **III(5.14)(i)** for abelian groups. Dimensions are counted over the reals. -/
theorem virtual_complex_iff_of_comm (f : Subgroup G → ℤ) :
    (∃ x : repRing ℂ G, (2 : ℤ) • dim ℂ G x = f) ↔
      IsBorelSmith f ∧ ∀ H, 2 ∣ f H := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨complex_virtual_realification x, fun H => ⟨dim ℂ G x H, rfl⟩⟩
  rintro ⟨hf, hd⟩
  obtain ⟨w, rfl, hw, _⟩ := exists_expansion f hf
  obtain ⟨x, hx⟩ := expand_mem_complex (w := fun H => w H / 2) (halve_cyclic hw)
  exact ⟨x, by rw [hx, halve hd]⟩

/-- **III(5.14)(ii)** for abelian p-groups. -/
theorem effective_complex_iff_of_comm {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (f : Subgroup G → ℤ) :
    (∃ V : FDRep ℂ G, (2 : ℤ) • dim ℂ G (SplitK0.of V) = f) ↔
      IsBorelSmith f ∧ (∀ H, 2 ∣ f H) ∧ IsMonotone f := by
  constructor
  · rintro ⟨V, rfl⟩
    exact ⟨complex_virtual_realification _, fun H => ⟨dim ℂ G (SplitK0.of V) H, rfl⟩,
      effective_monotone (complex_realification V)⟩
  rintro ⟨hf, hd, hm⟩
  obtain ⟨w, rfl, hw, _⟩ := exists_expansion f hf
  obtain ⟨V, hv⟩ := expand_mem_effective_complex (w := fun H => w H / 2) (halve_cyclic hw)
    (fun H => Int.ediv_nonneg (expansion_nonneg hG hw hm H) (by decide))
  exact ⟨V, by rw [hv, halve hd]⟩

end TopComb.BorelSmith
