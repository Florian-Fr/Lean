module

public import TopComb.GroupTheory.AdamsGalois
public import TopComb.GroupTheory.AdamsOrbits
public import TopComb.GroupTheory.EffectiveDimensions

/-!
# Detecting integral and effective dimension functions

An integer-valued table with a multiple in the dimension group can be tested
one Adams orbit at a time. Each linear functional isolating an orbit recovers
its coefficient up to multiplication by a nonzero integer. Divisibility and
sign tests on these values suffice for virtual and actual realizability.
-/

@[expose] public section

noncomputable section

open TauCeti CategoryTheory
open scoped Classical

namespace TopComb.BorelSmith

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G]

namespace Adams

/-- The basis vector of an Adams orbit, viewed as an integer-valued table. -/
def orbitTable (i : OrbitRep k G) : Subgroup G → ℤ := (orbitDim i).val

lemma orbitTable_simple (i : OrbitRep k G) :
    ∃ V : FDRep k G, Simple V ∧ orbitTable i = dim k G (SplitK0.of V) := by
  obtain ⟨V, hs, hv⟩ := exists_simple i.val
  exact ⟨V, hs, congrArg (dim k G) hv⟩

lemma orbitTable_injective : Function.Injective (orbitTable (k := k) (G := G)) :=
  fun _ _ h => linearIndependent_orbitDim.injective (Subtype.ext h)

lemma orbitTable_mem_effective (i : OrbitRep k G) : orbitTable i ∈ effectiveDimensions k G := by
  obtain ⟨V, _, hv⟩ := orbitTable_simple i
  exact ⟨V, hv.symm⟩

lemma orbitTable_expansion (y : dimensions k G) :
    ∑ i ∈ (orbitBasis.repr y).support, orbitBasis.repr y i • orbitTable i = y.val := by
  have h := orbitBasis.linearCombination_repr y
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  simp only [orbitBasis_apply] at h
  have he := congrArg (dimensions k G).subtype h
  rw [map_sum] at he
  simp only [map_zsmul] at he
  exact he

/-- After isolating an orbit, divisibility on the original table implies
divisibility of its integral expansion after clearing the denominator. -/
lemma orbit_coefficient {f : Subgroup G → ℤ} {n : ℕ} {pos : Prop}
    {m : OrbitRep k G →₀ ℤ}
    (he : ∑ i ∈ m.support, m i • orbitTable i = n • f) (i : OrbitRep k G)
    (χ : (Subgroup G → ℤ) →ₗ[ℤ] ℤ) (c : ℤ) (hnz : χ (orbitTable i) ≠ 0)
    (hc : χ f = c * χ (orbitTable i)) (hp : pos → 0 ≤ c)
    (ho : ∀ j : OrbitRep k G, j ≠ i → χ (orbitTable j) = 0) :
    ∃ b : ℤ, m i = (n : ℤ) * b ∧ (pos → 0 ≤ b) := by
  by_cases hi : i ∈ m.support
  · refine ⟨c, ?_, hp⟩
    have h := congrArg χ he
    rw [map_sum, Finset.sum_eq_single_of_mem i hi, map_zsmul, map_nsmul, hc, zsmul_eq_mul,
      nsmul_eq_mul, ← mul_assoc] at h
    · exact mul_right_cancel₀ hnz h
    · intro j _ hji
      rw [map_zsmul, ho j hji, smul_zero]
  · exact ⟨0, by rw [Finsupp.notMem_support_iff.mp hi, mul_zero], fun _ => le_rfl⟩

end Adams

open Adams

/-- Detect virtual and actual dimension functions using an integral functional
isolating each distinct irreducible dimension table. -/
theorem dimensions_of_detection {f : Subgroup G → ℤ} {pos : Prop}
    (h : ∃ n : ℕ, 0 < n ∧ n • f ∈ dimensions k G)
    (detect : ∀ (V : FDRep k G) [Simple V], ∃ (χ : (Subgroup G → ℤ) →ₗ[ℤ] ℤ) (c : ℤ),
      χ (dim k G (SplitK0.of V)) ≠ 0 ∧ χ f = c * χ (dim k G (SplitK0.of V)) ∧
      (pos → 0 ≤ c) ∧ ∀ (U : FDRep k G) [Simple U],
        dim k G (SplitK0.of U) ≠ dim k G (SplitK0.of V) → χ (dim k G (SplitK0.of U)) = 0) :
    f ∈ dimensions k G ∧ (pos → f ∈ effectiveDimensions k G) := by
  obtain ⟨n, hn, h⟩ := h
  let y : dimensions k G := ⟨n • f, h⟩
  let m := orbitBasis.repr y
  have he : ∑ i ∈ m.support, m i • orbitTable i = n • f := orbitTable_expansion y
  have hb (i : OrbitRep k G) : ∃ b : ℤ, m i = (n : ℤ) * b ∧ (pos → 0 ≤ b) := by
    obtain ⟨V, hV, hv⟩ := orbitTable_simple i
    obtain ⟨χ, c, hnz, hc, hp, ho⟩ := detect V
    have hz (j : OrbitRep k G) (hji : j ≠ i) : χ (orbitTable j) = 0 := by
      obtain ⟨U, hU, hu⟩ := orbitTable_simple j
      rw [hu]
      apply ho U
      rw [← hu, ← hv]
      exact fun hj => hji (orbitTable_injective hj)
    rw [← hv] at hnz hc
    exact orbit_coefficient he i χ c hnz hc hp hz
  choose b hb hbpos using hb
  have hf : f = ∑ i ∈ m.support, b i • orbitTable i := by
    have hsum : (n : ℤ) • f = (n : ℤ) • ∑ i ∈ m.support, b i • orbitTable i := by
      rw [natCast_zsmul, ← he, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hb i, mul_smul]
    ext H
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn.ne') (congrFun hsum H)
  rw [hf]
  constructor
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (orbitDim i).property
  · intro hpos
    apply AddSubmonoid.sum_mem
    intro i _
    rw [← Int.toNat_of_nonneg (hbpos i hpos), natCast_zsmul]
    exact (effectiveDimensions k G).nsmul_mem (orbitTable_mem_effective i) _

/-- Every coprime operation on a subgroup is the restriction of one on the
ambient group. We only need equality of the operations on the subgroup ring. -/
theorem adams_lift {H : Subgroup G} [Fintype H] {n : ℕ} (hn : (Nat.card H).Coprime n) :
    ∃ m : ℕ, m.Coprime (Nat.card G) ∧ ∀ x : repRing k H, adams m x = adams n x := by
  have hd := H.card_subgroup_dvd_card
  obtain ⟨a, ha⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime n hn.symm)
  refine ⟨a.val.val, ZMod.val_coe_unit_coprime a, fun x => ?_⟩
  have hv : a.val.val ≡ n [MOD Nat.card H] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have h := congrArg Units.val ha
    rw [ZMod.unitsMap_def, Units.coe_map, ZMod.coe_unitOfCoprime] at h
    rw [← map_natCast (ZMod.castHom hd (ZMod (Nat.card H))), ZMod.natCast_zmod_val]
    exact h
  rw [← adams_mod_card a.val.val, ← adams_mod_card n, show a.val.val % Nat.card H =
    n % Nat.card H from hv]

/-- Induction descends to fixed dimensions of virtual representations. -/
theorem dim_repRingInd_eq_of_dim_eq {H : Subgroup G} [Fintype H] {x y : repRing k H}
    (he : dim k H x = dim k H y) :
    dim k G (repRingInd k H x) = dim k G (repRingInd k H y) := by
  let F := (dim k G).comp (repRingInd k H).toIntLinearMap
  have h : LinearMap.ker (dim k H) ≤ LinearMap.ker F := by
    rw [← adamsDifferences_eq_ker_dim, adamsDifferences_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨n, z, hn, rfl⟩
    obtain ⟨m, hm, hz⟩ := adams_lift (k := k) hn
    change dim k G (repRingInd k H (z - adams n z)) = 0
    rw [map_sub, map_sub, ← hz z, ← adams_ind hm, dim_adams hm, sub_self]
  have e := h (show x - y ∈ LinearMap.ker (dim k H) by
    rw [LinearMap.mem_ker, map_sub, he, sub_self])
  change dim k G (repRingInd k H (x - y)) = 0 at e
  rwa [map_sub, map_sub, sub_eq_zero] at e

/-- Induction of two representations with equal fixed dimensions gives equal
fixed dimensions again. -/
theorem dim_ind_eq_of_dim_eq {H : Subgroup G} [Fintype H] (V W : FDRep k H)
    (he : dim k H (SplitK0.of V) = dim k H (SplitK0.of W)) :
    dim k G (SplitK0.of (indFDRep V)) = dim k G (SplitK0.of (indFDRep W)) := by
  simpa only [repRingInd_of] using dim_repRingInd_eq_of_dim_eq he

end TopComb.BorelSmith
