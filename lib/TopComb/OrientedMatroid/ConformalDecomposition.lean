module

public import TopComb.OrientedMatroid.VectorConfigurations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Conformal decomposition in subspaces

Let `U` be a subspace of `E → K` for a finite set `E` and an ordered field `K`. The minimal elements
of the nonzero sign vectors of `U`, in the conformal order, are the cocircuits of the oriented
matroid `OrientedMatroid.ofSubmodule U`. Every element of `U` is a sum of at most `dim U` elements
of `U` whose sign vectors are minimal and conform to the sign vector of the sum.

## Main definitions

* `SignVector.minimalNonzero S`: the minimal elements of `S \ {0}` for the conformal order.

## Main results

* `VectorConfiguration.exists_conformal_sum`: **the conformal decomposition**.
* `VectorConfiguration.orthogonal_minimalNonzero_signs`: the sign vectors orthogonal to the minimal
  sign vectors of `U` are the sign vectors of the orthogonal complement.
* `VectorConfiguration.orth_iff_exists`: two sign vectors are orthogonal if and only if they are the
  sign vectors of two vectors with product zero.
* `OrientedMatroid.mem_cocircuits_ofVectors_iff`: the cocircuits of a spanning vector configuration
  come from the linear hyperplanes that are spanned by vectors of the configuration.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 6.3.
-/

@[expose] public section

namespace TopComb

open SignVector Module

namespace SignVector

variable {E : Type*} {S : Set (E → SignType)} {X : E → SignType}

/-- The minimal elements, in the conformal order, among the elements of `S` different from zero. -/
def minimalNonzero (S : Set (E → SignType)) : Set (E → SignType) :=
  {X | X ∈ S ∧ X ≠ 0 ∧ ∀ Y ∈ S, Y ≠ 0 → Y ≤ₛ X → Y = X}

theorem mem_minimalNonzero :
    X ∈ minimalNonzero S ↔ X ∈ S ∧ X ≠ 0 ∧ ∀ Y ∈ S, Y ≠ 0 → Y ≤ₛ X → Y = X := Iff.rfl

/-- The cocircuits are the minimal covectors. -/
theorem minimalNonzero_covectors (M : OrientedMatroid E) :
    minimalNonzero M.covectors = M.cocircuits := rfl

/-- The circuits are the minimal vectors. -/
theorem minimalNonzero_vectors (M : OrientedMatroid E) :
    minimalNonzero M.vectors = M.circuits := rfl

end SignVector

namespace VectorConfiguration

open OrientedMatroid

variable {E K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {U : Submodule K (E → K)}

/-- The minimal sign vectors of a subspace are the cocircuits of its oriented matroid. -/
theorem minimalNonzero_signs [Finite E] (U : Submodule K (E → K)) :
    minimalNonzero (signs U) = (ofSubmodule U).cocircuits := by
  rw [← minimalNonzero_covectors, covectors_ofSubmodule]

/-- **The sign vectors of the orthogonal complement** are those orthogonal to the minimal sign
vectors of the subspace (G. M. Ziegler, *Lectures on Polytopes*, Proposition 6.8). -/
theorem orthogonal_minimalNonzero_signs [Fintype E] (U : Submodule K (E → K)) :
    orthogonal (minimalNonzero (signs U)) = signs (perp U) := by
  rw [minimalNonzero_signs, orthogonal_cocircuits, ← covectors_dual, dual_ofSubmodule,
    covectors_ofSubmodule]

private theorem sign_cast_aux (s : SignType) : SignType.sign (s : K) = s := by
  cases s <;> simp

variable (K) in
/-- **The meaning of orthogonality** (G. M. Ziegler, *Lectures on Polytopes*, p. 161): two sign
vectors are orthogonal if and only if there are vectors with these signs and with product zero. -/
theorem orth_iff_exists [Fintype E] {X Y : E → SignType} :
    X ⟂ₛ Y ↔ ∃ x y : E → K, (∀ e, SignType.sign (x e) = X e) ∧ (∀ e, SignType.sign (y e) = Y e) ∧
      x ⬝ᵥ y = 0 := by
  let y : E → K := fun e => (Y e : K)
  have key : ∀ (y : E → K) (x : E → K), x ∈ perp (Submodule.span K {y}) ↔ x ⬝ᵥ y = 0 := by
    intro y x
    rw [mem_perp]
    refine ⟨fun h => h y (Submodule.mem_span_singleton_self y), fun h u hu => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [dotProduct_smul, h, smul_zero]
  constructor
  · intro h
    have h1 : X ∈ orthogonal (signs (Submodule.span K {y})) := by
      rintro Z ⟨u, hu, hZ⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
      have h2 : ∀ e, Z e = SignType.sign a * Y e := fun e => by
        rw [← hZ, Pi.smul_apply, smul_eq_mul, sign_mul, sign_cast_aux]
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · rw [show Z = -Y from funext fun e => by simp [h2, sign_neg ha]]
        exact h.symm.neg_left
      · rw [show Z = 0 from funext fun e => by simp [h2]]
        exact zero_orth X
      · rw [show Z = Y from funext fun e => by simp [h2, sign_pos ha]]
        exact h.symm
    rw [orthogonal_signs] at h1
    obtain ⟨x, hx, h2⟩ := h1
    exact ⟨x, y, h2, fun e => sign_cast_aux _, (key y x).1 hx⟩
  · rintro ⟨x, y, hx, hy, h⟩
    have h1 : X ∈ orthogonal (signs (Submodule.span K {y})) := by
      rw [orthogonal_signs]
      exact ⟨x, (key y x).2 h, hx⟩
    exact (h1 Y ⟨y, Submodule.mem_span_singleton_self y, hy⟩).symm

/-- The elements of `U` that vanish where `u` does. -/
private def supportedIn (U : Submodule K (E → K)) (u : E → K) : Submodule K (E → K) where
  carrier := {x | x ∈ U ∧ ∀ e, u e = 0 → x e = 0}
  zero_mem' := ⟨U.zero_mem, fun _ _ => rfl⟩
  add_mem' := fun ha hb => ⟨U.add_mem ha.1 hb.1, fun e he => by
    rw [Pi.add_apply, ha.2 e he, hb.2 e he, add_zero]⟩
  smul_mem' := fun a c hc => ⟨U.smul_mem a hc.1, fun e he => by
    rw [Pi.smul_apply, hc.2 e he, smul_zero]⟩

/-- A multiple of a vector `c` with a sign vector that conforms to that of `u` can be subtracted
from `u` such that one more entry becomes zero and no sign changes. -/
theorem exists_sub_smul_conforms [Finite E] {u c : E → K} (h0 : c ≠ 0)
    (h : (fun e => SignType.sign (c e)) ≤ₛ fun e => SignType.sign (u e)) :
    ∃ t : K, 0 < t ∧ ((fun e => SignType.sign ((u - t • c) e)) ≤ₛ fun e => SignType.sign (u e)) ∧
      ∃ e, u e ≠ 0 ∧ (u - t • c) e = 0 := by
  have hs : ∀ e, c e ≠ 0 → 0 < u e / c e := fun e he => by
    have h1 := h e (by rwa [Ne, sign_eq_zero_iff])
    dsimp only at h1
    rcases he.lt_or_gt with h2 | h2
    · rw [sign_neg h2, eq_comm, sign_eq_neg_one_iff] at h1
      exact div_pos_of_neg_of_neg h1 h2
    · rw [sign_pos h2, eq_comm, sign_eq_one_iff] at h1
      exact div_pos h1 h2
  obtain ⟨f, hf⟩ := Function.ne_iff.1 h0
  obtain ⟨g, hg, hmin⟩ := Set.exists_min_image {e | c e ≠ 0} (fun e => u e / c e)
    (Set.toFinite _) ⟨f, hf⟩
  have hg' : c g ≠ 0 := hg
  refine ⟨u g / c g, hs g hg, fun e he => ?_, g, fun h1 => ?_, ?_⟩
  · dsimp only at he ⊢
    rw [Ne, sign_eq_zero_iff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hce : c e = 0
    · rw [hce, mul_zero, sub_zero]
    have h1 := hmin e hce
    have h2 := hs e hce
    have h3 : u e = u e / c e * c e := (div_mul_cancel₀ _ hce).symm
    rcases (show c e ≠ 0 from hce).lt_or_gt with h4 | h4
    · have h5 : u e < 0 := by rw [h3]; exact mul_neg_of_pos_of_neg h2 h4
      have h6 := mul_le_mul_of_nonpos_right h1 h4.le
      rw [← h3] at h6
      rw [sign_neg h5, sign_eq_neg_one_iff]
      exact lt_of_le_of_ne (by linarith) he
    · have h5 : 0 < u e := by rw [h3]; exact mul_pos h2 h4
      have h6 := mul_le_mul_of_nonneg_right h1 h4.le
      rw [← h3] at h6
      rw [sign_pos h5, sign_eq_one_iff]
      exact lt_of_le_of_ne (by linarith) (Ne.symm he)
  · have := hs g hg
    rw [h1, zero_div] at this
    exact this.false
  · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hg', sub_self]

/-- **Conformal decomposition** (G. M. Ziegler, *Lectures on Polytopes*, Lemma 6.7). Every element
`u` of a subspace `U` of `E → K` is a sum of at most `dim U` elements of `U` whose sign vectors
conform to that of `u` and are minimal among the nonzero sign vectors of `U`. -/
theorem exists_conformal_sum [Finite E] {u : E → K} (hu : u ∈ U) :
    ∃ k ≤ finrank K U, ∃ w : Fin k → E → K, ∑ j, w j = u ∧ ∀ j, w j ∈ U ∧
      ((fun e => SignType.sign (w j e)) ≤ₛ fun e => SignType.sign (u e)) ∧
      (fun e => SignType.sign (w j e)) ∈ minimalNonzero (signs U) := by
  suffices H : ∀ n, ∀ u ∈ U, finrank K (supportedIn U u) = n →
      ∃ k ≤ n, ∃ w : Fin k → E → K, ∑ j, w j = u ∧ ∀ j, w j ∈ U ∧
      ((fun e => SignType.sign (w j e)) ≤ₛ fun e => SignType.sign (u e)) ∧
      (fun e => SignType.sign (w j e)) ∈ minimalNonzero (signs U) by
    obtain ⟨k, hk, h⟩ := H _ u hu rfl
    exact ⟨k, hk.trans (Submodule.finrank_mono fun x hx => hx.1), h⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu hn
    by_cases h0 : u = 0
    · exact ⟨0, Nat.zero_le _, Fin.elim0, by simp [h0], fun j => j.elim0⟩
    obtain ⟨f, hf⟩ := Function.ne_iff.1 h0
    have hmem : (fun e => SignType.sign (u e)) ∈ (ofSubmodule U).covectors := by
      rw [covectors_ofSubmodule]
      exact sign_mem_signs hu
    obtain ⟨C, hC, h1, h2⟩ := exists_cocircuit_conforms (e := f) hmem
      (by rwa [Ne, sign_eq_zero_iff])
    rw [← minimalNonzero_signs] at hC
    obtain ⟨c, hcU, hc⟩ := hC.1
    obtain rfl : (fun e => SignType.sign (c e)) = C := funext hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hC.2.1 (funext fun e => sign_zero)
    obtain ⟨t, ht, h3, g, hg, hg'⟩ := exists_sub_smul_conforms hc0 h1
    have hlt : supportedIn U (u - t • c) < supportedIn U u := by
      refine lt_of_le_of_ne (fun x hx => ⟨hx.1, fun e he => hx.2 e ?_⟩) fun h => ?_
      · have h4 : e ∈ zeros fun e => SignType.sign (u e) := by rw [mem_zeros, he, sign_zero]
        have h5 := h3.zeros_subset h4
        rwa [mem_zeros, sign_eq_zero_iff] at h5
      · have h4 : u ∈ supportedIn U (u - t • c) := h ▸ ⟨hu, fun _ h => h⟩
        exact hg (h4.2 g hg')
    obtain ⟨k, hk, w, hw, hw'⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) _
      (U.sub_mem hu (U.smul_mem t hcU)) rfl
    have hsc : (fun e => SignType.sign ((t • c) e)) = fun e => SignType.sign (c e) :=
      funext fun e => by rw [Pi.smul_apply, smul_eq_mul, sign_mul, sign_pos ht, one_mul]
    refine ⟨k + 1, ?_, Fin.cons (t • c) w, ?_, fun j => ?_⟩
    · have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [hw, add_sub_cancel]
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.cons_zero, hsc]
        exact ⟨U.smul_mem t hcU, h1, hC⟩
      · rw [Fin.cons_succ]
        exact ⟨(hw' j).1, (hw' j).2.1.trans h3, (hw' j).2.2⟩

end VectorConfiguration

namespace OrientedMatroid

variable {E K V : Type*} [Finite E] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] {v : E → V} {X : E → SignType}

/-- **Cocircuits and spanned hyperplanes**: the cocircuits of a spanning vector configuration are
the sign vectors of the linear functionals `φ ≠ 0` whose kernel is spanned by vectors of the
configuration. -/
theorem mem_cocircuits_ofVectors_iff (hv : Submodule.span K (Set.range v) = ⊤) :
    X ∈ (ofVectors K v).cocircuits ↔ ∃ φ : V →ₗ[K] K, φ ≠ 0 ∧
      Submodule.span K (v '' {e | φ (v e) = 0}) = LinearMap.ker φ ∧
      ∀ e, SignType.sign (φ (v e)) = X e := by
  have hle : ∀ φ : V →ₗ[K] K, Submodule.span K (v '' {e | φ (v e) = 0}) ≤ LinearMap.ker φ := by
    intro φ
    rw [Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    exact he
  have hext : ∀ φ : V →ₗ[K] K, (∀ e, φ (v e) = 0) → φ = 0 := fun φ h =>
    LinearMap.ext_on hv (by rintro _ ⟨e, rfl⟩; exact h e)
  constructor
  · rintro hX
    obtain ⟨φ, hφ⟩ := mem_covectors_ofVectors.1 hX.1
    have hz : ∀ e, φ (v e) = 0 ↔ X e = 0 := fun e => by rw [← hφ, sign_eq_zero_iff]
    refine ⟨φ, ?_, (hle φ).antisymm fun u hu => ?_, hφ⟩
    · rintro rfl
      exact hX.2.1 (funext fun e => (hz e).1 rfl)
    · by_contra hne
      obtain ⟨ψ, hψ, hψ'⟩ := Submodule.exists_le_ker_of_notMem hne
      obtain ⟨e, he⟩ := Function.ne_iff.1 hX.2.1
      have he' : φ (v e) ≠ 0 := mt (hz e).1 he
      let χ := ψ - (ψ (v e) / φ (v e)) • φ
      have hχ : χ (v e) = 0 := by simp [χ, div_mul_cancel₀ _ he']
      have hcov : (fun f => SignType.sign (χ (v f))) ∈ (ofVectors K v).covectors :=
        mem_covectors_ofVectors.2 ⟨χ, fun _ => rfl⟩
      have hzero : zeros X ⊆ zeros fun f => SignType.sign (χ (v f)) := fun f hf => by
        have h1 : φ (v f) = 0 := (hz f).2 hf
        have h2 : ψ (v f) = 0 := hψ' (Submodule.subset_span ⟨f, h1, rfl⟩)
        rw [mem_zeros, sign_eq_zero_iff]
        simp [χ, h1, h2]
      have h3 : (fun f => SignType.sign (χ (v f))) = 0 := by
        by_contra h0
        rcases eq_or_eq_neg_of_mem_cocircuits hX hcov h0 hzero with h | h
        · have := congrFun h e
          rw [hχ, sign_zero] at this
          exact he this.symm
        · have := congrFun h e
          rw [hχ, sign_zero, Pi.neg_apply, eq_comm, SignType.neg_eq_zero_iff] at this
          exact he this
      have h4 := hext χ fun f => sign_eq_zero_iff.1 (congrFun h3 f)
      have h5 : χ u = 0 := by rw [h4, LinearMap.zero_apply]
      rw [LinearMap.mem_ker] at hu
      simp only [χ, LinearMap.sub_apply, LinearMap.smul_apply, hu, smul_zero, sub_zero] at h5
      exact hψ h5
  · rintro ⟨φ, hφ0, hφ, hX⟩
    have hz : ∀ e, φ (v e) = 0 ↔ X e = 0 := fun e => by rw [← hX, sign_eq_zero_iff]
    refine ⟨mem_covectors_ofVectors.2 ⟨φ, hX⟩, fun h => hφ0 (hext φ fun e => (hz e).2
      (congrFun h e)), fun Y hY hY0 hYX => ?_⟩
    obtain ⟨ψ, hψ⟩ := mem_covectors_ofVectors.1 hY
    have hker : LinearMap.ker φ ≤ LinearMap.ker ψ := by
      rw [← hφ, Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      have h1 : e ∈ zeros Y := hYX.zeros_subset (show e ∈ zeros X from (hz e).1 he)
      rw [mem_zeros, ← hψ, sign_eq_zero_iff] at h1
      exact h1
    obtain ⟨e, he⟩ := Function.ne_iff.1 hY0
    have hXe : X e ≠ 0 := fun h => he (hYX.zeros_subset (show e ∈ zeros X from h))
    have he' : φ (v e) ≠ 0 := mt (hz e).1 hXe
    have hψφ : ∀ u, ψ u = ψ (v e) / φ (v e) * φ u := fun u => by
      have h1 : u - (φ u / φ (v e)) • v e ∈ LinearMap.ker φ := by
        simp [div_mul_cancel₀ _ he']
      have h2 := hker h1
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
      rw [h2]
      ring
    have hs : SignType.sign (ψ (v e) / φ (v e)) = 1 := by
      have h1 : SignType.sign (ψ (v e)) = SignType.sign (φ (v e)) := by rw [hψ, hX, hYX e he]
      have h2 : SignType.sign (φ (v e)) ≠ 0 := by rwa [hX]
      have h3 := hψφ (v e)
      rw [h3, sign_mul] at h1
      revert h1 h2
      generalize SignType.sign (φ (v e)) = s
      generalize SignType.sign (ψ (v e) / φ (v e)) = t
      revert s t
      decide
    funext f
    rw [← hψ, ← hX, hψφ, sign_mul, hs, one_mul]

end OrientedMatroid

end TopComb
