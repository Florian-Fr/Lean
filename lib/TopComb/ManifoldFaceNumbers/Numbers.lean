module

public import TopComb.ManifoldFaceNumbers.Socle
public import TopComb.SimplicialPolytopes.Macaulay

/-!
# The numbers `h''` of a Buchsbaum complex

Let `K` be a pure complex of dimension `d` that is Buchsbaum over a field `k`, for example a
triangulated manifold, let `D = d + 1` and `β_i = dim H̃_i(K; k)`. Schenzel's numbers
`h'_s = h_s + (D choose s) · ∑_{p < s} (-1)^{s-p-1} β_{p-1}` are the dimensions of the reduction of
the face ring by a linear system of parameters. This file removes a part of the socle.

* `TopComb.ManifoldFaceNumbers.novikSwartzNumber`: the number `h''_s`, equal to
  `h'_s - (D choose s) · β_{s-1}` for `s < D` and to `h'_s` for `s ≥ D`.
* `TopComb.ManifoldFaceNumbers.exists_isMSequence_sub`: for each set `T` of degrees, the numbers
  `h'_s - (D choose s) · β_{s-1}` for `s ∈ T` and `h'_s` for `s ∉ T` form an M-sequence.
* `TopComb.ManifoldFaceNumbers.exists_isMSequence_novikSwartzNumber`: **the numbers `h''_s` form an
  M-sequence**; in particular they are nonnegative
  (`TopComb.ManifoldFaceNumbers.novikSwartzNumber_nonneg`).
* `TopComb.ManifoldFaceNumbers.schenzelNumber_succ_le_pseudopower`: **the upper bounds of I. Novik
  and E. Swartz**: `h'_{s+1} ≤ (h'_s - (D choose s) · β_{s-1})^{<s>}`.

The field can be finite.

## References

* I. Novik, *Upper bound theorems for homology manifolds*, Israel J. Math. 108 (1998), 45–82.
* I. Novik, E. Swartz, *Socles of Buchsbaum modules, complexes and posets*, Adv. Math. 222 (2009),
  2059–2084; arXiv:0711.0783.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial TopComb.MonomialIdeals PreAbstractSimplicialComplex TopComb.SetChain
  TopComb.FaceRing TopComb.FaceRingLocalCohomology
open TopComb.GTheorem (reduction)

namespace TopComb.ManifoldFaceNumbers

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : Type*} [Field k]
  {K : PreAbstractSimplicialComplex ι}

/-! ### Quotients in prescribed degrees -/

section Truncated

variable {D : ℕ} (Θ : Matrix (Fin D) ι k) (T : Set ℕ)

theorem reduction_X_mul_eq_zero {p : MvPolynomial ι k} (hp : p ∈ starKernelLift K Θ) (v : ι) :
    reduction K Θ (X v * p) = 0 := by
  have h1 := starKernel_le_paramSocle Θ ((reduction_mem_starKernel_iff Θ).mpr hp) v
  rwa [show paramQuotientMk K Θ (stanleyReisnerVar k K.faceIdeal v) = reduction K Θ (X v) by
    rw [reduction, AlgHom.comp_apply, stanleyReisnerMk_X], ← map_mul] at h1

variable (K) in
/-- The polynomials whose homogeneous components of degree `j` represent elements of the ideal
`TopComb.ManifoldFaceNumbers.starKernel` for `j ∈ T`, and zero for `j ∉ T`. -/
def truncatedKernel : Ideal (MvPolynomial ι k) where
  carrier := {p | ∀ j, homogeneousComponent j p ∈ starKernelLift K Θ ∧
    (j ∉ T → reduction K Θ (homogeneousComponent j p) = 0)}
  zero_mem' j := by rw [map_zero]; exact ⟨zero_mem _, fun _ => map_zero _⟩
  add_mem' {p q} hp hq j := by
    rw [map_add]
    exact ⟨add_mem (hp j).1 (hq j).1, fun h => by
      rw [map_add, (hp j).2 h, (hq j).2 h, add_zero]⟩
  smul_mem' q := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      intro p hp j
      rw [smul_eq_mul, ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
      exact ⟨Ideal.mul_mem_left _ _ (hp j).1, fun h => by rw [map_mul, (hp j).2 h, mul_zero]⟩
    | add q r hq hr =>
      intro p hp j
      rw [add_smul, map_add]
      exact ⟨add_mem (hq hp j).1 (hr hp j).1, fun h => by
        rw [map_add, (hq hp j).2 h, (hr hp j).2 h, add_zero]⟩
    | mul_X q v hq =>
      intro p hp
      rw [smul_eq_mul, mul_assoc]
      refine hq (x := X v * p) fun j => ?_
      rcases j with _ | j
      · rw [homogeneousComponent_zero_mul (isHomogeneous_X k v)]
        exact ⟨zero_mem _, fun _ => map_zero _⟩
      · rw [homogeneousComponent_succ_mul (isHomogeneous_X k v)]
        have h1 := reduction_X_mul_eq_zero Θ (hp j).1 v
        exact ⟨ker_reduction_le Θ h1, fun _ => h1⟩

theorem mem_truncatedKernel_iff {s : ℕ} {p : MvPolynomial ι k} (hp : p.IsHomogeneous s) :
    p ∈ truncatedKernel K Θ T ↔
      p ∈ starKernelLift K Θ ∧ (s ∉ T → reduction K Θ p = 0) := by
  constructor
  · intro h
    have := h s
    rwa [homogeneousComponent_of_mem hp, ite_eq_left rfl] at this
  · intro h j
    rw [homogeneousComponent_of_mem hp]
    split_ifs with hj
    · subst hj
      exact h
    · exact ⟨zero_mem _, fun _ => map_zero _⟩

/-- The dimension of the quotient by `TopComb.ManifoldFaceNumbers.truncatedKernel`. -/
theorem finrank_map_truncatedKernel [DecidablePred (· ∈ T)] (h : IsBuchsbaum k K) {d : ℕ}
    (hpure : K.IsPure d) (hne : K ≠ ⊥) {Θ : Matrix (Fin (d + 1)) ι k}
    (hΘ : ∀ σ ∈ K, SpansFace Θ σ) (s : ℕ) :
    (if s ∈ T then (d + 1).choose s * Module.finrank k (homologyOfCard k (augFaces K) s) else 0) +
      Module.finrank k ((homogeneousSubmodule ι k s).map
        ((truncatedKernel K Θ T).restrictScalars k).mkQ) =
          Module.finrank k (gradedPiece K Θ s) := by
  have hfin : Module.Finite k (homogeneousSubmodule ι k s) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ s)
  split_ifs with hs
  · rw [← finrank_starKernel_inf_gradedPiece h hpure hne hΘ s]
    refine finrank_inf_map_add _ (reduction K Θ).toLinearMap _ _ fun p hp => ?_
    refine (Submodule.Quotient.mk_eq_zero _).trans ((mem_truncatedKernel_iff Θ T hp).trans ?_)
    exact (and_iff_left fun h' => absurd hs h').trans (reduction_mem_starKernel_iff Θ).symm
  · have h1 := finrank_inf_map_add ((truncatedKernel K Θ T).restrictScalars k).mkQ
      (reduction K Θ).toLinearMap (homogeneousSubmodule ι k s) ⊥ fun p hp => by
        refine (Submodule.Quotient.mk_eq_zero _).trans ((mem_truncatedKernel_iff Θ T hp).trans ?_)
        exact ⟨fun h' => h'.2 hs, fun h' => ⟨ker_reduction_le Θ h', fun _ => h'⟩⟩
    rwa [bot_inf_eq, finrank_bot] at h1

end Truncated

/-! ### M-sequences -/

/-- A complex with a vertex has no reduced homology in degree `-1`. -/
theorem finrank_homologyOfCard_zero (hne : K ≠ ⊥) :
    Module.finrank k (homologyOfCard k (augFaces K) 0) = 0 := by
  obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hne
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  exact finrank_homologyOfCard_eq_zero_iff.mpr (acyc_zero k (w := v)
    (FaceRingLocalCohomology.isLowerSet_augFaces K (Finset.singleton_subset_iff.mpr hv) (.inr hσ)))

omit [Fintype ι] in
theorem schenzelNumber_zero (D : ℕ) : schenzelNumber k K D 0 = 1 := by simp [schenzelNumber]

/-- **M-sequences from the socle.** Let `K` be a pure complex of dimension `d` that is Buchsbaum
over the field `k`, and let `T` be a set of degrees. The numbers
`h'_s(K) - (d+1 choose s) · dim H̃_{s-1}(K; k)` for `s ∈ T` and `h'_s(K)` for `s ∉ T` form an
M-sequence. -/
theorem exists_isMSequence_sub (T : Set ℕ) [DecidablePred (· ∈ T)] (h : IsBuchsbaum k K) {d : ℕ}
    (hpure : K.IsPure d) (hne : K ≠ ⊥) :
    ∃ a : ℕ → ℕ, GTheorem.IsMSequence a ∧ ∀ s, (a s : ℤ) = schenzelNumber k K (d + 1) s -
      if s ∈ T then ((d + 1).choose s * Module.finrank k (homologyOfCard k (augFaces K) s) : ℤ)
        else 0 := by
  obtain ⟨Θ, hΘ, h', heq⟩ := exists_schenzelNumber_eq h hpure
  have hrank : ∀ s, (Module.finrank (AlgebraicClosure k)
      ((homogeneousSubmodule ι (AlgebraicClosure k) s).map
        ((truncatedKernel K Θ T).restrictScalars (AlgebraicClosure k)).mkQ) : ℤ) =
      schenzelNumber k K (d + 1) s -
        if s ∈ T then ((d + 1).choose s * Module.finrank k (homologyOfCard k (augFaces K) s) : ℤ)
          else 0 := fun s => by
    have h1 := finrank_map_truncatedKernel T h' hpure hne hΘ s
    rw [finrank_homologyOfCard_ringHom (algebraMap k (AlgebraicClosure k))
      (FaceRingLocalCohomology.isLowerSet_augFaces K)] at h1
    rw [← heq, ← finrank_gradedPiece_of_isBuchsbaum h' hpure hne hΘ, ← h1]
    split_ifs <;> push_cast <;> ring
  refine ⟨_, GTheorem.isMSequence_finrank (I := truncatedKernel K Θ T) (fun htop => ?_), hrank⟩
  have h1 := hrank 0
  rw [htop, finrank_homologyOfCard_zero hne, schenzelNumber_zero] at h1
  have h2 : (homogeneousSubmodule ι (AlgebraicClosure k) 0).map
      ((⊤ : Ideal (MvPolynomial ι (AlgebraicClosure k))).restrictScalars
        (AlgebraicClosure k)).mkQ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro _ ⟨p, -, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr Submodule.mem_top
  rw [h2, finrank_bot] at h1
  simp at h1

variable (k K) in
/-- **The number `h''_s(K)`** for a complex with at most `D` vertices in each face:
`h'_s(K) - (D choose s) · dim H̃_{s-1}(K; k)` for `s < D`, and `h'_s(K)` for `s ≥ D`. -/
def novikSwartzNumber (D s : ℕ) : ℤ :=
  schenzelNumber k K D s -
    if s < D then (D.choose s * Module.finrank k (homologyOfCard k (augFaces K) s) : ℤ) else 0

omit [Fintype ι] in
/-- `h''_s = h_s - (D choose s) · ∑_{p ≤ s} (-1)^{s-p} dim H̃_{p-1}(K; k)` for `s < D`. -/
theorem novikSwartzNumber_eq {D s : ℕ} (hs : s < D) : novikSwartzNumber k K D s =
    K.hNumber D s - D.choose s * ∑ p ∈ range (s + 1),
      (-1) ^ (s - p) * (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ) := by
  have h4 : ∑ p ∈ range s, (-1 : ℤ) ^ (s - p) *
      (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ) =
        -∑ p ∈ range s, (-1 : ℤ) ^ (s - p - 1) *
          (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    have h5 : s - p = s - p - 1 + 1 := by
      have := mem_range.mp hp
      omega
    conv_lhs => rw [h5, pow_succ]
    ring
  rw [novikSwartzNumber, ite_eq_left hs, schenzelNumber, sum_range_succ, h4, Nat.sub_self]
  ring

/-- **The numbers `h''_s(K)` of a Buchsbaum complex form an M-sequence.** -/
theorem exists_isMSequence_novikSwartzNumber (h : IsBuchsbaum k K) {d : ℕ} (hpure : K.IsPure d)
    (hne : K ≠ ⊥) : ∃ a : ℕ → ℕ, GTheorem.IsMSequence a ∧
      ∀ s, (a s : ℤ) = novikSwartzNumber k K (d + 1) s :=
  exists_isMSequence_sub {s | s < d + 1} h hpure hne

/-- **The numbers `h''_s(K)` of a Buchsbaum complex are nonnegative.** -/
theorem novikSwartzNumber_nonneg (h : IsBuchsbaum k K) {d : ℕ} (hpure : K.IsPure d) (hne : K ≠ ⊥)
    (s : ℕ) : 0 ≤ novikSwartzNumber k K (d + 1) s := by
  obtain ⟨a, -, ha⟩ := exists_isMSequence_novikSwartzNumber h hpure hne
  rw [← ha]
  exact Int.natCast_nonneg _

/-- **The upper bounds of Novik and Swartz** for the numbers `h'_s` of a Buchsbaum complex:
`h'_{s+1} ≤ (h'_s - (d+1 choose s) · dim H̃_{s-1}(K; k))^{<s>}` for `s ≥ 1`. This is Theorem 4.3 of
I. Novik and E. Swartz, *Socles of Buchsbaum modules, complexes and posets* (arXiv:0711.0783). -/
theorem schenzelNumber_succ_le_pseudopower (h : IsBuchsbaum k K) {d : ℕ} (hpure : K.IsPure d)
    (hne : K ≠ ⊥) {s : ℕ} (hs : s ≠ 0) : schenzelNumber k K (d + 1) (s + 1) ≤
      SimplicialPolytopes.pseudopower s (schenzelNumber k K (d + 1) s -
        (d + 1).choose s * Module.finrank k (homologyOfCard k (augFaces K) s)).toNat := by
  classical
  obtain ⟨a, ha, has⟩ := exists_isMSequence_sub {s} h hpure hne
  have h1 := has s
  have h2 := has (s + 1)
  rw [ite_eq_left (Set.mem_singleton s)] at h1
  rw [ite_eq_right (by simp), sub_zero] at h2
  rw [← h1, ← h2, Int.toNat_natCast]
  exact_mod_cast (SimplicialPolytopes.isMSequence_iff.mp ha).2 s hs

/-- The numbers `h''_s` grow at most as fast as the Hilbert function of an algebra. -/
theorem novikSwartzNumber_succ_le_pseudopower (h : IsBuchsbaum k K) {d : ℕ} (hpure : K.IsPure d)
    (hne : K ≠ ⊥) {s : ℕ} (hs : s ≠ 0) : novikSwartzNumber k K (d + 1) (s + 1) ≤
      SimplicialPolytopes.pseudopower s (novikSwartzNumber k K (d + 1) s).toNat := by
  obtain ⟨a, ha, has⟩ := exists_isMSequence_novikSwartzNumber h hpure hne
  rw [← has, ← has, Int.toNat_natCast]
  exact_mod_cast (SimplicialPolytopes.isMSequence_iff.mp ha).2 s hs

/-! ### The first and the last numbers -/

theorem novikSwartzNumber_zero (hne : K ≠ ⊥) (d : ℕ) : novikSwartzNumber k K (d + 1) 0 = 1 := by
  rw [novikSwartzNumber, schenzelNumber_zero, finrank_homologyOfCard_zero hne]
  simp

/-- `h'_1 = h_1`, that is, `h'_1 = f_0 - D`. -/
theorem schenzelNumber_one (hne : K ≠ ⊥) {D : ℕ} :
    schenzelNumber k K D 1 = K.hNumber D 1 := by
  rw [schenzelNumber, sum_range_one, finrank_homologyOfCard_zero hne]
  simp

end TopComb.ManifoldFaceNumbers
