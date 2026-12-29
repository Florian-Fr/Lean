module

public import SymRestr.ComplexSubspaces.Coefficient
public import SymRestr.Lib.SignedCount.Main

/-!
# The number of the complex subspaces on which generic forms vanish

Let `k ≥ 1` and `d₁, …, d_m`, suppose that `k` divides `M = ∑_i C(d_i + k - 1, k - 1)`, and let
`n = k + M/k`. We count the `k`-dimensional complex subspaces `V ⊆ ℂⁿ` on which forms `f₁, …, f_m`
of degrees `d₁, …, d_m` vanish.

* `SymRestr.finite_ncard_zeroSubspaces`: if all these `V` are nondegenerate, their number is finite
  and equal to `SymRestr.complexCountCoeff k d`, which is `1/k!` times the coefficient of
  `(y₁ ⋯ y_k)^{n-1}` in `∏_i F_{d_i}(y) ∏_{i≠j} (y_i - y_j)`, `F_d(y) = ∏_{|ℓ|=d} ⟨ℓ, y⟩`;
* `SymRestr.exists_isOpen_dense_ncard`: this holds for an open dense set of tuples of forms;
* `SymRestr.complexSubspaceCount k d`: the number `N_ℂ(d; k)` of the `V` for generic forms, which is
  well defined (`SymRestr.existsUnique_isGenericCount`);
* `SymRestr.complexSubspaceCount_eq`: `N_ℂ(d; k)` is the coefficient.

The manuscript obtains this from the top Chern class of `⨁ Sym^{d_i} S*` on the Grassmannian and the
integral in Lemma 5.1. The proof here counts the zeros of the equations in
`SymRestr/ComplexSubspaces/Equations.lean`: every `V` has exactly one adapted frame up to the torus,
the signs of all zeros are `1`, and the signed number of the zeros is the coefficient of
`(x₁ ⋯ x_k)^{n-1}` in the product of the weights.
-/

@[expose] public section

noncomputable section

open Module Topology Set

namespace SymRestr

variable {n k m : ℕ} {d : Fin m → ℕ}

theorem card_frameIndex (hk : 1 ≤ k) (hn : k ≤ n)
    (hdim : k * (n - k) = ∑ i, monomialCount k (d i)) :
    Fintype.card (FrameIndex k d) = Fintype.card (Fin k) * (n - 1) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma, ← two_mul, card_pairs,
    Finset.sum_congr rfl fun i _ ↦ card_exponents (d := d i) hk, Fintype.card_fin]
  change ∑ i, monomialCount k (d i) + _ = _
  rw [← hdim, ← mul_add]
  congr 1
  omega

/-- **The number of the subspaces.** Let `1 ≤ k ≤ n` with `k(n - k) = ∑_i C(d_i + k - 1, k - 1)`,
and let `f₁, …, f_m` be forms of degrees `d₁, …, d_m` on `ℂⁿ` such that every `k`-dimensional
subspace `V` with `f|_V = 0` is nondegenerate. Then the number of these `V` is finite, and it is
`1/k!` times the coefficient of `(y₁ ⋯ y_k)^{n-1}` in `∏_i F_{d_i}(y) ∏_{i≠j} (y_i - y_j)`. -/
theorem finite_ncard_eq_coeff (hk : 1 ≤ k) (hn : k ≤ n)
    (hdim : k * (n - k) = ∑ i, monomialCount k (d i)) {f : ∀ i, CForm n (d i)}
    (hf : IsRegularTuple f k) :
    (zeroSubspaces f k).Finite ∧ ((zeroSubspaces f k).ncard : ℚ) = (k.factorial : ℚ)⁻¹ *
      ((∏ i, weightProd k (d i)) * offDiagProd k ℚ).coeff (constExp k (n - 1)) := by
  have hn1 : 1 ≤ n := hk.trans hn
  have hcard := card_frameIndex hk hn hdim
  obtain ⟨a, ha⟩ := exists_separates (countable_zeroSubspaces hf) fun V hV ↦ hV.1
  have hd (z) : DifferentiableAt ℝ (flagFrameMap f a) z :=
    let ⟨_, hA, _⟩ := hasFDerivAt_frameMap f a z
    hA.differentiableAt
  have hzero {z} (hz : z ∈ unitSpheres (Fin k) n) (h0 : flagFrameMap f a z = 0) :=
    flagFrameMap_eq_zero_iff.1 ⟨hz, h0⟩
  have hsign {z} (hz : z ∈ unitSpheres (Fin k) n) (h0 : flagFrameMap f a z = 0) :=
    bijective_and_orientSign_frameMap (finrank_source hn1 hcard) (hzero hz h0).2
      (ha _ (hzero hz h0).1) (hf _ (hzero hz h0).1)
  have hnd : ∀ z ∈ unitSpheres (Fin k) n, flagFrameMap f a z = 0 →
      IsNondegenerateZero (flagFrameMap f a) z := fun z hz h0 ↦ ⟨h0, (hsign hz h0).1⟩
  obtain ⟨R, hR⟩ := exists_isZeroTransversal hn1 hcard (isTorusEquivariant_frameMap f a)
    (fun z _ ↦ hd z) hnd
  have hR0 {z} (hz : z ∈ R) := hzero (hR.mem_unitSpheres z hz) (hR.apply_eq_zero z hz)
  have hbij : BijOn (fun z : Fin k → EuclideanSpace ℂ (Fin n) ↦ Submodule.span ℂ (range z))
      R (zeroSubspaces f k) := by
    refine ⟨fun z hz ↦ (hR0 hz).1, fun z hz z' hz' h ↦ ?_, fun V hV ↦ ?_⟩
    · have h1 := (hR0 hz').2
      change Submodule.span ℂ (range z) = Submodule.span ℂ (range z') at h
      rw [← h] at h1
      obtain ⟨t, rfl⟩ := (hR0 hz).2.exists_smul_eq (ha _ (hR0 hz).1) (hR0 hz).1.1 h1
      exact (hR.smul_eq_self z hz t hz').symm
    · obtain ⟨z, hz⟩ := exists_isFlagFrame (ha V hV) hV.1
      have h1 := hz.span_eq hV.1
      obtain ⟨hz1, hz0⟩ := flagFrameMap_eq_zero_iff.2 (h1.symm ▸ ⟨hV, hz⟩ :
        Submodule.span ℂ (range z) ∈ zeroSubspaces f k ∧
          IsFlagFrame a (Submodule.span ℂ (range z)) z)
      obtain ⟨t, ht⟩ := hR.exists_smul_mem z hz1 hz0
      refine ⟨t • z, ht, le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j ↦ ?_)) ?_⟩
      · exact V.smul_mem (t j : ℂ) (hz.mem j)
      · conv_lhs => rw [← h1]
        refine Submodule.span_le.2 (range_subset_iff.2 fun j ↦ ?_)
        have h2 : z j = ((t j)⁻¹ : Circle) • (t • z) j := by simp
        rw [h2]
        exact Submodule.smul_mem _ (((t j)⁻¹ : Circle) : ℂ) (Submodule.subset_span ⟨j, rfl⟩)
  have hfin : (zeroSubspaces f k).Finite := hbij.image_eq ▸ R.finite_toSet.image _
  refine ⟨hfin, ?_⟩
  rw [← coeff_prod_frameWeight, ← sum_zeroSign_eq_coeff_cast ℚ hn1 hcard
    (isTorusEquivariant_frameMap f a) (fun z _ ↦ hd z) hnd hR fun _ ↦ rfl,
    Finset.sum_congr rfl fun z hz ↦
      (hsign (hR.mem_unitSpheres z hz) (hR.apply_eq_zero z hz)).2,
    ← hbij.image_eq, hbij.injOn.ncard_image, ncard_coe_finset]
  simp

/-- **The number of the subspaces for a regular tuple.** Let `n = k + M/k`, where `k ≥ 1` divides
`M = ∑_i C(d_i + k - 1, k - 1)`. If every `k`-dimensional subspace `V` of `ℂⁿ` with `f|_V = 0` is
nondegenerate, the number of these `V` is finite and equal to `SymRestr.complexCountCoeff k d`. -/
theorem finite_ncard_zeroSubspaces (hk : 1 ≤ k) (hM : k ∣ ∑ i, monomialCount k (d i))
    {f : ∀ i, CForm (k + (∑ i, monomialCount k (d i)) / k) (d i)} (hf : IsRegularTuple f k) :
    (zeroSubspaces f k).Finite ∧ ((zeroSubspaces f k).ncard : ℚ) = complexCountCoeff k d :=
  finite_ncard_eq_coeff hk (Nat.le_add_right _ _)
    (by rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel' hM]) hf

/-- **Generic forms.** Let `n = k + M/k`, where `k ≥ 1` divides `M = ∑_i C(d_i + k - 1, k - 1)`. For
an open dense set of tuples of complex forms of degrees `d₁, …, d_m` on `ℂⁿ`, the number of the
`k`-dimensional subspaces on which all forms vanish is finite and equal to
`SymRestr.complexCountCoeff k d`. -/
theorem exists_isOpen_dense_ncard (hk : 1 ≤ k) (hM : k ∣ ∑ i, monomialCount k (d i)) :
    ∃ U : Set (∀ i, CForm (k + (∑ i, monomialCount k (d i)) / k) (d i)), IsOpen U ∧ Dense U ∧
      ∀ f ∈ U, (zeroSubspaces f k).Finite ∧
        ((zeroSubspaces f k).ncard : ℚ) = complexCountCoeff k d := by
  obtain ⟨h1, h2⟩ := isOpen_dense_isRegularTuple (d := d) (k := k)
    (n := k + (∑ i, monomialCount k (d i)) / k) hk
    (by rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel' hM]; rfl)
  exact ⟨_, h1, h2, fun f hf ↦ finite_ncard_zeroSubspaces hk hM hf⟩

/-! ### The number for generic forms -/

/-- `N` is the number of the `k`-dimensional subspaces of `ℂⁿ`, `n = k + M/k`, on which generic
forms of degrees `d₁, …, d_m` vanish: this number is finite and equal to `N` for an open dense set
of tuples of forms. -/
def IsGenericCount (k : ℕ) {m : ℕ} (d : Fin m → ℕ) (N : ℕ) : Prop :=
  ∃ U : Set (∀ i, CForm (k + (∑ i, monomialCount k (d i)) / k) (d i)), IsOpen U ∧ Dense U ∧
    ∀ f ∈ U, (zeroSubspaces f k).Finite ∧ (zeroSubspaces f k).ncard = N

/-- There is at most one such number, because two open dense sets intersect. -/
theorem IsGenericCount.unique {N N' : ℕ} (h : IsGenericCount k d N) (h' : IsGenericCount k d N') :
    N = N' := by
  obtain ⟨U, hU, hUd, hN⟩ := h
  obtain ⟨U', -, hUd', hN'⟩ := h'
  obtain ⟨f, hf, hf'⟩ := hUd'.inter_open_nonempty U hU hUd.nonempty
  exact (hN f hf).2.symm.trans (hN' f hf').2

/-- **The number for generic forms exists and is unique.** -/
theorem existsUnique_isGenericCount (hk : 1 ≤ k) (hM : k ∣ ∑ i, monomialCount k (d i)) :
    ∃! N, IsGenericCount k d N := by
  obtain ⟨U, hU, hUd, h⟩ := exists_isOpen_dense_ncard (d := d) hk hM
  obtain ⟨f₀, hf₀⟩ := hUd.nonempty
  have h1 : IsGenericCount k d (zeroSubspaces f₀ k).ncard := ⟨U, hU, hUd, fun f hf ↦
    ⟨(h f hf).1, by exact_mod_cast (h f hf).2.trans (h f₀ hf₀).2.symm⟩⟩
  exact ⟨_, h1, fun N hN ↦ hN.unique h1⟩

/-- **The number `N_ℂ(d; k)`** of the `k`-dimensional subspaces of `ℂⁿ`, `n = k + M/k`, on which
generic forms of degrees `d₁, …, d_m` vanish. It is `0` if this is not defined; it is defined if
`k ≥ 1` divides `M = ∑_i C(d_i + k - 1, k - 1)`, see `SymRestr.existsUnique_isGenericCount`. -/
def complexSubspaceCount (k : ℕ) {m : ℕ} (d : Fin m → ℕ) : ℕ := sInf {N | IsGenericCount k d N}

theorem isGenericCount_complexSubspaceCount (hk : 1 ≤ k) (hM : k ∣ ∑ i, monomialCount k (d i)) :
    IsGenericCount k d (complexSubspaceCount k d) :=
  Nat.sInf_mem (s := {N | IsGenericCount k d N}) (existsUnique_isGenericCount hk hM).exists

/-- **`N_ℂ(d; k)` as a coefficient.** The number of the subspaces is `1/k!` times the coefficient of
`(y₁ ⋯ y_k)^{n-1}` in `∏_i F_{d_i}(y) ∏_{i≠j} (y_i - y_j)`. -/
theorem complexSubspaceCount_eq (hk : 1 ≤ k) (hM : k ∣ ∑ i, monomialCount k (d i)) :
    (complexSubspaceCount k d : ℚ) = complexCountCoeff k d := by
  obtain ⟨U, hU, hUd, h⟩ := isGenericCount_complexSubspaceCount (d := d) hk hM
  obtain ⟨U', -, hUd', h'⟩ := exists_isOpen_dense_ncard (d := d) hk hM
  obtain ⟨f, hf, hf'⟩ := hUd'.inter_open_nonempty U hU hUd.nonempty
  rw [← (h f hf).2, (h' f hf').2]

/-- `N_ℂ(d; k)` is the number of the subspaces for every regular tuple of forms. -/
theorem ncard_zeroSubspaces_eq_complexSubspaceCount (hk : 1 ≤ k)
    (hM : k ∣ ∑ i, monomialCount k (d i))
    {f : ∀ i, CForm (k + (∑ i, monomialCount k (d i)) / k) (d i)} (hf : IsRegularTuple f k) :
    (zeroSubspaces f k).ncard = complexSubspaceCount k d := by
  exact_mod_cast (finite_ncard_zeroSubspaces hk hM hf).2.trans (complexSubspaceCount_eq hk hM).symm

end SymRestr
