module

public import TopComb.VanKampen.GeneralPosition

@[expose] public section

/-!
# The obstruction class of a deleted product

Let `K` be a complex, `r ≥ 2` and `∑ dᵢ = (r - 1) d`. The deleted product
`Π = Π_r^{d₁,…,d_r}(K)` is a free `𝔖_r`-complex of dimension at most `(r - 1) d`, and the sphere
`S(W_r^{⊕d})` has dimension `(r - 1) d - 1`. So there is one obstruction to an `𝔖_r`-map
`Π → S(W_r^{⊕d})`, a class in `H^{(r-1)d}_{𝔖_r}(Π; ℤ)`, where `𝔖_r` acts on `ℤ` by `sign^d`.

* `obstructionClass K dd d m` (with `m = (r - 1) d`): the class of the cocycle `φ_f` of the
  `r`-fold intersection numbers of a map `f : |K| → ℝ^d` in general position;
* `obstructionClass_eq_mk`: it is the class of `φ_f` for every `f` in general position;
* `restrict_obstructionClass`: naturality for subcomplexes;
* `obstructionClass_eq_zero_of_srMap`, `obstructionClass_eq_zero_iff`: it vanishes if there is an
  `𝔖_r`-map `Π → S(W_r^{⊕d})`, and only then if `dᵢ ≤ d - 2` for all `i`;
* `obstructionClass_eq_zero_of_noCoincidence`: it vanishes if there is a continuous map
  `|K| → ℝ^d` without `r`-fold coincidences of disjoint faces of dimensions at most `dᵢ`.

For `r = 2` and `dᵢ = n`, `d = 2n` this is the van Kampen obstruction (`VanKampen/Embedding.lean`).
For `r`-fold intersections see I. Mabillard and U. Wagner, *Eliminating higher-multiplicity
intersections, I*, arXiv:1508.02349.
-/

noncomputable section

open Finset

namespace TopComb.VanKampen

variable {r N d m : ℕ} {K K' : Cx N} {dd dd' : Fin r → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}

theorem prodDim_le_sum {ν : Fin r → Finset (Fin (N + 1))} (hν : IsPiCell K dd ν) :
    prodDim ν ≤ ∑ i, dd i := by
  obtain ⟨-, -, π, hπ⟩ := hν
  rw [← Equiv.sum_comp π dd]
  exact sum_le_sum fun i _ => Nat.sub_le_iff_le_add.2 (hπ i)

/-- The cocycle `φ_f` of the `r`-fold intersection numbers of `f` is an equivariant cocycle; it
lives in the top degree. -/
theorem phi_mem_cocycles (hsum : ∑ i, dd i = (r - 1) * d) (hm : m = (r - 1) * d)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : phi K dd f ∈ cocycles K dd d m ℤ := by
  subst hm
  have h : phi K dd f ∈ equivariantCochains K dd d ((r - 1) * d) ℤ :=
    mem_equivariantCochains_int_iff.2 ⟨isCochain_phi K dd f, isEquivariant_phi K dd f⟩
  refine ⟨h, funext fun ν => (coboundaryMap_mem h).1 ν fun hν => ?_⟩
  have := prodDim_le_sum hν.1
  have := hν.2
  omega

open scoped Classical in
/-- **The obstruction class** of `Π_r^{d₁,…,d_r}(K)` in `H^m_{𝔖_r}(Π; ℤ)`, `m = (r - 1) d`, where
`𝔖_r` acts on `ℤ` by `sign^d`: the class of the cocycle `σ ↦ f(σ₁) · ⋯ · f(σ_r)` of `r`-fold
intersection numbers of a map `f : |K| → ℝ^d` in general position. It does not depend on the
choice of `f` (`obstructionClass_eq_mk`). (If there is no such `f`, or if `φ_f` is not a cocycle of
degree `m`, the value is `0`; for `r ≥ 2`, `dᵢ ≤ d` and `∑ dᵢ = m = (r - 1) d` neither happens.) -/
def obstructionClass (K : Cx N) (dd : Fin r → ℕ) (d m : ℕ) :
    EquivariantCohomology K dd d m ℤ :=
  if h : ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd f ∧ phi K dd f ∈ cocycles K dd d m ℤ then
    .mk ⟨phi K dd h.choose, h.choose_spec.2⟩
  else 0

/-- **Independence of choices.** The obstruction class is the class of the cocycle `φ_f` for every
map `f` in general position. -/
theorem obstructionClass_eq_mk (hr : 2 ≤ r) (hd : 1 ≤ d) (hsum : ∑ i, dd i = (r - 1) * d)
    (hm : m = (r - 1) * d) (hf : IsGP K dd f) :
    obstructionClass K dd d m = .mk ⟨phi K dd f, phi_mem_cocycles hsum hm f⟩ := by
  have h : ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd f ∧ phi K dd f ∈ cocycles K dd d m ℤ :=
    ⟨f, hf, phi_mem_cocycles hsum hm f⟩
  have hm1 : 1 ≤ m := hm ▸ Nat.mul_pos (by omega) hd
  rw [obstructionClass, dite_eq_left h, ← sub_eq_zero, ← map_sub,
    EquivariantCohomology.mk_eq_zero_iff_isEqCoboundary hm1]
  subst hm
  exact isEqCoboundary_phi_sub_phi hr hd hf h.choose_spec.1

/-- The obstruction class vanishes if and only if the intersection cocycle of a given map in general
position is an equivariant coboundary. -/
theorem obstructionClass_eq_zero_iff_isEqCoboundary (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hm : m = (r - 1) * d) (hf : IsGP K dd f) :
    obstructionClass K dd d m = 0 ↔ IsEqCoboundary K dd d (m - 1) (phi K dd f) := by
  rw [obstructionClass_eq_mk hr hd hsum hm hf,
    EquivariantCohomology.mk_eq_zero_iff_isEqCoboundary (hm ▸ Nat.mul_pos (by omega) hd)]

/-- **Naturality for subcomplexes.** If `K' ⊆ K` and every cell of `Π_r^{dd'}(K')` is a cell of
`Π_r^{dd}(K)`, the obstruction class of `K` restricts to that of `K'`. -/
theorem restrict_obstructionClass (hr : 2 ≤ r) (hd : 1 ≤ d) (hdd : ∀ i, dd i ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hsum' : ∑ i, dd' i = (r - 1) * d) (hm : m = (r - 1) * d)
    (h : K'.faces ⊆ K.faces) (hcell : ∀ μ, IsPiCell K' dd' μ → IsPiCell K dd μ) :
    EquivariantCohomology.restrict hcell (obstructionClass K dd d m) =
      obstructionClass K' dd' d m := by
  obtain ⟨f, hf, -⟩ := exists_isGP hr hdd K
  rw [obstructionClass_eq_mk hr hd hsum hm hf,
    obstructionClass_eq_mk hr hd hsum' hm (isGP_restrict hf h hcell),
    EquivariantCohomology.restrict_mk]
  exact congrArg _ (Subtype.ext (phi_restrict hcell f).symm)

/-- The obstruction class vanishes if there is an `𝔖_r`-map `Π_r^{d₁,…,d_r}(K) → S(W_r^{⊕d})`. -/
theorem obstructionClass_eq_zero_of_srMap (hr : 2 ≤ r) (hd : 1 ≤ d) (hdd : ∀ i, dd i ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hm : m = (r - 1) * d)
    (h : ∃ g, IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) : obstructionClass K dd d m = 0 := by
  obtain ⟨f, hf, -⟩ := exists_isGP hr hdd K
  rw [obstructionClass_eq_zero_iff_isEqCoboundary hr hd hsum hm hf]
  subst hm
  obtain ⟨g, hg⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk : 1 ≤ k * d := Nat.mul_pos (by omega) hd
  simpa only [Nat.add_sub_cancel] using Obstruction.isEqCoboundary_phi_of_srMap hk hf hg

/-- **The obstruction class is the only obstruction** to an `𝔖_r`-map
`Π_r^{d₁,…,d_r}(K) → S(W_r^{⊕d})`, for `r ≥ 2`, `∑ dᵢ = (r - 1) d` and `dᵢ ≤ d - 2`. -/
theorem obstructionClass_eq_zero_iff (hr : 2 ≤ r) (hdd : ∀ i, dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hm : m = (r - 1) * d) :
    obstructionClass K dd d m = 0 ↔ ∃ g, IsSrMap tupAct tupAct (PiK K dd) (SW r d) g := by
  have hd : 2 ≤ d := le_trans (Nat.le_add_left 2 _) (hdd ⟨0, by omega⟩)
  have hdd' : ∀ i, dd i ≤ d := fun i => le_trans (Nat.le_add_right _ 2) (hdd i)
  refine ⟨fun h => ?_, obstructionClass_eq_zero_of_srMap hr (by omega) hdd' hsum hm⟩
  obtain ⟨f, hf, -⟩ := exists_isGP hr hdd' K
  rw [obstructionClass_eq_zero_iff_isEqCoboundary hr (by omega) hsum hm hf] at h
  subst hm
  exact exists_srMap_of_isEqCoboundary hr hdd hsum hf h

/-- The obstruction class vanishes if some continuous map `|K| → ℝ^d` has no `r`-fold coincidences
of pairwise disjoint faces `σᵢ` with `dim σᵢ ≤ dᵢ`. -/
theorem obstructionClass_eq_zero_of_noCoincidence (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hdd : ∀ i, dd i ≤ d) (hsum : ∑ i, dd i = (r - 1) * d) (hm : m = (r - 1) * d)
    (hf : ContinuousOn f K.space) (h : NoCoincidence K dd f) : obstructionClass K dd d m = 0 :=
  obstructionClass_eq_zero_of_srMap hr hd hdd hsum hm
    (exists_srMap_SW_iff.2 ⟨_, isSrMap_testPi_PiK hf h⟩)

end TopComb.VanKampen

end
