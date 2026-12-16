module

public import TopComb.Connectivity.ArrangementComplement
public import TopComb.Index.Relations

@[expose] public section

/-!
# Connectivity of configuration spaces of Euclidean space

The ordered configuration space `Conf n d` of `n` pairwise distinct points of `ℝ^d` is the
complement of the arrangement of the diagonals `x i = x j` in `(ℝ^d)^n`, each of codimension `d`.
Hence it is `(d - 2)`-connected (`connGE_conf`, from `Arrangement.connGE_compl_arr`). For
`n ≥ 2` and `d ≥ 1` it is not `(d - 1)`-connected (`not_connGE_conf`): swapping the first two
points is a free involution, and the direction `(x 1 - x 0) / ‖x 1 - x 0‖` is an equivariant map
to the antipodal sphere `S^{d-1}`, so `coind ≤ ind ≤ d - 1`, while `conn ≥ d - 1` would give
`coind ≥ d`. Together, `conn Conf n d = d - 2` (`conn_conf`).

This is the connectivity that E. Fadell and L. Neuwirth derive from their fibrations
`Conf n d → Conf (n - 1) d`; the proof here is by general position instead.

## References

* E. Fadell, L. Neuwirth, *Configuration spaces*, Math. Scand. 10 (1962), 111–118.
-/

noncomputable section

open Module TopologicalSpace

namespace TopComb.Configuration

/-- The space `(ℝ^d)^n` of `n`-tuples of points of `ℝ^d`. -/
abbrev Tuple (n d : ℕ) : Type := Fin n → EuclideanSpace ℝ (Fin d)

/-- The ordered configuration space `Conf_n(ℝ^d)` of `n` pairwise distinct points of `ℝ^d`. -/
abbrev Conf (n d : ℕ) : Type := {x : Tuple n d // Function.Injective x}

variable {n d : ℕ}

/-- The pairs of distinct indices. -/
abbrev Pair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- `x ↦ x i - x j`. -/
def diffMap (n d : ℕ) (p : Fin n × Fin n) : Tuple n d →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => EuclideanSpace ℝ (Fin d)) p.1 -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => EuclideanSpace ℝ (Fin d)) p.2

/-- The diagonal `x i = x j`, a subspace of codimension `d`. -/
def diag (n d : ℕ) (p : Pair n) : Submodule ℝ (Tuple n d) := LinearMap.ker (diffMap n d p.1)

theorem surjective_diffMap (p : Pair n) : Function.Surjective (diffMap n d p.1) := fun y =>
  ⟨Pi.single p.1.1 y, by simp [diffMap, p.2.symm]⟩

theorem finrank_tuple : finrank ℝ (Tuple n d) = n * d := by
  rw [Module.finrank_pi_fintype]
  simp

theorem finrank_diag_add (p : Pair n) : finrank ℝ (diag n d p) + d = n * d := by
  have := LinearMap.finrank_range_add_finrank_ker (diffMap n d p.1)
  rw [LinearMap.range_eq_top.mpr (surjective_diffMap p), finrank_top, finrank_euclideanSpace_fin,
    finrank_tuple] at this
  rw [diag]
  omega

theorem injective_iff_mem_compl (x : Tuple n d) :
    Function.Injective x ↔ x ∈ (Arrangement.arr (fun _ => 0) (diag n d))ᶜ := by
  simp only [Set.mem_compl_iff, Arrangement.mem_arr, sub_zero, not_exists]
  constructor
  · intro hx p hp
    simp only [diag, diffMap, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.coe_proj,
      Function.eval, sub_eq_zero] at hp
    exact p.2 (hx hp)
  · intro h i j hij
    by_contra hne
    exact h ⟨(i, j), hne⟩ (by simp [diag, diffMap, hij])

/-- `Conf n d` is the complement of the arrangement of the diagonals. -/
def homeomorphCompl (n d : ℕ) : Conf n d ≃ₜ ↥(Arrangement.arr (fun _ => 0) (diag n d))ᶜ :=
  Homeomorph.subtype (Homeomorph.refl _) injective_iff_mem_compl

/-- **`Conf_n(ℝ^d)` is `(d - 2)`-connected.** -/
theorem connGE_conf (n d : ℕ) : ConnGE (Conf n d) ((d : ℤ) - 2) :=
  ConnGE.of_homeomorph (homeomorphCompl n d) (Arrangement.connGE_compl_arr _ _ _ fun p => by
    have := finrank_diag_add (d := d) p
    rw [finrank_tuple]
    omega)

/-! ### The upper bound -/

/-- Swapping the first two points. -/
def swap01 (x : Conf (n + 2) d) : Conf (n + 2) d :=
  ⟨x.1 ∘ Equiv.swap 0 1, x.2.comp (Equiv.injective _)⟩

theorem swap01_involutive : Function.Involutive (swap01 (n := n) (d := d)) := fun x =>
  Subtype.ext (by funext i; simp [swap01])

theorem continuous_swap01 : Continuous (swap01 (n := n) (d := d)) := by
  have : Continuous fun x : Conf (n + 2) d => x.1 ∘ Equiv.swap 0 1 :=
    continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
  exact this.subtype_mk _

instance : MulAction ℤˣ (Conf (n + 2) d) := Z2.ofInvolution swap01 swap01_involutive

instance : ContinuousConstSMul ℤˣ (Conf (n + 2) d) :=
  Z2.continuousConstSMul_ofInvolution swap01_involutive continuous_swap01

theorem neg_one_smul_eq (x : Conf (n + 2) d) : (-1 : ℤˣ) • x = swap01 x :=
  Z2.ofInvolution_neg_one_smul swap01_involutive x

/-- The direction from the first point to the second is an equivariant map to `S^{d-1}`. -/
theorem indexLE_conf (n e : ℕ) : Z2.IndexLE (Conf (n + 2) (e + 1)) e := by
  have hne : ∀ x : Conf (n + 2) (e + 1), x.1 1 - x.1 0 ≠ 0 := fun x h =>
    zero_ne_one (x.2 (sub_eq_zero.mp h)).symm
  refine ⟨⟨fun x => ‖x.1 1 - x.1 0‖⁻¹ • (x.1 1 - x.1 0), ?_⟩, fun x => ?_, fun x => ?_⟩
  · have hc : Continuous fun x : Conf (n + 2) (e + 1) => x.1 1 - x.1 0 :=
      ((continuous_apply 1).comp continuous_subtype_val).sub
        ((continuous_apply 0).comp continuous_subtype_val)
    exact (hc.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hne x)).smul hc
  · simp only [ContinuousMap.coe_mk, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x))
  · simp only [ContinuousMap.coe_mk, neg_one_smul_eq, swap01, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [← neg_sub (x.1 1) (x.1 0), norm_neg, smul_neg]

/-- **`Conf_n(ℝ^d)` is not `(d - 1)`-connected** for `n ≥ 2` and `d ≥ 1`. -/
theorem not_connGE_conf (n e : ℕ) : ¬ ConnGE (Conf (n + 2) (e + 1)) (e : ℤ) := by
  intro h
  have hc : Z2.CoindexGE (Conf (n + 2) (e + 1)) (e + 1) :=
    ConnGE.coindexGE (by simpa using h)
  have := Z2.CoindexGE.le_of_indexLE hc (indexLE_conf n e)
  omega

/-- **`conn Conf_n(ℝ^d) = d - 2`** for `n ≥ 2` and `d ≥ 1`. -/
theorem conn_conf {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    conn (Conf n d) = ((d : ℤ) - 2 : ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [conn_eq_iff]
  refine ⟨connGE_conf _ _, ?_⟩
  have := not_connGE_conf n e
  push_cast at this ⊢
  convert this using 2
  ring

end TopComb.Configuration
