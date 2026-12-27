module

public import TopComb.ConvexEquipartitions.ModelRetractVertices

@[expose] public section

/-!
# The model of the configuration space as an equivariant strong deformation retract

The configuration space of `n ≥ 2` different points of `ℝ^d` contains the complex of its cells, a
finite simplicial complex of the dimension `(d - 1)(n - 1)` with vertices in `W_n^{⊕d}`, as an
equivariant strong deformation retract. This is Theorem 3.13 of arXiv:1202.5504 without the
statement that the dual cells give a regular CW complex; the simplicial complex is the barycentric
subdivision of that complex.

* `exists_equivariant_strongDeformationRetract`: **the overview theorem**, for configurations
  `Fin n → Fin d → ℝ` and the vertices `cellVertex`; the points are indexed by `Fin (m + 1)`,
  `n = m + 1`.
* `exists_homotopyRel_cellModel_conf`: the deformation for points of `EuclideanSpace ℝ (Fin d)`.

The deformation moves every configuration along a segment within its cell
(`exists_ofInjective_modelDeformation`).

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

namespace TopComb.ConvexEquipartitions

variable {d m n : ℕ}

/-- **The simplicial model of the configuration space** (Theorem 3.13 of P. V. M. Blagojević and
G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*, arXiv:1202.5504, without
the statement on regular CW complexes). Let `d ≥ 1` and let `n = m + 1 ≥ 2`. The set
`M = cellModel cellVertex`, the realization of the complex of the chains of cells with the vertices
`cellVertex p`, is compact, consists of configurations in `W_n^{⊕d}`, is invariant under the
permutations, and is homeomorphic to the order complex by the affine extension of `cellVertex`. The
configuration space has an equivariant strong deformation retraction onto `M`. The complex has the
dimension `(d - 1)(n - 1)`, and the poset of cells has `n!` elements of the dimension `0`, `n!`
elements of the dimension `(d - 1)(n - 1)`, and, for `d ≥ 2`, `(n - 1) n!` elements of the dimension
`(d - 1)(n - 1) - 1`. -/
theorem exists_equivariant_strongDeformationRetract (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ∃ M : Set (Fin (m + 1) → Fin d → ℝ), M = cellModel cellVertex ∧
      IsCompact M ∧ (∀ x ∈ M, Function.Injective x) ∧ M ⊆ W (m + 1) d ∧
      (∀ (σ : Equiv.Perm (Fin (m + 1))), ∀ x ∈ M, tupAct σ x ∈ M) ∧
      (∃ e : Realization (cellComplex d (m + 1)) ≃ₜ M,
        ∀ q, (e q : Fin (m + 1) → Fin d → ℝ) = ∑ p, q.1 p • cellVertex p) ∧
      (∃ H : ℝ → (Fin (m + 1) → Fin d → ℝ) → Fin (m + 1) → Fin d → ℝ,
        ContinuousOn (fun z : ℝ × (Fin (m + 1) → Fin d → ℝ) => H z.1 z.2)
          (Set.Icc 0 1 ×ˢ {x | Function.Injective x}) ∧
        (∀ x, Function.Injective x → H 0 x = x ∧ H 1 x ∈ M ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (H t x)) ∧
          ∀ (σ : Equiv.Perm (Fin (m + 1))) (t : ℝ), H t (tupAct σ x) = tupAct σ (H t x)) ∧
        ∀ x ∈ M, ∀ t, H t x = x) ∧
      IsGreatest (Finset.card '' cellComplex d (m + 1)) ((d - 1) * m + 1) ∧
      {p : Cell d (m + 1) | cellDim p = 0}.ncard = (m + 1).factorial ∧
      {p : Cell d (m + 1) | cellDim p = (d - 1) * m}.ncard = (m + 1).factorial ∧
      (2 ≤ d → {p : Cell d (m + 1) | cellDim p + 1 = (d - 1) * m}.ncard =
        m * (m + 1).factorial) := by
  have hn : 2 ≤ m + 1 := by omega
  have hv := isCellSection_cellVertex (d := d) (m := m)
  refine ⟨_, rfl, isCompact_cellModel _, fun x hx => injective_of_mem_cellModel hn hv hx,
    cellModel_cellVertex_subset, fun σ x hx => tupAct_mem_cellModel cellVertex_smul σ hx,
    ⟨cellModelHomeomorph hn hv, fun q => rfl⟩,
    ⟨modelDeformation cellVertex, (continuousOn_modelDeformation hn hv).mono
      (Set.prod_mono_left (Set.subset_univ _)), fun x hx => ⟨modelDeformation_zero x, ?_,
        fun t ht => injective_modelDeformation hn hv hx ht,
        fun σ t => modelDeformation_tupAct hn hv cellVertex_smul σ hx t⟩,
      fun x hx t => modelDeformation_of_mem hn hv hx t⟩, ?_,
    card_cellDim_eq_zero (by omega) (by omega), card_cellDim_eq_top (by omega) (by omega),
    fun hd2 => card_cellDim_eq_ridge hd2 hn⟩
  · rw [modelDeformation_one]
    exact modelRetraction_mem hn hv hx
  · rw [mul_comm]
    exact isGreatest_card_cellComplex (by omega) (by omega)

/-! ### Points of the Euclidean space -/

/-- The coordinates of the points of a configuration in the Euclidean space. -/
noncomputable def confCoordinates (n d : ℕ) :
    Configuration.Conf n d ≃ₜ {x : Fin n → Fin d → ℝ // Function.Injective x} :=
  (Homeomorph.piCongrRight fun _ : Fin n => (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph).subtype
    fun x => ((EuclideanSpace.equiv (Fin d) ℝ).injective.of_comp_iff x).symm

@[simp] theorem confCoordinates_apply (x : Configuration.Conf n d) (a : Fin n) :
    (confCoordinates n d x).1 a = (x.1 a).ofLp := rfl

/-- **The model is an equivariant strong deformation retract of the configuration space** `Conf n d`
of the points of `EuclideanSpace ℝ (Fin d)`, for every equivariant choice `v` of one configuration
in each cell, in particular for `cellVertex` and `rankPoint`. -/
theorem exists_homotopyRel_cellModel_conf {v : Cell d n → Fin n → Fin d → ℝ} (hn : 2 ≤ n)
    (hv : IsCellSection v)
    (hve : ∀ (σ : Equiv.Perm (Fin n)) p, v (σ • p) = tupAct σ (v p)) :
    ∃ r : C(Configuration.Conf n d, Configuration.Conf n d),
      (∀ x, (confCoordinates n d (r x)).1 ∈ cellModel v) ∧
      (∀ x, (confCoordinates n d x).1 ∈ cellModel v → r x = x) ∧
      ∃ H : (ContinuousMap.id _).HomotopyRel r {x | (confCoordinates n d x).1 ∈ cellModel v},
        ∀ (σ : Equiv.Perm (Fin n)) t x y, y.1 = tupAct σ x.1 →
          (H (t, y)).1 = tupAct σ (H (t, x)).1 := by
  obtain ⟨r, hr, hrM, H, hH⟩ := exists_homotopyRel_cellModel hn hv hve
  let e := confCoordinates n d
  refine ⟨⟨fun x => e.symm (r (e x)), by fun_prop⟩, fun x => ?_, fun x hx => ?_,
    { toFun := fun z => e.symm (H (z.1, e z.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_
      prop' := fun t x hx => ?_ }, fun σ t x y h => ?_⟩
  · change (e (e.symm (r (e x)))).1 ∈ _
    rw [e.apply_symm_apply]
    exact hr _
  · change e.symm (r (e x)) = x
    rw [hrM _ hx, e.symm_apply_apply]
  · rw [H.apply_zero, ContinuousMap.id_apply, e.symm_apply_apply]
    rfl
  · rw [H.apply_one]
    rfl
  · change e.symm (H (t, e x)) = x
    rw [H.eq_fst t hx]
    exact e.symm_apply_apply x
  · have h1 : (e y).1 = tupAct σ (e x).1 := by
      funext a
      exact congrArg WithLp.ofLp (congrFun h a)
    have h2 := hH σ t (e x) (e y) h1
    funext a
    exact congrArg (WithLp.toLp 2) (congrFun h2 a)

end TopComb.ConvexEquipartitions
