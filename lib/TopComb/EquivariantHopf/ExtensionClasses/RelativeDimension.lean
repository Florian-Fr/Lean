module

public import TopComb.EquivariantHopf.ExtensionClasses.RelativeOrbitTypes

/-!
# The dimension of the fixed point sets outside a subcomplex

Let `(X, A)` be a relative `G`-complex for a compact Lie group `G`. A cell of type `G/H` and
dimension `k` contributes the product of a `k`-dimensional cube and `W(H)` to `X^H ∖ A`. So bounds
for the topological dimension of the sets `X^H ∖ A` give bounds for the dimension of the cells, and
the assumptions of the relative form of Theorem 5.4 in A. Kushkuley and Z. Balanov, *Geometric
Methods in Degree Theory for Equivariant Maps*, Lecture Notes in Math. 1632, Springer, 1996,
pp. 105–106, can be stated for the sets `X^H ∖ A`. No condition on the dimension of `A` is needed.

* `TopComb.RelGCWComplex.exists_cube_notMem_base`: a point of an open cell lies in a cube outside
  the base.
* `TopComb.RelGCWComplex.add_le_of_hasCoveringDimLE_diff`: `k + dim W(H) ≤ dim (X^H ∖ A)`.
* `TopComb.RelGCWComplex.fixedAbove_subset_of_hasCoveringDimLE_diff`: the cells in `X^{>H}` have
  dimension at most `dim (X^{>H} ∖ A)`.
* `TopComb.exists_gMap_extension_of_hasCoveringDimLE_diff`: extension of `G`-maps `A → Y`, if
  `πₖ(Y^H) = 0` for `k + dim W(H) < dim (X^H ∖ A)`.
* `TopComb.RelativeExtensionAssumptions.of_hasCoveringDimLE`: the assumptions for the topological
  dimension imply those for the cells.
-/

@[expose] public section

noncomputable section

open TauCeti Set Topology MulAction

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G] {X : Type} [MulAction G X] [TopologicalSpace X]

namespace RelGCWComplex

variable {D : Set X} (K : RelGCWComplex.{0, 0} G (univ : Set X) D) {H : Subgroup G}

/-- A point of an open `k`-cell lies in a `k`-dimensional cube outside the base, whose points have
the same isotropy group and lie in different orbits. -/
theorem exists_cube_notMem_base [ContinuousConstSMul G X] {k : ℕ} {j : K.cell k} {x : X}
    (hx : x ∈ K.openCell k j) : ∃ φ : C(Icc (0 : Fin k → ℝ) 1, X), (∀ z, φ z ∉ D) ∧
      (∀ z, stabilizer G (φ z) = stabilizer G x) ∧ ∀ (g : G) z z', g • φ z = φ z' → z = z' := by
  obtain ⟨g, y, hy, rfl⟩ := hx
  have hs (z : CubeDisk k) (hz : ‖z.1‖ < 1) :
      stabilizer G ((K.cells k).charMap j z) = (K.cells k).isotropy j := by
    refine le_antisymm (fun l hl ↦ ?_) fun l hl ↦ (K.cells k).smul_charMap j l hl z
    have h1 : (1 : G) • (K.cells k).charMap j z = l • (K.cells k).charMap j z := by
      rw [one_smul]
      exact hl.symm
    simpa using ((K.cells k).injective hz hz h1).2.2
  refine ⟨⟨fun z ↦ g • (K.cells k).charMap j (TorusRep.halfPoint z),
    (((K.cells k).charMap j).continuous.comp TorusRep.continuous_halfPoint).const_smul g⟩,
    fun z hz ↦ ?_, fun z ↦ ?_, fun l z z' h ↦ ?_⟩
  · exact disjoint_left.1 (K.disjoint_openCell_base k j)
      ((K.cells k).smul_charMap_mem_openCell j g (TorusRep.norm_halfPoint z)) hz
  · change stabilizer G (g • (K.cells k).charMap j (TorusRep.halfPoint z)) = _
    rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj,
      hs _ (TorusRep.norm_halfPoint z), hs _ hy]
  · refine TorusRep.halfPoint_injective ((K.cells k).injective (TorusRep.norm_halfPoint z)
      (TorusRep.norm_halfPoint z') (j := j) (j' := j) (g := l * g) (g' := g) ?_).2.1
    rw [mul_smul]
    exact h

variable [T2Space X] [IsTopologicalGroup G] [ContinuousSMul G X]

/-- **The dimension of `X^H ∖ A` and of `W(H)`.** Let a cell of type `G/H` and dimension `k` of
`(X, A)` exist, and let `W(H)` contain an injective image of `ℝᵈ`. Then `k + d` is at most the
topological dimension of `X^H ∖ A`. -/
theorem add_le_of_hasCoveringDimLE_diff {k d n : ℕ} {j : K.cell k}
    {x : X} (hx : x ∈ K.openCell k j) (hxH : stabilizer G x = H)
    (ψ : C(EuclideanSpace ℝ (Fin d), NormalizerQuotient H)) (hψ : Function.Injective ψ)
    (hd : HasCoveringDimLE (MulAction.fixedPoints H X \ D : Set X) n) : k + d ≤ n := by
  obtain ⟨φ, hD, hφ, hφ'⟩ := K.exists_cube_notMem_base hx
  let tl : Icc (0 : Fin (k + d) → ℝ) 1 → Icc (0 : Fin k → ℝ) 1 := fun z ↦
    ⟨fun i ↦ z.1 (Fin.castAdd d i), fun i ↦ z.2.1 _, fun i ↦ z.2.2 _⟩
  have htl : Continuous tl := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact (continuous_apply (Fin.castAdd d i)).comp continuous_subtype_val
  let w : Icc (0 : Fin (k + d) → ℝ) 1 → NormalizerQuotient H := fun z ↦
    ψ (WithLp.toLp 2 fun i ↦ z.1 (Fin.natAdd k i))
  have hw : Continuous w := ψ.continuous.comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (continuous_apply (Fin.natAdd k i)).comp continuous_subtype_val))
  let v : Icc (0 : Fin k → ℝ) 1 → MulAction.fixedPoints H X := fun z ↦
    ⟨φ z, fun l ↦ ((hφ z).trans hxH).ge l.2⟩
  have hv : Continuous v := φ.continuous.subtype_mk _
  have hvD (w : NormalizerQuotient H) (z) : ((w • v z : MulAction.fixedPoints H X) : X) ∉ D := by
    induction w using QuotientGroup.induction_on with | H g =>
    intro h
    refine hD z ?_
    have h1 := K.smul_mem_base (g : G)⁻¹ h
    change (g : G)⁻¹ • (g : G) • φ z ∈ D at h1
    rwa [inv_smul_smul] at h1
  let f : Icc (0 : Fin (k + d) → ℝ) 1 → (MulAction.fixedPoints H X \ D : Set X) := fun z ↦
    ⟨(w z • v (tl z) : MulAction.fixedPoints H X), (w z • v (tl z)).2, hvD _ _⟩
  have hf : Continuous f :=
    (continuous_subtype_val.comp (hw.smul (hv.comp htl))).subtype_mk _
  have hi : Function.Injective f := fun z z' h ↦ by
    have h0 : w z • v (tl z) = w z' • v (tl z') :=
      Subtype.ext (congrArg (fun y : (MulAction.fixedPoints H X \ D : Set X) ↦ (y : X)) h)
    have h1 : ((w z')⁻¹ * w z) • v (tl z) = v (tl z') := by
      rw [mul_smul, inv_smul_eq_iff]
      exact h0
    have h2 : tl z = tl z' := by
      revert h1
      induction (w z')⁻¹ * w z using QuotientGroup.induction_on with | H g =>
      exact fun h1 ↦ hφ' g _ _ (congrArg Subtype.val h1)
    have h3 : w z' = w z := by
      rw [← inv_mul_eq_one]
      rw [← h2] at h1
      revert h1
      induction (w z')⁻¹ * w z using QuotientGroup.induction_on with | H g =>
      intro h1
      have h4 : (g : G) ∈ H := ((hφ _).trans hxH).le (congrArg Subtype.val h1)
      exact (QuotientGroup.eq_one_iff g).2 (Subgroup.mem_subgroupOf.2 h4)
    have h5 := congrArg WithLp.ofLp (hψ h3)
    refine Subtype.ext (funext fun i ↦ ?_)
    induction i using Fin.addCases with
    | left i => exact congrFun (congrArg Subtype.val h2) i
    | right i => exact (congrFun h5 i).symm
  by_contra! hk
  exact not_hasCoveringDimLT_unitCube_pi (k + d)
    ((hf.isClosedEmbedding hi).hasCoveringDimLT (HasCoveringDimLT.mono hk hd))

/-- The cells of type `G/H` of `(X, A)` have dimension at most `dim (X^H ∖ A)`. -/
theorem le_of_hasCoveringDimLE_diff {k n : ℕ} {j : K.cell k} {x : X} (hx : x ∈ K.openCell k j)
    (hxH : stabilizer G x = H) (hd : HasCoveringDimLE (MulAction.fixedPoints H X \ D : Set X) n) :
    k ≤ n :=
  K.add_le_of_hasCoveringDimLE_diff (d := 0) hx hxH (.const _ 1)
    (Function.injective_of_subsingleton _) hd

/-- The cells of `(X, A)` in `X^{>H}` have dimension at most `dim (X^{>H} ∖ A)`. -/
theorem fixedAbove_subset_of_hasCoveringDimLE_diff {n : ℕ}
    (hd : HasCoveringDimLE (fixedAbove H X \ D : Set X) n) :
    fixedAbove H X ⊆ D ∪ K.skeletonLT (n + 1) := fun x hx ↦ by
  rcases K.mem_iff.1 (mem_univ x) with h | ⟨k, j, h⟩
  · exact .inl h
  -- the fixed point set of the isotropy group of `x` is a closed subset of `X^{>H}`
  have hHx : H ≤ stabilizer G x := fun a ha ↦ hx.1 ⟨a, ha⟩
  have hsub : MulAction.fixedPoints (stabilizer G x) X \ D ⊆ fixedAbove H X \ D := fun y hy ↦
    ⟨⟨fun a ↦ hy.1 ⟨a, hHx a.2⟩, fun h ↦ hx.2 (le_antisymm
      (fun a ha ↦ h.le (hy.1 ⟨a, ha⟩)) hHx)⟩, hy.2⟩
  have hcl : Topology.IsClosedEmbedding (inclusion hsub) :=
    ⟨.inclusion hsub, by
      have hr : range (inclusion hsub) = (↑) ⁻¹' MulAction.fixedPoints (stabilizer G x) X := by
        rw [range_inclusion]
        ext y
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, y.2.2⟩⟩
      rw [hr]
      exact (isClosed_fixedPoints_of_subgroup (stabilizer G x)).preimage continuous_subtype_val⟩
  exact .inr (K.skeletonLT_mono (Nat.succ_le_succ
    (K.le_of_hasCoveringDimLE_diff h rfl (hcl.hasCoveringDimLE hd)))
      (K.openCell_subset_skeletonLT k j h))

end RelGCWComplex

variable [T2Space X] [IsTopologicalGroup G] [ContinuousSMul G X] [CompactSpace G] {Y : Type}
  [MulAction G Y] [TopologicalSpace Y] [ContinuousSMul G Y] {A : Set X}

/-- **Extension of `G`-maps in terms of the topological dimension.** Let `(X, A)` be a relative
`G`-complex for a compact Lie group `G`. For the isotropy groups `H` of the points of `X ∖ A` let
`X^H ∖ A` have topological dimension at most `n(H)`, let `Y^H` be nonempty, and let `πₖ(Y^H) = 0`
for `k + dim W(H) < n(H)`. Then every `G`-map `A → Y` extends to `X`. -/
theorem exists_gMap_extension_of_hasCoveringDimLE_diff
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : RelGCWComplex.{0, 0} G (univ : Set X) A) {n : Subgroup G → ℕ}
    (hne : ∀ H ∈ isotropyTypesOff G A, Nonempty (fixedPoints H Y))
    (hdim : ∀ H ∈ isotropyTypesOff G A, HasCoveringDimLE (fixedPoints H X \ A : Set X) (n H))
    (hfin : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) → ∀ k < n H,
      ∀ y : fixedPoints H Y, Subsingleton (HomotopyGroup (Fin k) (fixedPoints H Y) y))
    (hinf : ∀ H ∈ isotropyTypesOff G A, Infinite (NormalizerQuotient H) → ∀ d,
      IsLocallyEuclideanAt (1 : NormalizerQuotient H) d → ∀ k, k + d < n H →
        ∀ y : fixedPoints H Y, Subsingleton (HomotopyGroup (Fin k) (fixedPoints H Y) y))
    (κ : X → Y) (hκ : ContinuousOn κ A) (hκG : ∀ (g : G), ∀ x ∈ A, κ (g • x) = g • κ x) :
    ∃ f : GMap G X Y, ∀ x ∈ A, f.1 x = κ x := by
  have hs (k : ℕ) (j : K.cell k) := K.stabilizer_charMap_center k j
  have hx (k : ℕ) (j : K.cell k) : K.charMap k j (CubeDisk.center k) ∈ K.openCell k j := by
    have h := (K.cells k).smul_charMap_mem_openCell j 1 (x := CubeDisk.center k) (by simp)
    rwa [one_smul] at h
  have hi (k : ℕ) (j : K.cell k) : K.isotropy k j ∈ isotropyTypesOff G A :=
    ⟨_, disjoint_left.1 (K.disjoint_openCell_base k j) (hx k j), hs k j⟩
  obtain ⟨L, hLc, hLG, hL⟩ := K.exists_extend_of_connected (fun k j ↦ hne _ (hi k j))
    (fun k j i hik ↦ by
      rcases finite_or_infinite (NormalizerQuotient (K.isotropy k j)) with hW | hW
      · exact hfin _ (hi k j) hW i
          (hik.trans_le (K.le_of_hasCoveringDimLE_diff (hx k j) (hs k j) (hdim _ (hi k j))))
      · obtain ⟨d, -, hWd⟩ := exists_isLocallyEuclideanAt_normalizerQuotient hG
          (isClosed_of_mem_isotropyTypesOff (hi k j)) hW
        obtain ⟨ψ, hψ, -⟩ := id hWd
        have := K.add_le_of_hasCoveringDimLE_diff (hx k j) (hs k j) ⟨ψ, hψ.continuous⟩ hψ.injective
          (hdim _ (hi k j))
        exact hinf _ (hi k j) hW d hWd i (by omega)) κ hκ hκG
  exact ⟨⟨⟨L, continuousOn_univ.1 hLc⟩, fun g x ↦ hLG g x (mem_univ x)⟩, hL⟩

/-- **The assumptions of the relative form of Theorem 5.4 in terms of the topological dimension.**
Let `(X, A)` be a relative `G`-complex for a compact Lie group `G`. For the isotropy groups `H` of
the points of `X ∖ A` let `X^H ∖ A` have topological dimension at most `n(H) = m(H) + 1`. If `W(H)`
is infinite of dimension `d`, let `πₖ(Y^H) = 0` for `k ≤ n(H) - d`; if `W(H)` is finite, let
`πₖ(Y^H) = 0` for `k ≤ n(H) - 1`. -/
theorem RelativeExtensionAssumptions.of_hasCoveringDimLE
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : RelGCWComplex.{0, 0} G (univ : Set X) A) {m : Subgroup G → ℕ}
    (hne : ∀ H ∈ isotropyTypesOff G A, Nonempty (fixedPoints H Y))
    (hdim : ∀ H ∈ isotropyTypesOff G A, HasCoveringDimLE (fixedPoints H X \ A : Set X) (m H + 1))
    (hfin : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) → ∀ k ≤ m H,
      ∀ y : fixedPoints H Y, Subsingleton (HomotopyGroup (Fin k) (fixedPoints H Y) y))
    (hinf : ∀ H ∈ isotropyTypesOff G A, Infinite (NormalizerQuotient H) → ∀ d,
      IsLocallyEuclideanAt (1 : NormalizerQuotient H) d → ∀ k, k + d ≤ m H + 1 →
        ∀ y : fixedPoints H Y, Subsingleton (HomotopyGroup (Fin k) (fixedPoints H Y) y))
    (hcyc : ∀ H ∈ relativeWeylSupport A Y (fun H ↦ m H + 1), ∀ y : fixedPoints H Y,
      Nonempty (HomotopyGroup (Fin (m H + 1)) (fixedPoints H Y) y ≃* Multiplicative ℤ)) :
    RelativeExtensionAssumptions K Y m where
  nonempty := hne
  dim_le H hH _ x hx := by
    by_cases hxH : stabilizer G x = H
    swap
    · exact .inl (.inr ⟨hx, hxH⟩)
    rcases K.mem_iff.1 (mem_univ x) with h | ⟨k, j, h⟩
    · exact .inl (.inl h)
    · exact .inr (K.skeletonLT_mono
        (Nat.succ_le_succ (K.le_of_hasCoveringDimLE_diff h hxH (hdim H hH)))
        (K.openCell_subset_skeletonLT k j h))
  connected H hH hW k hk := hfin H hH hW k (by omega)
  infinite H hH hW := by
    have hHc := isClosed_of_mem_isotropyTypesOff hH
    obtain ⟨d, -, hWd⟩ := exists_isLocallyEuclideanAt_normalizerQuotient hG hHc hW
    obtain ⟨ψ, hψ, -⟩ := id hWd
    have key {k : ℕ} {j : K.cell k} {x : X} (h : x ∈ K.openCell k j) (hxH : stabilizer G x = H) :
        k + d ≤ m H + 1 :=
      K.add_le_of_hasCoveringDimLE_diff h hxH ⟨ψ, hψ.continuous⟩ hψ.injective (hdim H hH)
    refine ⟨m H + 1 - d, fun x hx ↦ ?_, fun k hk y ↦ ?_⟩
    · by_cases hxH : stabilizer G x = H
      swap
      · exact .inl (.inr ⟨hx, hxH⟩)
      rcases K.mem_iff.1 (mem_univ x) with h | ⟨k, j, h⟩
      · exact .inl (.inl h)
      have := key h hxH
      exact .inr (K.skeletonLT_mono (by omega) (K.openCell_subset_skeletonLT k j h))
    · obtain ⟨x, hxA, hx⟩ := id hH
      obtain ⟨k', j, h⟩ := (K.mem_iff.1 (mem_univ x)).resolve_left hxA
      have := key h hx
      exact hinf H hH hW d hWd k (by omega) y
  homotopy_equiv := hcyc

end TopComb
