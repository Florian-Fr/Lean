module

public import TopComb.PLTop.Codim
public import TopComb.PLTop.GenericCone
public import TopComb.Unknot.ConeSetCollapse
public import TopComb.Unknot.CollapsePoly

@[expose] public section

/-!
# Cones from a generic apex (the traces of the radial collapses)

The trace of a polyhedron `X` under the radial collapse of a cell onto a point `a` is the cone
`coneSet a X`. For a generic apex this cone is in general position in the sense needed by the
Penrose–Whitehead–Zeeman embedding step (`TopComb.HW.PWZ`) and by Step B of Weber's theorem:

* `TopComb.HW.finrank_direction_sup_le`: the join of two affine subspaces of dimensions `k` and
  `m` has dimension `≤ k + m + 1`;
* `TopComb.HW.isConeInjective_of_not_mem_sup`: if `X` lies in affine subspaces `Pᵢ` and `a` is in
  no join `Pᵢ ⊔ Pⱼ`, then `a` sees `X` injectively;
* `TopComb.HW.coneSet_inter_subset`: if moreover `Y` lies in affine subspaces `Qⱼ` and `a` is in no
  join `Pᵢ ⊔ Qⱼ`, then the cone meets `Y` only in its base;
* `TopComb.HW.DimLE.coneSet`, `TopComb.HW.DimLE.image_of_isPiecewiseAffineOn`: dimension of a cone
  and of a piecewise-affine image;
* `TopComb.HW.TraceGPStmt`, proved as `TopComb.HW.traceGP`: a nonempty compact polyhedron `X` of
  dimension `≤ k` in `ℝ^M` with `2k + 2 ≤ M` and finitely many sets `Yⱼ` of dimension `≤ mⱼ` with
  `k + mⱼ + 2 ≤ M`: every nonempty open set contains an apex `a` such that `coneSet a X` is
  cone-injective, collapses onto `a`, is a compact polyhedron of dimension `≤ k + 1`, and meets
  each `Yⱼ` only in `X`.

## References

* E. C. Zeeman, *Seminar on combinatorial topology*, IHÉS 1963–66, Ch. 8 (the PWZ embedding
  step through cones in general position).
-/

noncomputable section

open Set Module Filter

namespace TopComb.HW

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Joins of affine subspaces -/

/-- The join of two affine subspaces of dimensions `k` and `m` has dimension `≤ k + m + 1`. -/
theorem finrank_direction_sup_le [FiniteDimensional ℝ E] (P Q : AffineSubspace ℝ E) :
    finrank ℝ (P ⊔ Q).direction ≤ finrank ℝ P.direction + finrank ℝ Q.direction + 1 := by
  rcases AffineSubspace.eq_bot_or_nonempty P with rfl | ⟨p, hp⟩
  · rw [bot_sup_eq]
    omega
  rcases AffineSubspace.eq_bot_or_nonempty Q with rfl | ⟨q, hq⟩
  · rw [sup_bot_eq]
    omega
  rw [AffineSubspace.direction_sup hp hq]
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
  refine add_le_add (Submodule.finrank_add_le_finrank_add_finrank _ _) ?_
  exact (finrank_span_le_card _).trans (by simp)

/-- A point of the line through `y ∈ P` and `y' ∈ Q` lies in the join `P ⊔ Q`. -/
theorem lineMap_mem_sup {P Q : AffineSubspace ℝ E} {y y' : E} (hy : y ∈ P) (hy' : y' ∈ Q)
    (r : ℝ) : AffineMap.lineMap y y' r ∈ P ⊔ Q :=
  AffineMap.lineMap_mem r ((le_sup_left : P ≤ P ⊔ Q) hy) ((le_sup_right : Q ≤ P ⊔ Q) hy')

/-! ### Cone-injectivity and the base of a cone -/

/-- **A generic apex sees `X` injectively.** If `X` lies in the affine subspaces `Pᵢ` and `a` lies
in no join `Pᵢ ⊔ Pⱼ`, then `a` sees `X` injectively. -/
theorem isConeInjective_of_not_mem_sup {a : E} {X : Set E} {n : ℕ}
    {P : Fin n → AffineSubspace ℝ E} (hX : X ⊆ ⋃ i, (P i : Set E))
    (ha : ∀ i j, a ∉ P i ⊔ P j) : IsConeInjective a X := by
  intro y hy y' hy' t _ t' _ h
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hX hy)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hX hy')
  by_cases htt : t = t'
  · subst htt
    have h' : t • y = t • y' := add_right_cancel h
    by_cases ht0 : t = 0
    · exact .inl ⟨ht0, ht0⟩
    · exact .inr ⟨rfl, smul_right_injective E ht0 h'⟩
  · exfalso
    have hne : t - t' ≠ 0 := sub_ne_zero.2 htt
    have hmem := lineMap_mem_sup hj hi (t / (t - t'))
    have heq : AffineMap.lineMap y' y (t / (t - t')) = a := by
      rw [AffineMap.lineMap_apply_module]
      have h2 : (t - t') • a = t • y - t' • y' := by
        rw [sub_smul]
        linear_combination (norm := module) -h
      apply smul_right_injective E hne
      simp only
      rw [h2, smul_add, smul_smul, smul_smul]
      have e1 : (t - t') * (1 - t / (t - t')) = -t' := by field_simp; ring
      have e2 : (t - t') * (t / (t - t')) = t := by field_simp
      rw [e1, e2]
      module
    rw [heq] at hmem
    exact ha j i hmem

/-- **The cone meets a generic background only in its base.** If `X` lies in the affine subspaces
`Pᵢ`, `Y` in the affine subspaces `Qⱼ`, and `a` lies in no join `Pᵢ ⊔ Qⱼ`, then
`coneSet a X ∩ Y ⊆ X`. -/
theorem coneSet_inter_subset {a : E} {X Y : Set E} {n m : ℕ}
    {P : Fin n → AffineSubspace ℝ E} {Q : Fin m → AffineSubspace ℝ E}
    (hX : X ⊆ ⋃ i, (P i : Set E)) (hY : Y ⊆ ⋃ j, (Q j : Set E))
    (ha : ∀ i j, a ∉ P i ⊔ Q j) : coneSet a X ∩ Y ⊆ X := by
  rintro x ⟨⟨y, hy, t, -, rfl⟩, hxY⟩
  by_cases ht : t = 1
  · subst ht
    simpa using hy
  · exfalso
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hX hy)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hY hxY)
    have hne : 1 - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
    have hmem := lineMap_mem_sup hi hj (1 / (1 - t))
    have heq : AffineMap.lineMap y (t • y + (1 - t) • a) (1 / (1 - t)) = a := by
      rw [AffineMap.lineMap_apply_module]
      apply smul_right_injective E hne
      simp only
      rw [smul_add, smul_smul, smul_smul]
      have e1 : (1 - t) * (1 - 1 / (1 - t)) = -t := by field_simp; ring
      have e2 : (1 - t) * (1 / (1 - t)) = 1 := by field_simp
      rw [e1, e2]
      module
    rw [heq] at hmem
    exact ha i j hmem

/-! ### Dimension of cones and of piecewise-affine images -/

/-- A cone over a set of dimension `≤ k` has dimension `≤ k + 1`. -/
theorem DimLE.coneSet [FiniteDimensional ℝ E] {X : Set E} {k : ℤ} (h : DimLE X k) (a : E) :
    DimLE (TopComb.coneSet a X) (k + 1) := by
  obtain ⟨n, P, hXP, hP⟩ := h
  refine ⟨n, fun i => affineSpan ℝ (insert a (P i : Set E)), ?_, fun i => ?_⟩
  · rintro _ ⟨y, hy, t, -, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hXP hy)
    refine mem_iUnion.2 ⟨i, ?_⟩
    have h1 : a ∈ affineSpan ℝ (insert a (P i : Set E)) :=
      subset_affineSpan ℝ _ (mem_insert _ _)
    have h2 : y ∈ affineSpan ℝ (insert a (P i : Set E)) :=
      subset_affineSpan ℝ _ (mem_insert_of_mem _ hi)
    have := AffineMap.lineMap_mem t h1 h2
    rw [AffineMap.lineMap_apply_module, add_comm] at this
    exact this
  · have := finrank_direction_affineSpan_insert_le a (P i)
    have h := hP i
    push_cast at this ⊢
    omega

/-- A piecewise-affine image of a set of dimension `≤ k` has dimension `≤ k`. -/
theorem DimLE.image_of_isPiecewiseAffineOn [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {f : E → F} {V S : Set E} (hf : TauCeti.IsPiecewiseAffineOn f V)
    {k : ℤ} (hS : DimLE S k) (hSV : S ⊆ V) : DimLE (f '' S) k := by
  obtain ⟨n, C, A, -, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hf
  have hsub : f '' S ⊆ ⋃ i ∈ (univ : Set (Fin n)), (A i).toAffineMap '' S := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hSV hx))
    exact mem_biUnion (mem_univ i) ⟨x, hx, (heq i ⟨hSV hx, hi⟩).symm⟩
  exact (DimLE.biUnion finite_univ fun i _ => hS.image _).mono hsub le_rfl

/-- The whole space `ℝ^M` has dimension `≤ M`. -/
theorem dimLE_univ (M : ℕ) : DimLE (univ : Set (Fin M → ℝ)) M :=
  dimLE_of_subset (P := ⊤) (by simp) (by
    exact_mod_cast (Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le)

/-- A generic point avoids an affine subspace of dimension `< dim E`. -/
theorem eventually_not_mem_of_finrank_lt [FiniteDimensional ℝ E] (Q : AffineSubspace ℝ E)
    (hQ : finrank ℝ Q.direction < finrank ℝ E) : ∀ᶠ a in genericFilter E, a ∉ Q :=
  (dimLE_of_subset (S := (Q : Set E)) subset_rfl le_rfl).eventually_genericFilter_not_mem
    (by exact_mod_cast hQ)

/-- A generic point avoids every join `P i ⊔ Q j` when `dim P i + dim Q j + 1 < dim E`. -/
theorem eventually_forall_not_mem_sup [FiniteDimensional ℝ E] {n m : ℕ}
    (P : Fin n → AffineSubspace ℝ E) (Q : Fin m → AffineSubspace ℝ E)
    (h : ∀ i j, finrank ℝ (P i).direction + finrank ℝ (Q j).direction + 1 < finrank ℝ E) :
    ∀ᶠ a in genericFilter E, ∀ i j, a ∉ P i ⊔ Q j := by
  simp only [eventually_all]
  intro i j
  exact eventually_not_mem_of_finrank_lt _ ((finrank_direction_sup_le _ _).trans_lt (h i j))

/-! ### The interface for Step B -/

/-- **Generic cones (traces of radial collapses) are in general position.** A nonempty compact
polyhedron `X ⊆ ℝ^M` of dimension `≤ k` with `2k + 2 ≤ M`, and finitely many sets `Y j` of
dimension `≤ m j` with `k + m j + 2 ≤ M`: every nonempty open set `O` contains an apex `a` such
that `coneSet a X` is cone-injective, collapses onto `a`, is a compact polyhedron of dimension
`≤ k + 1`, and meets every `Y j` only in `X`. -/
def TraceGPStmt : Prop :=
  ∀ (M : ℕ) (k : ℤ) (X : Set (Fin M → ℝ)), IsCompactPolyhedron X → X.Nonempty → DimLE X k →
    2 * k + 2 ≤ M →
  ∀ (r : ℕ) (Y : Fin r → Set (Fin M → ℝ)) (m : Fin r → ℤ), (∀ j, DimLE (Y j) (m j)) →
    (∀ j, k + m j + 2 ≤ M) →
  ∀ O : Set (Fin M → ℝ), IsOpen O → O.Nonempty →
    ∃ a ∈ O, IsConeInjective a X ∧ Collapses (coneSet a X) {a} ∧
      IsCompactPolyhedron (coneSet a X) ∧ DimLE (coneSet a X) (k + 1) ∧
      ∀ j, coneSet a X ∩ Y j ⊆ X

/-- **`TraceGPStmt` holds.** -/
theorem traceGP : TraceGPStmt := by
  intro M k X hXp hXne hXk hk r Y m hY hYk O hO hOne
  obtain ⟨n, P, hXP, hP⟩ := hXk
  choose nY QY hYQ hQY using hY
  -- the bad joins
  have hfin : finrank ℝ (Fin M → ℝ) = M := Module.finrank_fin_fun ℝ
  have h1 : ∀ᶠ a in genericFilter (Fin M → ℝ), ∀ i j, a ∉ P i ⊔ P j := by
    refine eventually_forall_not_mem_sup P P fun i j => ?_
    have := hP i
    have := hP j
    rw [hfin]
    omega
  have h2 : ∀ᶠ a in genericFilter (Fin M → ℝ), ∀ l, ∀ i j, a ∉ P i ⊔ QY l j := by
    simp only [eventually_all]
    intro l
    have h := eventually_forall_not_mem_sup P (QY l) fun i j => by
      have := hP i
      have := hQY l j
      have := hYk l
      rw [hfin]
      omega
    simpa only [eventually_all] using h
  obtain ⟨a, haO, ha1, ha2⟩ := genericFilter.exists_mem hO hOne (h1.and h2)
  have hinj : IsConeInjective a X := isConeInjective_of_not_mem_sup hXP ha1
  have hcol : Collapses (coneSet a X) {a} := collapses_coneSet hXp hXne hinj
  refine ⟨a, haO, hinj, hcol, isCompactPolyhedron_of_collapses_point hcol,
    DimLE.coneSet ⟨n, P, hXP, hP⟩ a, fun l => coneSet_inter_subset hXP (hYQ l) (ha2 l)⟩

end TopComb.HW
