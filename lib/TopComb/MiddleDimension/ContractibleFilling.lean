module

public import TopComb.MiddleDimension.RankReduction
public import TopComb.Cohomology.OpenCodimOne

@[expose] public section

/-!
# Contractible fillings

Let `S` be a simply connected closed manifold of dimension `2m - 1`, `m ≥ 4` even, with the homology
of a sphere. If `S` has an `(m-1)`-connected framed filling of index `0`, it has a contractible
filling. The rank of the middle homology group is reduced by
`TopComb.MiddleDimension.exists_filling_lower_rank` until the group is zero. By duality the filling
has then the homology of a point, and it is contractible by the theorems of Hurewicz and Whitehead.

* `TopComb.MiddleDimension.subsingleton_of_duality`: the homology groups above the middle dimension;
* `TopComb.MiddleDimension.contractibleSpace_filling`: acyclic simply connected fillings are
  contractible;
* `TopComb.MiddleDimension.exists_contractible_filling`: the existence of a contractible filling.
-/

noncomputable section

open Set Function Topology Manifold Module TauCeti Metric CategoryTheory TopologicalSpace Limits
open TopComb.FramedSurgery TopComb.FramedManifolds TopComb.LowestHandles TopComb.SimplexCochains
open DifferentialGeometry.Topology

open scoped ContDiff Manifold

namespace TopComb.MiddleDimension

/-- The cohomology of a path-connected space below its first homology group. -/
theorem subsingleton_absH_of_pathConnected {k : Type} [CommRing k] {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X]
    {p : ℕ} (hp : 0 < p) (hX : ∀ i, 0 < i → i ≤ p → Subsingleton (AbsHomology X i)) :
    Subsingleton (AbsH k X p) := by
  obtain ⟨p, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
  have h1 := hX (p + 1) hp le_rfl
  have : Projective (AbsHomology X p) := by
    rcases p with - | p
    · have h1 := Homology.isIso_ε_of_pathConnected (R := intObj) (TopCat.of X)
      exact Projective.of_iso (asIso (Homology.ε intObj (TopCat.of X))).symm inferInstance
    · exact projective_of_subsingleton (hX (p + 1) (by omega) (by omega))
  refine subsingleton_of_forall_eq 0 fun a ↦ eq_zero_of_absEval fun x ↦ ?_
  rw [Subsingleton.elim x 0]
  exact map_zero (absEvalHom a)

/-- The restriction in degree zero to a path-connected subset is surjective. -/
theorem surjective_absPull_zero {k : Type} [CommRing k] {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] {A : Set X} [PathConnectedSpace A] :
    Surjective (absPull (k := k) (ContinuousMap.subtypeVal A) 0) :=
  ((ConcreteCategory.isIso_iff_bijective _).1
    ((CodimOne.isNConnected_one_subtypeVal (isPathConnected_iff_pathConnectedSpace.2
      ‹PathConnectedSpace A›)).isIso_singularCohomologyMap
        (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) zero_lt_one)).2

/-- The cohomology of a simply connected space relative to a path-connected subset, below the first
homology groups. -/
theorem subsingleton_pairH {k : Type} [CommRing k] {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] {A : Set X}
    [PathConnectedSpace A] {p : ℕ} (hp : 0 < p)
    (hX : ∀ i, 0 < i → i ≤ p → Subsingleton (AbsHomology X i))
    (hA : ∀ i, 0 < i → i < p → Subsingleton (AbsHomology A i)) :
    Subsingleton (PairH k X A p) := by
  have h1 := subsingleton_absH_of_pathConnected (k := k) hp hX
  obtain ⟨p, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
  rcases p with - | p
  · refine subsingleton_of_forall_eq 0 fun a ↦ ?_
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).1
      ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomology_exact_relative (ModuleCat.of k k)
        k (ModuleCat.of k k) 0 (0 + 1) rfl) a (Subsingleton.elim (α := AbsH k X (0 + 1)) _ _)
    obtain ⟨c, rfl⟩ := surjective_absPull_zero b
    rw [← hb]
    exact ConcreteCategory.congr_hom
      ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomologyMap_comp_singularCohomologyδ
        (ModuleCat.of k k) k (ModuleCat.of k k) 0 (0 + 1) rfl) c
  · have := subsingleton_absH_of_pathConnected (k := k) p.succ_pos fun i h1 h2 ↦ hA i h1 (by omega)
    exact (injective_toAbs A rfl).subsingleton

variable {F H S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] {J : ModelWithCorners ℝ F H} {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The homology groups above the middle dimension.** Let `X` be a simply connected filling of
dimension `d + 1` of a path-connected homology sphere, and let `j + p = d + 1` with `0 < p < d`. If
`Hᵢ(X; ℤ) = 0` for `0 < i ≤ p`, then `Hⱼ(X; ℤ) = 0`. -/
theorem subsingleton_of_duality {d : ℕ} {u : AbsHomology S d} [PathConnectedSpace S]
    (P : FramedFilling J u V W) (hS : IsHomologySphere S d) [SimplyConnectedSpace P.carrier]
    {j p : ℕ} (h : p + j = d + 1) (hp₀ : 0 < p) (hp : p < d)
    (hX : ∀ i, 0 < i → i ≤ p → Subsingleton (AbsHomology P.carrier i)) :
    Subsingleton (AbsHomology P.carrier j) := by
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := P.carrier)
    (E := EuclideanSpace ℝ (Fin (d + 1))) (d := d + 1) finrank_euclideanSpace_fin
  have hδ₀ := half_pos P.collar.size_pos
  let Q := P.shrink hδ₀ (half_le_self P.collar.size_pos.le)
  obtain ⟨w, hw, -⟩ := exists_dualityClass P.collar o finrank_euclideanSpace_fin hδ₀
    (half_lt_self P.collar.size_pos) (A := Q.collar.collarSet) fun _ ↦ Iff.rfl
  have hE := Q.collar.homotopyEquivCollarSet
  have hA (i : ℕ) (h : 0 < i) (h' : i < d) : Subsingleton (AbsHomology Q.collar.collarSet i) := by
    have := hS.subsingleton i h h'
    exact (bijective_homMap hE i).2.subsingleton
  suffices h6 : Subsingleton (IntegralH P.carrier Q.collar.collarSet p) from
    (hw p j h).2.subsingleton
  have h4 : PathConnectedSpace Q.collar.collarSet := hE.pathConnectedSpace
  have h3 : SimplyConnectedSpace Q.carrier := ‹SimplyConnectedSpace P.carrier›
  have h5 : Subsingleton (PairH ℤ P.carrier Q.collar.collarSet p) :=
    subsingleton_pairH (X := Q.carrier) hp₀ hX fun i h1 h2 ↦ hA i h1 (by omega)
  obtain ⟨p, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
  exact bijective_castClass_int.1.subsingleton

/-- **Acyclic fillings are contractible**: a simply connected filling without homology in positive
degrees is contractible. -/
theorem contractibleSpace_filling {d : ℕ} {u : AbsHomology S d} (P : FramedFilling J u V W)
    [SimplyConnectedSpace P.carrier] (h : ∀ j, 0 < j → Subsingleton (AbsHomology P.carrier j)) :
    ContractibleSpace P.carrier := by
  have := sigmaCompactSpace_carrier P
  obtain ⟨Y, r, hY, hr⟩ :=
    exists_finiteCWType_retract (E := EuclideanSpace ℝ (Fin (d + 1))) P.collar
  obtain ⟨x⟩ : Nonempty P.carrier := inferInstance
  let f : C(P.carrier, PUnit.{1}) := ContinuousMap.const _ PUnit.unit
  have hf : f.IsWeakHomotopyEquivalence := by
    refine (ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective x).2 fun n ↦ ?_
    have h1 : IsNConnected (n + 1) P.carrier :=
      (isNConnected_iff_subsingleton (by omega)).2 fun j h1 _ ↦ h j h1
    have := h1.subsingleton_homotopyGroup n.le_succ x
    exact bijective_of_subsingleton' _
  have h1 : (ContinuousMap.subtypeVal Y).Homotopic (ContinuousMap.const Y x) :=
    hf.homotopic_of_comp_homotopic (.refl _)
  exact (contractible_iff_id_nullhomotopic _).2
    ⟨x, hr.trans (h1.comp (ContinuousMap.Homotopic.refl r))⟩

/-- **Contractible fillings.** Let `S` be a simply connected closed manifold of dimension `2m - 1`,
`m ≥ 4` even, with the homology of a sphere. If `S` has an `(m-1)`-connected framed filling of index
`0`, it has a framed filling that is contractible. -/
theorem exists_contractible_filling [IsManifold J ∞ S] [SimplyConnectedSpace S]
    [FiniteDimensional ℝ V] [Nontrivial V] [FiniteDimensional ℝ W] {n : ℕ}
    {u : AbsHomology S (n + 1 + 1 + (n + 1))} (P : FramedFilling J u V W)
    (hS : IsHomologySphere S (n + 1 + 1 + (n + 1))) (h3 : 3 ≤ n + 1) (he : Even (n + 1 + 1))
    (hP : IsNConnected (n + 1) P.carrier) (hu : u ≠ 0) (hi : P.index (mid_add (n + 1)) = 0) :
    ∃ (V' W' : Type) (_ : NormedAddCommGroup V') (_ : NormedSpace ℝ V')
      (_ : NormedAddCommGroup W') (_ : NormedSpace ℝ W') (Q : FramedFilling J u V' W'),
      ContractibleSpace Q.carrier := by
  obtain ⟨r, hr⟩ : ∃ r, r = finrank ℤ (AbsHomology P.carrier (n + 2)) := ⟨_, rfl⟩
  induction r using Nat.strong_induction_on generalizing V W with
  | ind r IH =>
    by_cases h0 : Subsingleton (AbsHomology P.carrier (n + 2))
    · refine ⟨V, W, _, _, _, _, P, ?_⟩
      have hs : SimplyConnectedSpace P.carrier :=
        isNConnected_one_iff_simplyConnectedSpace.1 (hP.mono (by omega))
      have hX := (isNConnected_iff_subsingleton (by omega)).1 hP
      refine contractibleSpace_filling P fun j hj ↦ ?_
      rcases le_or_gt j (n + 1) with h1 | h1
      · exact hX j hj h1
      obtain rfl | h2 := eq_or_lt_of_le (Nat.succ_le_of_lt h1)
      · exact h0
      rcases lt_or_ge j (n + 1 + 1 + (n + 1) + 1) with h4 | h4
      · exact subsingleton_of_duality P hS (p := n + 1 + 1 + (n + 1) + 1 - j) (by omega)
          (by omega) (by omega) fun i h5 h6 ↦ hX i h5 (by omega)
      · have := noncompactSpace_of_collar P.collar
        have h1 := isZero_singularHomology_of_noncompactSpace (M := P.carrier)
          (E := EuclideanSpace ℝ (Fin (n + 1 + 1 + (n + 1) + 1))) (ModuleCat.of ℤ ℤ)
          finrank_euclideanSpace_fin h4
        exact ModuleCat.subsingleton_of_isZero (h1.of_iso (absIso P.carrier j))
    · obtain ⟨Q, h1, h2, h3'⟩ := exists_filling_lower_rank P hS h3 he hP hu hi h0
      exact IH _ (hr ▸ h3') Q h1 h2 rfl

end TopComb.MiddleDimension
