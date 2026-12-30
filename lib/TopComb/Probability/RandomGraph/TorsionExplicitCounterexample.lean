module

public import TopComb.Probability.RandomGraph.TorsionExplicitGrouped
public import TopComb.Probability.RandomGraph.TorsionExplicitEndpoint
public import TopComb.Probability.RandomGraph.TorsionExteriorFilling
public import Mathlib.Algebra.Field.ZMod

/-!
# An explicit lower bound for torsion of order two in random complexes of dimension two

A sample of the random complex `Y_2(n, p)` is a set of triangles on the vertex set `Fin n`; the
complex has all vertices and edges and these triangles (`lmTwoComplex`), and each triangle is
present independently with probability `p`. The probability of an event is the sum of the
Bernoulli weights of the samples in it.

* `hasIntegralTwoTorsion_iff_singular`: an element of order two in the simplicial homology `H̃_1`
  with integral coefficients is the same as an element of order two in the integral singular
  homology `H_1` of the geometric realization;
* `grouped_singular_integral_torsion_probability`: for `n = 200 m` with `m ≥ 1` and `p = 100 / n`,
  the probability that `H_1(Y_2(n, p); ℤ)` has an element of order two is at least
  `(2^{-1006})²`;
* `luczak_peled_counterexample`: for `p(n) = min 1 (100 / n)` this probability does not tend to
  zero.

The proof places pentagons of triangles in five disjoint groups of vertices. An isolated pentagon
whose residual modulo two is filled by triangles outside the pentagon gives torsion of order two
(`torsion_of_pentagon_modTwo_fill`), and the residual is filled with conditional probability at
least `1 / 2` (`TopComb.LinialMeshulam.exterior_fillProb`).
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain TopComb.LinialMeshulam
open scoped BigOperators Classical

namespace TopComb.RandomGraph

/-- A sample of the random complex `Y_2(n, p)`: a set of triangles on `Fin n`. -/
abbrev LPSample (n : ℕ) := Finset (PossibleDFace (Fin n) 2)

/-- The triangles of a sample, as sets of vertices. -/
def selectedFacets {n : ℕ} (X : LPSample n) : Finset (Finset (Fin n)) :=
  X.image Subtype.val

/-- The simplicial homology `H̃_1` of the sample with integral coefficients has an element of
order two. -/
def hasIntegralTwoTorsion {n : ℕ} (X : LPSample n) : Prop :=
  ∃ u : RedHom ℤ (lmFaceFamily 2 (selectedFacets X)) 1, u ≠ 0 ∧ (2 : ℤ) • u = 0

/-- The five interior edges of the placed pentagon `a`. -/
def groupedRidges {m : ℕ} (a : GroupedPentagonIndex m) : Finset (Finset (Fin (200*m))) :=
  Finset.univ.image (pentagonRidge ∅ (groupedPentagonVertex a))

/-- A placed pentagon has five interior edges. -/
lemma groupedRidges_card {m : ℕ} (a : GroupedPentagonIndex m) :
    (groupedRidges a).card = 5 := by
  rw [groupedRidges,Finset.card_image_of_injective _
    (pentagonRidge_injective (groupedPentagonVertex_injective a) (by simp))]
  simp

/-- The interior edges are edges. -/
lemma groupedRidges_faces {m : ℕ} (a : GroupedPentagonIndex m)
    (r : Finset (Fin (200*m))) (hr : r ∈ groupedRidges a) : r.card = 2 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
  rw [card_pentagonRidge (groupedPentagonVertex_injective a) (by simp)]
  simp

/-- Every triangle whose presence or absence is prescribed contains an interior edge. -/
lemma groupedRidges_read {m : ℕ} (a : GroupedPentagonIndex m)
    (θ : PossibleDFace (Fin (200*m)) 2)
    (hθ : θ ∈ groupedPentagonPresent a ∪ groupedPentagonForbidden a) :
    ∃ r ∈ groupedRidges a, r ⊆ θ.val := by
  rcases Finset.mem_union.mp hθ with hp | hf
  · obtain ⟨i,hi⟩ := (mem_groupedPentagonPresent a θ).mp hp
    refine ⟨pentagonRidge ∅ (groupedPentagonVertex a) i,
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    rw [← hi]
    exact (pentagonRidge_subset_facet_iff (groupedPentagonVertex_injective a)
      (by simp) i i).mpr (Or.inl rfl)
  · have hh : θ.val ∈ pentagonForbidden ∅ (groupedPentagonVertex a) := by
      simpa [groupedPentagonForbidden,pentagonForbiddenDFaces] using hf
    obtain ⟨i,hi⟩ := (mem_pentagonForbidden.mp hh).2.1
    exact ⟨pentagonRidge ∅ (groupedPentagonVertex a) i,
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hi⟩

/-- The placed pentagon `a` is isolated, and its residual modulo two is a combination of
boundaries of present triangles that contain no interior edge of `a`. -/
def groupedExteriorGood {m : ℕ} (a : GroupedPentagonIndex m) (X : LPSample (200*m)) : Prop :=
  groupedPentagonIsolated a X ∧
    ExteriorFills 2 (groupedRidges a) X (pentagonResidual (groupedPentagonVertex a))

/-- A vertex outside all interior edges of a placed pentagon. -/
lemma groupedRidges_apex {m : ℕ} (hm : 0<m) (a : GroupedPentagonIndex m) :
    ∃ u : Fin (200*m), ∀ r ∈ groupedRidges a, u ∉ r := by
  let u : Fin (200*m) := ⟨5*m,by omega⟩
  have hv (i : Fin 5) : u ≠ groupedPentagonVertex a i := by
    intro h
    have he := congrArg Fin.val h
    change 5*m = i.val*m + (a i).val at he
    have hi := i.isLt
    have hai := (a i).isLt
    have hm' : i.val * m ≤ 4*m := Nat.mul_le_mul_right m (by omega)
    omega
  refine ⟨u,?_⟩
  intro r hr
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
  intro he
  have hh : u ∈ (pentagonPair i).image (groupedPentagonVertex a) := by
    simpa [pentagonRidge,pentagonJoin] using he
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hh
  exact hv j hj.symm

/-- An estimate at the density `p = 1 / (2 m)`. -/
lemma grouped_fill_factor (m k : ℕ) (hm : 0<m) (hk : k≤5) :
    (1/2:ℝ) ≤ 1 - (k:ℝ) * ((3:ℝ) /
      (groupedPentagonP m * (200*m-2-5:ℕ))) := by
  let p := groupedPentagonP m
  have hp : 0 < p := by unfold p groupedPentagonP; positivity
  have hp' : p ≤ 1 := grouped_p_le_one hm
  have hcast : ((200*m-2-5:ℕ):ℝ) = 200*(m:ℝ)-7 := by
    have h₂ : 2 ≤ 200*m := by omega
    have h₅ : 5 ≤ 200*m-2 := by omega
    rw [Nat.cast_sub h₅,Nat.cast_sub h₂]
    push_cast
    ring
  have hpn : p * (200*(m:ℝ)) = 100 := by
    have h : (m:ℝ)*p = 1/2 := grouped_mul_p hm
    calc
      p * (200*(m:ℝ)) = 200*((m:ℝ)*p) := by ring
      _ = 100 := by rw [h]; norm_num
  have hden : 93 ≤ p * ((200*m-2-5:ℕ):ℝ) := by
    rw [hcast]
    calc
      93 ≤ 100 - 7*p := by linarith only [hp']
      _ = p*(200*(m:ℝ)-7) := by rw [← hpn]; ring
  have hdenpos : 0 < p * ((200*m-2-5:ℕ):ℝ) := by linarith only [hden]
  have hδ : (3:ℝ)/(p*((200*m-2-5:ℕ):ℝ)) ≤ 1/30 := by
    apply (div_le_iff₀ hdenpos).mpr
    linarith only [hden]
  have hc : (k:ℝ) ≤ 5 := by exact_mod_cast hk
  have hprod : (k:ℝ) * ((3:ℝ) /(p * ((200*m-2-5:ℕ):ℝ))) ≤ 5*(1/30:ℝ) :=
    mul_le_mul hc hδ (by positivity) (by positivity)
  change (1/2:ℝ) ≤ 1 - (k:ℝ)*((3:ℝ)/(p*((200*m-2-5:ℕ):ℝ)))
  linarith only [hprod]

/-- The weight of `groupedExteriorGood a` as a sum over the samples with the pattern of `a`. -/
lemma groupedExteriorGood_weight_eq {m : ℕ} (a : GroupedPentagonIndex m) (p : ℝ) :
    (∑ X ∈ (prescribedPatternSamples (groupedPentagonPresent a)
        (groupedPentagonForbidden a)).filter
      (fun X => ExteriorFills 2 (groupedRidges a) X
        (pentagonResidual (groupedPentagonVertex a))), bernoulliSubsetWeight p X) =
      groupedEventWeight (bernoulliSubsetWeight p) (groupedExteriorGood a) := by
  unfold groupedEventWeight groupedExteriorGood groupedPentagonIsolated prescribedPatternSamples
  apply Finset.sum_congr
  · ext X
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  · intro X _
    rfl

/-- Each placed pentagon is isolated with filled residual with probability at least half the
probability that it is isolated. -/
lemma grouped_good_weight {m : ℕ} (hm : 0 < m) (a : GroupedPentagonIndex m) :
    (1/2 : ℝ) * prescribedPatternProb (groupedPentagonP m)
      (groupedPentagonPresent a) (groupedPentagonForbidden a) ≤
    groupedEventWeight (bernoulliSubsetWeight (groupedPentagonP m)) (groupedExteriorGood a) := by
  classical
  let v := groupedPentagonVertex a
  let P := groupedPentagonPresent a
  let F := groupedPentagonForbidden a
  let S := groupedRidges a
  let p := groupedPentagonP m
  let ξ := pentagonResidual v
  have hv : Function.Injective v := groupedPentagonVertex_injective a
  have hPF : Disjoint P F := by
    exact pentagonDFaces_disjoint ∅ v 2 hv (by simp) (by simp)
  have hread : ∀ θ ∈ P ∪ F, ∃ r ∈ S, r ⊆ θ.val := groupedRidges_read a
  have hcard : S.card = 5 := groupedRidges_card a
  have hd : 2 + S.card < Fintype.card (Fin (200*m)) := by
    rw [hcard,Fintype.card_fin]
    omega
  obtain ⟨u,hu⟩ := groupedRidges_apex hm a
  have hS : ∀ r ∈ S,r.card = 2 := groupedRidges_faces a
  have hξ : ∀ r ∈ ξ.support,r.card=2 ∧ r∉S := by
    intro r hr
    obtain ⟨hcard,hn⟩ := (pentagonResidual_support v hv).2 r hr
    refine ⟨hcard,?_⟩
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    exact hn j hj.symm
  have hz : bd (ZMod 2) ξ = 0 := pentagonResidual_cycle v
  have hp : 0 < p := by
    unfold p groupedPentagonP
    positivity
  have hp' : p ≤ 1 := grouped_p_le_one hm
  have hfill := exterior_fillProb (K:=ZMod 2) 2 S P F hPF hread hd ξ u hS hu hξ hz hp hp'
  have hPr : 0 ≤ prescribedPatternProb p P F :=
    Finset.sum_nonneg (fun X _ => bernoulliSubsetWeight_nonneg hp.le hp' X)
  have hfac : (1/2:ℝ) ≤ 1 - (ξ.support.card:ℝ) * ((3:ℝ) /
      (p * (Fintype.card (Fin (200*m))-2-S.card : ℕ))) := by
    rw [hcard,Fintype.card_fin]
    exact grouped_fill_factor m ξ.support.card hm (pentagonResidual_support v hv).1
  calc
    _ = prescribedPatternProb p P F * (1/2:ℝ) := by
      exact mul_comm _ _
    _ ≤ prescribedPatternProb p P F *
        (1 - (ξ.support.card:ℝ) * ((3:ℝ) /
          (p * (Fintype.card (Fin (200*m))-2-S.card : ℕ)))) :=
      mul_le_mul_of_nonneg_left hfac hPr
    _ ≤ _ := by
      have h := hfill.trans_eq (groupedExteriorGood_weight_eq a p)
      simpa only [Nat.cast_ofNat, show (2:ℝ)+1=3 by norm_num] using h

/-- An isolated placed pentagon with filled residual gives torsion of order two. -/
lemma grouped_exteriorGood_torsion {m : ℕ} (a : GroupedPentagonIndex m)
    (X : LPSample (200*m)) (h : groupedExteriorGood a X) :
    hasIntegralTwoTorsion X := by
  classical
  let v := groupedPentagonVertex a
  have hv : Function.Injective v := groupedPentagonVertex_injective a
  let D := selectedFacets X
  have hD : ∀ θ ∈ D, θ.card = 3 := by
    intro θ hθ
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hθ
    exact t.property
  have hPresent (i : Fin 5) : pentagonFacet ∅ v i ∈ D := by
    exact Finset.mem_image.mpr ⟨groupedFacet a i,
      h.1.1 ((mem_groupedPentagonPresent a _).mpr ⟨i,rfl⟩),rfl⟩
  have hIso (θ : Finset (Fin (200*m))) (hθ : θ ∈ D) :
      (∃ i, θ = pentagonFacet ∅ v i) ∨ (∀ j, ¬ pentagonRidge ∅ v j ⊆ θ) := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hθ
    by_cases he : ∃ i, t.val = pentagonFacet ∅ v i
    · exact Or.inl he
    · right
      intro j hj
      have hf : t ∈ groupedPentagonForbidden a := by
        unfold groupedPentagonForbidden pentagonForbiddenDFaces
        rw [mem_liftDFaces]
        exact mem_pentagonForbidden.mpr ⟨by simp [t.property],⟨j,hj⟩,
          fun i hi => he ⟨i,hi⟩⟩
      exact Finset.disjoint_left.mp h.1.2 ht hf
  obtain ⟨b,hb,hbs⟩ := h.2
  have hExt : ∀ θ ∈ b.support, θ ∈ D ∧ ∀ j, ¬ pentagonRidge ∅ v j ⊆ θ := by
    intro θ hθ
    obtain ⟨⟨t,ht,he⟩,havoid⟩ := hbs θ hθ
    exact ⟨Finset.mem_image.mpr ⟨t,ht,he⟩,
      fun j => havoid _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)⟩
  exact torsion_of_pentagon_modTwo_fill D hD v hv hPresent hIso b hb hExt

/-- The probability that `H̃_1` of `Y_2(n, p)` with integral coefficients has an element of order
two. -/
def integralTwoTorsionProb (n : ℕ) (p : ℝ) : ℝ :=
  groupedEventWeight (bernoulliSubsetWeight p) (hasIntegralTwoTorsion (n:=n))

/-- For `n = 200 m` with `m ≥ 1` and `p = 100 / n`, the probability that the simplicial homology
`H̃_1` of `Y_2(n, p)` with integral coefficients has an element of order two is at least
`(2^{-1006})²`. -/
theorem grouped_integral_torsion_probability {m : ℕ} (hm : 0<m) :
    ((1/2:ℝ) * (1/2:ℝ)^1005)^2 ≤
      integralTwoTorsionProb (200*m) (100 / ((200*m : ℕ):ℝ)) := by
  rw [← grouped_p_eq_c_over_n]
  have h := grouped_positive_prob hm (1/2:ℝ) (by norm_num) groupedExteriorGood
    (fun a X h => h.1) (grouped_good_weight hm)
  exact h.trans (groupedEventWeight_mono _ (bernoulliSubsetWeight_nonneg
    (grouped_p_nonneg _) (grouped_p_le_one hm))
    (fun X => ∃ a, groupedExteriorGood a X) hasIntegralTwoTorsion
    (fun X hx => by obtain ⟨a,ha⟩ := hx; exact grouped_exteriorGood_torsion a X ha))

/-- For `p = 100 / n` the probability of an element of order two in the simplicial homology `H̃_1`
with integral coefficients does not tend to zero. -/
theorem luczak_peled_integral_torsion_not_tendsto_zero :
    ¬ Filter.Tendsto (fun n : ℕ => integralTwoTorsionProb n (100/(n:ℝ)))
      Filter.atTop (nhds 0) := by
  apply grouped_not_tendsto_zero _ (((1/2:ℝ)*(1/2:ℝ)^1005)^2) (by positivity)
  exact fun m hm => grouped_integral_torsion_probability hm

/-- The complex of a sample, with all vertices and edges and the triangles of the sample. -/
def lmTwoComplex {n : ℕ} (X : LPSample n) : AbstractSimplicialComplex (Fin n) where
  faces := {s | s.Nonempty ∧ s ∈ lmFaceFamily 2 (selectedFacets X)}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1, fun t ht hne => ⟨hne,lmFaceFamily_lower 2 (selectedFacets X) s hs.2 t ht⟩⟩
  singleton_mem := by
    intro v
    exact ⟨Finset.singleton_nonempty _,Or.inl (by simp)⟩

/-- The faces of `lmTwoComplex X`, with the empty set, are `lmFaceFamily 2 (selectedFacets X)`. -/
lemma cxFaces_lmTwoComplex {n : ℕ} (X : LPSample n) :
    cxFaces (lmTwoComplex X) = lmFaceFamily 2 (selectedFacets X) := by
  ext s
  change s = ∅ ∨ (s.Nonempty ∧ s ∈ lmFaceFamily 2 (selectedFacets X)) ↔
    s ∈ lmFaceFamily 2 (selectedFacets X)
  constructor
  · rintro (rfl|h)
    · exact Or.inl (by simp)
    · exact h.2
  · intro h
    by_cases he : s = ∅
    · exact Or.inl he
    · exact Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr he,h⟩

/-- The simplicial homology `H̃_1` of `A` with integral coefficients has an element of order
two. -/
def redHasTwoTorsion {n : ℕ} (A : Set (Finset (Fin n))) : Prop :=
  ∃ u : RedHom ℤ A 1, u ≠ 0 ∧ (2:ℤ) • u = 0

/-- Torsion of order two in the simplicial homology `H̃_1` with integral coefficients is torsion of
order two in the integral singular homology `H_1` of the geometric realization. -/
theorem hasIntegralTwoTorsion_iff_singular {n : ℕ} (X : LPSample n) :
    hasIntegralTwoTorsion X ↔
    ∃ u : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (lmTwoComplex X).Realization),
        u ≠ 0 ∧ (2:ℤ) • u = 0 := by
  change redHasTwoTorsion (lmFaceFamily 2 (selectedFacets X)) ↔ _
  rw [← cxFaces_lmTwoComplex]
  unfold redHasTwoTorsion
  let e := redHomSingularLinearEquiv (lmTwoComplex X) ℤ 0
  constructor
  · rintro ⟨u,hu,ht⟩
    refine ⟨e u,?_,?_⟩
    · intro he
      exact hu (e.injective (he.trans e.map_zero.symm))
    · exact (map_zsmul e (2:ℤ) u).symm.trans
        ((congrArg e ht).trans e.map_zero)
  · rintro ⟨u,hu,ht⟩
    refine ⟨e.symm u,?_,?_⟩
    · intro he
      exact hu (e.symm.injective (he.trans e.symm.map_zero.symm))
    · exact (map_zsmul e.symm (2:ℤ) u).symm.trans
        ((congrArg e.symm ht).trans e.symm.map_zero)

/-- The probability that the integral singular homology `H_1` of the geometric realization of
`Y_2(n, p)` has an element of order two. -/
def singularIntegralTwoTorsionProb (n : ℕ) (p : ℝ) : ℝ :=
  groupedEventWeight (bernoulliSubsetWeight p) (fun X : LPSample n =>
    ∃ u : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (lmTwoComplex X).Realization),
        u ≠ 0 ∧ (2:ℤ) • u = 0)

/-- The probabilities of torsion of order two in simplicial and in singular homology agree. -/
theorem singularIntegralTwoTorsionProb_eq (n : ℕ) (p : ℝ) :
    singularIntegralTwoTorsionProb n p = integralTwoTorsionProb n p := by
  unfold singularIntegralTwoTorsionProb integralTwoTorsionProb
  congr 1
  funext X
  exact propext (hasIntegralTwoTorsion_iff_singular X).symm

/-- For `p = 100 / n` the probability of an element of order two in the integral singular
homology `H_1` does not tend to zero. -/
theorem luczak_peled_singular_integral_torsion_not_tendsto_zero :
    ¬ Filter.Tendsto (fun n : ℕ => singularIntegralTwoTorsionProb n (100/(n:ℝ)))
      Filter.atTop (nhds 0) := by
  simp only [singularIntegralTwoTorsionProb_eq]
  exact luczak_peled_integral_torsion_not_tendsto_zero

/-- The density `min 1 (100 / n)`, in `[0, 1]` for every `n` and equal to `100 / n` for
`n ≥ 100`. -/
def lpCounterexampleP (n : ℕ) : ℝ := min 1 (100/(n:ℝ))

/-- The density is nonnegative. -/
theorem lpCounterexampleP_nonneg (n : ℕ) : 0 ≤ lpCounterexampleP n := by
  unfold lpCounterexampleP
  exact le_min (by norm_num) (by positivity)

/-- The density is at most one. -/
theorem lpCounterexampleP_le_one (n : ℕ) : lpCounterexampleP n ≤ 1 :=
  min_le_left _ _

/-- The density is `100 / n` for `n ≥ 100`. -/
theorem lpCounterexampleP_eventually (n : ℕ) (hn : 100 ≤ n) :
    lpCounterexampleP n = 100/(n:ℝ) := by
  have h : (100:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith only [h]
  exact min_eq_right ((div_le_iff₀ hp).mpr (by simpa using h))

/-- **Explicit lower bound.** For `n = 200 m` with `m ≥ 1` and `p = min 1 (100 / n) = 100 / n`,
the probability that the integral singular homology `H_1` of the random complex `Y_2(n, p)` has
an element of order two is at least `(2^{-1006})²`. -/
theorem grouped_singular_integral_torsion_probability {m : ℕ} (hm : 0<m) :
    ((1/2:ℝ)*(1/2:ℝ)^1005)^2 ≤
      singularIntegralTwoTorsionProb (200*m) (lpCounterexampleP (200*m)) := by
  rw [lpCounterexampleP_eventually _ (by omega),singularIntegralTwoTorsionProb_eq]
  exact grouped_integral_torsion_probability hm

/-- **Torsion of order two does not disappear.** For the densities `p(n) = min 1 (100 / n)` the
probability that the integral singular homology `H_1` of `Y_2(n, p(n))` has an element of order
two does not tend to zero. -/
theorem luczak_peled_counterexample :
    ¬ Filter.Tendsto (fun n : ℕ => singularIntegralTwoTorsionProb n (lpCounterexampleP n))
      Filter.atTop (nhds 0) := by
  apply grouped_not_tendsto_zero _ (((1/2:ℝ)*(1/2:ℝ)^1005)^2) (by positivity)
  exact fun m hm => grouped_singular_integral_torsion_probability hm

end TopComb.RandomGraph
