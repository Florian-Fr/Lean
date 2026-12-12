module

public import TransversalEquipartitions.Lifting
public import TopComb.Convex.Gale
public import TopComb.Kneser.Sarkaria
public import Mathlib.Data.Finset.Union

/-!
# Finite families with a common hyperplane transversal

Proposition 2.2 of arXiv:2210.15423, for indexed configurations and for finite families of
finite point sets. It follows from Sarkaria's theorem applied to the Gale dual of a centered
spanning completion. The two disjoint barycentric supports give opposite weak signs on every
member of the family.
-/

@[expose] public section

noncomputable section

open Finset Set TopComb
open scoped RealInnerProductSpace

namespace TransversalEquipartitions

variable {d m : ℕ}

/-- Proposition 2.2 of arXiv:2210.15423, with indexed points (repetitions allowed).
Every family with a proper `d`-coloring of its Kneser graph has a common hyperplane
transversal to the convex hulls of its members. -/
theorem proposition_2_2 (hd : 1 ≤ d) (Y : Fin m → Pt d)
    (F : Set (Finset (Fin m))) (hχ : FamilyColorable 2 d F) :
    ∃ (u : Pt d) (c : ℝ), u ≠ 0 ∧
      ∀ A ∈ F, ∃ z ∈ convexHull ℝ (Y '' (A : Set (Fin m))), ⟪u, z⟫ = c := by
  classical
  -- The empty set is disjoint from itself, so a proper coloring excludes it.
  have hne : ∅ ∉ F := by
    intro h0
    obtain ⟨col, -, hp⟩ := hχ
    obtain ⟨i, j, hij⟩ := hp ![∅, ∅] (fun i => by fin_cases i <;> exact h0)
      (fun i j _ => by fin_cases i <;> fin_cases j <;> simp)
    fin_cases i <;> fin_cases j <;> simp at hij
  rcases F.eq_empty_or_nonempty with rfl | hF
  · let i : Fin d := ⟨0, by omega⟩
    refine ⟨EuclideanSpace.single i 1, 0, ?_, by simp⟩
    intro h
    have hi := congrArg (fun z : Pt d => z i) h
    simp at hi
  obtain ⟨C, hC, hcover⟩ := (colorable_iff_intersecting_cover hne).mp
    ((familyColorable_two_iff hne).mp hχ)
  let e := originalIndex m d
  let F' : Set (Finset (Fin (m + d + 2))) := Finset.map e '' F
  let C' : Fin d → Set (Finset (Fin (m + d + 2))) := fun i => Finset.map e '' C i
  have hC' (i : Fin d) : (C' i).Intersecting := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hdis
    exact hC i hA hB ((Finset.disjoint_map e).mp hdis)
  have hcover' : F' = ⋃ i, C' i := by
    simp only [F', C', hcover, Set.image_iUnion]
  let b := completedLift Y
  have hb0 : ∑ j, b j = 0 := sum_completedLift Y
  have hbspan : Submodule.span ℝ (Set.range b) = ⊤ := span_completedLift Y
  have hex := Gale.exists_isGaleDual b hb0
    (Gale.linearIndependent_coordinateRows_of_span b hbspan) (by omega)
  have hdim : m + d + 2 - (d + 1) - 1 = m := by omega
  change ∃ a : Fin (m + d + 2) → Pt (m + d + 2 - (d + 1) - 1),
    Gale.IsGaleDual a b at hex
  rw [hdim] at hex
  obtain ⟨a, ha⟩ := hex
  let f : (Fin (m + d + 2) → ℝ) → Pt m := fun z => ∑ j, z j • a j
  have hf : Continuous f := by unfold f; fun_prop
  let eu := EuclideanSpace.equiv (Fin m) ℝ
  obtain ⟨σ', hσ', hd', z, hz⟩ := sarkaria (r := 2) (N := m + d + 1)
    Nat.prime_two.isPrimePow (by simp) F' C'
    (fun i => noDisjointFamily_two_iff.mpr (hC' i)) hcover'.subset (eu ∘ f)
    (eu.continuous.comp hf).continuousOn
  have hit (i : Fin 2) : eu.symm z ∈ f '' face (σ' i) := by
    obtain ⟨x, hx, heq⟩ := hz i
    exact ⟨x, hx, by simpa using congrArg eu.symm heq⟩
  obtain ⟨σ, hσ, τ, hτ, hdisj, p, hpσ, hpτ⟩ :
      ∃ σ ∈ (Cx.ofMissing F').faces, ∃ τ ∈ (Cx.ofMissing F').faces,
        Disjoint σ τ ∧ (f '' face σ ∩ f '' face τ).Nonempty :=
    ⟨σ' 0, hσ' 0, σ' 1, hσ' 1, hd' 0 1 (by decide), eu.symm z, hit 0, hit 1⟩
  obtain ⟨x, hx, hfx⟩ := hpσ
  obtain ⟨y, hy, hfy⟩ := hpτ
  have hrel : Gale.IsAffRel a (fun j => x j - y j) := by
    constructor
    · rw [Finset.sum_sub_distrib, hx.1.2, hy.1.2, sub_self]
    · simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (hfx.trans hfy.symm)
  obtain ⟨U, hU⟩ := (ha.affRel_iff_exists_inner _).mp hrel
  have hUne : U ≠ 0 := by
    intro hzero
    have hxy : x = y := by
      funext j
      have hj := hU j
      simp only [hzero, inner_zero_right] at hj
      exact sub_eq_zero.mp hj.symm
    obtain ⟨j, hj⟩ := supp_nonempty_of_mem_Simplex hx.1
    exact Finset.disjoint_left.mp hdisj (hx.2 hj) (hy.2 (hxy ▸ hj))
  have signs (A : Finset (Fin m)) (hA : A ∈ F) :
      (∃ j ∈ A, ⟪b (e j), U⟫ ≤ 0) ∧ (∃ j ∈ A, 0 ≤ ⟪b (e j), U⟫) := by
    have hA' : A.map e ∈ F' := ⟨A, hA, rfl⟩
    have hσnot : ¬ A.map e ⊆ σ := hσ.2 _ hA'
    have hτnot : ¬ A.map e ⊆ τ := hτ.2 _ hA'
    obtain ⟨j, hj, hjσ⟩ := Finset.not_subset.mp hσnot
    obtain ⟨j, hjA, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨k, hk, hkτ⟩ := Finset.not_subset.mp hτnot
    obtain ⟨k, hkA, rfl⟩ := Finset.mem_map.mp hk
    have hxj : x (e j) = 0 := notMem_supp.mp (fun h => hjσ (hx.2 h))
    have hyk : y (e k) = 0 := notMem_supp.mp (fun h => hkτ (hy.2 h))
    constructor
    · refine ⟨j, hjA, ?_⟩
      rw [hU, hxj]
      linarith [hy.1.1 (e j)]
    · refine ⟨k, hkA, ?_⟩
      rw [hU, hyk]
      linarith [hx.1.1 (e k)]
  have eval (j : Fin m) :
      ⟪b (e j), U⟫ = ⟪spatialPart U, Y j⟫ + U (Fin.last d) := by
    exact (congrArg (fun v => inner ℝ v U) (completedLift_original Y j)).trans
      (inner_liftPoint (Y j) U)
  have hu : spatialPart U ≠ 0 := by
    intro hu0
    obtain ⟨A, hA⟩ := hF
    obtain ⟨⟨j, _, hj⟩, ⟨k, _, hk⟩⟩ := signs A hA
    rw [eval, hu0, inner_zero_left, zero_add] at hj hk
    exact hUne (eq_zero_of_spatialPart_eq_zero hu0 (le_antisymm hj hk))
  refine ⟨spatialPart U, -U (Fin.last d), hu, ?_⟩
  intro A hA
  obtain ⟨⟨j, hjA, hj⟩, ⟨k, hkA, hk⟩⟩ := signs A hA
  rw [eval] at hj hk
  exact exists_inner_eq_of_bounds (spatialPart U) (-U (Fin.last d))
    (Set.mem_image_of_mem Y hjA) (Set.mem_image_of_mem Y hkA)
    (by linarith) (by linarith)

/-- Proposition 2.2 of arXiv:2210.15423, for finite families of finite point sets. -/
theorem proposition_2_2_finset (hd : 1 ≤ d) (F : Finset (Finset (Pt d)))
    (hχ : FamilyColorable 2 d (F : Set (Finset (Pt d)))) :
    ∃ (u : Pt d) (c : ℝ), u ≠ 0 ∧
      ∀ A ∈ F, ∃ z ∈ convexHull ℝ (A : Set (Pt d)), ⟪u, z⟫ = c := by
  classical
  let W : Finset (Pt d) := F.biUnion id
  let Y : Fin W.card → Pt d := fun j => (W.equivFin.symm j).val
  have hY : Function.Injective Y := by
    intro i j h
    exact W.equivFin.symm.injective (Subtype.ext h)
  let G : Set (Finset (Fin W.card)) := {B | B.image Y ∈ F}
  have hcolor : FamilyColorable 2 d G := by
    obtain ⟨color, bound, proper⟩ := hχ
    refine ⟨fun B => color (B.image Y), fun B hB => bound _ hB, ?_⟩
    intro σ hσ hdis
    apply proper (fun i => (σ i).image Y) hσ
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzi
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hzj
    have hba' : b = a := hY hba
    subst b
    exact Finset.disjoint_left.mp (hdis i j hij) ha hb
  obtain ⟨u, c, hu, hall⟩ := proposition_2_2 hd Y G hcolor
  refine ⟨u, c, hu, ?_⟩
  intro A hA
  let B : Finset (Fin W.card) := Finset.univ.filter (fun j => Y j ∈ A)
  have himage : B.image Y = A := by
    ext z
    constructor
    · intro hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hj).2
    · intro hz
      have hzW : z ∈ W := Finset.mem_biUnion.mpr ⟨A, hA, hz⟩
      let j : Fin W.card := W.equivFin ⟨z, hzW⟩
      have hj : Y j = z := congrArg Subtype.val (W.equivFin.symm_apply_apply ⟨z, hzW⟩)
      refine Finset.mem_image.mpr ⟨j, ?_, hj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ hz⟩
  have hBG : B ∈ G := by simpa only [G, Set.mem_ofPred_eq, himage]
  obtain ⟨z, hz, hc⟩ := hall B hBG
  refine ⟨z, ?_, hc⟩
  simpa only [← Finset.coe_image, himage] using hz

end TransversalEquipartitions
