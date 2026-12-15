module

public import TopComb.Convex.Gale
public import TopComb.Kneser.Sarkaria
public import TopComb.Kneser.Family
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Union
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Common hyperplane transversals and the ham sandwich theorem for point sets

Moved from the paper package of arXiv:2210.15423 (Proposition 2.2, Theorems 1.2 and 1.1 there)
for Theorem 3.1.2 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003).

* `exists_transversal_of_familyColorable` (Proposition 2.2 of arXiv:2210.15423): every family of
  finite point sets in `ℝ^d` whose Kneser graph is `d`-colorable has a common hyperplane
  transversal to the convex hulls of its members. It follows from Sarkaria's theorem applied to
  the Gale dual of a centered spanning completion of the lifted points (`completedLift`).
* `exists_common_transversal_polytopes` (Dol'nikov's theorem for polytopes, Theorem 1.2 of
  arXiv:2210.15423): `d` intersecting families of polytopes in `ℝ^d` have a common hyperplane
  transversal.
* `exists_bisecting_hyperplane` (the ham sandwich theorem for point sets, Theorem 1.1 of
  arXiv:2210.15423 and Theorem 3.1.2 of the book): `d` finite sets in `ℝ^d`, `d ≥ 1`, are bisected
  by one hyperplane: each open side contains at most half of the points of each set.
-/

@[expose] public section

noncomputable section

open Finset Set Submodule TopComb
open scoped RealInnerProductSpace

namespace TopComb.Transversal

/-- Euclidean space with coordinates indexed by `Fin d`. -/
abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Homogeneous coordinates -/


/-- Append the homogeneous coordinate `1`. -/
def liftPoint {d : ℕ} (x : Pt d) : Pt (d + 1) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp 1)

/-- The first `d` coordinates of a homogeneous normal. -/
def spatialPart {d : ℕ} (u : Pt (d + 1)) : Pt d :=
  WithLp.toLp 2 (fun i => u i.castSucc)

theorem inner_liftPoint {d : ℕ} (x : Pt d) (u : Pt (d + 1)) :
    ⟪liftPoint x, u⟫ = ⟪spatialPart u, x⟫ + u (Fin.last d) := by
  simp [PiLp.inner_apply, Fin.sum_univ_castSucc, liftPoint, spatialPart, mul_comm]

theorem eq_zero_of_spatialPart_eq_zero {d : ℕ} {u : Pt (d + 1)}
    (hu : spatialPart u = 0) (hlast : u (Fin.last d) = 0) : u = 0 := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact hlast
  · exact congrArg (fun z : Pt d => z i) hu

/-- The original point indices inside the completed configuration. -/
def originalIndex (m d : ℕ) : Fin m ↪ Fin (m + d + 2) where
  toFun j := (j.castAdd (d + 1)).castSucc
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin (m + d + 2) => j.val) h)

@[simp] theorem originalIndex_apply (m d : ℕ) (j : Fin m) :
    originalIndex m d j = (j.castAdd (d + 1)).castSucc := rfl

/-- A centered spanning completion of the homogeneous lift. -/
def completedLift {m d : ℕ} (Y : Fin m → Pt d) : Fin (m + d + 2) → Pt (d + 1) :=
  let first := Fin.append (fun j => liftPoint (Y j))
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ)
  Fin.snoc first (-∑ j, first j)

@[simp] theorem completedLift_original {m d : ℕ} (Y : Fin m → Pt d) (j : Fin m) :
    completedLift Y (originalIndex m d j) = liftPoint (Y j) := by
  rw [originalIndex_apply]
  dsimp only [completedLift]
  rw [Fin.snoc_castSucc, Fin.append_left]

theorem sum_completedLift {m d : ℕ} (Y : Fin m → Pt d) :
    ∑ j, completedLift Y j = 0 := by
  unfold completedLift
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact add_neg_cancel _

theorem span_completedLift {m d : ℕ} (Y : Fin m → Pt d) :
    span ℝ (range (completedLift Y)) = ⊤ := by
  apply top_unique
  rw [← (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.span_eq]
  apply span_mono
  rintro _ ⟨i, rfl⟩
  refine ⟨(i.natAdd m).castSucc, ?_⟩
  simp only [completedLift, Fin.snoc_castSucc, Fin.append_right,
    OrthonormalBasis.coe_toBasis]

/-- A scalar linear functional takes every intermediate value on a convex hull. -/
theorem exists_inner_eq_of_bounds {d : ℕ} {S : Set (Pt d)} (u : Pt d) (c : ℝ)
    {a b : Pt d} (ha : a ∈ S) (hb : b ∈ S) (hlo : ⟪u, a⟫ ≤ c)
    (hhi : c ≤ ⟪u, b⟫) : ∃ z ∈ convexHull ℝ S, ⟪u, z⟫ = c := by
  exact (convex_convexHull ℝ S).isPreconnected.intermediate_value
    (subset_convexHull ℝ S ha) (subset_convexHull ℝ S hb)
    (by fun_prop) ⟨hlo, hhi⟩


/-! ### Finite families with a common transversal -/

variable {d m : ℕ}


variable {d m : ℕ}

/-- Proposition 2.2 of arXiv:2210.15423, with indexed points (repetitions allowed).
Every family with a proper `d`-coloring of its Kneser graph has a common hyperplane
transversal to the convex hulls of its members. -/
theorem exists_transversal_of_familyColorable (hd : 1 ≤ d) (Y : Fin m → Pt d)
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
theorem exists_transversal_of_familyColorable_finset (hd : 1 ≤ d) (F : Finset (Finset (Pt d)))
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
  obtain ⟨u, c, hu, hall⟩ := exists_transversal_of_familyColorable hd Y G hcolor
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


/-! ### Polytopes and point sets -/



/-- Theorem 1.2 of arXiv:2210.15423 (Dolnikov): intersecting families of polytopes
admit a common affine hyperplane transversal. -/
theorem exists_common_transversal_polytopes (hd : 1 ≤ d) (P : Fin d → Finset (Finset (Pt d)))
    (hint : ∀ i, ∀ A ∈ P i, ∀ B ∈ P i,
      (convexHull ℝ (A : Set (Pt d)) ∩ convexHull ℝ (B : Set (Pt d))).Nonempty) :
    ∃ (u : Pt d) (c : ℝ), u ≠ 0 ∧
      ∀ i, ∀ A ∈ P i, ∃ z ∈ convexHull ℝ (A : Set (Pt d)), ⟪u, z⟫ = c := by
  classical
  let Q (i : Fin d) := {A // A ∈ P i}
  have hpoint (i : Fin d) (A B : Q i) :
      ∃ z, z ∈ convexHull ℝ (A.val : Set (Pt d)) ∧
        z ∈ convexHull ℝ (B.val : Set (Pt d)) := hint i A.val A.property B.val B.property
  choose z hz using hpoint
  let expand (i : Fin d) (A : Q i) : Finset (Pt d) :=
    A.val ∪ Finset.univ.image (z i A) ∪ Finset.univ.image (fun B => z i B A)
  have hexpand (i : Fin d) (A : Q i) :
      convexHull ℝ (expand i A : Set (Pt d)) ⊆ convexHull ℝ (A.val : Set (Pt d)) := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact subset_convexHull ℝ _ hx
      · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hx
        exact (hz i A B).1
    · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hz i B A).2
  let R : Finset (Finset (Pt d)) :=
    Finset.univ.biUnion (fun i => Finset.univ.image (expand i))
  have hχ : FamilyColorable 2 d (R : Set (Finset (Pt d))) := by
    apply (familyColorable_iff_cover (by decide)).mpr
    refine ⟨fun i => Set.range (expand i), ?_, ?_⟩
    · intro i
      apply noDisjointFamily_two_iff.mpr
      rintro A ⟨A, rfl⟩ B ⟨B, rfl⟩ hdis
      have hA : z i A B ∈ expand i A :=
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨B, Finset.mem_univ _, rfl⟩))
      have hB : z i A B ∈ expand i B :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨A, Finset.mem_univ _, rfl⟩)
      exact Finset.disjoint_left.mp hdis hA hB
    · intro A hA
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hA
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hi
      exact Set.mem_iUnion.mpr ⟨i, B, rfl⟩
  obtain ⟨u, c, hu, hall⟩ := exists_transversal_of_familyColorable_finset hd R hχ
  refine ⟨u, c, hu, ?_⟩
  intro i A hA
  let B : Q i := ⟨A, hA⟩
  have hB : expand i B ∈ R := Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨B, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨x, hx, hc⟩ := hall (expand i B) hB
  exact ⟨x, hexpand i B hx, hc⟩

/-- Theorem 1.1 of arXiv:2210.15423: a single hyperplane bisects `d` finite point sets
in `ℝ^d`, with points on the hyperplane excluded from both counts. -/
theorem exists_bisecting_hyperplane (hd : 1 ≤ d) (X : Fin d → Finset (Pt d)) :
    ∃ (u : Pt d) (c : ℝ), u ≠ 0 ∧ ∀ i,
      2 * ((X i).filter fun x => c < ⟪u, x⟫).card ≤ (X i).card ∧
        2 * ((X i).filter fun x => ⟪u, x⟫ < c).card ≤ (X i).card := by
  classical
  let P (i : Fin d) : Finset (Finset (Pt d)) :=
    (X i).powerset.filter (fun A => (X i).card < 2 * A.card)
  have hmem {i : Fin d} {A : Finset (Pt d)} :
      A ∈ P i ↔ A ⊆ X i ∧ (X i).card < 2 * A.card := by
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
  have hint : ∀ i, ∀ A ∈ P i, ∀ B ∈ P i,
      (convexHull ℝ (A : Set (Pt d)) ∩ convexHull ℝ (B : Set (Pt d))).Nonempty := by
    intro i A hA B hB
    obtain ⟨hAX, hAc⟩ := hmem.mp hA
    obtain ⟨hBX, hBc⟩ := hmem.mp hB
    have hdis : ¬ Disjoint A B := by
      intro h
      have hc : A.card + B.card ≤ (X i).card := by
        rw [← Finset.card_union_of_disjoint h]
        exact Finset.card_le_card (Finset.union_subset hAX hBX)
      omega
    obtain ⟨x, hxA, hxB⟩ := Finset.not_disjoint_iff.mp hdis
    exact ⟨x, subset_convexHull ℝ _ hxA, subset_convexHull ℝ _ hxB⟩
  obtain ⟨u, c, hu, hall⟩ := exists_common_transversal_polytopes hd P hint
  refine ⟨u, c, hu, ?_⟩
  intro i
  constructor
  · by_contra hn
    have hA : (X i).filter (fun x => c < ⟪u, x⟫) ∈ P i :=
      hmem.mpr ⟨Finset.filter_subset _ _, Nat.lt_of_not_ge hn⟩
    obtain ⟨z, hz, hc⟩ := hall i _ hA
    have hhalf : convexHull ℝ (((X i).filter (fun x => c < ⟪u, x⟫)) : Set (Pt d)) ⊆
        {z | c < ⟪u, z⟫} := by
      apply convexHull_min
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · exact convex_halfSpace_gt (innerₗ (Pt d) u).isLinear c
    have hlt := hhalf hz
    exact (ne_of_gt hlt) hc
  · by_contra hn
    have hA : (X i).filter (fun x => ⟪u, x⟫ < c) ∈ P i :=
      hmem.mpr ⟨Finset.filter_subset _ _, Nat.lt_of_not_ge hn⟩
    obtain ⟨z, hz, hc⟩ := hall i _ hA
    have hhalf : convexHull ℝ (((X i).filter (fun x => ⟪u, x⟫ < c)) : Set (Pt d)) ⊆
        {z | ⟪u, z⟫ < c} := by
      apply convexHull_min
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · exact convex_halfSpace_lt (innerₗ (Pt d) u).isLinear c
    have hlt := hhalf hz
    exact (ne_of_lt hlt) hc

end TopComb.Transversal
