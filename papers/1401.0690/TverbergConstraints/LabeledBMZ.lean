module

public import TverbergConstraints.MixedRainbow
public import TopComb.Tverberg.AffineColored

@[expose] public section

/-!
# Labeled rainbow partitions

Theorem 2 of Matoušek, Tancer and Wagner, *A geometric proof of the colored
Tverberg theorem* (arXiv:1008.5275), follows from the optimal colored Tverberg
theorem on the simplex. Assigning every unused label to a part without its
color gives a partition of the whole set of labels.
-/

noncomputable section

open Finset TopComb

namespace TverbergConstraints

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {α κ : Type*} {r d : ℕ}

/-- When each color occurs at most `r` times, disjoint rainbow sets extend to
a rainbow partition of all the labels. Each color occurring exactly `r` times
contributes one label to every part. -/
theorem rainbow_partition_extension [DecidableEq κ] (hr : 0 < r)
    (S : Finset α) (col : α → κ) (hcard : ∀ c, (S.filter fun x => col x = c).card ≤ r)
    (σ : Fin r → Finset α) (hS : ∀ i, σ i ⊆ S)
    (hd : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) (hrain : ∀ i, Set.InjOn col (σ i : Set α)) :
    ∃ A : Fin r → Finset α, (∀ i, σ i ⊆ A i) ∧ (⋃ i, (A i : Set α)) = S ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i, Set.InjOn col (A i : Set α)) ∧
      ∀ i c, (S.filter fun x => col x = c).card = r →
        ((A i).filter fun x => col x = c).card = 1 := by
  classical
  let F (c : κ) := S.filter fun x => col x = c
  have hex (c : κ) : ∃ f : ↥(F c) → Fin r, Function.Injective f ∧
      ∀ x : F c, ∀ i, x.val ∈ σ i → f x = i := by
    let U : Finset ↥(F c) := univ.filter fun x => ∃ i, x.val ∈ σ i
    have hu : ∀ x ∈ U, ∃ i, x.val ∈ σ i := fun _ h => (mem_filter.mp h).2
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    choose! g hg using hu
    have hinj : Set.InjOn g U := by
      intro x hx y hy he
      have hy' : y.val ∈ σ (g x) := he.symm ▸ hg y hy
      exact Subtype.ext (hrain (g x) (hg x hx) hy'
        ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm))
    obtain ⟨f, hf, -, hfg⟩ := exists_injective_extend_of_card_le U g hinj univ
      (fun _ _ => mem_univ _) (by simpa only [Fintype.card_coe, card_univ,
        Fintype.card_fin] using hcard c)
    refine ⟨f, hf, fun x i hx => ?_⟩
    have hu' : x ∈ U := mem_filter.mpr ⟨mem_univ _, i, hx⟩
    rw [hfg x hu']
    by_contra h
    exact disjoint_left.mp (hd _ i h) (hg _ hu') hx
  choose f hf hσ using hex
  let A (i : Fin r) := S.filter fun x => ∃ c, ∃ v : F c, v.val = x ∧ f c v = i
  have hmem (i : Fin r) (c : κ) (x : F c) : x.val ∈ A i ↔ f c x = i := by
    refine ⟨fun h => ?_, fun h => mem_filter.mpr
      ⟨(mem_filter.mp x.property).1, c, x, rfl, h⟩⟩
    obtain ⟨c', v, hv, he⟩ := (mem_filter.mp h).2
    have hc : c' = c := (mem_filter.mp v.property).2.symm.trans
      ((congrArg col hv).trans (mem_filter.mp x.property).2)
    subst c'
    rwa [← (Subtype.ext hv : v = x)]
  have hrA (i : Fin r) : Set.InjOn col (A i : Set α) := by
    intro x hx y hy he
    let v : F (col x) := ⟨x, mem_filter.mpr ⟨(mem_filter.mp hx).1, rfl⟩⟩
    let w : F (col x) := ⟨y, mem_filter.mpr ⟨(mem_filter.mp hy).1, he.symm⟩⟩
    exact congrArg Subtype.val (hf _ ((hmem i _ v).mp hx |>.trans ((hmem i _ w).mp hy).symm))
  refine ⟨A, ?_, ?_, ?_, hrA, ?_⟩
  · intro i x hx
    let v : F (col x) := ⟨x, mem_filter.mpr ⟨hS i hx, rfl⟩⟩
    exact (hmem i _ v).mpr (hσ _ v i hx)
  · ext x
    rw [Set.mem_iUnion]
    refine ⟨fun ⟨_, h⟩ => (mem_filter.mp h).1, fun hx => ?_⟩
    let v : F (col x) := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
    exact ⟨f _ v, (hmem _ _ v).mpr rfl⟩
  · intro i j hij
    refine disjoint_left.mpr fun {x} hx hy => ?_
    let v : F (col x) := ⟨x, mem_filter.mpr ⟨(mem_filter.mp hx).1, rfl⟩⟩
    exact hij (((hmem i _ v).mp hx).symm.trans ((hmem j _ v).mp hy))
  · intro i c hc
    have hb : Function.Bijective (f c) := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hf c, by rw [Fintype.card_coe, Fintype.card_fin]; exact hc⟩
    obtain ⟨v, hv⟩ := hb.2 i
    refine le_antisymm (card_le_one.mpr ?_) (one_le_card.mpr
      ⟨v.val, mem_filter.mpr ⟨(hmem i c v).mpr hv, (mem_filter.mp v.property).2⟩⟩)
    intro x hx y hy
    obtain ⟨hx', hxc⟩ := mem_filter.mp hx
    obtain ⟨hy', hyc⟩ := mem_filter.mp hy
    exact hrA i hx' hy' (hxc.trans hyc.symm)

/-- Affine optimal colored Tverberg theorem for a finite set of labels.
The parts cover the labels even when several have the same position. -/
theorem labeled_optimal_colored_tverberg [DecidableEq κ] (hr : Nat.Prime r)
    (S : Finset α) (p : α → E d) (col : α → κ)
    (hsize : (r - 1) * (d + 1) + 1 ≤ S.card)
    (hcard : ∀ c, (S.filter fun x => col x = c).card ≤ r - 1) :
    ∃ A : Fin r → Finset α, (⋃ i, (A i : Set α)) = S ∧ (∀ i, (A i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i, Set.InjOn col (A i : Set α)) ∧
      (⋂ i, convexHull ℝ (p '' (A i : Set α))).Nonempty := by
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S.card ≠ 0)
  obtain ⟨e, he⟩ := simplex_labeling hN
  have hclass (c : κ) : (univ.filter fun v => (col ∘ e) v = c).card ≤ r - 1 := by
    have hc := hcard c
    rw [← he, filter_map, card_map] at hc
    exact hc
  have htv (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
      ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
        ∀ i, Set.InjOn (col ∘ e) (σ i : Set (Fin (N + 1))) := by
    obtain ⟨σ, hσ, hd, hm⟩ := optimal_colored_tverberg_simplex hr
      (by omega : (r - 1) * (d + 1) ≤ N) (col ∘ e) hclass f hf
    exact ⟨σ, ⟨fun i => (hσ i).1, hd, hm⟩, fun i => (hσ i).2⟩
  obtain ⟨σ, hs, hne, hd, hi, y, hy⟩ := affine_rainbow_hulls S p col e he htv
  obtain ⟨A, hsub, hA, hdisj, hrain, -⟩ := rainbow_partition_extension hr.pos S col
    (fun c => (hcard c).trans (Nat.sub_le _ _)) σ hs hd hi
  refine ⟨A, hA, fun i => (hne i).mono (hsub i), hdisj, hrain, y,
    Set.mem_iInter.mpr fun i => ?_⟩
  exact convexHull_mono (Set.image_mono (show (σ i : Set α) ⊆ A i from hsub i))
    (Set.mem_iInter.mp hy i)

/-- Matoušek–Tancer–Wagner, Theorem 2. There are `d + 1` color classes
of size `r - 1` and one singleton. -/
theorem labeled_bmz (hr : Nat.Prime r) (S : Finset α) (p : α → E d)
    (col : α → Fin (d + 2))
    (hclass : ∀ c : Fin (d + 1), (S.filter fun x => col x = c.castSucc).card = r - 1)
    (hlast : (S.filter fun x => col x = Fin.last (d + 1)).card = 1) :
    ∃ A : Fin r → Finset α, (⋃ i, (A i : Set α)) = S ∧ (∀ i, (A i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i, Set.InjOn col (A i : Set α)) ∧
      (⋂ i, convexHull ℝ (p '' (A i : Set α))).Nonempty := by
  refine labeled_optimal_colored_tverberg hr S p col ?_ ?_
  · rw [card_eq_sum_card_fiberwise (s := S) (f := col) (t := univ)
      (fun _ _ => mem_univ _), Fin.sum_univ_castSucc]
    simp [hclass, hlast, mul_comm]
  · intro c
    refine Fin.lastCases ?_ (fun j => (hclass j).le) c
    rw [hlast]
    have := hr.two_le
    omega

/-- The point-set form of Theorem 2. The given disjoint color classes partition
the points and each resulting part contains at most one point of each color. -/
theorem bmz_point_sets (hr : Nat.Prime r) (C : Fin (d + 2) → Finset (E d))
    (hC : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hclass : ∀ c : Fin (d + 1), (C c.castSucc).card = r - 1)
    (hlast : (C (Fin.last (d + 1))).card = 1) :
    ∃ A : Fin r → Finset (E d), (⋃ i, (A i : Set (E d))) = ⋃ c, (C c : Set (E d)) ∧
      (∀ i, (A i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i c, (A i ∩ C c).card ≤ 1) ∧ (⋂ i, convexHull ℝ (A i : Set (E d))).Nonempty := by
  classical
  let S := univ.biUnion C
  have hS : (S : Set (E d)) = ⋃ c, (C c : Set (E d)) := by ext; simp [S]
  have hex : ∀ x ∈ S, ∃ c, x ∈ C c := fun x hx =>
    Set.mem_iUnion.mp (show x ∈ ⋃ c, (C c : Set (E d)) from hS ▸ (show x ∈ (S : Set (E d)) from hx))
  choose! col hc using hex
  have hcol {x : E d} {c} (hx : x ∈ C c) : col x = c := by
    by_contra hn
    exact disjoint_left.mp (hC _ _ hn) (hc x (mem_biUnion.mpr ⟨c, mem_univ _, hx⟩)) hx
  have hfilter (c) : (S.filter fun x => col x = c) = C c := by
    ext x
    rw [mem_filter]
    exact ⟨fun ⟨h, e⟩ => e ▸ hc x h, fun h =>
      ⟨mem_biUnion.mpr ⟨c, mem_univ _, h⟩, hcol h⟩⟩
  obtain ⟨A, hu, hne, hd, hi, hm⟩ := labeled_bmz hr S id col
    (fun c => by rw [hfilter, hclass]) (by rw [hfilter, hlast])
  refine ⟨A, hu.trans hS, hne, hd, ?_, by simpa only [Set.image_id] using hm⟩
  intro i c
  refine card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨hx', hxc⟩ := mem_inter.mp hx
  obtain ⟨hy', hyc⟩ := mem_inter.mp hy
  exact hi i hx' hy' ((hcol hxc).trans (hcol hyc).symm)

end TverbergConstraints
