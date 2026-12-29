module

public import TopComb.TolerantTverberg.Sharp.Coincidence

/-!
# Configurations that a clean word does not have

A word `g` is clean on `W` if it avoids no small good labeling in `W`. The restrictions on clean
words in Section 5.1 of the paper have a common last step, `not_isClean_of_faces`: if `g` is equal
to `a` on `r - 1` pairwise disjoint sets and different from `a` on another set, and the images of
the faces spanned by these sets have a common point, then `g` is not clean.
`not_isClean_of_disjoint_faces` is the form with `q ≥ r` sets on the constant side.

`exists_coincidence_not_isClean` combines this step with Simon's coincidence for a family of
sites `σ (c, k)`, where `c` runs through a finite set of corners (or packets) and `k` through
`Jq d (2 ^ s)` copies, and a continuous family `β` of weights on the corners.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 5.1.
-/

@[expose] public section

open Finset TopComb.Discrepancy

namespace TopComb.TolerantTverberg

variable {V : Type} [Fintype V] {r d : ℕ}

theorem IsClean.mono {f : (V → ℝ) → Fin d → ℝ} {K : ℕ} {g : V → Fin r} {W W' : Finset V}
    (h : IsClean f K g W) (hW : W' ⊆ W) : IsClean f K g W' :=
  fun w hw => h w ⟨hw.1, hw.2.1, hw.2.2.1.trans hW, hw.2.2.2⟩

theorem mem_assigned {S A : Type} [Fintype S] {w : S → Option A} {s : S} :
    s ∈ assigned w ↔ ∃ a, w s = some a := by
  simp [assigned, Option.isSome_iff_exists]

variable [DecidableEq V]

/-- **The common step of the configurations in Section 5.1 of arXiv:2612.30206.** The word `g` is
equal to `a` on the pairwise disjoint sets `P b`, `b ≠ a`, and different from `a` on `P a`. If the
images of the faces spanned by all these sets have a common point, then `g` is not clean. -/
theorem not_isClean_of_faces {f : (V → ℝ) → Fin d → ℝ} {K : ℕ} {g : V → Fin r} {W : Finset V}
    (a : Fin r) (P : Fin r → Finset V) (hP : ∀ b, b ≠ a → ∀ v ∈ P b, g v = a)
    (hN : ∀ v ∈ P a, g v ≠ a) (hd : ∀ b c, b ≠ a → c ≠ a → b ≠ c → Disjoint (P b) (P c))
    (hW : univ.biUnion P ⊆ W) (hK : #(univ.biUnion P) ≤ K) (y : Fin d → ℝ)
    (hy : ∀ b, y ∈ f '' face (P b : Set V)) : ¬ IsClean f K g W := by
  classical
  have huniq : ∀ {v b c}, v ∈ P b → v ∈ P c → b = c := by
    intro v b c hb hc
    by_contra hbc
    rcases eq_or_ne b a with rfl | hba
    · exact hN v hb (hP c (Ne.symm hbc) v hc)
    rcases eq_or_ne c a with rfl | hca
    · exact hN v hc (hP b hba v hb)
    exact disjoint_left.1 (hd b c hba hca hbc) hb hc
  let w : V → Option (Fin r) := fun v => if h : ∃ b, v ∈ P b then some h.choose else none
  have hw : ∀ v b, w v = some b ↔ v ∈ P b := by
    intro v b
    by_cases h : ∃ b, v ∈ P b
    · simp only [w, h, ↓reduceDIte, Option.some.injEq]
      exact ⟨fun hb => hb ▸ h.choose_spec, fun hb => huniq h.choose_spec hb⟩
    · simp only [w, h, ↓reduceDIte, reduceCtorEq, false_iff]
      exact fun hb => h ⟨b, hb⟩
  have hsub : assigned w ⊆ univ.biUnion P := fun v hv => by
    obtain ⟨b, hb⟩ := mem_assigned.1 hv
    exact mem_biUnion.2 ⟨b, mem_univ _, (hw v b).1 hb⟩
  refine fun hc => hc w ⟨fun hbad => ?_, fun v hv => ?_, hsub.trans hW,
    (card_le_card hsub).trans hK⟩
  · have h0 : y ∈ ⋂ i, f '' face {v | w v = some i} := Set.mem_iInter.2 fun b => by
      have h1 : {v | w v = some b} = (P b : Set V) := by ext v; simp [hw]
      rw [h1]
      exact hy b
    rw [show ⋂ i, f '' face {v | w v = some i} = ∅ from hbad] at h0
    exact h0
  · have h1 := (hw v _).1 hv
    by_cases h2 : g v = a
    · exact hN v (h2 ▸ h1) h2
    · exact h2 (hP _ h2 v h1)

/-- The common step of the configurations in Section 5.1 of arXiv:2612.30206, with `q ≥ r` pairwise
disjoint supports `P j` on which `g` is equal to `a`, and one support `N` on which `g` is different
from `a`. -/
theorem not_isClean_of_disjoint_faces {q : ℕ} (hq : r ≤ q) {f : (V → ℝ) → Fin d → ℝ} {K : ℕ}
    {g : V → Fin r} {W : Finset V} (a : Fin r) (P : Fin q → Finset V) (N : Finset V)
    (hP : ∀ j, ∀ v ∈ P j, g v = a) (hN : ∀ v ∈ N, g v ≠ a)
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (hW : N ∪ univ.biUnion P ⊆ W)
    (hK : #(N ∪ univ.biUnion P) ≤ K) (y : Fin d → ℝ) (hy : ∀ j, y ∈ f '' face (P j : Set V))
    (hy' : y ∈ f '' face (N : Set V)) : ¬ IsClean f K g W := by
  let Q : Fin r → Finset V := fun b => if b = a then N else P (Fin.castLE hq b)
  have hQa : Q a = N := ite_eq_left rfl
  have hQ : ∀ b, b ≠ a → Q b = P (Fin.castLE hq b) := fun b hb => ite_eq_right hb
  have hsub : univ.biUnion Q ⊆ N ∪ univ.biUnion P := by
    refine biUnion_subset.2 fun b _ => ?_
    rcases eq_or_ne b a with rfl | hb
    · rw [hQa]
      exact subset_union_left
    · rw [hQ b hb]
      exact (subset_biUnion_of_mem P (mem_univ _)).trans subset_union_right
  refine not_isClean_of_faces a Q (fun b hb => ?_) (by rwa [hQa]) (fun b c hb hc hbc => ?_)
    (hsub.trans hW) ((card_le_card hsub).trans hK) y fun b => ?_
  · rw [hQ b hb]
    exact hP _
  · rw [hQ b hb, hQ c hc]
    exact hd _ _ fun h => hbc (Fin.castLE_injective hq h)
  · rcases eq_or_ne b a with rfl | hb
    · rwa [hQa]
    · rw [hQ b hb]
      exact hy _

/-- **Simon's coincidence for clean words.** Let `σ` place `Jq d (2 ^ s)` copies of every corner
`c ∈ C` at sites of `W`, and let `β` assign continuously to every point of the simplex with `d + 2`
vertices a point of the simplex on `C`. Then there are two points `p true`, `p false` with disjoint
supports such that no word `g` that is clean on `W` is equal to a label `a` on all corners used by
`β (p b)` and different from `a` on all corners used by `β (p !b)`, provided that the copies of the
corners on the constant side are different sites. -/
theorem exists_coincidence_not_isClean {s : ℕ} (hs : r ≤ 2 ^ s) {f : (V → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (simplex V)) {C : Type*} [Fintype C]
    (σ : C × Fin (Jq d (2 ^ s)) → V) (β : (Fin (d + 2) → ℝ) → C → ℝ)
    (hβ : ContinuousOn β (Simplex (d + 1))) (hβC : ∀ p ∈ Simplex (d + 1), β p ∈ simplex C)
    {K : ℕ} (hK : Fintype.card C * Jq d (2 ^ s) ≤ K) :
    ∃ p : Bool → Fin (d + 2) → ℝ, (∀ b, p b ∈ Simplex (d + 1)) ∧
      Disjoint (supp (p true)) (supp (p false)) ∧
      ∀ (b : Bool) (g : V → Fin r) (a : Fin r) (W : Finset V), (∀ x, σ x ∈ W) →
        (∀ c, β (p b) c ≠ 0 → ∀ k, g (σ (c, k)) = a) →
        (∀ c, β (p !b) c ≠ 0 → ∀ k, g (σ (c, k)) ≠ a) →
        (∀ c c' k k', β (p b) c ≠ 0 → β (p b) c' ≠ 0 → σ (c, k) = σ (c', k') → k = k') →
        ¬ IsClean f K g W := by
  classical
  let F : (Fin (d + 2) → ℝ) → (Fin ((2 * d + 1) * (2 ^ s - 1) + 1) → ℝ) → Fin d → ℝ :=
    fun p z => f (pushPoint σ fun x => β p x.1 * z x.2)
  obtain ⟨p, z, hp, hz, hpd, hzd, y, hy⟩ := exists_coincidence_shared_coordinates d s F (by
    refine hf.comp ((continuous_pushPoint σ).comp_continuousOn (continuousOn_pi.2 fun x => ?_))
      fun x hx => pushPoint_mem_simplex σ (mul_mem_simplex (hβC _ hx.1) hx.2)
    have h1 : ContinuousOn (fun p => β p x.1) (Simplex (d + 1)) :=
      (continuous_apply x.1).comp_continuousOn hβ
    refine ContinuousOn.mul ?_ ((continuous_apply x.2).comp continuous_snd).continuousOn
    exact h1.comp continuousOn_fst fun _ hu => hu.1)
  refine ⟨p, hp, hpd, fun b g a W hW ha hna hinj => ?_⟩
  -- the support of the point with the numbers `b` and `j`
  let S : Bool → (Fin s → Bool) → Finset V := fun b j =>
    ({x | β (p b) x.1 ≠ 0 ∧ z j x.2 ≠ 0} : Finset (C × Fin (Jq d (2 ^ s)))).image σ
  have hSmem : ∀ {b j v}, v ∈ S b j ↔ ∃ c k, (β (p b) c ≠ 0 ∧ z j k ≠ 0) ∧ σ (c, k) = v := by
    intro b j v
    simp only [S, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
    rfl
  have hSy : ∀ b j, y ∈ f '' face (S b j : Set V) := fun b j =>
    ⟨_, pushPoint_mem_face σ (mul_mem_simplex (hβC _ (hp b)) (hz j)) fun x hx =>
      mem_coe.2 (hSmem.2 ⟨x.1, x.2, ⟨left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩, rfl⟩),
      hy b j⟩
  let i : Fin (2 ^ s) ≃ (Fin s → Bool) := Fintype.equivOfCardEq (by simp)
  have hsub : S (!b) (fun _ => true) ∪ univ.biUnion (fun j => S b (i j)) ⊆ univ.image σ := by
    refine union_subset (image_mono _ (subset_univ _)) (biUnion_subset.2 fun j _ => ?_)
    exact image_mono _ (subset_univ _)
  refine not_isClean_of_disjoint_faces hs a (fun j => S b (i j)) (S (!b) fun _ => true)
    (fun j v hv => ?_) (fun v hv => ?_) (fun j k hjk => disjoint_left.2 fun v hv hv' => ?_)
    (hsub.trans (image_subset_iff.2 fun x _ => hW x)) ?_ y (fun j => hSy _ _) (hSy _ _)
  · obtain ⟨c, k, ⟨hc, -⟩, rfl⟩ := hSmem.1 hv
    exact ha c hc k
  · obtain ⟨c, k, ⟨hc, -⟩, rfl⟩ := hSmem.1 hv
    exact hna c hc k
  · obtain ⟨c, t, ⟨hc, ht⟩, rfl⟩ := hSmem.1 hv
    obtain ⟨c', t', ⟨hc', ht'⟩, h⟩ := hSmem.1 hv'
    obtain rfl := hinj _ _ _ _ hc' hc h
    exact disjoint_left.1 (hzd _ _ fun h => hjk (i.injective h)) (mem_supp.2 ht) (mem_supp.2 ht')
  · refine ((card_le_card hsub).trans card_image_le).trans (le_trans (le_of_eq ?_) hK)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]

end TopComb.TolerantTverberg
