module

public import TopComb.PosetSorting.GapModel

/-!
# Merging and separating adjacent ranks

A surjective ranking of `n+1` classes by `n` ranks has exactly one tied
pair of classes. Separating that pair in either order gives all the
rankings by `n+1` ranks that merge to the original ranking.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace TopComb.PosetSorting.GapModel

variable {V Q : Type*} {n : ℕ} {π : V → Q} {J : V → Fin n} {R : V → Fin (n+1)}
    {a b : V} {i : Fin n}

/-- Collapse the adjacent ranks `i` and `i+1`. -/
def mergeRank (i : Fin n) (j : Fin (n+1)) : Fin n :=
  ⟨if j.val ≤ i.val then j.val else j.val-1, by split <;> omega⟩

theorem mergeRank_val (i : Fin n) (j : Fin (n+1)) :
    (mergeRank i j).val = if j.val ≤ i.val then j.val else j.val-1 := rfl

theorem mergeRank_surjective (i : Fin n) : Surjective (mergeRank i) := by
  intro j
  rcases le_or_gt j i with h | h
  · exact ⟨j.castSucc, Fin.ext (by simp [mergeRank_val, Fin.le_def.mp h])⟩
  · refine ⟨j.succ, Fin.ext ?_⟩
    simp only [mergeRank_val, Fin.val_succ]
    split <;> omega

theorem mergeRank_mono (i : Fin n) : Monotone (mergeRank i) := by
  intro a b h
  rw [Fin.le_def, mergeRank_val, mergeRank_val]
  split_ifs <;> omega

/-- The unique tied pair of classes at a rank in a surjective word. -/
structure RankTie (π : V → Q) (J : V → Fin n) (a b : V) : Prop where
  surj : Surjective J
  desc : ∀ u v, π u = π v → J u = J v
  ne : π a ≠ π b
  eq : J a = J b
  only : ∀ u v, J u = J v → π u ≠ π v →
    (π u = π a ∧ π v = π b) ∨ (π u = π b ∧ π v = π a)

theorem exists_rankTie [Fintype Q] (hπ : Surjective π) (hc : Fintype.card Q = n+1)
    (hs : Surjective J) (hd : ∀ u v, π u = π v → J u = J v) :
    ∃ a b, RankTie π J a b := by
  let f := Function.surjInv hs
  have hf (j : Fin n) : J (f j) = j := Function.surjInv_eq hs j
  have hi : Injective (π ∘ f) := by
    intro j k he
    exact (hf j).symm.trans ((hd _ _ he).trans (hf k))
  let S := univ.image (π ∘ f)
  have hS : #S = n := by
    unfold S
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
  have hne : S ≠ univ := by
    intro he
    rw [he, card_univ] at hS
    omega
  obtain ⟨q,hq⟩ : ∃ q, q ∉ S := by
    by_contra! h
    exact hne (eq_univ_of_forall h)
  obtain ⟨b,rfl⟩ := hπ q
  have hu : insert (π b) S = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, card_insert_of_notMem hq, hS, hc]
  have hmem (v : V) (hv : π v ≠ π b) : π v = π (f (J v)) := by
    have hv' : π v ∈ insert (π b) S := by rw [hu]; exact mem_univ _
    obtain ⟨j,_,he⟩ := mem_image.1 ((mem_insert.1 hv').resolve_left hv)
    have he' := hd (f j) v he
    rw [hf] at he'
    exact he.symm.trans (congrArg (π ∘ f) he')
  have hnb : π (f (J b)) ≠ π b := by
    intro he
    exact hq (mem_image.2 ⟨J b, mem_univ _, he⟩)
  refine ⟨f (J b), b, hs, hd, hnb, hf _, ?_⟩
  intro u v huv hne'
  by_cases hu' : π u = π b
  · have hv' := hmem v (fun e => hne' (hu'.trans e.symm))
    rw [← huv, hd u b hu'] at hv'
    exact .inr ⟨hu',hv'⟩
  · have hu'' := hmem u hu'
    rw [huv] at hu''
    by_cases hv' : π v = π b
    · rw [hd v b hv'] at hu''
      exact .inl ⟨hu'',hv'⟩
    · exact (hne' (hu''.trans (hmem v hv').symm)).elim

theorem rank_sep [Fintype Q] (hπ : Surjective π) (hc : Fintype.card Q = n+1)
    (hs : Surjective R) (hd : ∀ u v, π u = π v → R u = R v) :
    ∀ u v, R u = R v → π u = π v := by
  let f := Function.surjInv hπ
  have hf (q : Q) : π (f q) = q := Function.surjInv_eq hπ q
  have hr (u : V) : R (f (π u)) = R u := hd _ _ (hf _)
  have hsurj : Surjective (R ∘ f) := by
    intro j
    obtain ⟨u,rfl⟩ := hs j
    exact ⟨π u, hr u⟩
  have hi := ((Fintype.bijective_iff_surjective_and_card (R ∘ f)).2
    ⟨hsurj, by simp [hc]⟩).1
  exact fun u v h => hi ((hr u).trans (h.trans (hr v).symm))

/-- Separate the pair by putting the class of `a` first. -/
def splitRank (π : V → Q) (J : V → Fin n) (a : V) (u : V) : Fin (n+1) :=
  if J u < J a ∨ π u = π a then (J u).castSucc else (J u).succ

namespace RankTie

variable (h : RankTie π J a b)
include h

theorem symm : RankTie π J b a := by
  refine ⟨h.surj,h.desc,h.ne.symm,h.eq.symm,?_⟩
  exact fun u v he hne => (h.only u v he hne).symm

theorem high : splitRank π J a b = (J a).succ := by
  simp [splitRank,h.eq,h.ne.symm]

theorem merge : mergeRank (J a) ∘ splitRank π J a = J := by
  ext u
  simp only [comp_apply, mergeRank_val, splitRank]
  split
  · rename_i hu
    have hu' : J u ≤ J a := hu.elim le_of_lt (fun he => le_of_eq (h.desc _ _ he))
    simp [Fin.le_def.mp hu']
  · simp; omega

theorem split_surj : Surjective (splitRank π J a) := by
  intro i
  rcases lt_trichotomy i.val (J a).val with hlt|he|hgt
  · obtain ⟨u,hu⟩ := h.surj ⟨i.val,by omega⟩
    have hu' : J u < J a := by rw [hu]; exact hlt
    exact ⟨u, by rw [splitRank, ite_eq_left (.inl hu')]; rw [hu]; rfl⟩
  · exact ⟨a, by rw [splitRank, ite_eq_left (.inr rfl)]; exact Fin.ext he.symm⟩
  · by_cases hi : i.val = (J a).val+1
    · exact ⟨b, by rw [h.high]; exact Fin.ext hi.symm⟩
    obtain ⟨u,hu⟩ := h.surj ⟨i.val-1,by omega⟩
    have hu' : (J u).val = i.val - 1 := congrArg Fin.val hu
    have hne : ¬ (J u < J a ∨ π u = π a) := by
      rintro (e|e)
      · omega
      · have := h.desc _ _ e
        omega
    exact ⟨u, by rw [splitRank, ite_eq_right hne, Fin.ext_iff, Fin.val_succ]; omega⟩

theorem split_desc {u v : V} (he : π u = π v) : splitRank π J a u = splitRank π J a v := by
  simp only [splitRank,he,h.desc _ _ he]

theorem split_mono {u v : V} (h₁ : J u ≤ J v) (h₂ : ¬ (π u = π b ∧ π v = π a)) :
    splitRank π J a u ≤ splitRank π J a v := by
  by_cases he : π u = π v
  · exact le_of_eq (h.split_desc he)
  unfold splitRank
  split_ifs with hu hv hv <;> simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
  · omega
  · omega
  · by_cases hlt : J u < J v
    · omega
    have huv : J u = J v := le_antisymm h₁ (not_lt.mp hlt)
    rcases h.only u v huv he with hp|hp
    · exact (hu (.inr hp.1)).elim
    · exact (h₂ hp).elim
  · omega

theorem split_unique (hd : ∀ u v, π u = π v → R u = R v)
    (hm : mergeRank i ∘ R = J) (hlt : R a < R b) :
    (R,i) = (splitRank π J a,J a) := by
  have he (u : V) : (J u).val =
      if (R u).val ≤ i.val then (R u).val else (R u).val-1 := by
    rw [← congrFun hm u]
    rfl
  have ha := he a
  have hb := he b
  have hab := h.eq
  have hpair : i = J a ∧ R a = i.castSucc ∧ R b = i.succ := by
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    split_ifs at ha hb <;> omega
  refine Prod.ext ?_ hpair.1
  apply funext
  intro v
  change R v = splitRank π J a v
  have hv := he v
  by_cases hev : J v = J a
  · by_cases heq : π v = π a
    · rw [hd v a heq, h.split_desc heq]
      simp [splitRank, hpair.2.1, hpair.1]
    · have heq' := ((h.only v a hev heq).resolve_left fun hh => heq hh.1).1
      rw [hd v b heq', h.split_desc heq', h.high, hpair.2.2, hpair.1]
  · have hne : π v ≠ π a := fun heq => hev (h.desc _ _ heq)
    simp only [splitRank,hne,or_false]
    split_ifs at hv ⊢ <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] <;> omega

end RankTie

end TopComb.PosetSorting.GapModel
