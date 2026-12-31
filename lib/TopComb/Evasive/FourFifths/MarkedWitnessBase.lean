module

public import TopComb.Evasive.FourFifths.MarkedCore

@[expose] public section

open TopComb Finset Finsupp
namespace TopComb.Evasive.FiveBlocks
open TopComb.SetChain

abbrev Face := Finset (Fin 10)
abbrev Terms := List (Face × ℤ)

def termsOf (l : List ℤ) : Terms :=
  l.map (fun t => (mask 10 t.natAbs, if t > 0 then 1 else -1))

def coeff (l : Terms) (s : Face) : ℤ :=
  (l.map fun t => if t.1 = s then t.2 else 0).sum

noncomputable def chainOf : Terms → Face →₀ ℚ
  | [] => 0
  | (s,a) :: l => Finsupp.single s (a : ℚ) + chainOf l

@[simp] theorem chainOf_apply (l : Terms) (s : Face) : chainOf l s = (coeff l s : ℚ) := by
  induction l with
  | nil => simp [chainOf, coeff]
  | cons t l ih =>
    rcases t with ⟨t,a⟩
    simp only [chainOf, Finsupp.add_apply, Finsupp.single_apply, ih, coeff, List.map_cons,
      List.sum_cons, Int.cast_add]
    split_ifs <;> simp_all

theorem coeff_zero_of_notMem {l : Terms} {s : Face} (h : s ∉ l.map Prod.fst) : coeff l s = 0 := by
  induction l with
  | nil => simp [coeff]
  | cons t l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [coeff, List.map_cons, List.sum_cons]
    have hz : (if t.1 = s then t.2 else 0) = 0 := by simp [Ne.symm h.1]
    rw [hz, zero_add]
    exact ih h.2

theorem coeff_nonzero_mem {l : Terms} {s : Face} (h : coeff l s ≠ 0) : s ∈ l.map Prod.fst := by
  by_contra hn
  exact h (coeff_zero_of_notMem hn)

theorem coeff_zero_of_all (l : Terms) (h : ∀ s ∈ l.map Prod.fst, coeff l s = 0) :
    chainOf l = 0 := by
  ext s
  rw [chainOf_apply, Finsupp.zero_apply]
  by_cases hs : s ∈ l.map Prod.fst
  · rw [h s hs]; simp
  · rw [coeff_zero_of_notMem hs]; simp

theorem chainOf_append (l m : Terms) : chainOf (l ++ m) = chainOf l + chainOf m := by
  induction l with
  | nil => simp [chainOf]
  | cons t l ih =>
    rcases t with ⟨s,a⟩
    simp [chainOf, ih, add_assoc]

def signInt (s : Face) (i : Fin 10) : ℤ := (-1)^SetChain.pos s i

def faceList (s : Face) : List (Fin 10) :=
  (List.finRange 10).filter (fun i => decide (i ∈ s))

theorem faceList_nodup (s : Face) : (faceList s).Nodup :=
  (List.nodup_finRange 10).filter _

theorem faceList_toFinset (s : Face) : (faceList s).toFinset = s := by
  ext i
  simp [faceList]

def bdTermsFace (s : Face) (a : ℤ) : Terms :=
  (faceList s).map fun i => (s.erase i, signInt s i * a)

def bdTerms (l : Terms) : Terms := l.flatMap fun t => bdTermsFace t.1 t.2

theorem chainOf_map (l : List (Fin 10)) (s : Face) (a : ℤ) :
    chainOf (l.map fun i => (s.erase i, signInt s i * a)) =
      (l.map fun i => (a : ℚ) • (sgn ℚ s i • Finsupp.single (s.erase i) 1)).sum := by
  induction l with
  | nil => simp [chainOf]
  | cons i l ih =>
    simp only [List.map_cons, chainOf, List.sum_cons]
    rw [ih, smul_smul, Finsupp.smul_single]
    congr 2
    simp [signInt, sgn, smul_eq_mul]
    ring


theorem chainOf_bdTermsFace (s : Face) (a : ℤ) :
    chainOf (bdTermsFace s a) = (a : ℚ) • bdFace ℚ s := by
  rw [bdTermsFace, chainOf_map]
  rw [← List.sum_toFinset _ (faceList_nodup s), faceList_toFinset, bdFace, Finset.smul_sum]

theorem chainOf_bdTerms (l : Terms) : chainOf (bdTerms l) = bd ℚ (chainOf l) := by
  induction l with
  | nil => simp [bdTerms, chainOf]
  | cons t l ih =>
    rcases t with ⟨s,a⟩
    simp only [bdTerms, List.flatMap_cons, chainOf_append, chainOf, map_add, bd_single] at ih ⊢
    rw [chainOf_bdTermsFace, ih]

def cochain (u : Terms) (s : Face) : ℝ := (coeff u s : ℝ)

def cobdCoeff (u : Terms) (s : Face) : ℤ :=
  ∑ i ∈ s, signInt s i * coeff u (s.erase i)

theorem cochain_cobd (u : Terms) (s : Face) :
    SetChain.cobd (cochain u) s = (cobdCoeff u s : ℝ) := by
  simp [SetChain.cobd, cochain, cobdCoeff, signInt, sgn, Int.cast_sum]

def pairing (z u : Terms) : ℤ := (z.map fun t => t.2 * coeff u t.1).sum

theorem eval_chainOf (z u : Terms) :
    SetChain.eval (cochain u) (chainOf z) = (pairing z u : ℝ) := by
  induction z with
  | nil => simp [chainOf, pairing]
  | cons t z ih =>
    rcases t with ⟨s,a⟩
    simp [chainOf, pairing, cochain, ih, SetChain.eval_single]

def cobdCandidates (u : Terms) : Finset Face :=
  (u.map Prod.fst).toFinset.biUnion fun t =>
    (Finset.univ \ t).image fun i => insert i t

theorem cobdCoeff_zero_of_notMem {u : Terms} {s : Face} (h : s ∉ cobdCandidates u) :
    cobdCoeff u s = 0 := by
  unfold cobdCoeff
  apply Finset.sum_eq_zero
  intro i hi
  have hnot : s.erase i ∉ u.map Prod.fst := by
    intro hm
    apply h
    unfold cobdCandidates
    apply Finset.mem_biUnion.2
    refine ⟨s.erase i, List.mem_toFinset.mpr hm, Finset.mem_image.2 ?_⟩
    exact ⟨i, by simp, Finset.insert_erase hi⟩
  rw [coeff_zero_of_notMem hnot, mul_zero]

theorem cobdCoeff_nonzero_mem {u : Terms} {s : Face} (h : cobdCoeff u s ≠ 0) :
    s ∈ cobdCandidates u := by
  by_contra hn
  exact h (cobdCoeff_zero_of_notMem hn)

theorem rejected_cycle_obstructs {v : Value} (h : MarkedAxioms v) (X : Finset (Fin 5))
    (hX : X.Nonempty) (hXp : X ≠ Finset.univ) (k : ℕ) (hk : 0 < k)
    (z u : Terms) (hsize : ∀ s ∈ z.map Prod.fst, s.card = k+1)
    (hbd : ∀ s ∈ (bdTerms z).map Prod.fst, coeff (bdTerms z) s = 0)
    (hpair : pairing z u ≠ 0)
    (hpositive : ∀ s, coeff z s ≠ 0 → v (s.map edgeEquiv.toEmbedding) X = false)
    (hnegative : ∀ s, cobdCoeff u s ≠ 0 → v (s.map edgeEquiv.toEmbedding) X = true) : False := by
  have hzero := h.hzero X hX hXp k hk
  have hsupp : supp ℚ {s : Face | v (s.map edgeEquiv.toEmbedding) X = false} (k+1) (chainOf z) := by
    rw [supp_iff]
    intro s hs
    have hc : coeff z s ≠ 0 := by
      intro h0
      apply hs
      simp [chainOf_apply, h0]
    exact ⟨hpositive s hc, hsize s (coeff_nonzero_mem hc)⟩
  have hbz : bd ℚ (chainOf z) = 0 := by
    rw [← chainOf_bdTerms]
    exact coeff_zero_of_all _ hbd
  obtain ⟨w, hw, hbw⟩ := hzero _ hsupp hbz
  have hw' := (supp_iff ℚ).1 hw
  have h0 : SetChain.eval (SetChain.cobd (cochain u)) w = 0 := by
    rw [SetChain.eval, Finsupp.linearCombination_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro t ht
    obtain ⟨hval, _⟩ := hw' t (Finsupp.mem_support_iff.mp ht)
    have hct : cobdCoeff u t = 0 := by
      by_contra hn
      have hv := hnegative t hn
      simp_all
    rw [cochain_cobd, hct]
    simp
  have hcontr := eval_bd (cochain u) w
  rw [hbw, eval_chainOf, h0] at hcontr
  exact hpair (by exact_mod_cast hcontr)

structure Witness where
  x : ℕ
  k : ℕ
  z : List ℤ
  u : List ℤ
  pos : List ℕ
  neg : List ℕ

def WitnessValid (w : Witness) : Prop :=
  (marks w.x).Nonempty ∧ marks w.x ≠ Finset.univ ∧ 0 < w.k ∧
  (∀ s ∈ (termsOf w.z).map Prod.fst, s.card = w.k+1) ∧
  (∀ s ∈ (bdTerms (termsOf w.z)).map Prod.fst, coeff (bdTerms (termsOf w.z)) s = 0) ∧
  pairing (termsOf w.z) (termsOf w.u) ≠ 0 ∧
  (∀ s ∈ (termsOf w.z).map Prod.fst, coeff (termsOf w.z) s ≠ 0 →
    s ∈ w.pos.map (mask 10)) ∧
  (∀ s ∈ cobdCandidates (termsOf w.u), cobdCoeff (termsOf w.u) s ≠ 0 →
    s ∈ w.neg.map (mask 10))

noncomputable instance (w : Witness) : Decidable (WitnessValid w) := by
  unfold WitnessValid
  have h1 : Decidable (∀ s ∈ (termsOf w.z).map Prod.fst, s.card = w.k+1) := List.decidableBAll _ _
  have h2 : Decidable (∀ s ∈ (bdTerms (termsOf w.z)).map Prod.fst, coeff (bdTerms (termsOf w.z)) s = 0) := List.decidableBAll _ _
  have h3 : Decidable (∀ s ∈ (termsOf w.z).map Prod.fst, coeff (termsOf w.z) s ≠ 0 → s ∈ w.pos.map (mask 10)) := List.decidableBAll _ _
  infer_instance

theorem WitnessValid.sound {v : Value} (h : MarkedAxioms v) {w : Witness}
    (hw : WitnessValid w) :
    (∀ g ∈ w.pos, stateVal v (g,w.x) = false) →
    (∀ g ∈ w.neg, stateVal v (g,w.x) = true) → False := by
  rcases hw with ⟨hX, hXp, hk, hsz, hbd, hp, hpos, hneg⟩
  intro hvp hvn
  apply rejected_cycle_obstructs h _ hX hXp _ hk (termsOf w.z) (termsOf w.u) hsz hbd hp
  · intro s hs
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (hpos s (coeff_nonzero_mem hs) hs)
    exact hvp g hg
  · intro s hs
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (hneg s (cobdCoeff_nonzero_mem hs) hs)
    exact hvn g hg

end TopComb.Evasive.FiveBlocks
