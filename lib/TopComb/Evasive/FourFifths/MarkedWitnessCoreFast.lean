module

public import TopComb.Evasive.FourFifths.MarkedWitnessBase
public import TopComb.Evasive.FourFifths.MarkedRelabel

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure WitnessCert where
  w : Witness
  pos : List (Fin 544)
  neg : List (Fin 544)
  posRel : List RelCert
  negRel : List RelCert

def WitnessCertValid (c : WitnessCert) : Prop :=
  WitnessValid c.w ∧
  c.posRel.map RelCert.g = c.w.pos ∧
  c.negRel.map RelCert.g = c.w.neg ∧
  (∀ r ∈ c.posRel, r.x = c.w.x ∧ r.i ∈ c.pos ∧ RelValid r) ∧
  (∀ r ∈ c.negRel, r.x = c.w.x ∧ r.i ∈ c.neg ∧ RelValid r)

noncomputable instance (c : WitnessCert) : Decidable (WitnessCertValid c) := by
  unfold WitnessCertValid
  infer_instance

theorem WitnessCertValid.sound {v : Value} (h : MarkedAxioms v) {c : WitnessCert}
    (hc : WitnessCertValid c) :
    (∃ i ∈ c.pos, assignment v i = true) ∨ (∃ i ∈ c.neg, assignment v i = false) := by
  by_contra hn
  push Not at hn
  rcases hc with ⟨hw, hp, hneg, hpR, hnR⟩
  apply WitnessValid.sound h hw
  · intro g hg
    rw [← hp] at hg
    obtain ⟨r,hr,rfl⟩ := List.mem_map.1 hg
    obtain ⟨hx, hi, hvalid⟩ := hpR r hr
    have hh := RelValid.sound h hvalid
    rw [hx] at hh
    rw [hh]
    exact Bool.eq_false_of_not_eq_true (hn.1 _ hi)
  · intro g hg
    rw [← hneg] at hg
    obtain ⟨r,hr,rfl⟩ := List.mem_map.1 hg
    obtain ⟨hx, hi, hvalid⟩ := hnR r hr
    have hh := RelValid.sound h hvalid
    rw [hx] at hh
    rw [hh]
    exact Bool.eq_true_of_not_eq_false (hn.2 _ hi)


abbrev CodeTerms := List (ℕ × ℤ)

def mapCodes (l : CodeTerms) : Terms := l.map fun t => (mask 10 t.1,t.2)

def pairCodes : CodeTerms → CodeTerms
  | [] => []
  | (g,a) :: l => (g,a) :: (g,-a) :: pairCodes l

theorem coeff_map_pairCodes (seeds : CodeTerms) (s : Face) :
    coeff (mapCodes (pairCodes seeds)) s = 0 := by
  induction seeds with
  | nil => simp [pairCodes, mapCodes, coeff]
  | cons t l ih =>
    rcases t with ⟨g,a⟩
    simp only [pairCodes, mapCodes, coeff, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs <;> simp_all

theorem fastBoundary (z : List ℤ) (l seeds : CodeTerms)
    (he : bdTerms (termsOf z) = mapCodes l) (hp : l.Perm (pairCodes seeds)) :
    ∀ s ∈ (bdTerms (termsOf z)).map Prod.fst, coeff (bdTerms (termsOf z)) s = 0 := by
  intro s _
  rw [he, coeff, mapCodes, List.map_map]
  have hh := (hp.map ((fun t : Face × ℤ => if t.1 = s then t.2 else 0) ∘
    fun t : ℕ × ℤ => (mask 10 t.1,t.2))).sum_eq
  rw [hh]
  simpa [coeff, mapCodes, List.map_map] using coeff_map_pairCodes seeds s


theorem ofListCheck {α : Type} {l : List α} {p : α → Prop} [DecidablePred p]
    (h : l.all (fun s => decide (p s)) = true) : ∀ s ∈ l, p s :=
  fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

theorem ofFinsetCheck {α : Type} [DecidableEq α] {l : Finset α} {p : α → Prop}
    [DecidablePred p] (h : @decide (∀ s ∈ l, p s) Finset.decidableDforallFinset = true) :
    ∀ s ∈ l, p s := @of_decide_eq_true _ Finset.decidableDforallFinset h

end TopComb.Evasive.FiveBlocks
