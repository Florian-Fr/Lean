module

public import TopComb.KneserRamsey.Basic
public import TopComb.Kneser.UnequalMultiplicities

/-!
# General lower bounds and ordinary Ramsey numbers

Coloring the Kneser graph properly and pulling edge colorings back along the vertex
coloring gives Proposition 10 of arXiv:2510.25734. The cases of ordinary graph Ramsey
numbers used for the upper bounds follow from elementary colorings.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.KneserRamsey

variable {ι : Type} {m n r s t : ℕ}

/-- A constant edge coloring tests each target separately. -/
theorem le_multiRamsey [Fintype ι] {sizes : ι → ℕ} (hs : ∀ i, 2 ≤ sizes i) (i : ι) :
    sizes i ≤ multiRamsey sizes := by
  obtain ⟨a, e, he⟩ := completeForces_multiRamsey sizes (fun _ _ => i) (fun _ _ => rfl)
  have ha := hs a
  have h : i = a := he ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  subst a
  simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding e

/-- Ordinary Ramsey numbers are at least each of the two targets. -/
theorem max_le_ramsey (hs : 2 ≤ s) (ht : 2 ≤ t) : max s t ≤ ramsey s t := by
  have h : ∀ i, 2 ≤ targets s t i := by
    intro i
    cases i
    · exact ht
    · exact hs
  exact max_le (le_multiRamsey h true) (le_multiRamsey h false)

/-- The lower bound from constant colorings in Section 1 of arXiv:2510.25734. -/
theorem mul_max_le_kneserRamsey (r : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t) :
    r * max s t ≤ kneserRamsey r s t := by
  have bound (i : Bool) : targets s t i * r ≤ kneserRamsey r s t := by
    obtain ⟨a, A, hA, hd⟩ := forces_kneserRamsey r s t (fun _ _ => i) (fun _ _ => rfl)
    have ha : 2 ≤ targets s t a := by cases a <;> assumption
    have h : i = a := (hd ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)).2
    subst a
    exact blocks_le A hA (fun j k hjk => (hd j k hjk).1)
  rw [Nat.mul_comm, max_mul_of_nonneg _ _ (Nat.zero_le r)]
  exact max_le (bound true) (bound false)

/-- Swapping the two colors interchanges the targets. -/
theorem kneserRamsey_comm (r s t : ℕ) : kneserRamsey r s t = kneserRamsey r t s := by
  have bound (s t : ℕ) : kneserRamsey r s t ≤ kneserRamsey r t s := by
    apply Forces.multiKneserRamsey_le
    intro c hc
    obtain ⟨i, A, hA, hd⟩ := forces_kneserRamsey r t s (fun x y => !c x y)
      (fun x y => by rw [hc])
    have e : targets s t (!i) = targets t s i := by cases i <;> rfl
    refine ⟨!i, ?_⟩
    rw [e]
    refine ⟨A, hA, fun j k hjk => ⟨(hd j k hjk).1, ?_⟩⟩
    rw [← (hd j k hjk).2, Bool.not_not]
  exact le_antisymm (bound s t) (bound t s)

/-- Proposition 10 of arXiv:2510.25734. The greedy vertex coloring gives the shift
by `2r - 2` from the ordinary Ramsey number. -/
theorem ramsey_add_le_kneserRamsey (hr : 1 ≤ r) (hs : 2 ≤ s) (ht : 2 ≤ t) :
    ramsey s t + 2 * r - 2 ≤ kneserRamsey r s t := by
  let N := kneserRamsey r s t
  have hN : 2 * r ≤ N :=
    (Nat.mul_le_mul_right r (hs.trans (le_max_left s t))).trans
      (by rw [Nat.mul_comm]; exact mul_max_le_kneserRamsey r hs ht)
  have hc : FamilyColorable 2 (N - 2 * r + 2) (kSets N r) := by
    have he : (N - 2 * (r - 1) + 2 - 2) / (2 - 1) = N - 2 * r + 2 := by omega
    rw [← he]
    exact familyColorable_kSets le_rfl hr hN
  obtain ⟨p, hp, hd⟩ := hc
  let f (x : Finset (Fin N)) : Fin (N - 2 * r + 2) :=
    if h : x.card = r then ⟨p x, hp x h⟩ else ⟨0, by omega⟩
  have hproper : ∀ x y, x.card = r → y.card = r → Disjoint x y → f x ≠ f y := by
    intro x y hx hy hxy he
    have he' : p x = p y := by simpa [f, hx, hy] using congrArg Fin.val he
    obtain ⟨i, j, hij⟩ := hd ![x, y] (by intro i; fin_cases i <;> assumption)
      (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [hxy.symm])
    fin_cases i <;> fin_cases j <;> simp_all
  have h : ramsey s t ≤ N - 2 * r + 2 :=
    ((forces_kneserRamsey r s t).completeForces f hproper).multiRamsey_le
  change ramsey s t + 2 * r - 2 ≤ N
  omega

/-- For rank one, Definition 1 of arXiv:2510.25734 recovers the ordinary Ramsey number. -/
theorem kneserRamsey_one (s t : ℕ) : kneserRamsey 1 s t = ramsey s t := by
  refine le_antisymm (by simpa using kneserRamsey_le_mul 1 s t) ?_
  apply CompleteForces.multiRamsey_le
  intro c hc
  let N := kneserRamsey 1 s t
  let point (x : Finset (Fin N)) (hx : x.card = 1) := (card_eq_one.mp hx).choose
  let f (x y : Finset (Fin N)) :=
    if hx : x.card = 1 then
      if hy : y.card = 1 then c (point x hx) (point y hy) else false
    else false
  have hf (x y) : f x y = f y x := by
    by_cases hx : x.card = 1 <;> by_cases hy : y.card = 1 <;> simp [f, hx, hy, hc]
  obtain ⟨i, A, hA, hd⟩ := forces_kneserRamsey 1 s t f hf
  let e (j) := point (A j) (hA j)
  have he (j) : A j = {e j} := (card_eq_one.mp (hA j)).choose_spec
  have hinj : Function.Injective e := by
    intro j k hjk
    by_contra h
    have hh := (hd j k h).1
    rw [he j, he k] at hh
    exact disjoint_singleton.mp hh hjk
  refine ⟨i, ⟨e, hinj⟩, fun j k hjk => ?_⟩
  change c (e j) (e k) = i
  simpa only [f, hA, dite_true, e] using (hd j k hjk).2

theorem ramsey_comm (s t : ℕ) : ramsey s t = ramsey t s := by
  rw [← kneserRamsey_one, ← kneserRamsey_one t, kneserRamsey_comm]

theorem ramsey_mono (hs : m ≤ s) (ht : n ≤ t) : ramsey m n ≤ ramsey s t := by
  apply CompleteForces.multiRamsey_le
  intro c hc
  obtain ⟨i, e, he⟩ := completeForces_ramsey s t c hc
  have h : targets m n i ≤ targets s t i := by cases i <;> assumption
  let g := Fin.castLEEmb h
  exact ⟨i, g.trans e, fun _ _ h => he _ _ (g.injective.ne h)⟩

/-- A red edge suffices for the first target, and with none all edges are blue. -/
theorem ramsey_two (ht : 2 ≤ t) : ramsey 2 t = t := by
  refine le_antisymm ?_ ((le_max_right _ _).trans (max_le_ramsey le_rfl ht))
  apply CompleteForces.multiRamsey_le
  intro c hc
  by_cases h : ∃ a b, a ≠ b ∧ c a b = true
  · obtain ⟨a, b, hab, he⟩ := h
    let f : Fin 2 → Fin t := ![a, b]
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f, hab.symm]
    refine ⟨true, (⟨f, hf⟩ : Fin 2 ↪ Fin t), ?_⟩
    change ∀ i j : Fin 2, i ≠ j → c (f i) (f j) = true
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, hc b a]
  · refine ⟨false, Function.Embedding.refl _, ?_⟩
    intro a b hab
    exact Bool.eq_false_iff.mpr fun he => h ⟨a, b, hab, he⟩

/-- The two disjoint blue cliques from the proof of Theorem 9 of arXiv:2510.25734. -/
theorem two_mul_lt_ramsey_three (m : ℕ) : 2 * m < ramsey 3 (m + 1) := by
  let N := ramsey 3 (m + 1)
  by_contra! hN
  let c (a b : Fin N) := decide ((a.val < m) ≠ (b.val < m))
  have hc (a b : Fin N) : c a b = c b a := by simp [c]; tauto
  obtain ⟨i, e, he⟩ := completeForces_ramsey 3 (m + 1) c hc
  cases i
  · change Fin (m + 1) ↪ Fin N at e
    change ∀ a b : Fin (m + 1), a ≠ b → c (e a) (e b) = false at he
    let f (a : Fin N) : Fin m :=
      ⟨if a.val < m then a.val else a.val - m, by split <;> omega⟩
    have hf : Function.Injective (f ∘ e) := by
      intro a b hab
      by_contra h
      have hside : (e a).val < m ↔ (e b).val < m := by simpa [c] using he a b h
      have hh := congrArg Fin.val hab
      simp only [Function.comp_apply, f] at hh
      apply e.injective.ne h
      apply Fin.ext
      split at hh <;> split at hh <;> omega
    have hcard := Fintype.card_le_of_injective _ hf
    simp at hcard
  · change Fin 3 ↪ Fin N at e
    change ∀ a b : Fin 3, a ≠ b → c (e a) (e b) = true at he
    have h₀ := he 0 1 (by decide)
    have h₁ := he 0 2 (by decide)
    have h₂ := he 1 2 (by decide)
    simp [c] at h₀ h₁ h₂
    tauto

end TopComb.KneserRamsey
