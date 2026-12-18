module

public import FairSplittings.KneserChromatic
public import FairSplittings.Product

/-!
# Balanced splittings into two path-stable sets

The balanced clause of Theorem 7.2 of arXiv:1809.03268. An independent set occupies at most
half of a consecutive tail, rounded up. The unused tail vertices give enough distinct
partition labels to trim the larger set while preserving all almost-fair quotas. The first
product rule of Theorem 6.6 extends the two-set case of Conjecture 7.1 to every power of two.
-/

@[expose] public section

noncomputable section

open Finset TopComb
open scoped BigOperators

namespace FairSplittings

/-- Restriction to the tail appended to the original path. -/
def restrictTail {n M : ℕ} (S : Finset (Fin (n + M))) : Finset (Fin M) :=
  univ.filter fun v => Fin.natAdd n v ∈ S

@[simp] theorem mem_restrictTail {n M : ℕ} {S : Finset (Fin (n + M))} {v : Fin M} :
    v ∈ restrictTail S ↔ Fin.natAdd n v ∈ S := by simp [restrictTail]

theorem pathStable_restrictTail {n M q : ℕ} {S : Finset (Fin (n + M))}
    (hS : IsPathStable q S) : IsPathStable q (restrictTail S) := by
  intro x hx y hy hxy
  have h := hS _ (mem_restrictTail.mp hx) _ (mem_restrictTail.mp hy)
    (fun he => hxy (Fin.natAdd_injective _ _ he))
  simpa only [Fin.val_natAdd, Nat.dist_add_add_left] using h

theorem disjoint_restrictTail {n M : ℕ} {S T : Finset (Fin (n + M))}
    (hST : Disjoint S T) : Disjoint (restrictTail S) (restrictTail T) := by
  apply disjoint_left.mpr
  intro v hv hw
  exact disjoint_left.mp hST (mem_restrictTail.mp hv) (mem_restrictTail.mp hw)

theorem card_initial_add_tail {n M : ℕ} (S : Finset (Fin (n + M))) :
    (restrictInitial S).card + (restrictTail S).card = S.card := by
  have h := Fin.sum_univ_add (fun v : Fin (n + M) => if v ∈ S then 1 else 0)
  simpa only [← sum_filter, sum_const, smul_eq_mul, mul_one,
    filter_mem_eq_inter, univ_inter, restrictInitial, restrictTail] using h.symm

/-- An independent set in a path with `n` vertices has at most `(n+1)/2` vertices. -/
theorem card_pathStable_two {n : ℕ} {S : Finset (Fin n)} (hS : IsPathStable 2 S) :
    2 * S.card ≤ n + 1 := by
  classical
  let f : Fin n → Fin ((n + 1) / 2) := fun v => ⟨v.val / 2, by omega⟩
  have hf : Set.InjOn f (S : Set (Fin n)) := by
    intro x hx y hy hxy
    by_contra hne
    have he := congrArg Fin.val hxy
    change x.val / 2 = y.val / 2 at he
    have hs := hS x hx y hy hne
    simp only [Nat.dist] at hs
    omega
  have hc := card_le_univ (s := S.image f)
  rw [card_image_of_injOn hf, Fintype.card_fin] at hc
  omega

/-- Blocks of at most one vertex: the appended tail vertices have distinct labels. -/
theorem paddingLabel_injective {m : ℕ} (t : Fin m → ℕ) (ht : ∀ j, t j ≤ 1) :
    Function.Injective (fun v : Fin (∑ j, t j) => (finSigmaFinEquiv.symm v).1) := by
  intro x y hxy
  obtain ⟨⟨j, u⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  obtain ⟨⟨k, v⟩, rfl⟩ := finSigmaFinEquiv.surjective y
  simp only [Equiv.symm_apply_apply] at hxy
  subst k
  have huv : u = v := Fin.ext (by have hu := u.isLt; have hv := v.isLt; have := ht j; omega)
  subst v
  rfl

/-- Blocks of at most one vertex: the block of a tail vertex's label is that vertex. -/
theorem paddingBlock_eq_singleton {n m : ℕ} (t : Fin m → ℕ)
    (ht : ∀ j, t j ≤ 1) (v : Fin (∑ j, t j)) :
    paddingBlock n t (finSigmaFinEquiv.symm v).1 = {Fin.natAdd n v} := by
  obtain ⟨⟨j, u⟩, rfl⟩ := finSigmaFinEquiv.surjective v
  simp only [Equiv.symm_apply_apply]
  have hj : t j = 1 := by have := u.isLt; have := ht j; omega
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨mem_map.mpr ⟨u, mem_univ _, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨w, -, rfl⟩ := mem_map.mp hx
  have hw : w = u := Fin.ext (by have hw := w.isLt; have hu := u.isLt; omega)
  subst w
  rfl

/-- Counting the intersections with a part after removing a subset. -/
theorem card_inter_sdiff_add {V : Type*} [DecidableEq V]
    (A R P : Finset V) (hR : R ⊆ A) :
    ((A \ R) ∩ P).card + (R ∩ P).card = (A ∩ P).card := by
  have he : (A \ R) ∩ P = (A ∩ P) \ (R ∩ P) := by
    ext v
    simp only [mem_inter, mem_sdiff]
    tauto
  rw [he]
  exact card_sdiff_add_card_eq_card (inter_subset_inter hR subset_rfl)

private theorem trim_fair_two {n m : ℕ} (c : Fin n → Fin m)
    (A B R : Finset (Fin n))
    (hfair : IsAlmostFairSplitting c ![A, B]) (hR : R ⊆ A)
    (hinj : Set.InjOn c (R : Set (Fin n)))
    (hgood : ∀ v ∈ R, (part c (c v)).card = 2 * (A ∩ part c (c v)).card ∧
      (A ∩ part c (c v)).card = (B ∩ part c (c v)).card) :
    IsAlmostFairSplitting c ![A \ R, B] := by
  have hdisj : Disjoint A B := hfair.disjoint 0 1 (by decide)
  have hd : ∀ i j : Fin 2, i ≠ j → Disjoint (![A \ R, B] i) (![A \ R, B] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hdisj.mono sdiff_subset subset_rfl
    · exact (hdisj.mono sdiff_subset subset_rfl).symm
    · exact False.elim (hij rfl)
  have hcounts (j : Fin m) : ((A \ R) ∩ part c j).card + (R ∩ part c j).card =
      (A ∩ part c j).card := card_inter_sdiff_add A R (part c j) hR
  have hRone (j : Fin m) : (R ∩ part c j).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact hinj (mem_inter.mp hx).1 (mem_inter.mp hy).1
      ((mem_part.mp (mem_inter.mp hx).2).trans (mem_part.mp (mem_inter.mp hy).2).symm)
  have hif (j : Fin m) (hj : 0 < (R ∩ part c j).card) :
      (part c j).card = 2 * (A ∩ part c j).card ∧
        (A ∩ part c j).card = (B ∩ part c j).card := by
    obtain ⟨v, hv⟩ := card_pos.mp hj
    have hlabel := mem_part.mp (mem_inter.mp hv).2
    simpa only [hlabel] using hgood v (mem_inter.mp hv).1
  refine ⟨hd, ?_, ?_⟩
  · intro i j
    fin_cases i
    · change ((part c j).card + 1) / 2 - 1 ≤ ((A \ R) ∩ part c j).card
      by_cases hz : (R ∩ part c j).card = 0
      · have ha := hfair.large 0 j
        change ((part c j).card + 1) / 2 - 1 ≤ (A ∩ part c j).card at ha
        have := hcounts j
        omega
      · have he := (hif j (by omega)).1
        have hc := hcounts j
        have hr := hRone j
        omega
    · exact hfair.large 1 j
  · intro j
    have hn := uncovered_add_sum c ![A \ R, B] hd j
    have ho := uncovered_add_sum c ![A, B] hfair.disjoint j
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hn ho
    have hc := hcounts j
    by_cases hz : (R ∩ part c j).card = 0
    · have := hfair.covers j
      omega
    · have he := hif j (by omega)
      have hr := hRone j
      omega

/-- A set meeting every part with a label in `J` contains `d ≤ |J|` vertices with distinct labels
in `J`. -/
theorem exists_vertices_with_labels {n m : ℕ} (c : Fin n → Fin m)
    (A : Finset (Fin n)) (J : Finset (Fin m)) (hJ : ∀ j ∈ J, (A ∩ part c j).Nonempty)
    {d : ℕ} (hd : d ≤ J.card) :
    ∃ R ⊆ A, R.card = d ∧ Set.InjOn c (R : Set (Fin n)) ∧ ∀ v ∈ R, c v ∈ J := by
  classical
  let f : J → Fin n := fun j => Classical.choose (hJ j j.property)
  have hf (j : J) : f j ∈ A ∧ c (f j) = j.val := by
    have h := Classical.choose_spec (hJ j j.property)
    exact ⟨(mem_inter.mp h).1, mem_part.mp (mem_inter.mp h).2⟩
  have hinj : Function.Injective f := by
    intro j k hjk
    apply Subtype.ext
    rw [← (hf j).2, ← (hf k).2, hjk]
  let D := J.attach.image f
  have hDcard : D.card = J.card := by simp [D, card_image_of_injective _ hinj]
  have hDsub : D ⊆ A := by
    intro v hv
    obtain ⟨j, -, rfl⟩ := mem_image.mp hv
    exact (hf j).1
  have hDlabel : ∀ v ∈ D, c v ∈ J := by
    intro v hv
    obtain ⟨j, -, rfl⟩ := mem_image.mp hv
    rw [(hf j).2]
    exact j.property
  have hDinj : Set.InjOn c (D : Set (Fin n)) := by
    intro x hx y hy hxy
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    obtain ⟨k, -, rfl⟩ := mem_image.mp hy
    rw [(hf j).2, (hf k).2] at hxy
    exact congrArg f (Subtype.ext hxy)
  obtain ⟨R, hR, hc⟩ := exists_subset_card_eq (s := D) (n := d) (by omega)
  exact ⟨R, hR.trans hDsub, hc, hDinj.mono (by exact_mod_cast hR),
    fun v hv => hDlabel v (hR hv)⟩

private theorem balanced_from_ordered_padding {n m : ℕ} (c : Fin n → Fin m)
    (hpart : ∀ j, 1 ≤ (part c j).card)
    (A B : Finset (Fin (n + ∑ j, paddingSizes 2 c j)))
    (hA : IsPathStable 2 A) (hB : IsPathStable 2 B) (hd : Disjoint A B)
    (hcA : ∀ j, (A ∩ part (paddedColor c (paddingSizes 2 c)) j).card =
      (part c j).card / 2)
    (hcB : ∀ j, (B ∩ part (paddedColor c (paddingSizes 2 c)) j).card =
      (part c j).card / 2)
    (hle : (restrictTail A).card ≤ (restrictTail B).card) :
    ∃ S : Fin 2 → Finset (Fin n), (∀ i, IsPathStable 2 (S i)) ∧
      IsAlmostFairSplitting c S ∧ IsBalanced S := by
  classical
  let t := paddingSizes 2 c
  let M := ∑ j, t j
  let A₀ := restrictInitial A
  let B₀ := restrictInitial B
  have ht (j : Fin m) : t j ≤ 1 := by dsimp [t, paddingSizes]; omega
  have hsame : A.card = B.card := by
    rw [← sum_card_inter_part (paddedColor c t) A,
      ← sum_card_inter_part (paddedColor c t) B]
    exact sum_congr rfl fun j _ => (hcA j).trans (hcB j).symm
  have hAsplit := card_initial_add_tail A
  have hBsplit := card_initial_add_tail B
  have hB_le_A : B₀.card ≤ A₀.card := by dsimp [A₀, B₀]; omega
  have hdpair : ∀ i j : Fin 2, i ≠ j → Disjoint (![A, B] i) (![A, B] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hd
    · exact hd.symm
    · exact False.elim (hij rfl)
  have hspair : ∀ i : Fin 2, IsPathStable 2 (![A, B] i) := by
    intro i
    fin_cases i <;> simpa
  have hcpair : ∀ i j, (![A, B] i ∩ part (paddedColor c (paddingSizes 2 c)) j).card =
      (part c j).card / 2 := by
    intro i j
    fin_cases i <;> simp [hcA, hcB]
  have hfair : IsAlmostFairSplitting c ![A₀, B₀] := by
    have he : (fun i : Fin 2 => restrictInitial (![A, B] i)) = ![A₀, B₀] := by
      funext i
      fin_cases i <;> rfl
    rw [← he]
    exact almostFair_restrict_padding (by omega) c ![A, B] hspair hdpair hcpair
  have hAs : IsPathStable 2 A₀ := pathStable_restrictInitial hA
  have hBs : IsPathStable 2 B₀ := pathStable_restrictInitial hB
  by_cases hbalanced : A₀.card ≤ B₀.card + 1
  · refine ⟨![A₀, B₀], ?_, hfair, ?_⟩
    · intro i
      fin_cases i <;> simpa
    · intro i j
      fin_cases i <;> fin_cases j <;> simp_all
      omega
  let D : Finset (Fin M) := univ \ (restrictTail A ∪ restrictTail B)
  have hDcount : D.card + (restrictTail A).card + (restrictTail B).card = M := by
    have h := card_sdiff_add_card_eq_card
      (s := restrictTail A ∪ restrictTail B) (subset_univ _)
    rw [card_union_of_disjoint (disjoint_restrictTail hd), card_univ, Fintype.card_fin] at h
    simpa only [D, Nat.add_assoc] using h
  have hBbound := card_pathStable_two (pathStable_restrictTail hB)
  let d := A₀.card - B₀.card - 1
  have hdD : d ≤ D.card := by dsimp [d, A₀, B₀, M, t] at *; omega
  let label : Fin M → Fin m := fun v => (finSigmaFinEquiv.symm v).1
  let J := D.image label
  have hJcard : J.card = D.card := card_image_of_injective _ (paddingLabel_injective t ht)
  have hJgood (j : Fin m) (hj : j ∈ J) :
      (part c j).card = 2 * (A₀ ∩ part c j).card ∧
        (A₀ ∩ part c j).card = (B₀ ∩ part c j).card := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
    have hAv : Fin.natAdd n v ∉ A := by
      intro h
      exact (mem_sdiff.mp hv).2 (mem_union_left _ (mem_restrictTail.mpr h))
    have hBv : Fin.natAdd n v ∉ B := by
      intro h
      exact (mem_sdiff.mp hv).2 (mem_union_right _ (mem_restrictTail.mpr h))
    have hblock : paddingBlock n t (label v) = {Fin.natAdd n v} :=
      paddingBlock_eq_singleton t ht v
    have hta : (A ∩ paddingBlock n t (label v)).card = 0 := by simp [hblock, hAv]
    have htb : (B ∩ paddingBlock n t (label v)).card = 0 := by simp [hblock, hBv]
    have hlen : t (label v) = 1 := by
      have := card_paddingBlock n t (label v)
      rw [hblock, card_singleton] at this
      exact this.symm
    have ha := card_restrictInitial_inter c t A (label v)
    have hb := card_restrictInitial_inter c t B (label v)
    rw [hta, add_zero, hcA] at ha
    rw [htb, add_zero, hcB] at hb
    have hsz := padding_sizes_identity (q := 2) (by omega) c (label v)
    change (part c (label v)).card + t (label v) = _ at hsz
    rw [hlen] at hsz
    change (A₀ ∩ part c (label v)).card = _ at ha
    change (B₀ ∩ part c (label v)).card = _ at hb
    omega
  have hJnonempty : ∀ j ∈ J, (A₀ ∩ part c j).Nonempty := by
    intro j hj
    apply card_pos.mp
    have he := (hJgood j hj).1
    have hp := hpart j
    omega
  obtain ⟨R, hRA, hRcard, hRinj, hRlabel⟩ :=
    exists_vertices_with_labels c A₀ J hJnonempty (d := d) (by omega)
  have htrim := trim_fair_two c A₀ B₀ R hfair hRA hRinj
    (fun v hv => hJgood (c v) (hRlabel v hv))
  refine ⟨![A₀ \ R, B₀], ?_, htrim, ?_⟩
  · intro i
    fin_cases i
    · exact hAs.mono sdiff_subset
    · exact hBs
  · have hc : (A₀ \ R).card = A₀.card - d := by rw [card_sdiff_of_subset hRA, hRcard]
    have he : (A₀ \ R).card = B₀.card + 1 := by dsimp [d] at hc; omega
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all <;> omega

/-- The balanced two-set clause of Theorem 7.2 of arXiv:1809.03268. -/
theorem theorem_7_2_two (hχ : PathStableChromaticFormula 2) : AMConjecture 2 := by
  intro n m c hpart
  obtain ⟨S, hs, hd, hc⟩ := exact_splitting_of_chromatic (q := 2) (by omega) hχ
    (paddedColor c (paddingSizes 2 c)) (fun j => (part c j).card / 2) (fun j => by
      rw [card_part_paddedColor]
      exact padding_sizes_identity (by omega) c j)
  rcases le_total (restrictTail (S 0)).card (restrictTail (S 1)).card with hle | hle
  · exact balanced_from_ordered_padding c hpart (S 0) (S 1) (hs 0) (hs 1)
      (hd 0 1 (by decide)) (hc 0) (hc 1) hle
  · exact balanced_from_ordered_padding c hpart (S 1) (S 0) (hs 1) (hs 0)
      (hd 1 0 (by decide)) (hc 1) (hc 0) hle

/-- Conjecture 6.1 for `q = 2`, as proved in Theorem 7.2 of arXiv:1809.03268. -/
theorem amConjecture_two : AMConjecture 2 :=
  theorem_7_2_two pathStableChromaticFormula_two

/-- One splitting set: the whole vertex set. -/
theorem splitProp_one (m : ℕ) : SplitProp 1 1 m := by
  intro n c _
  refine ⟨fun _ => univ, fun _ a _ b _ hab => Nat.dist_pos_of_ne (Fin.val_injective.ne hab),
    ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ j => ?_, fun j => ?_⟩⟩
  · simp
  · simp

/-- The splitting property for two sets, from Conjecture 6.1 for `q = 2`. -/
theorem splitProp_two (m : ℕ) : SplitProp 2 2 m := by
  intro n c hpart
  obtain ⟨S, hs, hfair, -⟩ := amConjecture_two n m c hpart
  exact ⟨S, hs, hfair⟩

/-- Conjecture 7.1 of arXiv:1809.03268 for every power of two: the case `q = 2` iterated by
the first product rule of Theorem 6.6. -/
theorem amUnbalancedConjecture_two_pow (t : ℕ) : AMUnbalancedConjecture (2 ^ t) := by
  have h : ∀ m, SplitProp (2 ^ t) (2 ^ t) m := by
    induction t with
    | zero => exact splitProp_one
    | succ t ih =>
      intro m
      rw [pow_succ]
      exact theorem_6_6 (Nat.one_le_two_pow) (by omega) (ih m) (splitProp_two m)
  intro n m c hpart
  exact h m n c hpart

end FairSplittings
