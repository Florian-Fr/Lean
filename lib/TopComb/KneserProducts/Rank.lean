module

public import TopComb.KneserProducts.Prime
public import TopComb.KneserProducts.Threshold

@[expose] public section

/-!
# The alternation bound for arbitrary ranks

For rank `p q`, first force a monochromatic `q`-matching in the restrictions
given by a tuple of threshold sets. Color such tuples by the resulting color
and take a monochromatic `p`-matching of them. The disjointness of the outer
sets allows the inner matchings to be combined.
-/

noncomputable section

namespace TopComb.KneserProducts

open Finset

variable {ι : Type} {X : ι → Type} {r p q c : ℕ}

/-- Monochromatic matchings forced by the ordered alternation estimates. -/
def Forces (ι : Type) (r c : ℕ) : Prop :=
  ∀ (X : ι → Type) [∀ i, Fintype (X i)] [∀ i, LinearOrder (X i)]
    (F : Families X), (∀ i, ∅ ∉ F i) →
    (∀ i, (r - 1) * c < Fintype.card (X i) - orderAlternation r 0 (F i)) →
    ∀ f : Tuple X → ℕ, (∀ x, Member F x → f x < c) →
      ∃ z : Fin r → Tuple X, (∀ j, Member F (z j)) ∧ Matching z ∧ ∀ j k, f (z j) = f (z k)

lemma forces_prime [Fintype ι] [Nonempty ι] (hp : p.Prime) : Forces ι p c := by
  classical
  intro X _ _ F ne gap f lt
  have hr := hp.two_le
  by_cases hc : c = 0
  · have m (i) : ∃ s, s ∈ F i := by
      by_contra! h
      have e := Set.eq_empty_iff_forall_notMem.mpr h
      exact not_familyColorable_of_orderAlternation hr (by simpa using gap i :
        (p - 1) * (c - 0) < Fintype.card (X i) - orderAlternation p 0 (F i))
        (by rw [e]; exact familyColorable_empty (by omega))
    choose x hx using m
    exact ((Nat.not_lt_zero _) (hc ▸ lt x hx)).elim
  by_cases h : c = 1
  · have m (i) : ∃ z : Fin p → Finset (X i), (∀ j, z j ∈ F i) ∧ Separate z := by
      have fail : ¬FamilyColorable p c (F i) :=
        not_familyColorable_of_orderAlternation (m := 0) hr (by simpa using gap i)
      obtain ⟨z, mem, dis, _⟩ := not_familyColorable_iff.mp fail (fun _ => 0)
        (fun _ _ => by omega)
      exact ⟨z, mem, dis⟩
    choose z mem dis using m
    let w : Fin p → Tuple X := fun j i => z i j
    have ok (j) : Member F (w j) := fun i => mem i j
    refine ⟨w, ok, fun j k e i => dis i j k e, fun j k => ?_⟩
    have := lt _ (ok j)
    have := lt _ (ok k)
    omega
  by_contra bad
  have prop : Proper p c F f := by
    refine ⟨lt, fun z mem dis => ?_⟩
    by_contra! eq
    exact bad ⟨z, mem, dis, eq⟩
  have pos : 0 < Fintype.card (Sigma X) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have gi := gap i
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (X i))
    exact Fintype.card_pos_iff.mpr ⟨⟨i, x⟩⟩
  obtain ⟨N, hn⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
  let _ : Fact p.Prime := ⟨hp⟩
  exact prime_contradiction hn (by omega : 0 < t) gap prop

lemma Forces.local_matching [∀ i, Fintype (X i)] [∀ i, LinearOrder (X i)]
    (force : Forces ι q c) {F : Families X} (ne : ∀ i, ∅ ∉ F i)
    (f : Tuple X → ℕ) (lt : ∀ x, Member F x → f x < c)
    {U : Tuple X} (m : Member (fun i => threshold q c (F i)) U) :
    ∃ z : Fin q → Tuple X, (∀ j, Member F (z j)) ∧ (∀ j i, z j i ⊆ U i) ∧
      Matching z ∧ ∀ j k, f (z j) = f (z k) := by
  classical
  let Y := fun i => Fin (U i).card
  let e := fun i => (U i).orderEmbOfFin rfl
  let H : Families Y := fun i => {s | s.map (e i).toEmbedding ∈ F i}
  let lift : Tuple Y → Tuple X := fun s i => (s i).map (e i).toEmbedding
  have empty : ∀ i, ∅ ∉ H i := fun i h => ne i (by simpa [H] using h)
  have gap (i) : (q - 1) * c < Fintype.card (Y i) - orderAlternation q 0 (H i) := by
    have b := orderAlternation_comap_le (r := q) (m := 0) (F := F i) (e i)
      (fun b => (U i).orderEmbOfFin_mem rfl b)
    rw [show Fintype.card (Y i) = (U i).card from Fintype.card_fin _]
    exact lt_of_lt_of_le (m i) (Nat.sub_le_sub_left b _)
  obtain ⟨z, mem, dis, eq⟩ := force Y H empty gap (fun s => f (lift s))
    (fun x h => lt _ h)
  refine ⟨fun j => lift (z j), mem, ?_, ?_, eq⟩
  · intro j i x hx
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact (U i).orderEmbOfFin_mem rfl y
  · intro j k h i
    exact (disjoint_map (e i).toEmbedding).mpr (dis j k h i)

lemma Forces.mul (a : Forces ι p c) (b : Forces ι q c) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Forces ι (p * q) c := by
  classical
  intro X _ _ F ne gap f lt
  let T : Families X := fun i => threshold q c (F i)
  have tg (i) := threshold_gap hp hq (ne i) (gap i)
  choose! z mem sub dis eq using fun U (h : Member T U) => b.local_matching ne f lt h
  let j : Fin q := ⟨0, by omega⟩
  let g := fun U => f (z U j)
  obtain ⟨A, ma, da, ea⟩ := a X T (fun _ => threshold_empty) tg g
    (fun U h => lt _ (mem U h j))
  let w := flatten fun i => z (A i)
  refine ⟨w, fun u => mem _ (ma _) _, ?_, ?_⟩
  · intro u v h i
    exact flatten_separate (A := fun l => A l i) (B := fun l j => z (A l) j i)
      (fun x y ne => da x y ne i) (fun x y => sub _ (ma x) y i)
      (fun l x y ne => dis _ (ma l) x y ne i) u v h
  · intro u v
    let i := finProdFinEquiv.symm u
    let k := finProdFinEquiv.symm v
    exact (eq _ (ma i.1) i.2 j).trans ((ea i.1 k.1).trans (eq _ (ma k.1) j k.2))

theorem forces [Fintype ι] [Nonempty ι] (hr : 2 ≤ r) : Forces ι r c := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases h : r.Prime
    · exact forces_prime h
    obtain ⟨p, ⟨q, rfl⟩, hp, lt⟩ := Nat.exists_dvd_of_not_prime2 hr h
    have hq : 2 ≤ q := by
      by_contra! hq
      interval_cases q <;> omega
    exact (ih p lt hp).mul (ih q (by nlinarith) hq) hp hq

/-- Ordered and unordered alternation estimates for every number of factors. -/
theorem Proper.alternation [Fintype ι] [Nonempty ι] [∀ i, Fintype (X i)] {F : Families X}
    {f : Tuple X → ℕ} (col : Proper r c F f) (hr : 2 ≤ r) (ne : ∀ i, ∅ ∉ F i) :
    ∃ i, Fintype.card (X i) - alternationNumber r 0 (F i) ≤ (r - 1) * c := by
  classical
  by_contra! bad
  choose inst small using fun i => exists_linearOrder_orderAlternation_le r 0 (F i)
  let _ : ∀ i, LinearOrder (X i) := inst
  obtain ⟨z, mem, dis, eq⟩ := forces hr X F ne (fun i =>
    (bad i).trans_le (Nat.sub_le_sub_left (small i) _)) f col.lt
  obtain ⟨j, k, diff⟩ := col.diff z mem dis
  exact diff (eq j k)

end TopComb.KneserProducts
