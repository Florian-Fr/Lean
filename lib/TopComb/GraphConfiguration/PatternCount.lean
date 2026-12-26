module

public import TopComb.GraphConfiguration.Unordered

/-!
# The number of patterns

Every orbit of the symmetric group on the patterns contains exactly one sorted pattern, and the
sorted patterns correspond to the pairs of a choice of at most one place at every vertex and of a
number for every edge, the number of points in the middle of the edge.

## Main results

* `TopComb.Multigraph.Pattern.sum_le_sign`: the signs `(-1) ^ m` of the patterns below a given
  pattern add up to one, where `m` is the number of moving points.
* `TopComb.Multigraph.Pattern.sum_eq_factorial_mul_sum_isSorted`: a sum over all patterns is `n!`
  times the sum over the sorted patterns.
* `TopComb.Multigraph.Pattern.sortedEquiv`: the sorted patterns.
-/

@[expose] public section

noncomputable section

open Set Function

namespace TopComb.Multigraph

universe u v

variable {V : Type u} {E : Type v} {Γ : Multigraph V E} {n : ℕ}

/-- The sign of a place: `-1` for a moving point, and `1` for the other places. -/
def Place.sign : Place V E → ℤ
  | .move _ _ => -1
  | _ => 1

namespace Pattern

/-- The sign `(-1) ^ m` of a pattern, where `m` is the number of moving points. -/
def sign (p : Γ.Pattern n) : ℤ := ∏ i, (p.place i).sign

theorem sign_smul (σ : Equiv.Perm (Fin n)) (p : Γ.Pattern n) : (σ • p).sign = p.sign :=
  Equiv.prod_comp σ.symm fun i => (p.place i).sign

/-! ### The patterns below a pattern -/

/-- The pattern below `q` with given places. -/
def restrict (q : Γ.Pattern n) (a : Fin n → Place V E) (ha : ∀ i, (a i).IsFace Γ (q.place i)) :
    Γ.Pattern n where
  place := a
  lt i j := q.lt i j ∧ (a i).edge? ≠ none ∧ (a j).edge? ≠ none
  exists_edge := by
    rintro i j ⟨h, h1, h2⟩
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 h1
    obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.1 h2
    refine ⟨e, he, ?_⟩
    have h3 := (ha j).edge?_eq he'
    rw [q.edge?_of_lt h ((ha i).edge?_eq he)] at h3
    rw [he', h3]
  irrefl i h := q.irrefl i h.1
  trans i j k h h' := ⟨q.trans i j k h.1 h'.1, h.2.1, h'.2.2⟩
  total i j e hi hj hij := (q.total i j e ((ha i).edge?_eq hi) ((ha j).edge?_eq hj) hij).imp
    (fun h => ⟨h, by simp [hi], by simp [hj]⟩) fun h => ⟨h, by simp [hj], by simp [hi]⟩
  first i j e hi hj hij := by
    have h := ha i
    rw [hi] at h
    have h1 : q.place i = .move e false := by
      rcases h with h | ⟨_, _, _, h | h⟩ <;> [exact h.symm; exact absurd h (by simp);
        exact absurd h (by simp)]
    exact ⟨q.first i j e h1 ((ha j).edge?_eq hj) hij, by simp [hi, Place.edge?], by simp [hj]⟩
  last i j e hi hj hij := by
    have h := ha i
    rw [hi] at h
    have h1 : q.place i = .move e true := by
      rcases h with h | ⟨_, _, _, h | h⟩ <;> [exact h.symm; exact absurd h (by simp);
        exact absurd h (by simp)]
    exact ⟨q.last i j e h1 ((ha j).edge?_eq hj) hij, by simp [hj], by simp [hi, Place.edge?]⟩
  occ_inj i j v hi hj := q.occ_inj i j v ((ha i).occ_eq hi) ((ha j).occ_eq hj)

/-- The patterns below `q` are given by faces of the places of `q`. -/
def lowerEquiv (q : Γ.Pattern n) :
    {p // p ≤ q} ≃ ∀ i, {a : Place V E // a.IsFace Γ (q.place i)} where
  toFun p i := ⟨p.1.place i, p.2.1 i⟩
  invFun a := ⟨q.restrict (fun i => a i) fun i => (a i).2, fun i => (a i).2, fun _ _ => Iff.rfl⟩
  left_inv p := Subtype.ext (Pattern.ext rfl fun i j => (p.2.2 i j).symm)
  right_inv _ := rfl

theorem finsum_isFace_sign (b : Place V E) :
    ∑ᶠ a : {a : Place V E // a.IsFace Γ b}, a.1.sign = 1 := by
  classical
  have key : ∀ s : Finset (Place V E), (∀ a, a ∈ s ↔ a.IsFace Γ b) →
      ∑ᶠ a : {a : Place V E // a.IsFace Γ b}, a.1.sign = ∑ a ∈ s, a.sign := fun s hs => by
    let := Fintype.subtype s hs
    rw [finsum_eq_sum_of_fintype, Finset.sum_subtype s hs]
  cases b with
  | rest v =>
    rw [key {.rest v} fun a => by simp [Place.IsFace]]
    simp [Place.sign]
  | mid e =>
    rw [key {.mid e} fun a => by simp [Place.IsFace]]
    simp [Place.sign]
  | move e c =>
    rw [key {.move e c, .rest (Γ.ends e c), .mid e} fun a => ?_]
    · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      simp [Place.sign]
    · simp only [Finset.mem_insert, Finset.mem_singleton, Place.IsFace]
      refine or_congr_right ⟨fun h => ⟨e, c, rfl, h⟩, ?_⟩
      rintro ⟨_, _, h, h'⟩
      cases h
      exact h'

variable [Finite V] [Finite E]

/-- The signs of the patterns below a given pattern add up to one. -/
theorem sum_le_sign (q : Γ.Pattern n) : ∑ᶠ p : {p // p ≤ q}, p.1.sign = 1 := by
  classical
  let := Fintype.ofFinite (Place V E)
  rw [← finsum_comp_equiv q.lowerEquiv.symm, finsum_eq_sum_of_fintype]
  change ∑ a : ∀ i, {a : Place V E // a.IsFace Γ (q.place i)}, ∏ i, (a i).1.sign = 1
  have h := Finset.prod_univ_sum
    (fun i => (Finset.univ : Finset {a : Place V E // a.IsFace Γ (q.place i)})) fun _ a => a.1.sign
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact Finset.prod_eq_one fun i _ => by rw [← finsum_eq_sum_of_fintype, finsum_isFace_sign]

end Pattern

/-! ### Sorted patterns -/

/-- Numbers for the places, such that the places on one edge have consecutive numbers in their
order. -/
def Place.key [Countable V] [Countable E] : Place V E → ℕ ×ₗ ℕ
  | .rest v => toLex (0, (exists_injective_nat V).choose v)
  | .move e b => toLex ((exists_injective_nat E).choose e + 1, bif b then 2 else 0)
  | .mid e => toLex ((exists_injective_nat E).choose e + 1, 1)

theorem Place.key_injective [Countable V] [Countable E] :
    Injective (Place.key : Place V E → ℕ ×ₗ ℕ) := by
  have h1 := (exists_injective_nat V).choose_spec
  have h2 := (exists_injective_nat E).choose_spec
  intro a b h
  have h3 := congrArg (fun x => (ofLex x).1) h
  have h4 := congrArg (fun x => (ofLex x).2) h
  rcases a with v | ⟨e, c⟩ | e <;> rcases b with v' | ⟨e', c'⟩ | e'
  · exact congrArg Place.rest (h1 h4)
  · simp [Place.key] at h3
  · simp [Place.key] at h3
  · simp [Place.key] at h3
  · obtain rfl : e = e' := h2 (Nat.succ_injective h3)
    cases c <;> cases c' <;> simp_all [Place.key]
  · cases c <;> simp [Place.key] at h4
  · simp [Place.key] at h3
  · cases c' <;> simp [Place.key] at h4
  · exact congrArg Place.mid (h2 (Nat.succ_injective h3))

namespace Pattern

section Sorted

variable [Countable V] [Countable E]

theorem key_le_of_lt {p : Γ.Pattern n} {i j : Fin n} (h : p.lt i j) :
    (p.place i).key ≤ (p.place j).key := by
  obtain ⟨e, hi, hj⟩ := p.exists_edge i j h
  have hij := p.ne_of_lt h
  have key : ∀ m : ℕ, ∀ a b : ℕ, a ≤ b → toLex (m, a) ≤ (toLex (m, b) : ℕ ×ₗ ℕ) :=
    fun m a b hab => Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, hab⟩)
  cases h1 : p.place i with
  | rest v => rw [h1] at hi; cases hi
  | move e₁ b =>
    rw [h1] at hi
    cases hi
    cases b
    · cases h2 : p.place j with
      | rest v => rw [h2] at hj; cases hj
      | move e₂ c => rw [h2] at hj; cases hj; exact key _ _ _ (Nat.zero_le _)
      | mid e₂ => rw [h2] at hj; cases hj; exact key _ _ _ (Nat.zero_le _)
    · exact absurd h (p.asymm (p.last i j e h1 hj hij.symm))
  | mid e₁ =>
    rw [h1] at hi
    cases hi
    cases h2 : p.place j with
    | rest v => rw [h2] at hj; cases hj
    | move e₂ c =>
      rw [h2] at hj
      cases hj
      cases c
      · exact absurd h (p.asymm (p.first j i e h2 (by rw [h1]; rfl) hij))
      · exact key _ _ _ one_le_two
    | mid e₂ => rw [h2] at hj; cases hj; exact le_rfl

/-- Numbers for the points of a pattern that agree with the order on the edges. -/
def sortKey (p : Γ.Pattern n) (i : Fin n) : (ℕ ×ₗ ℕ) ×ₗ ℕ :=
  toLex ((p.place i).key, {j | p.lt j i}.ncard)

theorem sortKey_lt_of_lt {p : Γ.Pattern n} {i j : Fin n} (h : p.lt i j) :
    p.sortKey i < p.sortKey j := by
  refine Prod.Lex.toLex_lt_toLex.2 ((key_le_of_lt h).lt_or_eq.imp_right fun h' => ⟨h', ?_⟩)
  exact ncard_lt_ncard (ssubset_iff_of_subset (fun k hk => p.trans k i j hk h) |>.2
    ⟨i, h, p.irrefl i⟩) (toFinite _)

/-- A pattern is sorted if the numbers of the points agree with a fixed order of the places, and
with the order on every edge. -/
def IsSorted (p : Γ.Pattern n) : Prop :=
  Monotone (fun i => (p.place i).key) ∧
    ∀ i j, p.lt i j ↔ i < j ∧ ∃ e, (p.place i).edge? = some e ∧ (p.place j).edge? = some e

/-- Every pattern can be sorted. -/
theorem exists_isSorted_smul (p : Γ.Pattern n) : ∃ σ : Equiv.Perm (Fin n), (σ • p).IsSorted := by
  let σ := Tuple.sort p.sortKey
  have hm : Monotone (p.sortKey ∘ σ) := Tuple.monotone_sort _
  refine ⟨σ⁻¹, fun i j hij => ?_, fun i j => ?_⟩
  · rcases Prod.Lex.toLex_le_toLex.1 (hm hij) with h | h
    exacts [h.le, h.1.le]
  · change p.lt (σ i) (σ j) ↔ i < j ∧ ∃ e, (p.place (σ i)).edge? = some e ∧
      (p.place (σ j)).edge? = some e
    refine ⟨fun h => ⟨?_, p.exists_edge _ _ h⟩, fun ⟨h, e, hi, hj⟩ => ?_⟩
    · by_contra! hij
      exact (hm hij).not_gt (sortKey_lt_of_lt h)
    · exact (p.total _ _ e hi hj (σ.injective.ne h.ne)).resolve_right fun h' =>
        (hm h.le).not_gt (sortKey_lt_of_lt h')

/-- Sorted patterns with the same places up to the order are equal. -/
theorem IsSorted.eq {p q : Γ.Pattern n} (hp : p.IsSorted) (hq : q.IsSorted)
    (h : Finset.univ.val.map p.place = Finset.univ.val.map q.place) : p = q := by
  have h1 := congrArg (Multiset.map Place.key) h
  rw [Multiset.map_map, Multiset.map_map, Fin.univ_val_map, Fin.univ_val_map,
    Multiset.coe_eq_coe] at h1
  have h2 : p.place = q.place := funext fun i => Place.key_injective
    (congrFun (List.ofFn_injective (h1.eq_of_sortedLE hp.1.sortedLE_ofFn hq.1.sortedLE_ofFn)) i)
  exact Pattern.ext h2 fun i j => by rw [hp.2, hq.2, h2]

end Sorted

variable [Finite V] [Finite E]

omit [Finite V] [Finite E] in
/-- The symmetric group acts freely on the patterns. -/
theorem eq_one_of_smul_eq {p : Γ.Pattern n} {σ : Equiv.Perm (Fin n)} (h : σ • p = p) : σ = 1 := by
  have hl : ∀ _ : E, 2 ≤ n + 2 := fun _ => Nat.le_add_left _ _
  have h1 := (centre_mem (l := fun _ => n + 2) hl (p.edgeCount_lt_of_lt fun _ =>
    Nat.lt_add_of_pos_right zero_lt_two)).2
  have h2 := comp_mem_star σ h1
  rw [h] at h2
  exact eq_one_of_mem_star h1 h2

/-- Every pattern arises from exactly one sorted pattern, by exactly one permutation. -/
theorem bijective_smul_isSorted : Bijective
    fun x : Equiv.Perm (Fin n) × {p : Γ.Pattern n // p.IsSorted} => x.1 • x.2.1 := by
  constructor
  · rintro ⟨σ, p, hp⟩ ⟨τ, q, hq⟩ h
    change σ • p = τ • q at h
    have h1 : p = (σ⁻¹ * τ) • q := by rw [mul_smul, ← h, inv_smul_smul]
    obtain rfl := hp.eq hq (by
      conv_lhs => rw [h1]
      change Finset.univ.val.map (q.place ∘ (σ⁻¹ * τ).symm) = _
      rw [← Multiset.map_map, Multiset.map_univ_val_equiv])
    have h2 := eq_one_of_smul_eq h1.symm
    obtain rfl : σ = τ := by rwa [inv_mul_eq_one] at h2
    rfl
  · intro p
    obtain ⟨σ, hσ⟩ := p.exists_isSorted_smul
    exact ⟨(σ⁻¹, ⟨_, hσ⟩), inv_smul_smul σ p⟩

/-- The sum of an invariant function over all patterns. -/
theorem sum_eq_factorial_mul_sum_isSorted {f : Γ.Pattern n → ℤ}
    (hf : ∀ (σ : Equiv.Perm (Fin n)) p, f (σ • p) = f p) :
    ∑ᶠ p, f p = n.factorial * ∑ᶠ p : {p : Γ.Pattern n // p.IsSorted}, f p.1 := by
  classical
  let := Fintype.ofFinite (Γ.Pattern n)
  let := Fintype.ofFinite {p : Γ.Pattern n // p.IsSorted}
  rw [← finsum_comp_equiv (Equiv.ofBijective _ bijective_smul_isSorted), finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp [hf, Fintype.card_perm]

end Pattern

/-! ### The occupation numbers -/

section Occupation

variable (Γ) in
/-- **Occupation numbers**: at every vertex at most one place that occupies it, and for every edge
the number of the points in the middle. -/
abbrev Occupation : Type (max u v) :=
  (∀ v, Option {a : Place V E // a.occ Γ = some v}) × (E → ℕ)

variable [Fintype V] [Fintype E]

/-- The multiset of the places given by occupation numbers. -/
def Occupation.places (x : Γ.Occupation) : Multiset (Place V E) :=
  ∑ v, (x.1 v).elim 0 (fun a => {a.1}) + ∑ e, Multiset.replicate (x.2 e) (.mid e)

/-- The number of the points. -/
def Occupation.size (x : Γ.Occupation) : ℕ :=
  ∑ v, (x.1 v).elim 0 (fun _ => 1) + ∑ e, x.2 e

theorem Occupation.card_places (x : Γ.Occupation) : x.places.card = x.size := by
  rw [places, size, Multiset.card_add, Multiset.card_sum, Multiset.card_sum]
  simp only [Multiset.card_replicate]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  cases x.1 v <;> rfl

open Classical in
theorem Occupation.count_mid (x : Γ.Occupation) (e : E) : x.places.count (.mid e) = x.2 e := by
  rw [places, Multiset.count_add, Multiset.count_sum', Multiset.count_sum',
    Finset.sum_eq_zero fun v _ => ?_, zero_add]
  · simp [Multiset.count_replicate, Finset.sum_ite_eq']
  · cases h : x.1 v with
    | none => rfl
    | some a =>
      refine Multiset.count_eq_zero.2 fun h' => ?_
      have h1 := a.2
      rw [← Multiset.mem_singleton.1 h'] at h1
      cases h1

open Classical in
theorem Occupation.count_of_occ (x : Γ.Occupation) {a : Place V E} {v : V}
    (h : a.occ Γ = some v) : x.places.count a = if x.1 v = some ⟨a, h⟩ then 1 else 0 := by
  rw [places, Multiset.count_add, Multiset.count_sum', Multiset.count_sum',
    Finset.sum_eq_zero (s := (Finset.univ : Finset E)) fun e _ => ?_, add_zero,
    Finset.sum_eq_single v]
  · cases h' : x.1 v with
    | none => simp
    | some b =>
      by_cases hab : b.1 = a
      · obtain ⟨b, hb⟩ := b
        obtain rfl : b = a := hab
        simp
      · rw [ite_eq_right fun h'' => hab (congrArg Subtype.val (Option.some_injective _ h''))]
        exact Multiset.count_eq_zero.2 fun h'' => hab (Multiset.mem_singleton.1 h'').symm
  · intro w _ hw
    cases h' : x.1 w with
    | none => rfl
    | some b =>
      refine Multiset.count_eq_zero.2 fun h'' => hw ?_
      have h1 := b.2
      rw [← Multiset.mem_singleton.1 h'', h] at h1
      exact (Option.some_injective _ h1).symm
  · simp
  · refine Multiset.count_eq_zero.2 fun h' => ?_
    rw [Multiset.eq_of_mem_replicate h'] at h
    cases h

theorem Occupation.places_injective : Injective (Occupation.places (Γ := Γ)) := by
  classical
  intro x y h
  refine Prod.ext (funext fun v => Option.ext fun a => ?_) (funext fun e => ?_)
  · have h1 := x.count_of_occ a.2
    rw [h, y.count_of_occ a.2] at h1
    by_cases h2 : x.1 v = some a <;> by_cases h3 : y.1 v = some a <;> simp_all
  · rw [← x.count_mid, h, y.count_mid]

end Occupation

namespace Pattern

variable [Fintype V] [Fintype E]

/-- The places of every pattern are given by occupation numbers. -/
theorem exists_occupation (p : Γ.Pattern n) :
    ∃ x : Γ.Occupation, x.places = Finset.univ.val.map p.place := by
  classical
  let x : Γ.Occupation :=
    (fun v => if h : ∃ i, (p.place i).occ Γ = some v then some ⟨_, h.choose_spec⟩ else none,
      fun e => (Finset.univ.filter fun i => p.place i = .mid e).card)
  have hc : ∀ a, (Finset.univ.val.map p.place).count a =
      (Finset.univ.filter fun i => p.place i = a).card := fun a => by
    rw [Multiset.count_map]
    simp only [eq_comm (a := a)]
    rfl
  refine ⟨x, Multiset.ext.2 fun a => ?_⟩
  rw [hc]
  have hocc : ∀ v, (h : a.occ Γ = some v) →
      x.places.count a = (Finset.univ.filter fun i => p.place i = a).card := by
    intro v h
    rw [x.count_of_occ h]
    by_cases h1 : ∃ i, (p.place i).occ Γ = some v
    · have h2 : x.1 v = some ⟨_, h1.choose_spec⟩ := dite_eq_left h1
      rw [h2]
      by_cases h3 : p.place h1.choose = a
      · rw [ite_eq_left (by simp [h3]), eq_comm, Finset.card_eq_one]
        refine ⟨h1.choose, Finset.ext fun i => ?_⟩
        rw [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun hi => p.occ_inj i _ v (by rw [hi.2, h]) h1.choose_spec, ?_⟩
        rintro rfl
        exact ⟨Finset.mem_univ _, h3⟩
      · rw [ite_eq_right (by simp [h3]), eq_comm, Finset.card_eq_zero]
        refine Finset.filter_eq_empty_iff.2 fun i _ hi => h3 ?_
        rw [p.occ_inj _ i v h1.choose_spec (by rw [hi, h]), hi]
    · have h2 : x.1 v = none := dite_eq_right h1
      rw [h2, ite_eq_right (by simp), eq_comm, Finset.card_eq_zero]
      exact Finset.filter_eq_empty_iff.2 fun i _ hi => h1 ⟨i, by rw [hi, h]⟩
  cases a with
  | rest v => exact hocc v rfl
  | move e b => exact hocc _ rfl
  | mid e => rw [x.count_mid]

/-- All occupation numbers belong to sorted patterns. -/
theorem exists_isSorted_of_occupation (x : Γ.Occupation) (hx : x.size = n) :
    ∃ p : Γ.Pattern n, p.IsSorted ∧ Finset.univ.val.map p.place = x.places := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : Fin n → Place V E, Finset.univ.val.map a = x.places := by
    obtain rfl : x.places.toList.length = n := by rw [Multiset.length_toList, x.card_places, hx]
    refine ⟨x.places.toList.get, ?_⟩
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  let σ := Tuple.sort fun i => (a i).key
  have hm : Monotone fun i => (a (σ i)).key := Tuple.monotone_sort fun i => (a i).key
  set b : Fin n → Place V E := a ∘ σ with hb
  have hb' : Finset.univ.val.map b = x.places := by
    rw [← ha, hb, ← Multiset.map_map]
    congr 1
    exact congrArg Finset.val (Finset.map_univ_equiv σ)
  have hcount : ∀ i, 1 ≤ x.places.count (b i) := fun i => by
    rw [← hb']
    exact Multiset.one_le_count_iff_mem.2 (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  have hinj : ∀ i j v, (b i).occ Γ = some v → (b j).occ Γ = some v → i = j := by
    intro i j v hi hj
    have h1 := hcount i
    have h2 := hcount j
    rw [x.count_of_occ hi] at h1
    rw [x.count_of_occ hj] at h2
    have h3 : x.1 v = some ⟨b i, hi⟩ := by
      by_contra h
      rw [ite_eq_right h] at h1
      omega
    have h4 : x.1 v = some ⟨b j, hj⟩ := by
      by_contra h
      rw [ite_eq_right h] at h2
      omega
    have h5 : b i = b j := congrArg Subtype.val (Option.some_injective _ (h3.symm.trans h4))
    by_contra hij
    have h6 : (Finset.univ.filter fun k => b i = b k).card ≤ 1 := by
      have h7 := x.count_of_occ hi
      rw [← hb', Multiset.count_map] at h7
      change Multiset.card (Finset.univ.filter fun k => b i = b k).val ≤ 1
      rw [Finset.filter_val, h7]
      split_ifs
      exact le_rfl
    exact hij (Finset.card_le_one.1 h6 i (by simp) j (by simp [h5]))
  have key : ∀ m : ℕ, ∀ c d : ℕ, toLex (m, c) ≤ (toLex (m, d) : ℕ ×ₗ ℕ) → c ≤ d :=
    fun m c d h => ((Prod.Lex.toLex_le_toLex.1 h).resolve_left (lt_irrefl _)).2
  let p : Γ.Pattern n :=
    { place := b
      lt := fun i j => i < j ∧ ∃ e, (b i).edge? = some e ∧ (b j).edge? = some e
      exists_edge := fun _ _ h => h.2
      irrefl := fun _ h => lt_irrefl _ h.1
      trans := fun i j k h h' => by
        obtain ⟨e, h1, h2⟩ := h.2
        obtain ⟨e', h3, h4⟩ := h'.2
        obtain rfl : e = e' := Option.some_injective _ (h2.symm.trans h3)
        exact ⟨h.1.trans h'.1, e, h1, h4⟩
      total := fun i j e hi hj hij =>
        hij.lt_or_gt.imp (fun h => ⟨h, e, hi, hj⟩) fun h => ⟨h, e, hj, hi⟩
      first := fun i j e hi hj hij => by
        refine ⟨not_le.1 fun h => ?_, e, by rw [hi]; rfl, hj⟩
        have h1 : (b j).key ≤ (b i).key := hm h
        rw [hi] at h1
        cases hj' : b j with
        | rest v => rw [hj'] at hj; cases hj
        | move e' c =>
          rw [hj'] at hj h1
          cases hj
          have h2 := key _ _ _ h1
          cases c
          · exact hij (hinj j i _ (by rw [hj']; rfl) (by rw [hi]; rfl))
          · simp at h2
        | mid e' =>
          rw [hj'] at hj h1
          cases hj
          have h2 := key _ _ _ h1
          simp at h2
      last := fun i j e hi hj hij => by
        refine ⟨not_le.1 fun h => ?_, e, hj, by rw [hi]; rfl⟩
        have h1 : (b i).key ≤ (b j).key := hm h
        rw [hi] at h1
        cases hj' : b j with
        | rest v => rw [hj'] at hj; cases hj
        | move e' c =>
          rw [hj'] at hj h1
          cases hj
          have h2 := key _ _ _ h1
          cases c
          · simp at h2
          · exact hij (hinj j i _ (by rw [hj']; rfl) (by rw [hi]; rfl))
        | mid e' =>
          rw [hj'] at hj h1
          cases hj
          have h2 := key _ _ _ h1
          simp at h2
      occ_inj := hinj }
  exact ⟨p, ⟨hm, fun _ _ => Iff.rfl⟩, hb'⟩

/-- **The sorted patterns correspond to the occupation numbers.** -/
def sortedEquiv (Γ : Multigraph V E) (n : ℕ) :
    {x : Γ.Occupation // x.size = n} ≃ {p : Γ.Pattern n // p.IsSorted} :=
  Equiv.ofBijective (fun x => ⟨_, (exists_isSorted_of_occupation x.1 x.2).choose_spec.1⟩) <| by
    constructor
    · intro x y h
      refine Subtype.ext (Occupation.places_injective ?_)
      rw [← (exists_isSorted_of_occupation x.1 x.2).choose_spec.2,
        ← (exists_isSorted_of_occupation y.1 y.2).choose_spec.2]
      exact congrArg (fun p : {p : Γ.Pattern n // p.IsSorted} => Finset.univ.val.map p.1.place) h
    · rintro ⟨p, hp⟩
      obtain ⟨x, hx⟩ := p.exists_occupation
      have hn : x.size = n := by rw [← x.card_places, hx]; simp
      refine ⟨⟨x, hn⟩, Subtype.ext ?_⟩
      have h := (exists_isSorted_of_occupation x hn).choose_spec
      exact h.1.eq hp (h.2.trans hx)

theorem map_place_sortedEquiv (x : {x : Γ.Occupation // x.size = n}) :
    Finset.univ.val.map (sortedEquiv Γ n x).1.place = x.1.places :=
  (exists_isSorted_of_occupation x.1 x.2).choose_spec.2

omit [Fintype V] [Fintype E] in
theorem prod_map_sign_sum {ι : Type*} (t : Finset ι) (f : ι → Multiset (Place V E)) :
    ((∑ i ∈ t, f i).map Place.sign).prod = ∏ i ∈ t, ((f i).map Place.sign).prod := by
  rw [← Multiset.prod_sum]
  exact congrArg Multiset.prod (map_sum (Multiset.mapAddMonoidHom Place.sign) f t)

/-- The sign of a sorted pattern. -/
theorem sign_sortedEquiv (x : {x : Γ.Occupation // x.size = n}) :
    (sortedEquiv Γ n x).1.sign = ∏ v, (x.1.1 v).elim 1 fun a => a.1.sign := by
  have h1 : (sortedEquiv Γ n x).1.sign = (x.1.places.map Place.sign).prod := by
    rw [← map_place_sortedEquiv, Multiset.map_map]
    rfl
  rw [h1, Occupation.places, Multiset.map_add, Multiset.prod_add, prod_map_sign_sum,
    prod_map_sign_sum,
    Finset.prod_eq_one (s := (Finset.univ : Finset E)) fun e _ => by simp [Place.sign], mul_one]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases x.1.1 v <;> simp

end Pattern

end TopComb.Multigraph
