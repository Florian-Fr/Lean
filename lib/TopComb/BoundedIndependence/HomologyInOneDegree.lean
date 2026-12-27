module

public import TopComb.CohenMacaulay.TopHomology
public import TopComb.Simplicial.Homology.FlagVanishing
public import TopComb.Simplicial.Homology.Join
public import TopComb.Leray.VertexSequence

/-!
# Complexes with homology in one degree

Let `S` be a simplicial complex on a finite vertex set whose reduced homology over a field vanishes
in all degrees except possibly `d`. Then `(-1)^(d + 1) dim H̃_d(S) = ∑_{s ∈ S} (-1)^|s|`, where the
sum contains the empty face (`TopComb.BoundedIndependence.finrank_redHom_of_forall_ne`).

`TopComb.BoundedIndependence.acyc_unionOfSimplices` gives such complexes: unions of simplices of
which any `r` have a common vertex and any `r + 1` have none.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray TopComb.SetChain

namespace TopComb.BoundedIndependence

variable {V : Type*} [LinearOrder V] {K : Type*} [Field K] {S : Set (Finset V)}

/-- The dimensions of the homology, of the boundaries, and of the cycles. -/
theorem finrank_redHom_add_finrank_map (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hfin : S.Finite) (d : ℕ) :
    Module.finrank K (RedHom K S d) +
      Module.finrank K ((Finsupp.supported K K (faces S (d + 2))).map (bd K)) =
        Module.finrank K (cyclesOfCard K S (d + 1)) := by
  have hf : ∀ j, Module.Finite K (Finsupp.supported K K (faces S j)) := fun j => by
    have := (hfin.subset fun s (hs : s ∈ faces S j) => hs.1).to_subtype
    exact Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  have := hf (d + 1)
  have : Module.Finite K (cycles K S d) :=
    Submodule.finiteDimensional_of_le (S₂ := Finsupp.supported K K (faces S (d + 1))) inf_le_left
  have h1 := finrank_map_add_finrank_inf_ker (cycles K S d) (boundaries K S d).mkQ
  have h2 : boundaries K S d ≤ cycles K S d := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨supp_bd K hS hy, bd_bd K y⟩
  rw [Submodule.ker_mkQ, inf_eq_right.2 h2] at h1
  exact h1

omit [LinearOrder V] in
/-- An alternating sum of the numbers of faces with a given number of vertices. -/
theorem sum_neg_one_pow_mul_ncard_faces [Fintype V] [DecidablePred (· ∈ S)] {N : ℕ}
    (hN : ∀ s ∈ S, #s ≤ N) : ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (faces S i).ncard =
      ∑ s : Finset V with s ∈ S, (-1 : ℤ) ^ #s := by
  rw [← sum_fiberwise_of_maps_to (t := range (N + 1)) (g := card) fun s hs =>
    mem_range.2 (Nat.lt_succ_of_le (hN s (mem_filter.1 hs).2))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], sum_const, nsmul_eq_mul, mul_comm,
    ← Set.ncard_coe_finset]
  congr 3
  ext s
  simp [faces]

/-- **Homology in one degree.** If the reduced homology of a finite complex `S` over a field
vanishes in all degrees except possibly `d`, then `(-1)^(d + 1) dim H̃_d(S) = ∑_{s ∈ S} (-1)^|s|`.
Here `Acyc K S j` is the vanishing of the homology in degree `j - 1`, for all `j ≥ 0`. -/
theorem finrank_redHom_of_forall_ne [Fintype V] [DecidablePred (· ∈ S)]
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {d : ℕ} (h : ∀ j, j ≠ d + 1 → Acyc K S j) :
    (-1 : ℤ) ^ (d + 1) * Module.finrank K (RedHom K S d) =
      ∑ s : Finset V with s ∈ S, (-1 : ℤ) ^ #s := by
  have hfin : S.Finite := S.toFinite
  -- the alternating sums up to the numbers `d + 2 + n`
  have key : ∀ n, (-1 : ℤ) ^ (d + 2 + n) * Module.finrank K (cyclesOfCard K S (d + 2 + n)) =
      ∑ i ∈ range (d + 2 + n + 1), (-1 : ℤ) ^ i * (faces S i).ncard -
        (-1) ^ (d + 1) * Module.finrank K (RedHom K S d) := by
    intro n
    induction n with
    | zero =>
      have h1 := finrank_cyclesOfCard (k := K) hS hfin (n := d + 1) fun j hj => h j hj.ne
      have h2 := finrank_redHom_add_finrank_map (K := K) hS hfin d
      have h3 : Module.finrank K ((Finsupp.supported K K (faces S (d + 2))).map (bd K)) +
          Module.finrank K (cyclesOfCard K S (d + 2)) = (faces S (d + 2)).ncard := by
        have := (hfin.subset fun s (hs : s ∈ faces S (d + 2)) => hs.1).to_subtype
        have : Module.Finite K (Finsupp.supported K K (faces S (d + 2))) :=
          Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
        rw [← finrank_supported (k := K)]
        exact finrank_map_add_finrank_inf_ker _ _
      rw [Nat.add_zero, sum_range_succ, ← h1, ← h3, ← h2, pow_succ _ (d + 1)]
      push_cast
      ring
    | succ n ih =>
      have h1 := finrank_cyclesOfCard_succ (k := K) hS (j := d + 2 + n)
        (hfin.subset fun s hs => hs.1) (h _ (by omega))
      rw [← Nat.add_assoc, sum_range_succ, ← h1, pow_succ]
      push_cast
      linear_combination ih
  -- there are no faces with more than `|V|` vertices
  have h1 : faces S (d + 2 + Fintype.card V) = ∅ := Set.eq_empty_of_forall_notMem fun s hs => by
    have := card_le_univ s
    rw [hs.2] at this
    omega
  have h2 : cyclesOfCard K S (d + 2 + Fintype.card V) = ⊥ := by
    rw [cyclesOfCard, h1, Finsupp.supported_empty, bot_inf_eq]
  have h3 := key (Fintype.card V)
  rw [h2, finrank_bot, Nat.cast_zero, mul_zero, sum_neg_one_pow_mul_ncard_faces fun s _ =>
    (card_le_univ s).trans (by omega)] at h3
  linear_combination h3

/-! ### Unions of simplices -/

/-- The union of the simplices on the sets `F i`, `i ∈ s`. -/
def unionOfSimplices {ι : Type*} (s : Finset ι) (F : ι → Finset V) : Set (Finset V) :=
  {σ | ∃ i ∈ s, σ ⊆ F i}

/-- **Unions of simplices with homology in one degree.** Let `F i`, `i ∈ s`, be sets such that at
most `r` of them have a common element, and at least `r + 1` of them do not. Then the homology of
the union of the simplices on the sets `F i` vanishes in all degrees except possibly `r - 1`. -/
theorem acyc_unionOfSimplices [Fintype V] (R : Type*) [CommRing R] {ι : Type*} {s : Finset ι}
    {F : ι → Finset V} {r : ℕ} (h1 : ∀ T ⊆ s, T.Nonempty → #T ≤ r → ∃ x, ∀ i ∈ T, x ∈ F i)
    (h2 : ∀ T ⊆ s, #T = r + 1 → ∀ x, ∃ i ∈ T, x ∉ F i) {n : ℕ} (hn : n ≠ r) :
    Acyc R (unionOfSimplices s F) n := by
  classical
  induction s using Finset.induction_on generalizing F r n with
  | empty => exact acyc_of_card_ne fun σ ⟨i, hi, _⟩ => absurd hi (notMem_empty i)
  | insert j s hj ih =>
    rcases r with _ | r
    · -- all sets are empty
      refine acyc_of_card_ne fun σ hσ h => hn ?_
      obtain ⟨i, hi, hσi⟩ := hσ
      rw [← h, card_eq_zero, eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨i', hi', hx'⟩ := h2 {i} (singleton_subset_iff.2 hi) (by simp) x
      exact hx' (mem_singleton.1 hi' ▸ hσi hx)
    obtain ⟨v, hv⟩ := h1 {j} (singleton_subset_iff.2 (mem_insert_self j s)) (singleton_nonempty j)
      (by simp)
    have hv := hv j (mem_singleton_self j)
    have hsimplex : ∀ m, Acyc R {σ | σ ⊆ F j} m := fun m =>
      acyc_of_cone R (v := v) (fun σ hσ => insert_subset hv hσ) m
    have hunion : unionOfSimplices (insert j s) F = unionOfSimplices s F ∪ {σ | σ ⊆ F j} := by
      ext σ
      simp only [unionOfSimplices, mem_insert, exists_eq_or_imp, Set.mem_ofPred_eq, Set.mem_union]
      exact or_comm
    have hdown : ∀ σ ∈ unionOfSimplices s F, ∀ τ ⊆ σ, τ ∈ unionOfSimplices s F :=
      fun σ ⟨i, hi, hσ⟩ τ hτ => ⟨i, hi, hτ.trans hσ⟩
    rcases n with _ | n
    · -- the empty face is the boundary of a vertex
      intro z hz _
      have hz' : z = Finsupp.single ∅ (z ∅) := by
        ext t
        by_cases ht : t = ∅
        · rw [ht, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne ht]
          by_contra h
          exact ht (card_eq_zero.1 ((supp_iff R).1 hz t h).2)
      obtain ⟨y, hy, hyz⟩ := hsimplex 0 z ((supp_iff R).2 fun t ht =>
        have h3 := ((supp_iff R).1 hz t ht).2
        ⟨(card_eq_zero.1 h3 ▸ empty_subset _ : t ⊆ F j), h3⟩)
        (by rw [hz', bd_single]; simp [bdFace])
      refine ⟨y, (supp_iff R).2 fun t ht => ?_, hyz⟩
      have h3 := (supp_iff R).1 hy t ht
      exact ⟨⟨j, mem_insert_self j s, h3.1⟩, h3.2⟩
    rw [hunion]
    refine acyc_union R hdown (fun σ hσ τ hτ => hτ.trans hσ) (ih
      (fun T hT => h1 T (hT.trans (subset_insert j s)))
      (fun T hT => h2 T (hT.trans (subset_insert j s))) hn) (hsimplex _) ?_
    rw [show unionOfSimplices s F ∩ {σ | σ ⊆ F j} = unionOfSimplices s fun i => F i ∩ F j from
      Set.ext fun σ => ⟨fun ⟨⟨i, hi, h⟩, h'⟩ => ⟨i, hi, subset_inter h h'⟩, fun ⟨i, hi, h⟩ =>
        ⟨⟨i, hi, h.trans inter_subset_left⟩, h.trans inter_subset_right⟩⟩]
    refine ih (r := r) (fun T hT _ hTr => ?_) (fun T hT hTr x => ?_) (by omega)
    · obtain ⟨x, hx⟩ := h1 (insert j T) (insert_subset_insert j hT) (insert_nonempty j T)
        ((card_insert_le j T).trans (by omega))
      exact ⟨x, fun i hi => mem_inter.2 ⟨hx i (mem_insert_of_mem hi), hx j (mem_insert_self j T)⟩⟩
    · obtain ⟨i, hi, hx⟩ := h2 (insert j T) (insert_subset_insert j hT)
        (by rw [card_insert_of_notMem fun h => hj (hT h), hTr]) x
      rcases mem_insert.1 hi with rfl | hi
      · obtain ⟨i', hi'⟩ := card_pos.1 (show 0 < #T by omega)
        exact ⟨i', hi', fun h => hx (mem_inter.1 h).2⟩
      · exact ⟨i, hi, fun h => hx (mem_inter.1 h).1⟩

end TopComb.BoundedIndependence
