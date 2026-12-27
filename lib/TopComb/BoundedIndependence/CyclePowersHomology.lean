module

public import TopComb.BoundedIndependence.CyclePowers
public import TopComb.CohenMacaulay.TopHomology
public import TopComb.ColorfulCaratheodory.Connectivity
public import TopComb.Leray.AlexanderDual
public import TopComb.Simplicial.Homology.RedHomVanishing

/-!
# Joins of boundaries of simplices and the homology for powers of cycles

Let a finite set `V` be partitioned into classes with `n` elements each. The sets that contain no
class form the join of the boundaries of the simplices on the classes. This is a sphere of dimension
`c (n - 1) - 1`, where `c` is the number of classes. This file computes its reduced homology over a
field. For the `r`-th power `G` of the cycle with `(r + 1) n` vertices, the complex `Iₙ(G)` has this
form with `c = r + 1`.

* `TopComb.BoundedIndependence.classComplex p`: the sets that contain no fibre of `p`;
* `TopComb.BoundedIndependence.acyc_classComplex`: the homology vanishes in low degrees;
* `TopComb.BoundedIndependence.finrank_redHom_classComplex`: the dimensions of the homology;
* `TopComb.BoundedIndependence.finrank_redHom_cyclePower`: **the homology of `Iₙ(G)` for powers of
  cycles is that of a sphere of dimension `(r + 1) (n - 1) - 1`**.

## References

* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605,
  Proposition 7.1.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray TopComb.SetChain

namespace TopComb.BoundedIndependence

variable {V κ : Type*} [Fintype V] [DecidableEq κ]

/-- The complex of the sets that contain no fibre of the map `p`. -/
def classComplex (p : V → κ) : Set (Finset V) := {s | ∀ i, ¬ ({x | p x = i} : Finset V) ⊆ s}

theorem isLowerSet_classComplex (p : V → κ) : IsLowerSet (classComplex p) :=
  fun _ _ hba ha i h => ha i (h.trans hba)

variable [Fintype κ] {p : V → κ} {n : ℕ}

theorem card_le_of_mem_classComplex (hp : ∀ i, #{x | p x = i} = n) {s : Finset V}
    (hs : s ∈ classComplex p) : #s ≤ Fintype.card κ * (n - 1) := by
  rw [card_eq_sum_card_fiberwise (f := p) (t := univ) fun x _ => mem_coe.2 (mem_univ _)]
  refine (sum_le_card_nsmul univ _ (n - 1) fun i _ => ?_).trans
    (by rw [card_univ, smul_eq_mul])
  have h1 : ({x ∈ s | p x = i} : Finset V) ⊂ ({x | p x = i} : Finset V) := by
    refine ⟨filter_subset_filter _ (subset_univ s), fun h => hs i fun x hx => ?_⟩
    exact (mem_filter.1 (h hx)).1
  have h2 := card_lt_card h1
  rw [hp] at h2
  omega

omit [Fintype V] in
/-- The sum of the signs `(-1)^|s|` of the proper subsets `s` of a set with `m + 1` elements. -/
theorem sum_ssubsets_neg_one_pow_card [DecidableEq V] {C : Finset V} {m : ℕ} (hC : #C = m + 1) :
    ∑ s ∈ C.ssubsets, (-1 : ℤ) ^ #s = (-1) ^ m := by
  have h := sum_powerset_neg_one_pow_card_of_nonempty (x := C) (card_pos.1 (by omega))
  have h1 : ∑ s ∈ C.ssubsets, (-1 : ℤ) ^ #s + (-1) ^ #C = ∑ s ∈ C.powerset, (-1 : ℤ) ^ #s :=
    sum_erase_add _ _ (mem_powerset_self C)
  rw [h, hC, pow_succ] at h1
  linarith

open Classical in
/-- The sum of the signs `(-1)^|s|` over the faces of the complex is a product over the classes. -/
theorem sum_classComplex_neg_one_pow_card (hp : ∀ i, #{x | p x = i} = n + 1) :
    ∑ s : Finset V with s ∈ classComplex p, (-1 : ℤ) ^ #s = (-1) ^ (Fintype.card κ * n) := by
  have h1 : ∏ i : κ, ∑ s ∈ ({x | p x = i} : Finset V).ssubsets, (-1 : ℤ) ^ #s =
      (-1) ^ (Fintype.card κ * n) := by
    rw [prod_congr rfl fun i _ => sum_ssubsets_neg_one_pow_card (hp i), prod_const, card_univ,
      ← pow_mul, mul_comm]
  rw [← h1, prod_univ_sum]
  have hfib : ∀ (x : κ → Finset V), (∀ i, x i ⊂ ({x | p x = i} : Finset V)) → ∀ i,
      (univ.biUnion x).filter (p · = i) = x i := by
    intro x hx i
    ext y
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj⟩, hy⟩
      have := (mem_filter.1 ((hx j).1 hj)).2
      rwa [← hy, this]
    · exact fun h => ⟨⟨i, h⟩, (mem_filter.1 ((hx i).1 h)).2⟩
  refine sum_bij' (fun s _ i => s.filter (p · = i)) (fun x _ => univ.biUnion x) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    refine Fintype.mem_piFinset.2 fun i => mem_ssubsets.2
      ⟨filter_subset_filter _ (subset_univ s), fun h => (mem_filter.1 hs).2 i fun x hx => ?_⟩
    exact (mem_filter.1 (h hx)).1
  · intro x hx
    have hx' := fun i => mem_ssubsets.1 (Fintype.mem_piFinset.1 hx i)
    refine mem_filter.2 ⟨mem_univ _, fun i hi => (hx' i).2 fun y hy => ?_⟩
    rw [← hfib x hx' i]
    exact mem_filter.2 ⟨hi hy, (mem_filter.1 hy).2⟩
  · intro s _
    ext y
    simp
  · intro x hx
    exact funext (hfib x fun i => mem_ssubsets.1 (Fintype.mem_piFinset.1 hx i))
  · intro s _
    rw [prod_pow_eq_pow_sum, ← card_eq_sum_card_fiberwise fun x _ => mem_coe.2 (mem_univ _)]

variable [LinearOrder V]

/-- The boundary of a simplex has no homology below the top degree. -/
theorem acyc_ssubsets (R : Type*) [CommRing R] {C : Finset V} {k : ℕ} (hk : k + 1 < #C) :
    Acyc R {s | s ⊂ C} k := by
  intro z hz hbz
  have hsub : {s | s ⊂ C} ⊆ {s | s ⊆ C} := fun _ hs => hs.1
  obtain ⟨y, hy, hyz⟩ := acyc_subsets R (card_pos.1 (by omega : 0 < #C)) k z
    (supp_mono R hsub hz) hbz
  refine ⟨y, (supp_iff R).2 fun s hs => ?_, hyz⟩
  obtain ⟨h1, h2⟩ := (supp_iff R).1 hy s hs
  have h3 : s ⊆ C := h1
  refine ⟨show s ⊂ C from ssubset_of_subset_of_ne h3 fun h => ?_, h2⟩
  rw [← h, h2] at hk
  omega

/-- The homology of the complex vanishes in low degrees. -/
theorem acyc_classComplex (R : Type*) [CommRing R] (hp : ∀ i, #{x | p x = i} = n) {k : ℕ}
    (hk : k < Fintype.card κ * (n - 1)) : Acyc R (classComplex p) k := by
  have h := acyc_familyJoin (R := R) (univ : Finset κ)
    (S := fun i => {s | s ⊂ ({x | p x = i} : Finset V)})
    (fun i _ s t hts hs => hts.trans_ssubset hs)
    (B := fun i => {x | p x = i}) (fun i _ j _ hij => Set.disjoint_left.2 fun x hx hx' =>
      hij (hx.symm.trans hx')) (fun i _ s hs x hx => (mem_filter.1 (hs.1 hx)).2)
    (m := fun _ => n - 1) (fun i _ k hk => acyc_ssubsets R (by rw [hp]; omega)) (k := k)
    (by rwa [sum_const, card_univ, smul_eq_mul])
  convert h using 1
  ext s
  constructor
  · refine fun hs => ⟨fun i => s.filter (p · = i), fun i _ =>
      ⟨filter_subset_filter _ (subset_univ s), fun h => hs i fun x hx => ?_⟩, by ext y; simp⟩
    exact (mem_filter.1 (h hx)).1
  · rintro ⟨t, ht, rfl⟩ i hi
    refine (ht i (mem_univ i)).2 fun x hx => ?_
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 (hi hx)
    have h1 := (mem_filter.1 ((ht j (mem_univ j)).1 hj)).2
    have h2 := (mem_filter.1 hx).2
    rwa [← h2, h1]

open Classical in
/-- **The homology of the complex of the sets that contain no class.** For `c` classes with `n`
elements the reduced homology over a field is that of a sphere of dimension `c (n - 1) - 1`. -/
theorem finrank_redHom_classComplex (K : Type*) [Field K] (hn : 1 ≤ n)
    (hp : ∀ i, #{x | p x = i} = n) (d : ℕ) : Module.finrank K (RedHom K (classComplex p) d) =
      if d + 1 = Fintype.card κ * (n - 1) then 1 else 0 := by
  have hdown : ∀ s ∈ classComplex p, ∀ t ⊆ s, t ∈ classComplex p :=
    fun s hs t hts => isLowerSet_classComplex p hts hs
  split_ifs with hd
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hd
    have hno : faces (classComplex p) (d + 2) = ∅ := Set.eq_empty_of_forall_notMem fun s hs => by
      have := card_le_of_mem_classComplex hp hs.1
      rw [hs.2, Nat.add_sub_cancel] at this
      omega
    rw [finrank_redHom_eq_finrank_cyclesOfCard hno]
    have h1 := finrank_cyclesOfCard (k := K) hdown (Set.toFinite _) (n := d + 1)
      fun j hj => acyc_classComplex K hp (by rw [Nat.add_sub_cancel]; omega)
    have h2 : ∑ i ∈ range (d + 1 + 1), (-1 : ℤ) ^ i * (faces (classComplex p) i).ncard =
        (-1) ^ (d + 1) := by
      rw [hd, ← sum_classComplex_neg_one_pow_card hp,
        ← sum_fiberwise_of_maps_to (t := range (Fintype.card κ * n + 1)) (g := card) fun s hs => ?_]
      · refine sum_congr rfl fun i _ => ?_
        rw [sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], sum_const, nsmul_eq_mul,
          mul_comm, ← Set.ncard_coe_finset]
        congr 3
        ext s
        simp [faces]
      · have := card_le_of_mem_classComplex hp (mem_filter.1 hs).2
        rw [Nat.add_sub_cancel] at this
        exact mem_range.2 (by omega)
    rw [h2] at h1
    have h3 : (-1 : ℤ) ^ (d + 1) ≠ 0 := by simp
    exact_mod_cast mul_left_cancel₀ h3 (h1.trans (mul_one _).symm)
  · have : Subsingleton (RedHom K (classComplex p) d) := by
      rw [subsingleton_redHom_iff]
      rcases lt_or_gt_of_ne hd with h | h
      · exact acyc_classComplex K hp h
      · exact acyc_of_card_ne fun s hs hsc => by
          have := card_le_of_mem_classComplex hp hs
          omega
    exact Module.finrank_zero_of_subsingleton

omit [LinearOrder V] [Fintype V] in
/-- **The homology for powers of cycles** (Proposition 7.1 of arXiv:1912.12605). Let `G` be the
`r`-th power of the cycle with `(r + 1) n` vertices, that is, `G_{k,n}` with `k = 2r`. Over a field,
`H̃_d(Iₙ(G))` has dimension one for `d = (r + 1) (n - 1) - 1`, and it is zero for all other `d`. -/
theorem finrank_redHom_cyclePower (K : Type*) [Field K] (r n : ℕ) [NeZero n]
    [LinearOrder (ZMod ((r + 1) * n))] (d : ℕ) :
    Module.finrank K (RedHom K (boundedIndepComplex (cyclePower ((r + 1) * n) r) n) d) =
      if d + 1 = (r + 1) * (n - 1) then 1 else 0 := by
  have h1 : boundedIndepComplex (cyclePower ((r + 1) * n) r) n = classComplex (residue r n) :=
    Set.ext fun s => mem_boundedIndepComplex_cyclePower_iff
  rw [h1, finrank_redHom_classComplex K (NeZero.pos n) (fun i => card_residueClass i),
    ZMod.card]

end TopComb.BoundedIndependence
