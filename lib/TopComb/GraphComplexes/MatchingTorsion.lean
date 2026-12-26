module

public import TopComb.GraphComplexes.MatchingCocycle

/-!
# The bottom homology of matching complexes does not vanish

Let `M_n` be the matching complex of the complete graph on `n` vertices. A. Björner, L. Lovász,
S. T. Vrećica and R. T. Živaljević proved that `M_n` is `(ν - 1)`-connected for
`ν = ⌊(n + 1) / 3⌋ - 1` (`TopComb.MatchingConnectivity.connGE_matchingPre`). In this file:

* `TopComb.GraphComplexes.not_acyc_matchingPre`: for `n ≥ 3` the reduced homology `H̃_ν(M_n; R)`
  does not vanish, for each coefficient ring `R` with a homomorphism to `ℤ/3`, for instance `ℤ`.
* `TopComb.GraphComplexes.connGE_matchingPre_two_iff`: for `n ≥ 3`, the complex `M_n` is
  `k`-connected if and only if `k ≤ ⌊(n + 1) / 3⌋ - 2`. The bound is sharp for all `n ≥ 3`.

For `n ≡ 1 mod 3`, `n ≥ 7`, the group `H̃_ν(M_n; ℤ)` is `ℤ/3`, see
`TopComb.GraphComplexes.MatchingZModThree`.

The class of the cycle `(ab - ac) * (de - df) * ⋯` is not zero because a cocycle with values in
`ℤ/3` has the value `± 1` on it (`TopComb.GraphComplexes.exists_isSignCocycle`). For
`n ≡ 2 mod 3` the cycle is the join of a hexagon in `M_5` with such a cycle, and the coefficient of
one edge of the hexagon is a cycle for `n - 2`.

`TopComb.GraphComplexes.not_acyc_of_tripleCycle` and
`TopComb.GraphComplexes.not_acyc_of_hexagonCycle` give the nonvanishing for every complex of
matchings that contains the cycle.

## References

* S. Bouc, *Homologie de certains ensembles de 2-sous-groupes des groupes symétriques*,
  J. Algebra 150 (1992), 158–186.
* J. Shareshian and M. L. Wachs, *Torsion in the matching complex and chessboard complex*,
  Adv. Math. 212 (2007), 525–570, arXiv:math/0409054.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopologicalSpace

namespace TopComb.GraphComplexes

open SetChain MatchingConnectivity

section Coefficients

variable {E : Type*} [LinearOrder E] {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)

theorem mapCoeff_cone (v : E) (c : Finset E →₀ A) :
    mapCoeff φ (cone A v c) = cone B v (mapCoeff φ c) := by
  rw [cone, mapCoeff_linearCombination, cone]
  congr 2
  funext s
  rw [coneFace, coneFace]
  split_ifs
  · exact Finsupp.mapRange_zero
  · rw [mapCoeff_smul, mapCoeff_single, map_one]
    simp [sgn]

variable {V : Type*} [DecidableEq V] {ρ : E ≃ Finset V}

theorem mapCoeff_tripleCycle : ∀ l : List V,
    mapCoeff φ (tripleCycle ρ A l) = tripleCycle ρ B l
  | a :: b :: c :: l => by
    rw [tripleCycle_cons, tripleCycle_cons, mapCoeff_sub, mapCoeff_cone, mapCoeff_cone,
      mapCoeff_tripleCycle l]
  | [] => by rw [tripleCycle_nil, tripleCycle_nil, mapCoeff_single, map_one]
  | [a] => by rw [tripleCycle_singleton, tripleCycle_singleton, mapCoeff_single, map_one]
  | [a, b] => by
    rw [tripleCycle, tripleCycle, mapCoeff_single, map_one]
    all_goals simp

omit [LinearOrder E] in
theorem supp_mapCoeff {S : Set (Finset E)} {n : ℕ} {c : Finset E →₀ A} (h : supp A S n c) :
    supp B S n (mapCoeff φ c) := by
  rw [supp_iff] at h ⊢
  refine fun s hs => h s fun h0 => hs ?_
  rw [mapCoeff, mapRange_apply, h0, map_zero]

end Coefficients

/-- The chain map of a map of the vertices sends the cycle of a list to the cycle of the image. -/
theorem chainMap_tripleCycle {V V' E E' : Type*} [LinearOrder E] [LinearOrder E'] [DecidableEq V]
    [DecidableEq V'] {ρ : E ≃ Finset V} {ρ' : E' ≃ Finset V'} (R : Type*) [CommRing R] (g : V → V')
    (f : E → E') (hf : ∀ a b, f (pairEdge ρ a b) = pairEdge ρ' (g a) (g b)) {m r : ℕ} (hr : r < 3)
    {l : List V} (hl : l.Nodup) (hm : l.length = 3 * m + r) :
    chainMap R f (tripleCycle ρ R l) = tripleCycle ρ' R (l.map g) := by
  induction m generalizing l with
  | zero =>
    match l, hm with
    | [], _ => simp [chainMap_single]
    | [a], _ => simp [chainMap_single]
    | [a, b], _ =>
      rw [List.map_cons, List.map_cons, List.map_nil, tripleCycle, tripleCycle]
      · simp [chainMap_single]
      all_goals simp
    | a :: b :: c :: l, h => simp only [List.length_cons] at h; omega
  | succ m ih =>
    obtain ⟨a, b, c, l, rfl, hl'⟩ := exists_eq_cons_cons_cons (l := l) (n := 3 * m + r) (by omega)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hl
    have hs := supp_tripleCycle (ρ := ρ) (R := R) (W := l.toFinset) hl.2.2.2 hl' hr
      fun x hx => List.mem_toFinset.2 hx
    have ha : a ∉ l.toFinset := fun h => hl.1.2.2 (List.mem_toFinset.1 h)
    rw [tripleCycle_cons, map_sub, chainMap_cone R f (avoids_of_supp hs b ha),
      chainMap_cone R f (avoids_of_supp hs c ha), ih hl.2.2.2 hl', hf, hf]
    simp only [List.map_cons, tripleCycle_cons]

variable {V : Type} {E : Type*} [LinearOrder E] {ρ : E ≃ Finset V} {R : Type*} [CommRing R]
  [Fintype V] [DecidableEq V]

theorem tripleCycle_ne_bd_aux (φ : R →+* ZMod 3) {m : ℕ} {l : List V} (hl : l.Nodup)
    (hm : l.length = 3 * m + 1) {y : Finset E →₀ R}
    (hy : supp R (matchingFaces ρ l.toFinset) (m + 1) y) : bd R y ≠ tripleCycle ρ R l := by
  obtain ⟨o⟩ := exists_linearOrder V
  obtain rfl := Subsingleton.elim ‹DecidableEq V› o.toDecidableEq
  intro h
  obtain ⟨F, hF⟩ := exists_isSignCocycle (ρ := ρ) (W := l.toFinset) (m := m)
    (by rw [List.toFinset_card_of_nodup hl, hm])
  have h1 := hF.apply_bd _ (supp_mapCoeff φ hy)
  rw [← mapCoeff_bd, h, mapCoeff_tripleCycle, hF.apply_tripleCycle l hl rfl] at h1
  rcases oriented_apply_toFinset_eq_or (ZMod 3) hl with h2 | h2 <;> rw [h2] at h1 <;>
    exact absurd h1 (by decide)

/-- **The cycles of lists are not boundaries**: for a list `l` of `3 m` or `3 m + 1` different
elements, the cycle `(ab - ac) * (de - df) * ⋯` is not the boundary of a chain of the matching
complex on the elements of `l`, if the coefficient ring has a homomorphism to `ℤ/3`. -/
theorem tripleCycle_ne_bd (φ : R →+* ZMod 3) {m : ℕ} {l : List V} (hl : l.Nodup)
    (hm : l.length = 3 * m ∨ l.length = 3 * m + 1) {y : Finset E →₀ R}
    (hy : supp R (matchingFaces ρ l.toFinset) (m + 1) y) : bd R y ≠ tripleCycle ρ R l := by
  rcases hm with hm | hm
  swap
  · exact tripleCycle_ne_bd_aux φ hl hm hy
  -- one further vertex
  obtain ⟨E', _, ⟨ρ'⟩⟩ : ∃ (E' : Type) (_ : LinearOrder E'), Nonempty (E' ≃ Finset (Option V)) :=
    ⟨_, (exists_linearOrder _).some, ⟨Equiv.refl _⟩⟩
  intro h
  let f : E → E' := fun x => ρ'.symm ((ρ x).map Function.Embedding.some)
  have hf : Function.Injective f := fun x y hxy =>
    ρ.injective (map_injective _ (ρ'.symm.injective hxy))
  have hl' : (l.map some ++ [none]).Nodup :=
    List.nodup_append.2 ⟨hl.map (Option.some_injective _), List.nodup_singleton _, by
      simp⟩
  have hST : ∀ s ∈ matchingFaces ρ l.toFinset,
      s.image f ∈ matchingFaces ρ' (l.map some ++ [none]).toFinset := by
    refine fun s hs => ⟨fun x hx => ?_, fun x hx y hy h => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      simp only [f, Equiv.apply_symm_apply, card_map]
      refine ⟨fun z hz => ?_, (hs.1 u hu).2⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz
      have := List.mem_toFinset.1 ((hs.1 u hu).1 hw)
      simp [this]
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
      simp only [f, Equiv.apply_symm_apply, disjoint_map]
      exact hs.2 u hu v hv fun h' => h (h' ▸ rfl)
  refine tripleCycle_ne_bd_aux (ρ := ρ') (R := R) φ (m := m) hl' (by simp [hm])
    (y := chainMap R f y) (supp_chainMap R hf hST hy) ?_
  rw [bd_chainMap R hf, h, tripleCycle_append_singleton (by simpa using hm)]
  refine chainMap_tripleCycle R some f (fun a b => ?_) (m := m) (r := 0) (by omega) hl hm
  simp only [f, pairEdge]
  congr 1
  ext x
  simp

/-- A family of matchings that contains the cycle of a list with `3 m` or `3 m + 1` elements has
nonvanishing homology in degree `m - 1`. -/
theorem not_acyc_of_tripleCycle (φ : R →+* ZMod 3) {m : ℕ} {l : List V} (hl : l.Nodup)
    (hm : l.length = 3 * m ∨ l.length = 3 * m + 1) {T : Set (Finset E)}
    (hT : T ⊆ matchingFaces ρ l.toFinset) (h : supp R T m (tripleCycle ρ R l)) :
    ¬ Acyc R T m := by
  intro ha
  obtain ⟨y, hy, hby⟩ := ha _ h (bd_tripleCycle l)
  refine tripleCycle_ne_bd φ hl hm ((supp_iff R).2 fun s hs => ?_) hby
  exact ⟨hT ((supp_iff R).1 hy s hs).1, ((supp_iff R).1 hy s hs).2⟩

omit [Fintype V] in
variable (ρ R) in
/-- The join of the hexagon `{a, b} × {x, y, z}` in the matching complex on five vertices with the
cycle of the list `l`. -/
def hexagonCycle (a b x y z : V) (l : List V) : Finset E →₀ R :=
  cone R (pairEdge ρ a x) (tripleCycle ρ R (b :: y :: z :: l)) +
    cone R (pairEdge ρ a y) (tripleCycle ρ R (b :: z :: x :: l)) +
    cone R (pairEdge ρ a z) (tripleCycle ρ R (b :: x :: y :: l))

omit [Fintype V] in
theorem bd_hexagonCycle (a b x y z : V) (l : List V) :
    bd R (hexagonCycle ρ R a b x y z l) = 0 := by
  simp only [hexagonCycle, map_add, bd_cone_eq, bd_tripleCycle, map_zero, sub_zero]
  simp only [tripleCycle_cons]
  abel

omit [Fintype V] in
theorem supp_hexagonCycle {a b x y z : V} {l : List V} (hl : (a :: b :: x :: y :: z :: l).Nodup)
    {m : ℕ} (hm : l.length = 3 * m) {W : Finset V}
    (hW : ∀ v ∈ a :: b :: x :: y :: z :: l, v ∈ W) :
    supp R (matchingFaces ρ W) (m + 2) (hexagonCycle ρ R a b x y z l) := by
  have key : ∀ x y z : V, (a :: b :: x :: y :: z :: l).Nodup →
      (∀ v ∈ a :: b :: x :: y :: z :: l, v ∈ W) →
      supp R (matchingFaces ρ W) (m + 2)
        (cone R (pairEdge ρ a x) (tripleCycle ρ R (b :: y :: z :: l))) := by
    intro x y z hl hW
    have hperm : (a :: b :: x :: y :: z :: l).Perm (a :: x :: b :: y :: z :: l) :=
      (List.Perm.swap x b _).cons a
    have hl' := hperm.nodup_iff.1 hl
    rw [List.nodup_cons, List.nodup_cons] at hl'
    obtain ⟨ha, hx, hl'⟩ := hl'
    refine supp_cone (fun h => ha (by simp [h])) (hW a (by simp)) (hW x (by simp))
      (supp_tripleCycle (r := 0) hl' (by simp [hm]; ring) (by omega) fun v hv => ?_)
    have h1 := hW v (hperm.mem_iff.2 (List.mem_cons_of_mem a (List.mem_cons_of_mem x hv)))
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
    exact ⟨h1, fun h => ha (h ▸ List.mem_cons_of_mem x hv), fun h => hx (h ▸ hv)⟩
  have h1 : (a :: b :: x :: y :: z :: l).Perm (a :: b :: y :: z :: x :: l) :=
    ((List.perm_append_comm (l₁ := [x]) (l₂ := [y, z])).append_right l).cons b |>.cons a
  have h2 : (a :: b :: x :: y :: z :: l).Perm (a :: b :: z :: x :: y :: l) :=
    ((List.perm_append_comm (l₁ := [x, y]) (l₂ := [z])).append_right l).cons b |>.cons a
  exact Submodule.add_mem _ (Submodule.add_mem _ (key x y z hl hW)
    (key y z x (h1.nodup_iff.1 hl) fun v hv => hW v (h1.mem_iff.2 hv)))
    (key z x y (h2.nodup_iff.1 hl) fun v hv => hW v (h2.mem_iff.2 hv))

/-- A family of matchings that contains the cycle of a hexagon and a list with `3 m` elements has
nonvanishing homology in degree `m + 1`. -/
theorem not_acyc_of_hexagonCycle (φ : R →+* ZMod 3) {m : ℕ} {a b x y z : V} {l : List V}
    (hl : (a :: b :: x :: y :: z :: l).Nodup) (hm : l.length = 3 * m) {T : Set (Finset E)}
    (hT : T ⊆ matchingFaces ρ (a :: b :: x :: y :: z :: l).toFinset)
    (h : supp R T (m + 2) (hexagonCycle ρ R a b x y z l)) : ¬ Acyc R T (m + 2) := by
  intro hac
  obtain ⟨u, hu, hbu⟩ := hac _ h (bd_hexagonCycle a b x y z l)
  have hu : supp R (matchingFaces ρ (a :: b :: x :: y :: z :: l).toFinset) (m + 2 + 1) u :=
    (supp_iff R).2 fun s hs => ⟨hT ((supp_iff R).1 hu s hs).1, ((supp_iff R).1 hu s hs).2⟩
  have hperm : (a :: b :: x :: y :: z :: l).Perm (a :: x :: b :: y :: z :: l) :=
    (List.Perm.swap x b _).cons a
  have hl' := hperm.nodup_iff.1 hl
  rw [List.nodup_cons, List.nodup_cons] at hl'
  obtain ⟨ha, hx, hl'⟩ := hl'
  -- the coefficient of the edge `{a, x}`
  have hset : (a :: b :: x :: y :: z :: l).toFinset \ {a, x} = (b :: y :: z :: l).toFinset := by
    rw [List.toFinset_eq_of_perm _ _ hperm]
    ext v
    simp only [mem_sdiff, List.mem_toFinset, List.mem_cons (b := a), List.mem_cons (b := x),
      mem_insert, mem_singleton, not_or]
    constructor
    · tauto
    · exact fun hv => ⟨.inr (.inr hv), fun h => ha (h ▸ List.mem_cons_of_mem x hv),
        fun h => hx (h ▸ hv)⟩
  have h1 := supp_coef a x hu
  rw [hset] at h1
  refine tripleCycle_ne_bd φ (m := m + 1) hl' (.inl (by simp [hm]; ring))
    (Submodule.neg_mem _ h1) ?_
  rw [map_neg, ← coef_bd, hbu]
  -- the edges at `a` are not in the cycles
  have hv : ∀ p q : V, (b :: p :: q :: l).Nodup → a ∉ b :: p :: q :: l →
      Avoids R (pairEdge ρ a x) (tripleCycle ρ R (b :: p :: q :: l)) := fun p q h1 h2 =>
    avoids_of_supp (supp_tripleCycle (W := (b :: p :: q :: l).toFinset) (m := m + 1) (r := 0) h1
      (by simp [hm]; ring) (by omega) fun v hv => List.mem_toFinset.2 hv) x
        fun h => h2 (List.mem_toFinset.1 h)
  simp only [List.nodup_cons, List.mem_cons, not_or] at hl
  rw [hexagonCycle, map_add, map_add, coef_cone_apply (hv y z ?_ ?_),
    coef_cone_apply (hv z x ?_ ?_), coef_cone_apply (hv x y ?_ ?_), ite_eq_left rfl,
    ite_eq_right (pairEdge_ne_left ?_ ?_), ite_eq_right (pairEdge_ne_left ?_ ?_), add_zero,
    add_zero]
  all_goals first
    | (simp only [List.nodup_cons, List.mem_cons, not_or]; tauto)
    | tauto

/-- The homology of the matching complex on `W` does not vanish in degree
`⌊(|W| + 1) / 3⌋ - 1`. -/
theorem not_acyc_matchingFaces (φ : R →+* ZMod 3) {W : Finset V} (hW : 3 ≤ #W) :
    ¬ Acyc R (matchingFaces ρ W) ((#W + 1) / 3) := by
  have hlen : W.toList.length = #W := length_toList W
  have hset := W.toList_toFinset
  have hnd := W.nodup_toList
  obtain ⟨m, hm⟩ : ∃ m, #W = 3 * m ∨ #W = 3 * m + 1 ∨ #W = 3 * m + 5 := ⟨if #W % 3 = 2 then
    (#W - 5) / 3 else #W / 3, by split_ifs <;> omega⟩
  by_cases h5 : #W = 3 * m + 5
  · rw [show (#W + 1) / 3 = m + 2 by omega]
    match hl : W.toList, hlen with
    | a :: b :: x :: y :: z :: l, hlen =>
      rw [hl] at hset hnd
      have hm : l.length = 3 * m := by simp only [List.length_cons] at hlen; omega
      exact not_acyc_of_hexagonCycle φ hnd hm (by rw [hset]) (supp_hexagonCycle hnd hm fun v hv =>
        hset ▸ List.mem_toFinset.2 hv)
    | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h =>
      simp only [List.length_cons, List.length_nil] at h; omega
  · rw [show (#W + 1) / 3 = m by omega]
    refine not_acyc_of_tripleCycle (ρ := ρ) φ hnd (by omega) (by rw [hset])
      (supp_tripleCycle (r := #W - 3 * m) hnd (by omega) (by omega) fun x hx => mem_toList.1 hx)

/-- **Nonvanishing of the bottom homology of matching complexes.** For a set `U` with at least
three elements, the reduced homology of the matching complex on `U` does not vanish in degree
`⌊(|U| + 1) / 3⌋ - 1`, with coefficients in `ℤ` or in every other ring with a homomorphism
to `ℤ/3`. (`Acyc R S j` is about chains with `j` vertices, i.e. of degree `j - 1`.) -/
theorem not_acyc_matchingPre [o : LinearOrder (Finset V)] (φ : R →+* ZMod 3) {U : Finset V}
    (hU : 3 ≤ #U) : ¬ Acyc R (augFaces (matchingPre 2 U)) ((#U + 1) / 3) := by
  rw [← matchingFaces_refl]
  exact not_acyc_matchingFaces φ hU

/-- **The connectivity of matching complexes.** For a set `U` with at least three elements, the
matching complex on `U` is `k`-connected if and only if `k ≤ ⌊(|U| + 1) / 3⌋ - 2`. -/
theorem connGE_matchingPre_two_iff {U : Finset V} (hU : 3 ≤ #U) {k : ℤ} :
    ConnGE (Nerve.Poly (matchingPre 2 U)) k ↔ k ≤ ((#U + 1) / 3 : ℕ) - 2 := by
  refine ⟨fun h => ?_, fun h => (connGE_matchingPre two_pos U (by omega)).mono (h.trans_eq (by
    norm_num))⟩
  by_contra hk
  obtain ⟨o⟩ := exists_linearOrder (Finset V)
  exact not_acyc_matchingPre (Int.castRingHom (ZMod 3)) hU
    (isAcyclicBelow_of_isConnBelow (R := ℤ) (h ((#U + 1) / 3) (by omega)) o _ (Nat.lt_succ_self _))

end TopComb.GraphComplexes
