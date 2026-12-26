module

public import TopComb.PosetFibers.HomologyFiber
public import TopComb.PosetFibers.QuillenCohenMacaulay

/-!
# Cohen–Macaulay posets and fibers, in homology

Let `f : P → Q` be a strictly monotone map of finite posets and `R` a commutative ring. If `Q` is
Cohen–Macaulay over `R` and every fiber `f⁻¹(Q_{≤ y})` is Cohen–Macaulay over `R` of the same
dimension as `Q_{≤ y}`, then `P` is Cohen–Macaulay over `R`. This is a theorem of K. Baclawski; the
homotopy form is `TopComb.isHomotopyCohenMacaulay_of_fibers`.

* `TopComb.isCohenMacaulay_of_fibers`: the theorem.
* `TopComb.isAcyclicBelowDim_of_fibers`: the vanishing of the homology of `Δ(P)` itself.
* `TopComb.nonempty_simplicialRedHom_equiv_of_strictMono`: the decomposition of the homology of
  `Δ(P)` in all degrees.

## References

* K. Baclawski, *Cohen–Macaulay ordered sets*, J. Algebra 63 (1980), 226–258.
* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28
  (1978), 101–128.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.Nerve

universe u

namespace TopComb

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-- The vanishing of the homology of the order complex of a subset of a subset. -/
theorem isAcyclicBelowDim_orderComplex_coe_coe_iff {P : Type*} [PartialOrder P] [DecidableEq P]
    {R : Type*} [CommRing R] {A : Set P} {B : Set A} {C : Set P} (h : Subtype.val '' B = C) :
    IsAcyclicBelowDim R (orderComplex B).toPreAbstractSimplicialComplex ↔
      IsAcyclicBelowDim R Δ[C] := by
  have hmap := map_fullSub_orderComplex_image (OrderEmbedding.subtype (· ∈ A)) B
  rw [isAcyclicBelowDim_orderComplex_coe_iff, ← h]
  refine (isAcyclicBelowDim_map_iff (OrderEmbedding.subtype (· ∈ A)).injective).symm.trans ?_
  rw [hmap]
  rfl

section Fibers

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] [Finite Q] {R : Type*}
  [CommRing R]

/-- For a strictly monotone map whose fibers have at least the dimension of `Q_{≤ y}` and no
homology below their dimension, the hypotheses of the poset fiber theorem in homology are
satisfied. -/
theorem exists_bound_of_strictMono (f : P →o Q) (hf : StrictMono f)
    (hfib : ∀ y, IsAcyclicBelowDim R Δ[{p | f p ≤ y}])
    (hdim : ∀ y, ∀ ρ ∈ Δ[Set.Iic y], ∃ σ ∈ Δ[{p | f p ≤ y}], ρ.card ≤ σ.card) (y : Q) :
    ∃ n, (∀ σ ∈ Δ[{p | f p < y}], σ.card ≤ n) ∧
      IsAcyclicBelow R Δ[{p | f p ≤ y}] (n + 1) := by
  classical
  have := Fintype.ofFinite Q
  -- a longest chain below `y`
  obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun M : Finset Q => M = ∅ ∨ M ∈ Δ[Set.Iio y]) Finset.card
    ⟨∅, by simp⟩
  have hM' : (∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a) ∧ ∀ a ∈ M, a < y := by
    rcases (Finset.mem_filter.1 hM).2 with rfl | h
    · simp
    · exact (mem_fullSub_orderComplex.1 h).2
  refine ⟨M.card, fun σ hσ => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := image_mem_fullSub_orderComplex (T := Set.Iio y) hf (fun p hp => hp) hσ
    rw [← h₂]
    exact hMmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr h₁⟩)
  · obtain ⟨σ, hσ, hle⟩ := hdim y (insert y M) (mem_fullSub_orderComplex.2
      ⟨Finset.insert_nonempty _ _, fun a ha b hb => by
        rcases Finset.mem_insert.1 ha with rfl | ha' <;>
          rcases Finset.mem_insert.1 hb with rfl | hb'
        · exact Or.inl le_rfl
        · exact Or.inr (hM'.2 b hb').le
        · exact Or.inl (hM'.2 a ha').le
        · exact hM'.1 a ha' b hb', fun a ha => by
        rcases Finset.mem_insert.1 ha with rfl | ha'
        exacts [le_rfl, (hM'.2 a ha').le]⟩)
    rw [Finset.card_insert_of_notMem fun h => lt_irrefl _ (hM'.2 y h)] at hle
    exact (hfib y σ hσ).mono hle

/-- **The homology of `Δ(P)` for a strictly monotone map.** Let `f : P → Q` be strictly monotone.
Suppose that every fiber `f⁻¹(Q_{≤ y})` has at least the dimension of `Q_{≤ y}` and no homology
below its dimension. Then the reduced homology of `Δ(P)` is the direct sum of that of `Δ(Q)` and
of the joins `Δ(f⁻¹(Q_{≤ y})) * Δ(Q_{> y})`. -/
theorem nonempty_simplicialRedHom_equiv_of_strictMono (f : P →o Q) (hf : StrictMono f)
    (hfib : ∀ y, IsAcyclicBelowDim R Δ[{p | f p ≤ y}])
    (hdim : ∀ y, ∀ ρ ∈ Δ[Set.Iic y], ∃ σ ∈ Δ[{p | f p ≤ y}], ρ.card ≤ σ.card) (d : ℕ) :
    Nonempty (simplicialRedHom R (orderComplex P).toPreAbstractSimplicialComplex d ≃ₗ[R]
      simplicialRedHom R (orderComplex Q).toPreAbstractSimplicialComplex d ×
        ∀ q, simplicialRedHom R (fiberJoin f q) d) := by
  choose n h₁ h₂ using exists_bound_of_strictMono f hf hfib hdim
  exact nonempty_simplicialRedHom_orderComplex_equiv f n h₁ h₂ d

/-- **The homology of `Δ(P)` for a map to a Cohen–Macaulay poset.** Let `f : P → Q` be strictly
monotone, where `Q` is Cohen–Macaulay over `R`. Suppose that every fiber `f⁻¹(Q_{≤ y})` has at least
the dimension of `Q_{≤ y}` and no homology below its dimension. Then `Δ(P)` has no homology below
its dimension. -/
theorem isAcyclicBelowDim_of_fibers [DecidableEq Q] [Nontrivial R] (f : P →o Q) (hf : StrictMono f)
    (hQ : IsCohenMacaulay R (orderComplex Q).toPreAbstractSimplicialComplex)
    (hfib : ∀ y, IsAcyclicBelowDim R Δ[{p | f p ≤ y}])
    (hdim : ∀ y, ∀ ρ ∈ Δ[Set.Iic y], ∃ σ ∈ Δ[{p | f p ≤ y}], ρ.card ≤ σ.card) :
    IsAcyclicBelowDim R (orderComplex P).toPreAbstractSimplicialComplex := by
  classical
  have := Fintype.ofFinite Q
  intro τ hτ
  rw [← fullSub_univ (orderComplex P).toPreAbstractSimplicialComplex] at hτ
  obtain ⟨hτQ, hcard⟩ := image_mem_fullSub_orderComplex (T := Set.univ) hf (fun _ _ => trivial) hτ
  have hQ' : IsCohenMacaulay R (Δ[(Set.univ : Set Q)]) := by rwa [fullSub_univ]
  choose n h₁ h₂ using exists_bound_of_strictMono f hf hfib hdim
  refine (isAcyclicBelow_orderComplex_iff_fiberJoin f n h₁ h₂ _).2 ⟨?_, fun y => ?_⟩
  · have := hQ'.isAcyclicBelow hτQ
    rwa [hcard, fullSub_univ] at this
  -- a chain through `y` that is as long as the image of `τ`
  obtain ⟨M, hM, hyM, hMτ⟩ := exists_mem_card_le_of_isCohenMacaulay hQ' (Set.mem_univ y) hτQ
  have hMcard := card_chain_eq hM hyM
  have hρ : M.filter (· ≤ y) ∈ Δ[Set.Iic y] :=
    filter_mem_fullSub_orderComplex hM _ (fun x _ hx => hx)
      ⟨y, Finset.mem_filter.2 ⟨hyM, le_rfl⟩⟩
  have hρcard : (M.filter (· ≤ y)).card = (M.filter (· < y)).card + 1 := by
    rw [← Finset.card_insert_of_notMem (a := y) (by simp)]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hxy⟩
      exact (eq_or_lt_of_le hxy).imp id fun h => ⟨hx, h⟩
    · rintro (rfl | h)
      exacts [⟨hyM, le_rfl⟩, ⟨h.1, h.2.le⟩]
  obtain ⟨σ, hσ, hle⟩ := hdim y _ hρ
  have hup := (isCohenMacaulay_orderComplex_Ioi (fun τ _ => τ.card_le_univ) hQ y).isAcyclicBelowDim
  have hup' : IsAcyclicBelow R Δ[Set.Ioi y] (M.filter (y < ·)).card := by
    rcases (M.filter (y < ·)).eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.card_empty]
      exact isAcyclicBelow_zero
    · exact isAcyclicBelowDim_orderComplex_coe_iff.1 hup _
        (filter_mem_fullSub_orderComplex hM _ (fun x _ hx => hx) hne)
  exact ((hfib y σ hσ).join hup').mono (by omega)

variable [Finite P] [DecidableEq P] [DecidableEq Q]

/-- **Cohen–Macaulay posets and fibers** (K. Baclawski, *Cohen–Macaulay ordered sets*; compare
D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*).
Let `f : P → Q` be a strictly monotone map of finite posets. If `Q` is Cohen–Macaulay over `R`, and
every fiber `f⁻¹(Q_{≤ y})` is Cohen–Macaulay over `R` of the same dimension as `Q_{≤ y}`, then `P`
is Cohen–Macaulay over `R`. The condition on the dimension is stated in the form that every chain in
`Q_{≤ y}` has at most as many elements as some chain in the fiber. -/
theorem isCohenMacaulay_of_fibers (f : P →o Q) (hf : StrictMono f)
    (hQ : IsCohenMacaulay R (orderComplex Q).toPreAbstractSimplicialComplex)
    (hfib : ∀ y, IsCohenMacaulay R Δ[{p | f p ≤ y}])
    (hdim : ∀ y, ∀ ρ ∈ Δ[Set.Iic y], ∃ σ ∈ Δ[{p | f p ≤ y}], ρ.card ≤ σ.card) :
    IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact isCohenMacaulay_of_subsingleton
  classical
  have := Fintype.ofFinite P
  have := Fintype.ofFinite Q
  have hfib' (y : Q) : IsCohenMacaulay R
      (orderComplex {p | f p ≤ y}).toPreAbstractSimplicialComplex :=
    isCohenMacaulay_orderComplex_coe_iff.2 (hfib y)
  refine isCohenMacaulay_orderComplex_of_intervals
    (isAcyclicBelowDim_of_fibers f hf hQ (fun y => (hfib y).isAcyclicBelowDim) hdim) (fun x => ?_)
    (fun x => ?_) fun x y hxy => ?_
  · -- `P_{< x}` is a lower interval of the fiber of `f x`
    have h := (isCohenMacaulay_orderComplex_Iio (fun τ _ => τ.card_le_univ) (hfib' (f x))
      ⟨x, le_rfl⟩).isAcyclicBelowDim
    rw [isAcyclicBelowDim_orderComplex_coe_coe_iff (C := Set.Iio x)] at h
    · exact isAcyclicBelowDim_orderComplex_coe_iff.2 h
    · ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · exact fun hp => ⟨⟨p, f.monotone (le_of_lt hp)⟩, hp, rfl⟩
  · -- `P_{> x}` maps to `Q_{> f x}`
    let g : Set.Ioi x →o Set.Ioi (f x) := ⟨fun p => ⟨f p.1, hf p.2⟩, fun a b h => f.monotone h⟩
    refine isAcyclicBelowDim_of_fibers g (fun a b h => hf h)
      (isCohenMacaulay_orderComplex_Ioi (fun τ _ => τ.card_le_univ) hQ (f x))
      (fun y => ?_) fun y ρ hρ => ?_
    · have h := (isCohenMacaulay_orderComplex_Ioi (fun τ _ => τ.card_le_univ)
        (hfib' y.1) ⟨x, le_of_lt y.2⟩).isAcyclicBelowDim
      rw [isAcyclicBelowDim_orderComplex_coe_coe_iff (C := {p | x < p ∧ f p ≤ y.1})] at h
      · refine isAcyclicBelowDim_orderComplex_coe_iff.1
          ((isAcyclicBelowDim_orderComplex_coe_coe_iff ?_).2 h)
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨q.2, hq⟩
        · exact fun hp => ⟨⟨p, hp.1⟩, hp.2, rfl⟩
      · ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨hq, q.2⟩
        · exact fun hp => ⟨⟨p, hp.2⟩, hp.1, rfl⟩
    · exact exists_card_le_of_Ioi (R := R) f hf hfib hdim y ρ hρ
  · -- the interval lies in the fiber of `f y`
    have h := (isCohenMacaulay_orderComplex_Ioo (fun τ _ => τ.card_le_univ) (hfib' (f y))
      (x := ⟨x, f.monotone hxy.le⟩) (y := ⟨y, le_rfl⟩) hxy).isAcyclicBelowDim
    rw [isAcyclicBelowDim_orderComplex_coe_coe_iff (C := Set.Ioo x y)] at h
    · exact isAcyclicBelowDim_orderComplex_coe_iff.2 h
    · ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · exact fun hp => ⟨⟨p, f.monotone (le_of_lt hp.2)⟩, hp, rfl⟩

end Fibers

end TopComb
