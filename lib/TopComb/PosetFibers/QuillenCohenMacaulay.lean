module

public import TopComb.CohenMacaulay.Poset
public import TopComb.CohenMacaulay.Purity
public import TopComb.Nerve.Connectivity
public import TopComb.PosetFibers.FiberTheorem

/-!
# Cohen–Macaulay posets and fibers

Let `f : P → Q` be a strictly monotone map of finite posets, where `Q` and all fibers
`f⁻¹(Q_{≤ y})` are homotopy Cohen–Macaulay and the dimension of `f⁻¹(Q_{≤ y})` is that of `Q_{≤ y}`.
Then `P` is homotopy Cohen–Macaulay. This is a theorem of D. Quillen, *Homotopy
properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28 (1978).

* `TopComb.isHomotopyCohenMacaulay_of_fibers`: the theorem.
* `TopComb.isConnBelowDim_of_fibers`: the connectivity of `Δ(P)` itself, where the fibers are only
  assumed to be highly connected.

The condition on the dimension says that for every chain in `Q_{≤ y}` there is a chain in
`f⁻¹(Q_{≤ y})` with at least as many elements. The other inequality holds since `f` is strictly
monotone. -/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.Nerve TopologicalSpace
open scoped ContinuousMap

namespace TopComb

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

section Chains

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- A strictly monotone map maps chains to chains with the same number of elements. -/
theorem image_mem_fullSub_orderComplex [DecidableEq Q] {f : P → Q} (hf : StrictMono f)
    {S : Set P} {T : Set Q} (hST : ∀ p ∈ S, f p ∈ T) {σ : Finset P} (hσ : σ ∈ Δ[S]) :
    σ.image f ∈ Δ[T] ∧ (σ.image f).card = σ.card := by
  obtain ⟨hne, hch, hS⟩ := mem_fullSub_orderComplex.1 hσ
  refine ⟨mem_fullSub_orderComplex.2 ⟨hne.image _, fun a ha b hb => ?_, fun a ha => ?_⟩,
    Finset.card_image_of_injOn fun a ha b hb hab => ?_⟩
  · obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
    exact (hch a ha' b hb').imp (fun h => hf.monotone h) fun h => hf.monotone h
  · obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    exact hST a (hS a ha')
  · by_contra hne
    rcases hch a ha b hb with h | h
    · exact (hf (lt_of_le_of_ne h hne)).ne hab
    · exact (hf (lt_of_le_of_ne h (Ne.symm hne))).ne hab.symm

variable [DecidableEq P]

/-- A chain that contains `x` consists of the elements below `x`, of `x` and of the elements
above `x`. -/
theorem card_chain_eq [DecidableLT P] {S : Set P} {σ : Finset P} (hσ : σ ∈ Δ[S]) {x : P}
    (hx : x ∈ σ) : σ.card = (σ.filter (· < x)).card + 1 + (σ.filter (x < ·)).card := by
  obtain ⟨-, hch, -⟩ := mem_fullSub_orderComplex.1 hσ
  have h₁ : σ = (insert x (σ.filter (· < x))) ∪ σ.filter (x < ·) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hy
      rcases eq_or_ne y x with rfl | hne
      · exact Or.inl (Or.inl rfl)
      · rcases hch y hy x hx with h | h
        · exact Or.inl (Or.inr ⟨hy, lt_of_le_of_ne h hne⟩)
        · exact Or.inr ⟨hy, lt_of_le_of_ne h hne.symm⟩
    · rintro ((rfl | h) | h)
      exacts [hx, h.1, h.1]
  have h₂ : Disjoint (insert x (σ.filter (· < x))) (σ.filter (x < ·)) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    have hxy := (Finset.mem_filter.1 hy').2
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact lt_irrefl _ hxy
    · exact lt_asymm hxy (Finset.mem_filter.1 hy).2
  conv_lhs => rw [h₁]
  rw [Finset.card_union_of_disjoint h₂, Finset.card_insert_of_notMem (by simp)]

omit [DecidableEq P] in
/-- A nonempty part of a chain is a chain. -/
theorem filter_mem_fullSub_orderComplex {S T : Set P} {σ : Finset P} (hσ : σ ∈ Δ[S])
    (p : P → Prop) [DecidablePred p] (hT : ∀ x ∈ S, p x → x ∈ T) (hne : (σ.filter p).Nonempty) :
    σ.filter p ∈ Δ[T] := by
  obtain ⟨-, hch, hS⟩ := mem_fullSub_orderComplex.1 hσ
  exact mem_fullSub_orderComplex.2 ⟨hne, fun a ha b hb => hch a (Finset.mem_filter.1 ha).1 b
    (Finset.mem_filter.1 hb).1, fun a ha => hT a (hS a (Finset.mem_filter.1 ha).1)
      (Finset.mem_filter.1 ha).2⟩

/-- In a Cohen–Macaulay order complex, every element lies in a chain with at least as many elements
as any given chain. -/
theorem exists_mem_card_le_of_isCohenMacaulay {R : Type*} [CommRing R] [Nontrivial R]
    [Finite P] {S : Set P} (h : IsCohenMacaulay R Δ[S]) {x : P} (hx : x ∈ S)
    {τ : Finset P} (hτ : τ ∈ Δ[S]) :
    ∃ σ ∈ Δ[S], x ∈ σ ∧ τ.card ≤ σ.card := by
  have := Fintype.ofFinite P
  obtain ⟨σ, hxσ, hσ⟩ := exists_maximal_of_card_le (fun τ _ => τ.card_le_univ)
    (singleton_mem_fullSub_orderComplex.2 hx)
  exact ⟨σ, hσ.1, Finset.singleton_subset_iff.1 hxσ, h.card_le_of_maximal hσ hτ⟩

end Chains

/-- The connectivity of the order complex of a subset of a subset. -/
theorem isConnBelowDim_orderComplex_coe_coe_iff {P : Type*} [PartialOrder P] [DecidableEq P]
    {A : Set P} {B : Set A} {C : Set P} (h : Subtype.val '' B = C) :
    IsConnBelowDim (orderComplex B).toPreAbstractSimplicialComplex ↔ IsConnBelowDim Δ[C] := by
  have hmap := map_fullSub_orderComplex_image (OrderEmbedding.subtype (· ∈ A)) B
  rw [isConnBelowDim_orderComplex_coe_iff, ← h]
  refine (isConnBelowDim_map_iff (OrderEmbedding.subtype (· ∈ A)).injective).symm.trans ?_
  rw [hmap]
  rfl

/-- **The condition on the dimension for the upper intervals.** Let `f : P → Q` be strictly monotone
such that the fibers `f⁻¹(Q_{≤ y})` are Cohen–Macaulay and every chain in `Q_{≤ y}` has at most as
many elements as some chain in the fiber. The same holds for the map `P_{> x} → Q_{> f x}`. -/
theorem exists_card_le_of_Ioi {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q]
    [DecidableEq P] [DecidableEq Q] {R : Type*} [CommRing R] [Nontrivial R] (f : P →o Q)
    (hf : StrictMono f) (hfib : ∀ y, IsCohenMacaulay R Δ[{p | f p ≤ y}])
    (hdim : ∀ y, ∀ ρ ∈ Δ[Set.Iic y], ∃ σ ∈ Δ[{p | f p ≤ y}], ρ.card ≤ σ.card) {x : P}
    (y : Set.Ioi (f x)) (ρ : Finset (Set.Ioi (f x))) (hρ : ρ ∈ Δ[Set.Iic y]) :
    ∃ σ ∈ Δ[{p : Set.Ioi x | (⟨f p.1, hf p.2⟩ : Set.Ioi (f x)) ≤ y}], ρ.card ≤ σ.card := by
  classical
  have := Fintype.ofFinite Q
  -- a longest chain below `f x`
  obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun M : Finset Q => M = ∅ ∨ M ∈ Δ[Set.Iio (f x)]) Finset.card
    ⟨∅, by simp⟩
  have hM' : (∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a) ∧ ∀ a ∈ M, a < f x := by
    rcases (Finset.mem_filter.1 hM).2 with rfl | h
    · simp
    · exact (mem_fullSub_orderComplex.1 h).2
  obtain ⟨hρne, hρch, hρy⟩ := mem_fullSub_orderComplex.1 hρ
  -- it is extended by `f x` and by the chain `ρ`
  have hchain : insert (f x) M ∪ ρ.image Subtype.val ∈ Δ[Set.Iic y.1] := by
    have h₁ : ∀ a ∈ insert (f x) M, a ≤ f x := fun a ha => by
      rcases Finset.mem_insert.1 ha with rfl | ha
      exacts [le_rfl, (hM'.2 a ha).le]
    have h₂ : ∀ b ∈ ρ.image Subtype.val, f x < b ∧ b ≤ y.1 := fun b hb => by
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
      exact ⟨b.2, hρy b hb'⟩
    refine mem_fullSub_orderComplex.2 ⟨(Finset.insert_nonempty _ _).mono
      Finset.subset_union_left, fun a ha b hb => ?_, fun a ha => ?_⟩
    · rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
      · rcases Finset.mem_insert.1 ha with rfl | ha'
        · exact Or.inr (h₁ b hb)
        · rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact Or.inl (h₁ a ha)
          · exact hM'.1 a ha' b hb'
      · exact Or.inl ((h₁ a ha).trans (h₂ b hb).1.le)
      · exact Or.inr ((h₁ b hb).trans (h₂ a ha).1.le)
      · obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
        exact hρch a ha' b hb'
    · rcases Finset.mem_union.1 ha with ha | ha
      · exact (h₁ a ha).trans (le_of_lt y.2)
      · exact (h₂ a ha).2
  have hcard : (insert (f x) M ∪ ρ.image Subtype.val).card = M.card + 1 + ρ.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_insert_of_notMem,
      Finset.card_image_of_injective _ Subtype.val_injective]
    · exact fun h => lt_irrefl _ (hM'.2 _ h)
    · rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hb
      rcases Finset.mem_insert.1 ha with h | h
      · exact (ne_of_gt b.2) h
      · exact lt_asymm (hM'.2 _ h) b.2
  obtain ⟨σ₀, hσ₀, hle₀⟩ := hdim y.1 _ hchain
  -- a chain through `x` in the fiber that is at least as long
  obtain ⟨N, hN, hxN, hNle⟩ := exists_mem_card_le_of_isCohenMacaulay
    (hfib y.1) (show x ∈ {p | f p ≤ y.1} from le_of_lt y.2) hσ₀
  have hNcard := card_chain_eq hN hxN
  have hlow : (N.filter (· < x)).card ≤ M.card := by
    rcases (N.filter (· < x)).eq_empty_or_nonempty with h0 | hne
    · rw [h0]
      simp
    · obtain ⟨h₁, h₂⟩ := image_mem_fullSub_orderComplex (T := Set.Iio (f x)) hf
        (fun p hp => hf hp)
        (filter_mem_fullSub_orderComplex (T := Set.Iio x) hN (· < x) (fun p _ hp => hp) hne)
      rw [← h₂]
      exact hMmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr h₁⟩)
  have hρpos := Finset.card_pos.2 hρne
  have hup : N.filter (x < ·) ∈
      Δ[Subtype.val '' {p : Set.Ioi x | (⟨f p.1, hf p.2⟩ : Set.Ioi (f x)) ≤ y}] :=
    filter_mem_fullSub_orderComplex hN _ (fun p hp hxp => ⟨⟨p, hxp⟩, hp, rfl⟩)
      (Finset.card_pos.1 (by omega))
  have hmap := map_fullSub_orderComplex_image (OrderEmbedding.subtype (· ∈ Set.Ioi x))
    {p : Set.Ioi x | (⟨f p.1, hf p.2⟩ : Set.Ioi (f x)) ≤ y}
  rw [show Subtype.val '' {p : Set.Ioi x | (⟨f p.1, hf p.2⟩ : Set.Ioi (f x)) ≤ y} =
    OrderEmbedding.subtype (· ∈ Set.Ioi x) ''
      {p : Set.Ioi x | (⟨f p.1, hf p.2⟩ : Set.Ioi (f x)) ≤ y} from rfl, ← hmap] at hup
  obtain ⟨σ, hσ, hσN⟩ := mem_map_iff.1 hup
  refine ⟨σ, hσ, ?_⟩
  have : σ.card = (N.filter (x < ·)).card := by
    rw [← hσN, Finset.card_image_of_injective _
      (OrderEmbedding.subtype (· ∈ Set.Ioi x)).injective]
  omega

section Fibers

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q] [DecidableEq P]
  [DecidableEq Q]

/-- **The connectivity of `Δ(P)` for a map to a Cohen–Macaulay poset.** Let `f : P → Q` be strictly
monotone, where `Q` is homotopy Cohen–Macaulay. Suppose that every fiber `f⁻¹(Q_{≤ y})` has at least
the dimension of `Q_{≤ y}` and is connected up to its dimension. Then `Δ(P)` is
connected up to its dimension. -/
theorem isConnBelowDim_of_fibers (f : P →o Q) (hf : StrictMono f)
    (hQ : IsHomotopyCohenMacaulay (orderComplex Q).toPreAbstractSimplicialComplex)
    (hfib : ∀ y, IsConnBelowDim Δ[{p | f p ≤ y}])
    (hdim : ∀ y, ∀ ρ ∈ Δ[Set.Iic y], ∃ σ ∈ Δ[{p | f p ≤ y}], ρ.card ≤ σ.card) :
    IsConnBelowDim (orderComplex P).toPreAbstractSimplicialComplex := by
  classical
  have := Fintype.ofFinite Q
  intro τ hτ
  rw [← fullSub_univ (orderComplex P).toPreAbstractSimplicialComplex] at hτ
  obtain ⟨hτQ, hcard⟩ := image_mem_fullSub_orderComplex (T := Set.univ) hf (fun _ _ => trivial) hτ
  have hQ' : IsHomotopyCohenMacaulay (Δ[(Set.univ : Set Q)]) := by rwa [fullSub_univ]
  refine (IsConnBelow.homeomorph_iff (realizationHomeomorph _) _).1
    (Nerve.isConnBelow_orderComplex_of_fibers f ?_ fun y => ?_)
  · refine (IsConnBelow.homeomorph_iff (realizationHomeomorph _) _).2 ?_
    have := hQ'.isConnBelow hτQ
    rwa [hcard, fullSub_univ] at this
  -- a chain through `y` that is as long as the image of `τ`
  obtain ⟨M, hM, hyM, hMτ⟩ := exists_mem_card_le_of_isCohenMacaulay (R := ℤ)
    hQ'.isCohenMacaulay (Set.mem_univ y) hτQ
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
  have hfiber : IsConnBelow (M.filter (· < y)).card
      (Realization (orderComplex {x : P // f x ≤ y})) := by
    refine (IsConnBelow.homeomorph_iff (orderComplexHomeomorph (OrderEmbedding.subtype _)) _).2 ?_
    have h := (hfib y σ hσ).mono (by omega : (M.filter (· < y)).card ≤ σ.card - 1)
    rw [show Set.range (OrderEmbedding.subtype fun x : P => f x ≤ y) = {p | f p ≤ y} from
      Set.ext fun p => ⟨fun ⟨q, hq⟩ => hq ▸ q.2, fun h => ⟨⟨p, h⟩, rfl⟩⟩]
    exact h
  by_cases hemp : IsEmpty {z : Q // y < z}
  · refine Or.inl ⟨hemp, hfiber.mono ?_⟩
    have : M.filter (y < ·) = ∅ := Finset.filter_eq_empty_iff.2 fun z _ hz => hemp.false ⟨z, hz⟩
    rw [this, Finset.card_empty] at hMcard
    omega
  · refine Or.inr ⟨_, (M.filter (y < ·)).card - 1, by omega, hfiber, ?_⟩
    have hup := (isHomotopyCohenMacaulay_orderComplex_Ioi (fun τ _ => τ.card_le_univ) hQ
      y).isConnBelowDim
    rcases (M.filter (y < ·)).eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.card_empty]
      rw [not_isEmpty_iff] at hemp
      exact (isConnBelow_zero _).2 ⟨vertex _ hemp.some⟩
    · refine (IsConnBelow.homeomorph_iff (orderComplexHomeomorph (OrderEmbedding.subtype _)) _).2 ?_
      rw [show Set.range (OrderEmbedding.subtype fun z : Q => y < z) = Set.Ioi y from
        Set.ext fun p => ⟨fun ⟨q, hq⟩ => hq ▸ q.2, fun h => ⟨⟨p, h⟩, rfl⟩⟩]
      exact isConnBelowDim_orderComplex_coe_iff.1 hup _
        (filter_mem_fullSub_orderComplex hM _ (fun x _ hx => hx) hne)

/-- **Quillen's theorem on Cohen–Macaulay posets**, homotopy form (D. Quillen, *Homotopy properties
of the poset of nontrivial p-subgroups of a group*, 1978). Let `f : P → Q` be a strictly
monotone map of finite posets. If `Q` is homotopy Cohen–Macaulay, and every fiber `f⁻¹(Q_{≤ y})` is
homotopy Cohen–Macaulay of the same dimension as `Q_{≤ y}`, then `P` is homotopy Cohen–Macaulay.
The condition on the dimension is stated in the form that every chain in `Q_{≤ y}` has at most as
many elements as some chain in the fiber. -/
theorem isHomotopyCohenMacaulay_of_fibers (f : P →o Q) (hf : StrictMono f)
    (hQ : IsHomotopyCohenMacaulay (orderComplex Q).toPreAbstractSimplicialComplex)
    (hfib : ∀ y, IsHomotopyCohenMacaulay Δ[{p | f p ≤ y}])
    (hdim : ∀ y, ∀ ρ ∈ Δ[Set.Iic y], ∃ σ ∈ Δ[{p | f p ≤ y}], ρ.card ≤ σ.card) :
    IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex := by
  classical
  have := Fintype.ofFinite P
  have := Fintype.ofFinite Q
  have hfib' (y : Q) : IsHomotopyCohenMacaulay
      (orderComplex {p | f p ≤ y}).toPreAbstractSimplicialComplex :=
    isHomotopyCohenMacaulay_orderComplex_coe_iff.2 (hfib y)
  refine isHomotopyCohenMacaulay_orderComplex_of_intervals
    (isConnBelowDim_of_fibers f hf hQ (fun y => (hfib y).isConnBelowDim) hdim) (fun x => ?_)
    (fun x => ?_) fun x y hxy => ?_
  · -- `P_{< x}` is a lower interval of the fiber of `f x`
    have h := (isHomotopyCohenMacaulay_orderComplex_Iio (fun τ _ => τ.card_le_univ) (hfib' (f x))
      ⟨x, le_rfl⟩).isConnBelowDim
    rw [isConnBelowDim_orderComplex_coe_coe_iff (C := Set.Iio x)] at h
    · exact isConnBelowDim_orderComplex_coe_iff.2 h
    · ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · exact fun hp => ⟨⟨p, f.monotone (le_of_lt hp)⟩, hp, rfl⟩
  · -- `P_{> x}` maps to `Q_{> f x}`
    let g : Set.Ioi x →o Set.Ioi (f x) := ⟨fun p => ⟨f p.1, hf p.2⟩, fun a b h => f.monotone h⟩
    refine isConnBelowDim_of_fibers g (fun a b h => hf h)
      (isHomotopyCohenMacaulay_orderComplex_Ioi (fun τ _ => τ.card_le_univ) hQ (f x))
      (fun y => ?_) fun y ρ hρ => ?_
    · have h := (isHomotopyCohenMacaulay_orderComplex_Ioi (fun τ _ => τ.card_le_univ)
        (hfib' y.1) ⟨x, le_of_lt y.2⟩).isConnBelowDim
      rw [isConnBelowDim_orderComplex_coe_coe_iff (C := {p | x < p ∧ f p ≤ y.1})] at h
      · refine isConnBelowDim_orderComplex_coe_iff.1
          ((isConnBelowDim_orderComplex_coe_coe_iff ?_).2 h)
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
    · exact exists_card_le_of_Ioi (R := ℤ) f hf (fun y => (hfib y).isCohenMacaulay) hdim y ρ hρ
  · -- the interval lies in the fiber of `f y`
    have h := (isHomotopyCohenMacaulay_orderComplex_Ioo (fun τ _ => τ.card_le_univ) (hfib' (f y))
      (x := ⟨x, f.monotone hxy.le⟩) (y := ⟨y, le_rfl⟩) hxy).isConnBelowDim
    rw [isConnBelowDim_orderComplex_coe_coe_iff (C := Set.Ioo x y)] at h
    · exact isConnBelowDim_orderComplex_coe_iff.2 h
    · ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · exact fun hp => ⟨⟨p, f.monotone (le_of_lt hp.2)⟩, hp, rfl⟩

end Fibers

end TopComb
